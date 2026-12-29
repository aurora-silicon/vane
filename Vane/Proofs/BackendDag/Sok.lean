module

import all Vane.Backend.ValidateDag
import Vane.Proofs.ProofHelpers
import Vane.Proofs.BackendDag.Conv
import Vane.Proofs.BackendDag.Shared
public import Vane.Proofs.BackendDag.Core.NeNorm
import Vane.Proofs.BackendDag.Core

public section

/-!
# BackendDag `Sok`

SOK channel-split dense conv soundness (Pattern 1A & Pattern 1B): `SokSlicesMatch`, `SokPartition`, slice collection and materialized copy soundness.
-/

namespace Vane.Proofs

open Vane.Binary Vane.Float16 Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify
open Vane.Lut Vane.Pe Vane.Pool Vane.IR Vane.Ane Vane.Spec Vane.Spec.Machine
open Vane.Backend.ValidatePe Vane.Backend.ValidateNeAct Vane.Backend.ValidateDag
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 3b. SOK Channel-Split Dense Conv Soundness (Pattern 1A & Pattern 1B)
-- ============================================================================

/-- Every collected SOK output slice `(r, sd, c0)` is valid and matches the corresponding
    channel slice `[c0, c0 + sd.c)` of `fullOutT` in `st`. -/
@[expose]
def SokSlicesMatch (st : ProgState) (outDims : TensorDims) (fullOutT : Tensor UInt16 outDims)
    (slices : List (MemRegion × TensorDims × Nat)) : Prop :=
  ∀ r sd c0, (r, sd, c0) ∈ slices →
    ∃ (hH : sd.h = outDims.h) (hW : sd.w = outDims.w) (_hC : 0 < sd.c) (hBound : c0 + sd.c ≤ outDims.c),
      RegionValid r sd ∧
      RegionMatches st r sd (fun ch row col =>
        fullOutT ⟨c0 + ch.val, by have := ch.isLt; omega⟩
          ⟨row.val, hH ▸ row.isLt⟩
          ⟨col.val, hW ▸ col.isLt⟩)

/-- Contiguous partition of channel interval `[lo, hi)` by a list of SOK slices. -/
@[expose]
def SokPartition : Nat → Nat → List (MemRegion × TensorDims × Nat) → Prop
  | lo, hi, [] => lo = hi
  | lo, hi, (_, sd, c0) :: rest =>
    c0 = lo ∧ 0 < sd.c ∧ c0 + sd.c ≤ hi ∧ SokPartition (c0 + sd.c) hi rest

private theorem array_extract_3d_getD {α : Type} (arr : Array α) (d : α)
    {outC inC taps cOff dc ch ci tp : Nat}
    (hSz : arr.size = outC * inC * taps) (hBound : cOff + dc ≤ outC)
    (hCh : ch < dc) (hCi : ci < inC) (hTp : tp < taps) :
    (arr.extract (cOff * inC * taps) ((cOff + dc) * inC * taps)).getD ((ch * inC + ci) * taps + tp) d =
    arr.getD (((cOff + ch) * inC + ci) * taps + tp) d := by
  have hHi : (cOff + dc) * inC * taps ≤ arr.size := by
    rw [hSz]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hBound)
  have hAdd : (cOff + dc) * inC * taps = cOff * inC * taps + dc * inC * taps := by
    rw [Nat.add_mul, Nat.add_mul]
  have hOffEq : cOff * inC * taps + ((ch * inC + ci) * taps + tp) = ((cOff + ch) * inC + ci) * taps + tp := by
    simp only [Nat.add_mul, Nat.add_assoc]
  rw [hAdd, array_extract_add_getD arr d (hAdd ▸ hHi) (mul_add_lt_mul (mul_add_lt_mul hCh hCi) hTp), hOffEq]

private theorem intCodeAt_extract (codes : ByteArray)
    {outC inC taps cOff dc ch ci tp : Nat}
    (hSz : codes.size = outC * inC * taps) (hBound : cOff + dc ≤ outC)
    (hCh : ch < dc) (hCi : ci < inC) (hTp : tp < taps) :
    intCodeAt (codes.extract (cOff * inC * taps) ((cOff + dc) * inC * taps)) ((ch * inC + ci) * taps + tp) =
    intCodeAt codes (((cOff + ch) * inC + ci) * taps + tp) := by
  have h : ∀ (bs : ByteArray) i, intCodeAt bs i = bs.data.getD i 0 := by
    intro bs i; cases bs; rfl
  rw [h, h, ByteArray.data_extract]
  exact array_extract_3d_getD codes.data 0 hSz hBound hCh hCi hTp

private theorem sokSlicesMatch_cons_frame {st st1 : ProgState} {outDims : TensorDims} {fullOutT : Tensor UInt16 outDims}
    {acc : List (MemRegion × TensorDims × Nat)} {dst : MemRegion} {dc cOff taskId : Nat} {stages : List L2Range} {sliceLoc allLoc : LiveLocMap}
    (hDcPos : 0 < dc) (hDcBound : cOff + dc ≤ outDims.c) (hDstV : RegionValid dst { outDims with c := dc })
    (hDstM : RegionMatches st1 dst { outDims with c := dc } (fun ch row col => fullOutT ⟨cOff + ch.val, add_lt_of_lt_bound ch.isLt hDcBound⟩ ⟨row.val, row.isLt⟩ ⟨col.val, col.isLt⟩))
    (hAccM : SokSlicesMatch st outDims fullOutT acc) (hSliceLoc : ∀ r sd c0, (r, sd, c0) ∈ acc → (0, r, sd, true) ∈ sliceLoc)
    (hSub : ∀ e ∈ sliceLoc, e ∈ allLoc) (hDisj : checkDisjointAll dst { outDims with c := dc } taskId allLoc = .ok ())
    (hStage : checkStageDisjointAll stages taskId allLoc = .ok ()) (hFrame : FramePred dst { outDims with c := dc } stages st st1) :
    SokSlicesMatch st1 outDims fullOutT ((dst, { outDims with c := dc }, cOff) :: acc) := fun r sd c0 hm => by
  rcases List.mem_cons.mp hm with heq | hm'
  · cases heq; exact ⟨rfl, rfl, hDcPos, hDcBound, hDstV, hDstM⟩
  · obtain ⟨hsh, hsw, hsc, hsb, hrv, hrm⟩ := hAccM r sd c0 hm'; have hInAll := hSub _ (hSliceLoc r sd c0 hm')
    exact ⟨hsh, hsw, hsc, hsb, hrv, hFrame r sd _ hrv hrm (checkDisjointAll_elim hDisj 0 r sd true hInAll) (checkStageDisjointAll_elim hStage 0 r sd true hInAll)⟩

@[expose]
def SokCollectPost (hwx : ByteArray) (info : HwxInfo) (out0 : ValidatedSurface) (totalTasks : Nat) (outDims : TensorDims)
    (fullOutT : Tensor UInt16 outDims) (vEnv : DagEnv) (baseLoc : LiveLocMap) (forbidOutputSurf : Bool)
    (taskId nextTaskId : Nat) (tasks remTasks : List DecodedTask) (slices : List (MemRegion × TensorDims × Nat)) (st : ProgState) : Prop :=
  ∃ (tsConsumed : List DecodedTask) (stFinal : ProgState), tasks = tsConsumed ++ remTasks ∧ nextTaskId = taskId + tsConsumed.length ∧
    Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧ LiveStateMatch out0 vEnv baseLoc stFinal ∧
    SokSlicesMatch stFinal outDims fullOutT slices ∧ SokPartition 0 outDims.c slices ∧ stFinal.inputs = st.inputs ∧
    (forbidOutputSurf = true → stFinal.outputs = st.outputs)

private theorem sok_done_return {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks : Nat}
    {outDims : TensorDims} {fullOutT : Tensor UInt16 outDims} {vEnv : DagEnv} {baseLoc : LiveLocMap} {forbidOutputSurf : Bool}
    {cOff taskId nextTaskId : Nat} {acc slices : List (MemRegion × TensorDims × Nat)} {tasks remTasks : List DecodedTask} {st : ProgState} {cond : Bool} {errMsg : String}
    (hInv : LiveStateMatch out0 vEnv baseLoc st) (hAccM : SokSlicesMatch st outDims fullOutT acc) (hPart : SokPartition 0 cOff acc.reverse)
    (hVal : (if (cOff == outDims.c && cond) = true then Except.ok (acc.reverse, taskId, tasks) else Except.error errMsg) = Except.ok (slices, nextTaskId, remTasks)) :
    SokCollectPost hwx info out0 totalTasks outDims fullOutT vEnv baseLoc forbidOutputSurf taskId nextTaskId tasks remTasks slices st := by
  obtain ⟨hDone, hEq⟩ := except_ite_ok_error hVal
  rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩; rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hDone
  exact ⟨[], st, rfl, rfl, rfl, hInv, fun r sd c0 hm => hAccM r sd c0 (List.mem_reverse.mp hm), hDone.1 ▸ hPart, rfl, fun _ => rfl⟩

private theorem sok_recover_src
    {out0 : ValidatedSurface} {vEnv : DagEnv} {baseLoc : LiveLocMap} {st : ProgState}
    {inDims : TensorDims} {srcReg : MemRegion} {t : Tensor UInt16 inDims}
    (hInv : LiveStateMatch out0 vEnv baseLoc st)
    (hSrcInBase : ∃ inId srcNorm, (inId, srcReg, inDims, srcNorm) ∈ baseLoc ∧
      lookupDagVal vEnv inId = some ⟨inDims, t⟩) :
    RegionMatches st srcReg inDims t := by
  rcases hSrcInBase with ⟨inId, srcNorm, hSrcMem, hSrcLu⟩
  exact elimLive hInv hSrcMem fun _ t' ht'Lu hSrcM' _ => by
    rw [hSrcLu] at ht'Lu
    exact (eq_of_heq (Sigma.mk.inj (Option.some.inj ht'Lu)).2) ▸ hSrcM'

private theorem sokPartition_snoc :
    ∀ {xs : List (MemRegion × TensorDims × Nat)} {lo mid hi : Nat} {r : MemRegion} {sd : TensorDims},
      SokPartition lo mid xs → 0 < sd.c → mid + sd.c = hi →
      SokPartition lo hi (xs ++ [(r, sd, mid)]) := by
  intro xs
  induction xs with
  | nil =>
    intro lo mid hi r sd hP hc hEq
    dsimp only [SokPartition] at hP ⊢; subst hP; exact ⟨rfl, hc, Nat.le_of_eq hEq, hEq⟩
  | cons hd tl ih =>
    intro lo mid hi r sd hP hc hEq
    rcases hd with ⟨r0, sd0, c0⟩
    rcases hP with ⟨h1, h2, h3, hRest⟩
    exact ⟨h1, h2, Nat.le_trans h3 (hEq ▸ Nat.le_add_right _ _), ih hRest hc hEq⟩

private theorem sokPartition_mem_of_lt :
    ∀ {xs : List (MemRegion × TensorDims × Nat)} {lo hi ch : Nat},
      SokPartition lo hi xs → lo ≤ ch → ch < hi →
      ∃ r sd c0, (r, sd, c0) ∈ xs ∧ c0 ≤ ch ∧ ch < c0 + sd.c := by
  intro xs
  induction xs with
  | nil =>
    intro lo hi ch hP hLo hHi
    dsimp only [SokPartition] at hP; exact absurd (Nat.lt_of_le_of_lt hLo (hP ▸ hHi)) (Nat.lt_irrefl _)
  | cons hd tl ih =>
    intro lo hi ch hP hLo hHi
    rcases hd with ⟨r0, sd0, c0⟩
    rcases hP with ⟨h1, _, _, hRest⟩
    by_cases hlt : ch < c0 + sd0.c
    · exact ⟨r0, sd0, c0, List.mem_cons_self .., h1.symm ▸ hLo, hlt⟩
    · obtain ⟨r, sd, c, hm, hL, hU⟩ := ih hRest (Nat.le_of_not_lt hlt) hHi
      exact ⟨r, sd, c, List.mem_cons_of_mem _ hm, hL, hU⟩

private theorem forIn_except_guard_list {α : Type} (p : α → Bool) (msg : α → String)
    (xs : List α)
    (hOk : forIn xs () (fun x _ => do guardOk (p x) (msg x); pure (ForInStep.yield ())) = .ok ()) :
    ∀ x ∈ xs, p x = true :=
  fun x hm => guardOk_ok_dag (forIn_list_except_unit hOk x hm)

private theorem shiftBiasWordsList?_props {sh : UInt16} :
    ∀ {ws us : List UInt16}, shiftBiasWordsList? sh ws = some us →
      us.length = ws.length ∧
      ∀ i (hi : i < ws.length), shiftBiasWord? sh ws[i] = us[i]? := by
  intro ws
  induction ws with
  | nil => intro us h; cases h; exact ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | cons w ws ih =>
    intro us h
    unfold shiftBiasWordsList? at h
    cases hw : shiftBiasWord? sh w with
    | none => rw [hw] at h; cases h
    | some u =>
      rw [hw] at h
      cases hws : shiftBiasWordsList? sh ws with
      | none => rw [hws] at h; cases h
      | some us' =>
        rw [hws] at h; cases h
        rcases ih hws with ⟨hlen, hget⟩
        refine ⟨by simp only [List.length_cons, hlen], fun i hi => ?_⟩
        cases i with | zero => exact hw | succ i' => exact hget i' (Nat.lt_of_succ_lt_succ hi)

private theorem shiftBiasWordsList?_of_forall {sh : UInt16} :
    ∀ {ws : List UInt16} {f : Nat → UInt16},
      (∀ i (hi : i < ws.length), shiftBiasWord? sh ws[i] = some (f i)) →
      ∃ us : List UInt16, shiftBiasWordsList? sh ws = some us ∧
        us.length = ws.length ∧
        ∀ i, i < ws.length → us[i]? = some (f i) := by
  intro ws
  induction ws with
  | nil => intro _ _; exact ⟨[], rfl, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | cons w ws ih =>
    intro f hall
    have h0 : shiftBiasWord? sh w = some (f 0) := hall 0 (Nat.zero_lt_succ _)
    obtain ⟨us', hws, hlen, hget⟩ := ih (f := fun j => f (j + 1)) fun j hj => hall (j + 1) (Nat.succ_lt_succ hj)
    refine ⟨f 0 :: us', by unfold shiftBiasWordsList?; rw [h0, hws], by simp only [List.length_cons, hlen], fun i hi => ?_⟩
    cases i with | zero => rfl | succ i' => exact hget i' (Nat.lt_of_succ_lt_succ hi)

theorem effectiveConvBias?_slice {cout cOff dc : Nat}
    {bias? : Option (Array UInt16)} {act : ConvActDesc} {effBias? : Option (Array UInt16)}
    (hEff : effectiveConvBias? cout bias? act = some effBias?)
    (hBSz : ∀ b, bias? = some b → b.size = cout) (hBound : cOff + dc ≤ cout) :
    ∃ sliceEffBias?,
      effectiveConvBias? dc (bias?.map fun b => b.extract cOff (cOff + dc)) act = some sliceEffBias? ∧
      ∀ ch, ch < dc →
        (match (generalizing := false) sliceEffBias? with | none => 0x0000 | some b => b.getD ch 0x0000) =
        (match (generalizing := false) effBias? with | none => 0x0000 | some b => b.getD (cOff + ch) 0x0000) := by
  unfold effectiveConvBias? at hEff ⊢
  cases hSh : act.inputShift? with
  | none =>
    simp only [hSh, Option.some.injEq] at hEff ⊢; subst hEff
    refine ⟨bias?.map fun b => b.extract cOff (cOff + dc), rfl, fun ch hch => ?_⟩
    cases hbi : bias? with
    | none => rfl
    | some b => simp only [Option.map_some]; exact array_extract_add_getD b 0x0000 ((hBSz b hbi).symm ▸ hBound) hch
  | some sh =>
    simp only [hSh] at hEff ⊢
    cases hFin : f16IsFinite sh with | false => rw [hFin] at hEff; cases hEff | true =>
    simp only [hFin, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEff ⊢
    cases hbi : bias? with
    | none =>
      simp only [hbi, Option.map_none, Option.some.injEq] at hEff ⊢; subst hEff
      exact ⟨some (Array.replicate dc sh), rfl, fun ch hch => by
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, hch, add_lt_of_lt_bound hch hBound, ↓reduceIte]⟩
    | some b =>
      have hBSz' := hBSz b hbi; have hBoundB : cOff + dc ≤ b.size := hBSz'.symm ▸ hBound
      simp only [hbi, Option.map_some, hBSz', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hEff ⊢
      cases hList : shiftBiasWordsList? sh b.toList with | none => rw [hList] at hEff; cases hEff | some fullUs =>
      simp only [hList, Option.map_some, Option.some.injEq] at hEff; subst hEff
      rcases shiftBiasWordsList?_props hList with ⟨hFullLen, hFullGet⟩
      let bSlice := b.extract cOff (cOff + dc)
      have hSliceSz : bSlice.size = dc := array_extract_add_size b hBoundB
      have hSliceLen : bSlice.toList.length = dc := by rw [Array.length_toList]; exact hSliceSz
      have hSliceAll : ∀ i (hi : i < bSlice.toList.length), shiftBiasWord? sh bSlice.toList[i] = some (fullUs.getD (cOff + i) 0x0000) := by
        intro i hi; have hiDc : i < dc := hSliceLen ▸ hi; have hiB := add_lt_of_lt_bound hiDc hBoundB
        have h1 : bSlice.getD i 0x0000 = b.getD (cOff + i) 0x0000 := array_extract_add_getD b 0x0000 hBoundB hiDc
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (hSliceSz.symm ▸ hiDc),
          Array.getElem?_eq_getElem hiB, Option.getD_some] at h1
        have hlt : cOff + i < fullUs.length := hFullLen.symm ▸ Array.length_toList ▸ hiB
        have hfg := hFullGet (cOff + i) (Array.length_toList ▸ hiB); rw [List.getElem?_eq_getElem hlt] at hfg
        rw [show bSlice.toList[i] = b.toList[cOff + i]'(Array.length_toList ▸ hiB) by simpa only [Array.getElem_toList] using h1]
        simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] using hfg
      obtain ⟨sliceUs, hSliceList, _, hSliceUsGet⟩ := shiftBiasWordsList?_of_forall hSliceAll
      have hSliceBne : (bSlice.size != dc) = false := by rw [hSliceSz, bne_self_eq_false]
      simp only [bSlice] at hSliceBne hSliceList
      simp only [hSliceBne, Bool.false_eq_true, ↓reduceIte, hSliceList, Option.map_some]
      exact ⟨some sliceUs.toArray, rfl, fun ch hch => by
        have h2l : cOff + ch < fullUs.length := hFullLen.symm ▸ Array.length_toList ▸ add_lt_of_lt_bound hch hBoundB
        simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, hSliceUsGet ch (hSliceLen.symm ▸ hch),
          Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2l]⟩

private theorem evalNeConvPixel_shift_oc
    {hin win cinW kh kw sy sx pt pl cOff oc oy ox : Nat}
    {readIn : Nat → Nat → Nat → UInt16}
    {w1 w2 : Nat → Nat → Nat → UInt16} {b1 b2 : Nat → UInt16}
    (hB : b1 oc = b2 (cOff + oc))
    (hW : ∀ ci < cinW, ∀ tp < kh * kw, ∀ x : UInt16,
      macProd x (w1 oc ci tp) = macProd x (w2 (cOff + oc) ci tp)) :
    evalNeConvPixel hin win cinW kh kw sy sx pt pl false readIn w1 b1 oc oy ox =
    evalNeConvPixel hin win cinW kh kw sy sx pt pl false readIn w2 b2 (cOff + oc) oy ox :=
  evalNeConvPixel_congr (weightAt2 := fun o ci tp => w2 (cOff + o) ci tp) (biasAt2 := fun o => b2 (cOff + o))
    hB hW (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ _ _ _ _ => rfl)

section Sok
variable {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks : Nat}
  {outDims : TensorDims} {vEnv : DagEnv} {baseLoc : LiveLocMap} {forbidOutputSurf : Bool}

private theorem sok_collect_step_glue {fullOutT : Tensor UInt16 outDims} {sliceLoc : LiveLocMap}
    {cOff dc taskId nextTaskId : Nat} {task : DecodedTask} {rest remTasks : List DecodedTask}
    {dst : MemRegion} {stages : List L2Range} {acc slices : List (MemRegion × TensorDims × Nat)} {st st1 : ProgState}
    (hDcPos : 0 < dc) (hDcBound : cOff + dc ≤ outDims.c) (hStep1 : Machine.stepTask hwx info totalTasks taskId task st = .ok st1)
    (hDstV : RegionValid dst { outDims with c := dc }) (hOuts1 : ∃ y, st1.outputs = #[(out0, y)])
    (hDstM1 : RegionMatches st1 dst { outDims with c := dc } (fun ch row col => fullOutT ⟨cOff + ch.val, add_lt_of_lt_bound ch.isLt hDcBound⟩ ⟨row.val, row.isLt⟩ ⟨col.val, col.isLt⟩))
    (hOutPres1 : OutputsPreservedOutside out0 dst { outDims with c := dc } st st1) (hFrame1 : FramePred dst { outDims with c := dc } stages st st1)
    (hNoOutF : forbidOutputSurf = true → ∀ a sp, dst.target ≠ .outputSurf a sp)
    (hDisjAll : checkDisjointAll dst { outDims with c := dc } taskId (sliceLoc ++ baseLoc) = .ok ())
    (hStageAll : checkStageDisjointAll stages taskId (sliceLoc ++ baseLoc) = .ok ())
    (hInv : LiveStateMatch out0 vEnv baseLoc st) (hAccM : SokSlicesMatch st outDims fullOutT acc) (hPart : SokPartition 0 cOff acc.reverse)
    (hSliceLoc : ∀ r sd c0, (r, sd, c0) ∈ acc → (0, r, sd, true) ∈ sliceLoc)
    (hRec : LiveStateMatch out0 vEnv baseLoc st1 → SokSlicesMatch st1 outDims fullOutT ((dst, { outDims with c := dc }, cOff) :: acc) →
      SokPartition 0 (cOff + dc) ((dst, { outDims with c := dc }, cOff) :: acc).reverse →
      (∀ r sd c0, (r, sd, c0) ∈ (dst, { outDims with c := dc }, cOff) :: acc → (0, r, sd, true) ∈ (0, dst, { outDims with c := dc }, true) :: sliceLoc) →
      SokCollectPost hwx info out0 totalTasks outDims fullOutT vEnv baseLoc forbidOutputSurf (taskId + 1) nextTaskId rest remTasks slices st1) :
    SokCollectPost hwx info out0 totalTasks outDims fullOutT vEnv baseLoc forbidOutputSurf taskId nextTaskId (task :: rest) remTasks slices st := by
  have hInv1 := liveStateMatch_frame hInv hOuts1 (fun _ h => List.mem_append_right _ h) hDisjAll hStageAll hFrame1
  have hAccM1 := sokSlicesMatch_cons_frame hDcPos hDcBound hDstV hDstM1 hAccM hSliceLoc (fun _ h => List.mem_append_left _ h) hDisjAll hStageAll hFrame1
  have hPart1 : SokPartition 0 (cOff + dc) ((dst, { outDims with c := dc }, cOff) :: acc).reverse := by rw [List.reverse_cons]; exact sokPartition_snoc hPart hDcPos rfl
  have hSliceLoc1 : ∀ r sd c0, (r, sd, c0) ∈ (dst, { outDims with c := dc }, cOff) :: acc → (0, r, sd, true) ∈ (0, dst, { outDims with c := dc }, true) :: sliceLoc := fun r sd c0 hm => by
    rcases List.mem_cons.mp hm with heq | hm'
    · cases heq; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (hSliceLoc r sd c0 hm')
  rcases hRec hInv1 hAccM1 hPart1 hSliceLoc1 with ⟨tsRest, stFinal, hTasksRest, hNextId, hRunRest, hInvF, hSlicesF, hPartF, hInF, hOutF⟩
  exact ⟨task :: tsRest, stFinal, by rw [hTasksRest]; rfl, by rw [hNextId, add_len_cons], by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]; exact hRunRest,
    hInvF, hSlicesF, hPartF, hInF.trans hOutPres1.1, fun hF => (hOutF hF).trans (hOutPres1.2.1 (hNoOutF hF))⟩

theorem collectSokConvSlices_sound {inDims : TensorDims} {kh kw sy sx pt pl : Nat}
    {weights : Array UInt16} {bias? : Option (Array UInt16)} {act : ConvActDesc} {effBias? : Option (Array UInt16)}
    {srcReg : MemRegion} {t : Tensor UInt16 inDims}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) (_hInPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w)
    (hSy : sy = 1 ∨ sy = 2) (hSx : sx = 1 ∨ sx = 2) (hActV : act.Valid) (hEff : effectiveConvBias? outDims.c bias? act = some effBias?)
    (hWSz : weights.size = outDims.c * inDims.c * (kh * kw)) (hBSz : ∀ b, bias? = some b → b.size = outDims.c)
    (hSrcInBase : ∃ inId srcNorm, (inId, srcReg, inDims, srcNorm) ∈ baseLoc ∧ lookupDagVal vEnv inId = some ⟨inDims, t⟩) :
    let taps := kh * kw
    let readIn (ch y x : Nat) : UInt16 := if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then t ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000
    let weightAt (oc ci tp : Nat) : UInt16 := weights.getD ((oc * inDims.c + ci) * taps + tp) 0x0000
    let biasAt (oc : Nat) : UInt16 := match (generalizing := false) effBias? with | none => 0x0000 | some b => b.getD oc 0x0000
    let fullOutT : Tensor UInt16 outDims := fun ch row col => act.eval (evalNeConvPixel inDims.h inDims.w inDims.c kh kw sy sx pt pl false readIn weightAt biasAt ch.val row.val col.val)
    ∀ (tasks : List DecodedTask) {cOff taskId nextTaskId : Nat} {acc slices : List (MemRegion × TensorDims × Nat)} {sliceLoc : LiveLocMap} {remTasks : List DecodedTask} {st : ProgState},
      LiveStateMatch out0 vEnv baseLoc st → SokSlicesMatch st outDims fullOutT acc → SokPartition 0 cOff acc.reverse →
      (∀ r sd c0, (r, sd, c0) ∈ acc → (0, r, sd, true) ∈ sliceLoc) →
      collectSokConvSlices hwx info out0 totalTasks inDims outDims kh kw sy sx pt pl weights bias? act srcReg baseLoc cOff taskId tasks acc sliceLoc forbidOutputSurf = .ok (slices, nextTaskId, remTasks) →
      SokCollectPost hwx info out0 totalTasks outDims fullOutT vEnv baseLoc forbidOutputSurf taskId nextTaskId tasks remTasks slices st := by
  intro taps readIn weightAt biasAt fullOutT tasks; induction tasks with
  | nil =>
    intro cOff taskId nextTaskId acc slices sliceLoc remTasks st hInv hAccM hPart _ hVal; unfold collectSokConvSlices at hVal
    by_cases hGe : cOff ≥ outDims.c <;> simp only [hGe, ↓reduceIte] at hVal
    · exact sok_done_return hInv hAccM hPart hVal
    · cases hVal
  | cons task rest ih =>
    intro cOff taskId nextTaskId acc slices sliceLoc remTasks st hInv hAccM hPart hSliceLoc hVal; unfold collectSokConvSlices at hVal
    by_cases hGe : cOff ≥ outDims.c
    · simp only [hGe, ↓reduceIte] at hVal; exact sok_done_return hInv hAccM hPart hVal
    · simp only [hGe, ↓reduceIte] at hVal
      refine eguard hVal fun hNodupB hV1 => eguardKind hV1 fun hCls hV2 => bd_ebind hV2 fun dTup _ hV3 => ?_; clear hVal hV1 hV2
      rcases dTup with ⟨_, _, _, dc, _, _⟩
      refine eguard hV3 fun hDcOk hV4 => ebindPair hV4 fun dst stages hConv hV5 => eguardForbid hV5 fun hNoOutF hV6 => ebindDisj hV6 fun hDisjAll hStageAll hRecVal => ?_; clear hV3 hV4 hV5 hV6
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hDcOk; rcases hDcOk with ⟨hDcPos, hDcBound⟩
      obtain ⟨sliceEffBias?, hSliceEff, hSliceChEq⟩ := effectiveConvBias?_slice hEff hBSz hDcBound
      obtain ⟨hDstV, st1, hStepNeConv, hOuts1, hDstM1, hOutPres1, hFrame1⟩ :=
        validateDagNeConv_sound (isDw := false) (outDims := { outDims with c := dc }) (hx := 1) (vy := 1) (edgePad := false)
          ⟨hDcPos, hOutPos.2.1, hOutPos.2.2⟩ hSy hSx (fun hc => by cases hc) hActV (by simpa only [Nat.mul_one] using hSliceEff) hInv.1 (sok_recover_src hInv hSrcInBase) hConv
      have hDstM1' : RegionMatches st1 dst { outDims with c := dc } (fun ch row col => fullOutT ⟨cOff + ch.val, add_lt_of_lt_bound ch.isLt hDcBound⟩ ⟨row.val, row.isLt⟩ ⟨col.val, col.isLt⟩) := by
        rcases hDstM1 with ⟨buf1, hRead1, hElem1⟩
        refine ⟨buf1, hRead1, fun ch row col => (hElem1 ch row col).trans (congrArg some ?_)⟩
        dsimp only [fullOutT]; simp only [Nat.div_one, Nat.mod_one, Nat.mul_one, Nat.add_zero, Bool.false_eq_true, ↓reduceIte]
        exact congrArg act.eval (evalNeConvPixel_shift_oc (cOff := cOff) (hSliceChEq ch.val ch.isLt) fun ci hci tp htp _ => by
          dsimp only [weightAt]; rw [array_extract_3d_getD weights 0x0000 hWSz hDcBound ch.isLt hci htp])
      exact sok_collect_step_glue hDcPos hDcBound (by rw [stepTask_of_nodup hNodupB, hCls]; exact hStepNeConv)
        hDstV hOuts1 hDstM1' hOutPres1 hFrame1 hNoOutF hDisjAll hStageAll hInv hAccM hPart hSliceLoc (fun h1 h2 h3 h4 => ih h1 h2 h3 h4 hRecVal)

private theorem foldQuantBiasesExact_size {storedScales biasWords : Array UInt16} {scalePexp bShift : Nat} {forcedShift? : Option Nat} {folded : Array UInt16}
    (hFold : Vane.Quant.foldQuantBiasesExact storedScales scalePexp biasWords forcedShift? = .ok (bShift, folded)) : folded.size = biasWords.size := by
  unfold Vane.Quant.foldQuantBiasesExact at hFold
  have hFold := (except_ite_error_ok (except_ite_error_ok (except_ite_prop_error_ok (except_ite_error_ok hFold).2).2).2).2
  cases forcedShift? with
  | none => rcases except_ite_ok_error hFold with ⟨_, hEq⟩; cases (Prod.mk.inj hEq).2; simp only [Array.size_map, Array.size_ofFn]
  | some fs =>
    dsimp only at hFold; by_cases hGt : fs > maxQuantBiasShift <;> simp only [hGt, ↓reduceIte] at hFold
    · cases hFold
    · rcases except_ite_ok_error hFold with ⟨_, hEq⟩; cases (Prod.mk.inj hEq).2; simp only [Array.size_map, Array.size_ofFn]

private theorem evalNeConvQuantIntPixel_shift_oc {hin win cin kh kw pt pl : Nat} {wKind : UInt32} {hasZP biasInKernel : Bool}
    {scalePexp biasShift cOff oc oy ox : Nat} {relu : Bool} {readIn : Nat → Nat → Nat → UInt16}
    {code1 code2 : Nat → Nat → Nat → UInt8} {zp1 zp2 : Nat → UInt8} {sc1 sc2 bias1 bias2 : Nat → UInt16}
    (hBias : biasInKernel = true → bias1 oc = bias2 (cOff + oc)) (hSc : sc1 oc = sc2 (cOff + oc))
    (hCode : ∀ ci < cin, ∀ ky < kh, ∀ kx < kw, code1 oc ci (ky * kw + kx) = code2 (cOff + oc) ci (ky * kw + kx)) (hZp : zp1 oc = zp2 (cOff + oc)) :
    evalNeConvQuantIntPixel hin win cin kh kw pt pl wKind hasZP biasInKernel scalePexp biasShift relu readIn code1 zp1 sc1 bias1 oc oy ox =
    evalNeConvQuantIntPixel hin win cin kh kw pt pl wKind hasZP biasInKernel scalePexp biasShift relu readIn code2 zp2 sc2 bias2 (cOff + oc) oy ox :=
  evalNeConvQuantIntPixel_congr (code2 := fun o ci tp => code2 (cOff + o) ci tp) (zp2 := fun o => zp2 (cOff + o))
    (sc2 := fun o => sc2 (cOff + o)) (bias2 := fun o => bias2 (cOff + o)) hBias hSc (fun _ _ _ _ => Iff.rfl) (fun ci hci ky hky kx hkx _ _ => by rw [hCode ci hci ky hky kx hkx, hZp])

private theorem evalNeConvQuantTensor_slice {inDims : TensorDims} {kh kw pt pl cOff dc : Nat}
    {qWeights : QuantConvWeights} {bias? : Option (Array UInt16)} {forcedBShift? : Option Nat} {act : ConvActDesc}
    {t : Tensor UInt16 inDims} {fullOutT : Tensor UInt16 outDims}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) (hDcPos : 0 < dc) (hDcBound : cOff + dc ≤ outDims.c)
    (hQWValid : qWeights.Valid outDims.c inDims.c (kh * kw)) (hBSz : ∀ b, bias? = some b → b.size = outDims.c)
    (hEvalQ : evalNeConvQuantTensor inDims outDims kh kw pt pl qWeights bias? act t = some fullOutT)
    (hForced : match (generalizing := false) qWeights, bias? with
      | .int _ _ storedScales scalePexp _ fbs?, some b => ∃ bShift folded, Vane.Quant.foldQuantBiasesExact storedScales scalePexp b fbs? = .ok (bShift, folded) ∧ forcedBShift? = some bShift
      | _, _ => forcedBShift? = none) :
    evalNeConvQuantTensor inDims { outDims with c := dc } kh kw pt pl (sliceQuantConvWeights qWeights cOff dc inDims.c (kh * kw) forcedBShift?)
      (bias?.map fun b => b.extract cOff (cOff + dc)) act t =
    some (fun ch row col => fullOutT ⟨cOff + ch.val, add_lt_of_lt_bound ch.isLt hDcBound⟩ ⟨row.val, row.isLt⟩ ⟨col.val, col.isLt⟩) := by
  let sliceOutDims : TensorDims := { outDims with c := dc }
  cases hQW : qWeights with
  | pal wWidth pal codes =>
    rw [hQW] at hEvalQ hQWValid; rcases hQWValid with ⟨_, _, _, hCSz, _⟩
    unfold evalNeConvQuantTensor at hEvalQ ⊢; simp only [sliceQuantConvWeights, Option.some.injEq] at hEvalQ ⊢
    funext ch row col; rw [← hEvalQ]; dsimp only; apply congrArg act.eval
    refine evalNeConvPixel_shift_oc (cOff := cOff) ?_ fun ci hci tp htp _ => by rw [array_extract_3d_getD codes 0 hCSz hDcBound ch.isLt hci htp]
    cases hbi : bias? with | none => rfl | some b => simpa only [Option.map_some] using array_extract_add_getD b 0x0000 ((hBSz b hbi).symm ▸ hDcBound) ch.isLt
  | int wKind codes storedScales scalePexp zeroPoints? fbs? =>
    rw [hQW] at hEvalQ hQWValid hForced; rcases hQWValid with ⟨_, hCSz, hScSz, _, _, hZpSz, _⟩
    let scSlice := if storedScales.size > 1 then storedScales.extract cOff (cOff + dc) else storedScales
    have hScAt : ∀ (ch : Fin sliceOutDims.c),
        (if scSlice.size == 1 then scSlice.getD 0 0x3c00 else scSlice.getD ch.val 0x3c00) =
        (if storedScales.size == 1 then storedScales.getD 0 0x3c00 else storedScales.getD (cOff + ch.val) 0x3c00) := fun ch => by
      rcases hScSz with h1 | hEq
      · have hEqS : scSlice = storedScales := by simp only [scSlice, h1, Nat.lt_irrefl, ↓reduceIte]
        rw [hEqS, h1]; rfl
      · by_cases hgt : storedScales.size > 1
        · have hEx : scSlice = storedScales.extract cOff (cOff + dc) := by simp only [scSlice, hgt, ↓reduceIte]
          have hBoundSc : cOff + dc ≤ storedScales.size := hEq.symm ▸ hDcBound
          have hExSz : scSlice.size = dc := hEx ▸ array_extract_add_size storedScales hBoundSc
          simp only [beq_false_of_ne (Nat.ne_of_gt hgt), Bool.false_eq_true, ↓reduceIte]
          by_cases hdc1 : dc = 1
          · have hch0 : ch.val = 0 := Nat.lt_one_iff.mp (by rw [← hdc1]; exact ch.isLt)
            rw [hExSz, hEx, hdc1, hch0]; simp only [beq_self_eq_true, ↓reduceIte]
            exact array_extract_add_getD storedScales 0x3c00 (hdc1 ▸ hBoundSc) Nat.zero_lt_one
          · rw [beq_false_of_ne (hExSz.symm ▸ hdc1)]; simp only [Bool.false_eq_true, ↓reduceIte, hEx]; exact array_extract_add_getD storedScales 0x3c00 hBoundSc ch.isLt
        · have h1 : storedScales.size = 1 := Nat.le_antisymm (Nat.le_of_not_lt hgt) (hEq.symm ▸ hOutPos.1)
          have hEqS : scSlice = storedScales := by simp only [scSlice, h1, Nat.lt_irrefl, ↓reduceIte]
          rw [hEqS, h1]; rfl
    have hZpAt : ∀ (ch : Fin sliceOutDims.c), (match Option.map (fun zps => zps.extract cOff (cOff + dc)) zeroPoints? with | none => (0 : UInt8) | some zps => zps.getD ch.val 0) =
        (match (generalizing := false) zeroPoints? with | none => 0 | some zps => zps.getD (cOff + ch.val) 0) := fun ch => by
      cases hzp : zeroPoints? with | none => rfl | some zps => simpa only [Option.map_some] using array_extract_add_getD zps 0 ((hZpSz zps hzp).symm ▸ hDcBound) ch.isLt
    have hHasZP : (zeroPoints?.map fun zps => zps.extract cOff (cOff + dc)).isSome = zeroPoints?.isSome := by cases zeroPoints? <;> rfl
    cases hbi : bias? with
    | none =>
      rw [hbi] at hEvalQ; unfold evalNeConvQuantTensor at hEvalQ ⊢; simp only [sliceQuantConvWeights, Option.map_none, Option.some.injEq] at hEvalQ ⊢
      funext ch row col; rw [← hEvalQ, hHasZP]; dsimp only; apply congrArg act.eval
      exact evalNeConvQuantIntPixel_shift_oc (cOff := cOff) (fun hc => by cases hc) (hScAt ch) (fun ci hci ky hky kx hkx => intCodeAt_extract codes hCSz hDcBound ch.isLt hci (mul_add_lt_mul hky hkx)) (hZpAt ch)
    | some b =>
      rw [hbi] at hEvalQ hForced; rcases hForced with ⟨bShift, folded, hFold, hFbsEq⟩
      have hbLen : b.size = outDims.c := hBSz b hbi
      have hFoldSl := foldQuantBiasesExact_slice hFold hDcPos (hbLen.symm ▸ hDcBound)
      have hFoldedSz : folded.size = outDims.c := (foldQuantBiasesExact_size hFold).trans hbLen
      unfold evalNeConvQuantTensor at hEvalQ ⊢; simp only [sliceQuantConvWeights, Option.map_some, hFold, hFbsEq] at hEvalQ ⊢
      rw [hFoldSl]; simp only [Option.some.injEq] at hEvalQ ⊢; funext ch row col; rw [← hEvalQ, hHasZP]; dsimp only; apply congrArg act.eval
      exact evalNeConvQuantIntPixel_shift_oc (cOff := cOff) (fun _ => array_extract_add_getD folded 0x0000 (hFoldedSz.symm ▸ hDcBound) ch.isLt) (hScAt ch)
        (fun ci hci ky hky kx hkx => intCodeAt_extract codes hCSz hDcBound ch.isLt hci (mul_add_lt_mul hky hkx)) (hZpAt ch)

theorem collectSokQuantConvSlices_sound {inDims : TensorDims} {kh kw pt pl : Nat}
    {qWeights : QuantConvWeights} {bias? : Option (Array UInt16)} {forcedBShift? : Option Nat} {act : ConvActDesc}
    {srcReg : MemRegion} {t : Tensor UInt16 inDims} {fullOutT : Tensor UInt16 outDims}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) (hActV : act.Valid)
    (hQWValid : qWeights.Valid outDims.c inDims.c (kh * kw)) (hBSz : ∀ b, bias? = some b → b.size = outDims.c)
    (hEvalQ : evalNeConvQuantTensor inDims outDims kh kw pt pl qWeights bias? act t = some fullOutT)
    (hForced : match (generalizing := false) qWeights, bias? with
      | .int _ _ storedScales scalePexp _ fbs?, some b => ∃ bShift folded, Vane.Quant.foldQuantBiasesExact storedScales scalePexp b fbs? = .ok (bShift, folded) ∧ forcedBShift? = some bShift
      | _, _ => forcedBShift? = none)
    (hSrcInBase : ∃ inId srcNorm, (inId, srcReg, inDims, srcNorm) ∈ baseLoc ∧ lookupDagVal vEnv inId = some ⟨inDims, t⟩) :
    ∀ (tasks : List DecodedTask) {cOff taskId nextTaskId : Nat} {acc slices : List (MemRegion × TensorDims × Nat)} {sliceLoc : LiveLocMap} {remTasks : List DecodedTask} {st : ProgState},
      LiveStateMatch out0 vEnv baseLoc st → SokSlicesMatch st outDims fullOutT acc → SokPartition 0 cOff acc.reverse →
      (∀ r sd c0, (r, sd, c0) ∈ acc → (0, r, sd, true) ∈ sliceLoc) →
      collectSokQuantConvSlices hwx info out0 totalTasks inDims outDims kh kw pt pl qWeights bias? forcedBShift? act srcReg baseLoc cOff taskId tasks acc sliceLoc forbidOutputSurf = .ok (slices, nextTaskId, remTasks) →
      SokCollectPost hwx info out0 totalTasks outDims fullOutT vEnv baseLoc forbidOutputSurf taskId nextTaskId tasks remTasks slices st := by
  intro tasks; induction tasks with
  | nil =>
    intro cOff taskId nextTaskId acc slices sliceLoc remTasks st hInv hAccM hPart _ hVal; unfold collectSokQuantConvSlices at hVal
    by_cases hGe : cOff ≥ outDims.c <;> simp only [hGe, ↓reduceIte] at hVal
    · exact sok_done_return hInv hAccM hPart hVal
    · cases hVal
  | cons task rest ih =>
    intro cOff taskId nextTaskId acc slices sliceLoc remTasks st hInv hAccM hPart hSliceLoc hVal; unfold collectSokQuantConvSlices at hVal
    by_cases hGe : cOff ≥ outDims.c
    · simp only [hGe, ↓reduceIte] at hVal; exact sok_done_return hInv hAccM hPart hVal
    · simp only [hGe, ↓reduceIte] at hVal
      refine eguard hVal fun hNodupB hV1 => eguardKind hV1 fun hCls hV2 => bd_ebind hV2 fun dTup _ hV3 => ?_; clear hVal hV1 hV2
      rcases dTup with ⟨_, _, _, dc, _, _⟩
      refine eguard hV3 fun hDcOk hV4 => ebindPair hV4 fun dst stages hConv hV5 => eguardForbid hV5 fun hNoOutF hV6 => ebindDisj hV6 fun hDisjAll hStageAll hRecVal => ?_; clear hV3 hV4 hV5 hV6
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hDcOk; rcases hDcOk with ⟨hDcPos, hDcBound⟩
      have hSliceEval := evalNeConvQuantTensor_slice hOutPos hDcPos hDcBound hQWValid hBSz hEvalQ hForced
      obtain ⟨hDstV, st1, hStepNeConv, hOuts1, hDstM1, hOutPres1, hFrame1⟩ :=
        validateDagNeConvQuant_sound (outDims := { outDims with c := dc }) ⟨hDcPos, hOutPos.2.1, hOutPos.2.2⟩ hActV hSliceEval hInv.1 (sok_recover_src hInv hSrcInBase) hConv
      exact sok_collect_step_glue hDcPos hDcBound (by rw [stepTask_of_nodup hNodupB, hCls]; exact hStepNeConv)
        hDstV hOuts1 hDstM1 hOutPres1 hFrame1 hNoOutF hDisjAll hStageAll hInv hAccM hPart hSliceLoc (fun h1 h2 h3 h4 => ih h1 h2 h3 h4 hRecVal)

theorem checkSokZeroCopy_sound {st : ProgState} {fullOutT : Tensor UInt16 outDims} {taskId : Nat}
    {slices : List (MemRegion × TensorDims × Nat)} {parentReg : MemRegion}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) (hSlicesM : SokSlicesMatch st outDims fullOutT slices)
    (hPart : SokPartition 0 outDims.c slices) (hVal : checkSokZeroCopy outDims taskId slices = .ok parentReg) :
    RegionValid parentReg outDims ∧ RegionMatches st parentReg outDims fullOutT := by
  unfold checkSokZeroCopy at hVal; cases slices with | nil => cases hVal | cons s0 rest =>
  rcases s0 with ⟨dst0, d0, c0⟩
  refine eguardBeq hVal fun hc0 hV1 => eguardLayout hV1 fun hLay0 hV2 => bd_ebind hV2 fun _ _ hV3 => eguard hV3 fun hEq0 hV4 => bd_ebind hV4 fun _ hFor hPure => ?_
  subst hc0; cases hPure; clear hVal hV1 hV2 hV3 hV4
  have hAllRest := forIn_except_guard_list (fun x : MemRegion × TensorDims × Nat => memRegionEquiv x.2.1 x.1 ⟨dst0.target, ⟨.chw, dst0.port.base + x.2.2 * surfPlane outDims, surfPlane outDims, surfRow outDims⟩⟩)
    (fun x => s!"DAG validator (task {taskId}): SOK zero-copy slice at c={x.2.2} region mismatch") rest hFor
  obtain ⟨_, _, _, _, hDst0V, ⟨buf, hRead0, _⟩⟩ := hSlicesM dst0 d0 0 (List.mem_cons_self ..)
  refine ⟨regionValid_canonChw hOutPos (regionValid_base_dvd_64 hDst0V hLay0), ⟨buf, hRead0, fun ch row col => ?_⟩⟩
  obtain ⟨r, sd, cJ, hm, hcLo, hcHi⟩ := sokPartition_mem_of_lt hPart (Nat.zero_le ch.val) ch.isLt
  obtain ⟨hsdh, hsdw, _, _, _, hSliceM⟩ := hSlicesM r sd cJ hm
  have hEqJ : memRegionEquiv sd r ⟨dst0.target, ⟨.chw, dst0.port.base + cJ * surfPlane outDims, surfPlane outDims, surfRow outDims⟩⟩ = true := by
    rcases List.mem_cons.mp hm with heq | hm'
    · cases heq; simpa only [Nat.zero_mul, Nat.add_zero] using hEq0
    · exact hAllRest (r, sd, cJ) hm'
  rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hEqJ) hSliceM with ⟨buf', hRead', hElem'⟩
  have hBufEq := ok_eq_of_eq_ok hRead' hRead0; subst hBufEq; have hChAdd : cJ + (ch.val - cJ) = ch.val := Nat.add_sub_cancel' hcLo
  rw [← hChAdd, memPort_chw_offset_cShift]
  have h1 := hElem' ⟨ch.val - cJ, Nat.sub_lt_left_of_lt_add hcLo hcHi⟩ ⟨row.val, hsdh.symm ▸ row.isLt⟩ ⟨col.val, hsdw.symm ▸ col.isLt⟩
  simpa only [show (⟨cJ + (ch.val - cJ), hChAdd.symm ▸ ch.isLt⟩ : Fin outDims.c) = ch from Fin.ext hChAdd] using h1

private theorem sokMatCopy_slices_frame {st st1 : ProgState} {fullOutT : Tensor UInt16 outDims} {restSlices : List (MemRegion × TensorDims × Nat)}
    {dst : MemRegion} {d : TensorDims} {stages : List L2Range} {taskId : Nat}
    (hSlicesM : SokSlicesMatch st outDims fullOutT restSlices)
    (hDisj : checkDisjointAll dst d taskId ((restSlices.map fun (r, sd, _) => (0, r, sd, true)) ++ baseLoc) = .ok ())
    (hStage : checkStageDisjointAll stages taskId ((restSlices.map fun (r, sd, _) => (0, r, sd, true)) ++ baseLoc) = .ok ())
    (hFrame : FramePred dst d stages st st1) : SokSlicesMatch st1 outDims fullOutT restSlices := fun r sd cJ hm => by
  obtain ⟨hsh, hsw, hsc, hsb, hrv, hrm⟩ := hSlicesM r sd cJ hm
  have hInAll : (0, r, sd, true) ∈ (restSlices.map fun (r, sd, _) => (0, r, sd, true)) ++ baseLoc := List.mem_append_left _ (List.mem_map.mpr ⟨(r, sd, cJ), hm, rfl⟩)
  exact ⟨hsh, hsw, hsc, hsb, hrv, hFrame r sd _ hrv hrm (checkDisjointAll_elim hDisj 0 r sd true hInAll) (checkStageDisjointAll_elim hStage 0 r sd true hInAll)⟩

private def SokMatRestPost (hwx : ByteArray) (info : HwxInfo) (out0 : ValidatedSurface) (totalTasks : Nat) (vEnv : DagEnv) (baseLoc : LiveLocMap)
    (outDims : TensorDims) (parentTgt : MemTarget) (parentBase : Nat) (forbidOutputSurf : Bool) (fullOutT : Tensor UInt16 outDims)
    (taskId nextTaskId : Nat) (tasks remTasks : List DecodedTask) (st : ProgState) : Prop :=
  ∃ (tsConsumed : List DecodedTask) (stFinal : ProgState) (bufF : Surface UInt16),
    tasks = tsConsumed ++ remTasks ∧ nextTaskId = taskId + tsConsumed.length ∧
    Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧ LiveStateMatch out0 vEnv baseLoc stFinal ∧
    stFinal.readBuf parentTgt = .ok bufF ∧
    (∀ (ch : Fin outDims.c) (row : Fin outDims.h) (col : Fin outDims.w), bufF.getD ((MemPort.mk .chw parentBase (surfPlane outDims) (surfRow outDims)).offset ch.val row.val col.val / 2) none = some (fullOutT ch row col)) ∧
    stFinal.inputs = st.inputs ∧ (forbidOutputSurf = true → stFinal.outputs = st.outputs)

private theorem validateSokMatCopiesRest_sound {parentTgt : MemTarget} {parentBase : Nat} {fullOutT : Tensor UInt16 outDims}
    (hNotL2 : parentTgt ≠ .l2) (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) (hFullNorm : TensorNormed outDims fullOutT) :
    ∀ {slices : List (MemRegion × TensorDims × Nat)} {taskId cOff nextTaskId : Nat} {tasks remTasks : List DecodedTask} {st : ProgState} {buf0 : Surface UInt16},
      LiveStateMatch out0 vEnv baseLoc st → SokSlicesMatch st outDims fullOutT slices → SokPartition cOff outDims.c slices → st.readBuf parentTgt = .ok buf0 →
      (∀ ch' (_hch' : ch' < cOff) (hcLt : ch' < outDims.c) (row : Fin outDims.h) (col : Fin outDims.w),
        buf0.getD ((MemPort.mk .chw parentBase (surfPlane outDims) (surfRow outDims)).offset ch' row.val col.val / 2) none = some (fullOutT ⟨ch', hcLt⟩ row col)) →
      validateSokMatCopiesRest info out0 baseLoc outDims parentTgt parentBase taskId slices tasks forbidOutputSurf = .ok (nextTaskId, remTasks) →
      SokMatRestPost hwx info out0 totalTasks vEnv baseLoc outDims parentTgt parentBase forbidOutputSurf fullOutT taskId nextTaskId tasks remTasks st := by
  intro slices; induction slices with
  | nil =>
    intro taskId cOff _ tasks remTasks st buf0 hInv _ hPart hRead0 hPrev hVal; cases hVal; dsimp only [SokPartition] at hPart
    exact ⟨[], st, buf0, rfl, rfl, rfl, hInv, hRead0, fun ch row col => hPrev ch.val (hPart ▸ ch.isLt) ch.isLt row col, rfl, fun _ => rfl⟩
  | cons hd restSlices ih =>
    rcases hd with ⟨srcReg, d, c0⟩; intro taskId cOff nextTaskId tasks remTasks st buf0 hInv hSlicesM hPart hRead0 hPrev hVal
    rcases hPart with ⟨hc0Eq, hdcPos, hdcBound, hPartRest⟩; subst hc0Eq
    cases tasks with | nil => cases hVal | cons task restTasks =>
    unfold validateSokMatCopiesRest at hVal
    refine ebindPair hVal fun dst stages hViewCopy hV1 => eguardForbid hV1 fun hNoOutF hV2 => eguard hV2 fun hDstEq hV3 => ebindDisj hV3 fun hDisjAll hStageAll hRestVal => ?_; clear hVal hV1 hV2 hV3
    obtain ⟨hdh, hdw, _, _, _, hSrcM⟩ := hSlicesM srcReg d c0 (List.mem_cons_self ..)
    obtain ⟨hDstV, st1, hStep1, hOuts1, hDstM1, hOutPres1, hFrame1⟩ := validateDagViewCopy_sound (hwx := hwx) (totalTasks := totalTasks) ⟨hdcPos, hdh ▸ hOutPos.2.1, hdw ▸ hOutPos.2.2⟩ (fun _ _ _ => hFullNorm _ _ _) hInv.1 hSrcM hViewCopy
    rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hDstEq) hDstM1 with ⟨buf1, hRead1, hElem1⟩
    have hInv1 := liveStateMatch_frame hInv hOuts1 (fun _ h => List.mem_append_right _ h) hDisjAll hStageAll hFrame1
    have hSlicesM1 := sokMatCopy_slices_frame (fun r sd cJ hm => hSlicesM r sd cJ (List.mem_cons_of_mem _ hm)) hDisjAll hStageAll hFrame1
    have hPrev1 : ∀ ch' (_hch' : ch' < c0 + d.c) (hcLt : ch' < outDims.c) (row : Fin outDims.h) (col : Fin outDims.w),
        buf1.getD ((MemPort.mk .chw parentBase (surfPlane outDims) (surfRow outDims)).offset ch' row.val col.val / 2) none = some (fullOutT ⟨ch', hcLt⟩ row col) := fun ch' hch' hcLt row col => by
      by_cases hlt : ch' < c0
      · exact chw_earlier_chan_preserved hNotL2 hOutPos hDstV hDstEq hRead0 hRead1 hFrame1 hlt (hPrev ch' hlt hcLt) row col
      · have hge := Nat.le_of_not_lt hlt; have hChAdd : c0 + (ch' - c0) = ch' := Nat.add_sub_cancel' hge
        rw [memPort_chw_offset_cSub (cOff := c0) (hge := hge)]
        have h1 := hElem1 ⟨ch' - c0, Nat.sub_lt_left_of_lt_add hge hch'⟩ ⟨row.val, hdh.symm ▸ row.isLt⟩ ⟨col.val, hdw.symm ▸ col.isLt⟩
        simpa only [show (⟨c0 + (ch' - c0), hChAdd.symm ▸ hcLt⟩ : Fin outDims.c) = ⟨ch', hcLt⟩ from Fin.ext hChAdd] using h1
    rcases ih hInv1 hSlicesM1 hPartRest hRead1 hPrev1 hRestVal with ⟨tsConsumedRest, stFinal, bufF, hTasksRest, hNextId, hRunRest, hInvF, hReadF, hElemF, hInF, hOutF⟩
    exact ⟨task :: tsConsumedRest, stFinal, bufF, by rw [hTasksRest]; rfl, by rw [hNextId, add_len_cons],
      by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]; exact hRunRest, hInvF, hReadF, hElemF, hInF.trans hOutPres1.1, fun hF => (hOutF hF).trans (hOutPres1.2.1 (hNoOutF hF))⟩

@[expose]
def SokMatPost (hwx : ByteArray) (info : HwxInfo) (out0 : ValidatedSurface) (totalTasks : Nat) (vEnv : DagEnv) (baseLoc : LiveLocMap)
    (outDims : TensorDims) (taskId nextTaskId : Nat) (tasks remTasks : List DecodedTask) (st : ProgState) (parentReg : MemRegion) (forbidOutputSurf : Bool)
    (fullOutT : Tensor UInt16 outDims) : Prop :=
  RegionValid parentReg outDims ∧ ∃ (tsConsumed : List DecodedTask) (stFinal : ProgState),
    tasks = tsConsumed ++ remTasks ∧ nextTaskId = taskId + tsConsumed.length ∧
    Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧ LiveStateMatch out0 vEnv baseLoc stFinal ∧
    RegionMatches stFinal parentReg outDims fullOutT ∧ stFinal.inputs = st.inputs ∧ (forbidOutputSurf = true → stFinal.outputs = st.outputs)

theorem validateSokMatCopies_sound {slices : List (MemRegion × TensorDims × Nat)} {taskId nextTaskId : Nat}
    {tasks remTasks : List DecodedTask} {st : ProgState} {parentReg : MemRegion} {fullOutT : Tensor UInt16 outDims}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) (hFullNorm : TensorNormed outDims fullOutT)
    (hInv : LiveStateMatch out0 vEnv baseLoc st) (hSlicesM : SokSlicesMatch st outDims fullOutT slices) (hPart : SokPartition 0 outDims.c slices)
    (hVal : validateSokMatCopies info out0 baseLoc outDims slices taskId tasks forbidOutputSurf = .ok (parentReg, nextTaskId, remTasks)) :
    SokMatPost hwx info out0 totalTasks vEnv baseLoc outDims taskId nextTaskId tasks remTasks st parentReg forbidOutputSurf fullOutT := by
  unfold validateSokMatCopies at hVal; cases slices with | nil => cases hVal | cons s0 restSlices =>
  rcases s0 with ⟨srcReg0, d0, c0⟩; cases tasks with | nil => cases hVal | cons task0 restTasks =>
  refine eguardBeq hVal fun hc0 hV1 => ebindPair hV1 fun dst0 stages0 hView0 hV2 => eguardForbid hV2 fun hNoOutF hV3 =>
    eguardLayout hV3 fun hLay0 hV4 => eguardNotL2 hV4 fun hNotL2 hV5 => eguard hV5 fun hDst0Eq hV6 =>
    ebindDisj hV6 fun hDisj0 hStage0 hV8 => ebindPair hV8 fun nextTaskId' remTasks' hRestMat hPure => ?_
  subst hc0; cases hPure; clear hVal hV1 hV2 hV3 hV4 hV5 hV6 hV8; rcases hPart with ⟨_, hd0Pos, _, hPartRest⟩
  obtain ⟨hd0h, hd0w, _, _, _, hSrcM0⟩ := hSlicesM srcReg0 d0 0 (List.mem_cons_self ..)
  obtain ⟨hDst0V, st1, hStep0, hOuts1, hDstM0, hOutPres0, hFrame0⟩ := validateDagViewCopy_sound (hwx := hwx) (totalTasks := totalTasks) ⟨hd0Pos, hd0h ▸ hOutPos.2.1, hd0w ▸ hOutPos.2.2⟩ (fun _ _ _ => hFullNorm _ _ _) hInv.1 hSrcM0 hView0
  rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hDst0Eq) hDstM0 with ⟨buf1, hRead1, hElem0⟩
  have hInv1 := liveStateMatch_frame hInv hOuts1 (fun _ h => List.mem_append_right _ h) hDisj0 hStage0 hFrame0
  have hSlicesM1 := sokMatCopy_slices_frame (fun r sd cJ hm => hSlicesM r sd cJ (List.mem_cons_of_mem _ hm)) hDisj0 hStage0 hFrame0
  rcases validateSokMatCopiesRest_sound hNotL2 hOutPos hFullNorm hInv1 hSlicesM1 hPartRest hRead1
      (fun ch' hch' _ row col => by simpa only [Nat.zero_add] using hElem0 ⟨ch', Nat.zero_add d0.c ▸ hch'⟩ ⟨row.val, hd0h.symm ▸ row.isLt⟩ ⟨col.val, hd0w.symm ▸ col.isLt⟩) hRestMat with
    ⟨tsConsumedRest, stFinal, bufF, hTasksRest, hNextId, hRunRest, hInvF, hReadF, hElemF, hInF, hOutF⟩
  exact ⟨regionValid_canonChw hOutPos (regionValid_base_dvd_64 hDst0V hLay0), task0 :: tsConsumedRest, stFinal, by rw [hTasksRest]; rfl, by rw [hNextId, add_len_cons],
    by simp only [Machine.runTasksFrom, hStep0, bind, Except.bind]; exact hRunRest, hInvF, ⟨bufF, hReadF, hElemF⟩, hInF.trans hOutPres0.1, fun hF => (hOutF hF).trans (hOutPres0.2.1 (hNoOutF hF))⟩

end Sok

end Vane.Proofs
