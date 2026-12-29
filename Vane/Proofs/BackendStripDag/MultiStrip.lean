module

import all Vane.Backend.ValidateDag
import Vane.Proofs.CoreIR
import Vane.Proofs.ProofHelpers
import Vane.Proofs.BackendDag
import Vane.Proofs.BackendWStripDag
import Vane.Proofs.MachineFootprint.Common
public import Vane.Proofs.BackendStripDag.StripConv
import Vane.Proofs.StripHelpers

public section

/-!
# BackendStripDag `MultiStrip`

Strip input initialisation, view-copy preservation, output-band matching, and multi-strip loop soundness.
-/

namespace Vane.Proofs

open Vane.Binary Vane.Float16 Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify
open Vane.Lut Vane.Pe Vane.Tiling Vane.IR Vane.Ane
open Vane.Backend.Cascade Vane.Backend.ValidatePe
open Vane.Backend.ValidateNeAct Vane.Backend.ValidateDag Vane.Backend.ValidateStripDag
open Vane.Backend.ValidateWStripDag 
open Vane.Spec Vane.Spec.Machine 
open Vane.Proofs Vane.Proofs.ProofHelpers

theorem stripDag_initStripInputMap_props (hFull wFull : Nat)
    {ss : List ValidatedSurface} {inps : List DagAneInput} {inMap : StripInputMap}
    (hNoSt : ∀ inp ∈ inps, inp.staticData? = none)
    (h : initStripInputMap hFull wFull ss inps = .ok inMap) :
    (∀ (s : ValidatedSurface) (inp : DagAneInput), (s, inp) ∈ ss.zip inps → s.span.toNat = surfSpan inp.dims) ∧
    (∀ v s d, (v, s, d) ∈ inMap →
      (s, { id := v, dims := d : DagAneInput }) ∈ ss.zip inps ∧ d.h = hFull ∧ d.w = wFull) := by
  induction ss generalizing inps inMap with
  | nil => cases inps with | cons _ _ => cases h | nil => cases h; exact ⟨(fun _ _ hm => by cases hm), fun _ _ _ hm => by cases hm⟩
  | cons s ss ih =>
    cases inps with | nil => cases h | cons inp inps =>
    have hInpNone : inp.staticData? = none := hNoSt inp (List.mem_cons_self ..)
    have hRestNone : ∀ x ∈ inps, x.staticData? = none := fun x hx => hNoSt x (List.mem_cons_of_mem _ hx)
    apply stripDag_ebind_eq h; clear h; intro hSpan h; apply stripDag_ebind_g h; clear h; intro hDims h
    simp only [Bool.and_eq_true, beq_iff_eq] at hDims
    apply stripDag_ebind h; clear h; intro rest hRest hPure; cases hPure
    rcases ih hRestNone hRest with ⟨hSpRest, hMapRest⟩
    refine ⟨fun s' inp' hm => ?_, fun v s' d hm => ?_⟩
    · rcases List.mem_cons.mp hm with heq | hm'
      · cases heq; exact hSpan
      · exact hSpRest s' inp' hm'
    · rcases List.mem_cons.mp hm with heq | hm'
      · cases heq
        have hInpEq : ({ id := inp.id, dims := inp.dims : DagAneInput }) = inp := by
          cases inp; simp only [DagAneInput.mk.injEq, true_and]; exact hInpNone.symm
        rw [hInpEq]; exact ⟨List.mem_cons_self .., hDims.1, hDims.2⟩
      · rcases hMapRest v s' d hm' with ⟨hm', hh', hw'⟩; exact ⟨List.mem_cons_of_mem _ hm', hh', hw'⟩

private theorem evalDagNodes_preserves_lookup_sd
    {sE sEO : List (ValueId × TensorDims)} {vE vEO : DagEnv} {nds : List DagAneNode}
    (hV : DagNodesValid sE nds sEO)
    (hD : ∀ k, (lookupDagVal vE k).isSome = (lookupShape sE k).isSome)
    (hEv : evalDagNodes vE nds = some vEO) :
    ∀ k val, lookupDagVal vE k = some val → lookupDagVal vEO k = some val := by
  induction nds generalizing sE vE with
  | nil => intro k val hl; cases hEv; exact hl
  | cons nd rest ih =>
    intro k val hl; rcases hV with ⟨hnd, hrest⟩; unfold evalDagNodes at hEv
    cases h1 : evalDagNode vE nd with
    | none => rw [h1] at hEv; cases hEv
    | some vE' =>
      rw [h1] at hEv; have hFreshV := lookupDagVal_none_of_shape_none hD hnd.fresh
      rcases evalDagNode_eq_cons h1 with ⟨val', rfl⟩
      have hD' : ∀ k', (lookupDagVal ((nd.outId, val') :: vE) k').isSome = (lookupShape ((nd.outId, nd.outDims) :: sE) k').isSome := fun k' => by
        unfold lookupDagVal lookupShape; cases hk : (nd.outId == k') <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.isSome_some, hD k']
      have hNe : nd.outId ≠ k := fun hEq => by subst hEq; rw [hFreshV] at hl; cases hl
      exact ih hrest hD' hEv k val (by unfold lookupDagVal; simp only [beq_eq_false_iff_ne.mpr hNe, Bool.false_eq_true, ↓reduceIte, hl])

theorem stripDag_strip_init_inputs_match
    {info : HwxInfo} {inputs : Array DagAneInput}
    {xs : (i : Fin inputs.size) → Tensor UInt16 (inputs[i]'i.isLt).dims}
    {hFull wFull : Nat} {inMap : StripInputMap}
    {outs0 : Array (ValidatedSurface × Machine.Surface UInt16)}
    (hInSz : (info.surfaces.filter (·.direction == .input)).size = inputs.size)
    (hInNdList : ((info.surfaces.filter (·.direction == .input)).toList.map (·.sect.addr)).Nodup)
    (hIdNd : (inputs.toList.map (·.id)).Nodup)
    (hInPos : ∀ inp ∈ inputs.toList, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w)
    (hInMapMem : ∀ v s d, (v, s, d) ∈ inMap →
      (s, { id := v, dims := d : DagAneInput }) ∈
        (info.surfaces.filter (·.direction == .input)).toList.zip inputs.toList ∧
      d.h = hFull ∧ d.w = wFull) :
    StripInputMatch hFull wFull
      (List.ofFn fun i : Fin inputs.size => ((inputs[i]'i.isLt).id, (⟨(inputs[i]'i.isLt).dims, xs i⟩ : DagVal))) inMap
      { inputs := (info.surfaces.filter (·.direction == .input)).zip
          (Array.ofFn fun i : Fin inputs.size => surfaceOf (inputs[i]'i.isLt).dims (xs i))
        outputs := outs0, l2 := #[], scratch := #[] } := by
  intro v s d hm; rcases hInMapMem v s d hm with ⟨hsMem, hdH, hdW⟩
  rcases init_inputSurf_lookup (xs := xs) hInSz hInNdList hIdNd hsMem with ⟨i, hd, hid, hValLu, hReadBuf⟩
  have hPosI := hInPos (inputs[i]'i.isLt) (Array.getElem_mem_toList i.isLt)
  rw [← hd, ← hid]; exact ⟨hPosI.1, hd ▸ hdH, hd ▸ hdW, xs i, hValLu, hReadBuf⟩

theorem stripDag_all_not_static_of_static_empty_sd {inps : Array DagAneInput}
    (hNoSt : (staticDagInputs inps).isEmpty = true) (i : Fin inps.size) :
    (inps[i]'i.isLt).staticData? = none := by
  have hRtEq : runtimeDagInputs inps = inps := runtimeDagInputs_eq_of_static_empty hNoSt
  have hMem : inps[i]'i.isLt ∈ (runtimeDagInputs inps).toList := by
    rw [hRtEq]; exact Array.getElem_mem_toList i.isLt
  have hF : (!(inps[i]'i.isLt).isStatic) = true := by
    rw [runtimeDagInputs, Array.toList_filter] at hMem
    exact (List.mem_filter.mp hMem).2
  cases hsd : (inps[i]'i.isLt).staticData? with
  | none => rfl
  | some _ => simp only [DagAneInput.isStatic, hsd] at hF; cases hF

private theorem dagInputTensor_of_static_empty_sd {inps : Array DagAneInput}
    (hNoSt : (staticDagInputs inps).isEmpty = true)
    (xs : (i : Fin (runtimeDagInputs inps).size) → Tensor UInt16 ((runtimeDagInputs inps)[i]'i.isLt).dims)
    (i : Fin inps.size)
    (hRtSz : (runtimeDagInputs inps).size = inps.size)
    (hElemEq : (runtimeDagInputs inps)[i.val]'(hRtSz.symm ▸ i.isLt) = inps[i]'i.isLt) :
    dagInputTensor inps xs i = congrArg DagAneInput.dims hElemEq ▸ xs ⟨i.val, hRtSz.symm ▸ i.isLt⟩ := by
  have hNone := stripDag_all_not_static_of_static_empty_sd hNoSt i
  have hRtEq : runtimeDagInputs inps = inps := runtimeDagInputs_eq_of_static_empty hNoSt
  have hRtList : (runtimeDagInputs inps).toList = inps.toList := congrArg Array.toList hRtEq
  have hAllRt : ∀ x ∈ inps.toList, (!x.isStatic) = true := fun x hx => by
    have hMem : x ∈ (runtimeDagInputs inps).toList := hRtList.symm ▸ hx
    rw [runtimeDagInputs, Array.toList_filter] at hMem
    exact (List.mem_filter.mp hMem).2
  have hTakeFilter : ((inps.toList.take i.val).filter (!·.isStatic)).length = i.val := by
    rw [List.filter_eq_self.mpr (fun x hx => hAllRt x (List.mem_of_mem_take hx)),
      List.length_take, Array.length_toList, Nat.min_eq_left (Nat.le_of_lt i.isLt)]
  unfold dagInputTensor
  split
  · rename_i ws hWs; rw [hNone] at hWs; cases hWs
  · rename_i hN
    dsimp only
    have hAux : ∀ (k : Nat) (hk : k < (runtimeDagInputs inps).size)
        (he1 : (runtimeDagInputs inps)[k]'hk = inps[i]'i.isLt)
        (hd2 : ((runtimeDagInputs inps)[i.val]'(hRtSz.symm ▸ i.isLt)).dims = (inps[i]'i.isLt).dims),
        k = i.val →
        he1 ▸ xs ⟨k, hk⟩ = hd2 ▸ xs ⟨i.val, hRtSz.symm ▸ i.isLt⟩ := by
      intro k hk he1 hd2 hkEq; subst hkEq
      have h : ∀ (x y : DagAneInput) (he : x = y) (hd : x.dims = y.dims) (t : Tensor UInt16 x.dims),
          he ▸ t = hd ▸ t := fun x y he _ _ => by cases he; rfl
      exact h _ _ he1 hd2 (xs ⟨i.val, hk⟩)
    exact hAux _ _ _ _ hTakeFilter

theorem stripDag_castInps_of_static_empty_sd {inps : Array DagAneInput}
    (hNoSt : (staticDagInputs inps).isEmpty = true)
    (xs : (i : Fin (runtimeDagInputs inps).size) → Tensor UInt16 ((runtimeDagInputs inps)[i]'i.isLt).dims) :
    ∃ (xs' : (i : Fin inps.size) → Tensor UInt16 (inps[i]'i.isLt).dims),
      (∀ i, dagInputTensor inps xs i = xs' i) ∧
      (Array.ofFn fun i : Fin (runtimeDagInputs inps).size => surfaceOf ((runtimeDagInputs inps)[i]'i.isLt).dims (xs i)) =
        Array.ofFn (fun i : Fin inps.size => surfaceOf (inps[i]'i.isLt).dims (xs' i)) ∧
      (List.ofFn fun i : Fin inps.size => ((inps[i]'i.isLt).id, (⟨(inps[i]'i.isLt).dims, dagInputTensor inps xs i⟩ : DagVal))) =
        List.ofFn (fun i : Fin inps.size => ((inps[i]'i.isLt).id, (⟨(inps[i]'i.isLt).dims, xs' i⟩ : DagVal))) := by
  have hRtEq : runtimeDagInputs inps = inps := runtimeDagInputs_eq_of_static_empty hNoSt
  have hRtSz : (runtimeDagInputs inps).size = inps.size := congrArg Array.size hRtEq
  have hElemEq : ∀ (i : Fin inps.size),
      (runtimeDagInputs inps)[i.val]'(hRtSz.symm ▸ i.isLt) = inps[i]'i.isLt := fun i => by
    have hG := congrArg (fun a : Array DagAneInput => a[i.val]?) hRtEq
    rw [Array.getElem?_eq_getElem (hRtSz.symm ▸ i.isLt), Array.getElem?_eq_getElem i.isLt] at hG
    exact Option.some.inj hG
  let xs' : (i : Fin inps.size) → Tensor UInt16 (inps[i]'i.isLt).dims := fun i =>
    congrArg DagAneInput.dims (hElemEq i) ▸ xs ⟨i.val, hRtSz.symm ▸ i.isLt⟩
  have hDagEq : ∀ i : Fin inps.size, dagInputTensor inps xs i = xs' i := fun i =>
    dagInputTensor_of_static_empty_sd hNoSt xs i hRtSz (hElemEq i)
  have hSurfEq : (Array.ofFn fun i : Fin (runtimeDagInputs inps).size => surfaceOf ((runtimeDagInputs inps)[i]'i.isLt).dims (xs i)) =
      Array.ofFn (fun i : Fin inps.size => surfaceOf (inps[i]'i.isLt).dims (xs' i)) := by
    apply Array.ext (by simp only [Array.size_ofFn, hRtSz])
    intro j hj1 hj2
    rw [Array.size_ofFn] at hj2
    simp only [Array.getElem_ofFn, xs']
    have hCastS : ∀ {d1 d2 : TensorDims} (hd : d1 = d2) (t : Tensor UInt16 d1),
        surfaceOf d1 t = surfaceOf d2 (hd ▸ t) := fun hd _ => by subst hd; rfl
    exact hCastS (congrArg DagAneInput.dims (hElemEq ⟨j, hj2⟩)) (xs ⟨j, hRtSz.symm ▸ hj2⟩)
  exact ⟨xs', hDagEq, hSurfEq, congrArg List.ofFn (funext fun i => by rw [hDagEq i])⟩

-- ============================================================================
-- 4B. Multi-Output Packed Spatial H-Strip Soundness (`validateMultiStripDagHwx_sound`)
-- ============================================================================

private theorem checkL2Pairwise_elim_sd {a : L2Access} {xs : List L2Access}
    (h : checkL2Pairwise a xs = .ok ()) :
    ∀ b ∈ xs, (a.isWrite = true ∨ b.isWrite = true) → a.range.disjoint b.range = true := by
  induction xs with
  | nil => intro _ hm _; cases hm
  | cons b rest ih =>
    intro x hm hW
    change (if ((a.isWrite || b.isWrite) && !a.range.disjoint b.range) = true then _ else checkL2Pairwise a rest) = .ok () at h
    cases hC : ((a.isWrite || b.isWrite) && !a.range.disjoint b.range) with
    | true => rw [hC] at h; cases h
    | false =>
      rw [hC] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      rcases List.mem_cons.mp hm with rfl | hm'
      · have hW' : (a.isWrite || x.isWrite) = true :=
          hW.elim (fun hw => by rw [hw]; rfl) (fun hw => by rw [hw]; exact Bool.or_true _)
        rw [hW', Bool.true_and] at hC
        cases hd : a.range.disjoint x.range with
        | true => rfl
        | false => rw [hd] at hC; cases hC
      · exact ih h x hm' hW

private theorem l2Range_disjoint_symm_sd {r1 r2 : L2Range} (h : r1.disjoint r2 = true) :
    r2.disjoint r1 = true := by
  unfold L2Range.disjoint at h ⊢; simp only [Bool.or_eq_true, decide_eq_true_eq] at h ⊢; exact h.symm

private theorem decodeNeViewSrcPort_l2_props_sd
    {info : HwxInfo} {ws : Array DecodedWrite} {c h w : Nat} {src : NeViewSrcPort}
    (hPos : 0 < c ∧ 0 < h ∧ 0 < w)
    (hOk : Machine.decodeNeViewSrcPort info ws 1 c h w = .ok src) :
    (src.isL2 = false → src.target ≠ .l2) ∧
    (src.isL2 = true → src.target = .l2 ∧ RegionValid (src.toMemRegion3D c h w) ⟨c, h, w⟩ ∧
      (src.toMemRegion3D c h w).target = .l2 ∧ (src.toMemRegion3D c h w).port.base = src.base ∧
      (src.toMemRegion3D c h w).port.extent c h w = src.extent 1 c h w) := by
  dsimp only [Machine.decodeNeViewSrcPort] at hOk
  apply stripDag_ebind_d3 hOk; clear hOk; intro _ mode _ hOk; apply stripDag_ebind_ite_err hOk; clear hOk; intro _ hOk
  cases hModeL2 : (mode == portModeL2) with
  | true =>
    rw [hModeL2] at hOk; simp only [↓reduceIte] at hOk
    apply stripDag_ebind_ite_err2 hOk; clear hOk; intro _ _ hOk; apply stripDag_ebind_d hOk; clear hOk; intro wBase hOk
    apply stripDag_ebind_ite_err hOk; clear hOk; intro hBaseMod hOk; apply stripDag_ebind_d2 hOk; clear hOk; intro wChs wRow hOk
    apply stripDag_ebind_ite_err2 hOk; clear hOk; intro hChsEq hRowEq hOk; apply stripDag_ebind_ite_prop_err hOk; clear hOk; intro _ hOk; cases hOk
    refine ⟨(fun h => by cases h), fun _ => ?_⟩
    refine ⟨rfl, ⟨hPos.1, hPos.2.1, hPos.2.2, ?_⟩, rfl, rfl, rfl⟩
    dsimp only [NeViewSrcPort.toMemRegion3D, memPortStridesOk]; simp only [↓reduceIte]
    rw [bne_eq_false_iff_eq.mp hChsEq, bne_eq_false_iff_eq.mp hRowEq]
    have h16 : (2 * alignUp w 8) % 16 = 0 := stripDag_mod16_of_two_mul_mod8 (alignUp8_dvd_dag w)
    exact ⟨bne_eq_false_iff_eq.mp hBaseMod, h16, mul_mod_zero_of_right h16, Nat.mul_le_mul_left 2 (alignUp8_ge_dag w), Nat.le_refl _⟩
  | false =>
    rw [hModeL2] at hOk; simp only [Bool.false_eq_true, ↓reduceIte] at hOk
    cases hModeDma : (mode == portModeDma) with | false => rw [hModeDma] at hOk; cases hOk | true =>
    rw [hModeDma] at hOk; simp only [↓reduceIte] at hOk
    apply stripDag_ebind_d hOk; clear hOk; intro _ hOk; apply stripDag_ebind_ite_err hOk; clear hOk; intro _ hOk
    cases hLo : ws.find? (·.byteAddr == regSrc1BaseLo) with | none => rw [hLo] at hOk; cases hOk | some wLo =>
    rw [hLo] at hOk; dsimp only at hOk
    cases hHi : ws.find? (·.byteAddr == regSrc1BaseHi) with | none => rw [hHi] at hOk; cases hOk | some wHi =>
    rw [hHi] at hOk; dsimp only at hOk
    cases hSl : wLo.barSlot with | none => rw [hSl] at hOk; cases hOk | some slot =>
    rw [hSl] at hOk; dsimp only at hOk
    apply stripDag_ebind_ite_err2 hOk; clear hOk; intro _ _ hOk
    apply stripDag_ebind_d4 hOk; clear hOk; intro _ _ _ _ hOk; apply stripDag_ebind_d hOk; clear hOk; intro bt hOk
    cases bt with
    | surface _ | scratch _ =>
      apply stripDag_ebind_ite_err hOk; clear hOk; intro _ hOk; apply stripDag_ebind_ite_prop_err hOk; clear hOk; intro _ hOk
      cases hOk; exact ⟨(fun _ h => by cases h), fun h => by cases h⟩
    | kernel _ | configZero => cases hOk

private theorem mem_stage_l2Access {srcStage? dstStage? : Option L2Range} {r : L2Range}
    (hrMem : r ∈ srcStage?.toList ++ dstStage?.toList) :
    ({ range := r, isWrite := true : L2Access } ∈ (srcStage?.map fun x => { range := x, isWrite := true : L2Access }).toList) ∨
    ({ range := r, isWrite := true : L2Access } ∈ (dstStage?.map fun x => { range := x, isWrite := true : L2Access }).toList) := by
  rcases List.mem_append.mp hrMem with hm | hm
  · left; cases srcStage? with | none => cases hm | some rs => rcases List.mem_singleton.mp hm with rfl; exact List.mem_singleton_self _
  · right; cases dstStage? with | none => cases hm | some rd => rcases List.mem_singleton.mp hm with rfl; exact List.mem_singleton_self _

private theorem validateDagViewCopy_neAct_oneSrc
    {info : HwxInfo} {out0 : ValidatedSurface} {packTask : DecodedTask}
    {dims : TensorDims} {dst packDst : MemRegion} {packStages : List L2Range} {taskId : Nat}
    (hNotView : (classifyTask packTask == .neView) = false)
    (hCopy : validateDagViewCopy info out0 packTask dims dst taskId = .ok (packDst, packStages)) :
    validateDagOneSrc info out0 packTask.writes Machine.neActRegs true dims dst taskId = .ok (packDst, packStages) := by
  dsimp only [validateDagViewCopy] at hCopy; apply stripDag_ebind_g hCopy; clear hCopy; intro _ hCopy
  rw [hNotView] at hCopy; simp only [Bool.false_eq_true, ↓reduceIte] at hCopy
  apply stripDag_ebind_g hCopy; clear hCopy; intro _ hCopy; apply stripDag_ebind_d2 hCopy; clear hCopy; intro _ _ hCopy
  apply stripDag_ebind_g hCopy; clear hCopy; intro _ hCopy; apply stripDag_ebind_d3 hCopy; clear hCopy; intro _ _ _ hCopy
  apply stripDag_ebind_g hCopy; clear hCopy; intro _ hCopy; apply stripDag_ebind_d2 hCopy; clear hCopy; intro _ _ hCopy
  apply stripDag_ebind_g hCopy; clear hCopy; intro _ hCopy; apply stripDag_ebind_d4 hCopy; clear hCopy; intro _ _ _ _ hCopy
  apply stripDag_ebind_g hCopy; clear hCopy; intro _ hCopy; apply stripDag_ebind_d2 hCopy; clear hCopy; intro _ _ hCopy
  exact stripDag_ebind_g hCopy fun _ h => h

/-- For `pack_out` (`validateDagViewCopy info out0 packTask dims dst taskId`), when
    `dst.target ≠ .outputSurf _ _` and `packDst` matches `outputStripSurfRegionAt`,
    there exists a decoded `src` equivalent to `dst` that is preserved by `packTask`
    (so `dst` itself is preserved via `memRegionEquiv_regionMatches`). -/
private theorem validateDagViewCopy_preserves_src
    {info : HwxInfo} {out0 : ValidatedSurface} {packTask : DecodedTask}
    {dims : TensorDims} {dst packDst : MemRegion} {packStages : List L2Range} {taskId : Nat}
    {fullD : TensorDims} {slotOff y0 : Nat}
    (hPos : 0 < dims.c ∧ 0 < dims.h ∧ 0 < dims.w) (hDstV : RegionValid dst dims)
    (hCopy : validateDagViewCopy info out0 packTask dims dst taskId = .ok (packDst, packStages))
    (hDstNotOut : ∀ a sp, dst.target ≠ .outputSurf a sp)
    (hPackEquiv : memRegionEquiv dims packDst (outputStripSurfRegionAt out0 fullD slotOff y0) = true) :
    ∃ src : MemRegion, RegionValid src dims ∧ memRegionEquiv dims src dst = true ∧
      regionDisjointFromWrite packDst dims src dims = true ∧
      (src.target = .l2 → ∀ r ∈ packStages,
        r.disjoint { lo := src.port.base, hi := src.port.base + src.port.extent dims.c dims.h dims.w } = true) := by
  have hPackTgt : packDst.target = .outputSurf out0.sect.addr out0.span.toNat := (memRegionEquiv_elim hPackEquiv).1
  cases hView : (classifyTask packTask == .neView) with
  | true =>
    dsimp only [validateDagViewCopy] at hCopy; apply stripDag_ebind_g hCopy; clear hCopy; intro _ hCopy
    rw [hView] at hCopy; dsimp only [↓reduceIte, validateDagNeViewCopy] at hCopy
    apply stripDag_ebind_d2 hCopy; clear hCopy; rintro _ ⟨batchN, c, h, w⟩ hC2; dsimp only at hC2
    apply stripDag_ebind_g hC2; clear hC2; intro hDimEq hC3; simp only [Bool.and_eq_true, beq_iff_eq] at hDimEq
    rcases hDimEq with ⟨⟨⟨rfl, hcEq⟩, hhEq⟩, hwEq⟩
    have hDimsMk : dims = ⟨c, h, w⟩ := by cases dims; dsimp only at hcEq hhEq hwEq; subst hcEq; subst hhEq; subst hwEq; rfl
    apply stripDag_ebind_d4 hC3; clear hC3; intro _ _ _ _ hC3; apply stripDag_ebind hC3; clear hC3; intro srcPort hDecSrc hC8
    apply stripDag_ebind_g hC8; clear hC8; intro hSrcEq hC9; apply stripDag_ebind_d4 hC9; clear hC9; intro dstPort _ _ _ hC9
    apply stripDag_ebind_d2 hC9; clear hC9; intro srcStage? dstStage? hC15; apply stripDag_ebind hC15; clear hC15; intro ⟨⟩ hIntra hPure; cases hPure
    rcases decodeNeViewSrcPort_l2_props_sd (by rw [hDimsMk] at hPos; exact hPos) hDecSrc with ⟨hNotL2Props, hL2Props⟩
    cases hL2 : srcPort.isL2 with
    | false =>
      have hDstNotL2 : dst.target ≠ .l2 := by rw [← (memRegionEquiv_elim hSrcEq).1]; unfold NeViewSrcPort.toMemRegion3D; simp only [hL2]; exact hNotL2Props hL2
      have hDisj : regionDisjointFromWrite (dstPort.toMemRegion3D c h w) dims dst dims = true := by
        unfold regionDisjointFromWrite targetsAlias; rw [hPackTgt]
        cases hdt : dst.target with | outputSurf a sp => exact absurd hdt (hDstNotOut a sp) | l2 => exact absurd hdt hDstNotL2 | _ => rfl
      have hDstEquivSelf : memRegionEquiv dims dst dst = true := by
        unfold memRegionEquiv; cases dst.target <;> cases dst.port.layout <;>
          simp only [BEq.beq, instBEqMemTarget.beq, instBEqMemLayout.beq, decide_true, Bool.and_self, Bool.or_true]
      exact ⟨dst, hDstV, hDstEquivSelf, hDisj, fun h => absurd h hDstNotL2⟩
    | true =>
      rcases hL2Props hL2 with ⟨hSrcPortTgtL2, hSrcV3, hSrcTgtL2, hSrcBaseEq, hSrcExtEq⟩
      have hDisj : regionDisjointFromWrite (dstPort.toMemRegion3D c h w) dims (srcPort.toMemRegion3D c h w) dims = true := by
        unfold regionDisjointFromWrite targetsAlias; rw [hPackTgt, hSrcTgtL2]; rfl
      refine ⟨srcPort.toMemRegion3D c h w, hDimsMk ▸ hSrcV3, hSrcEq, hDisj, fun _ r hrMem => ?_⟩
      unfold neViewL2Accesses at hIntra; simp only [hSrcPortTgtL2, List.cons_append] at hIntra
      apply stripDag_ebind hIntra; clear hIntra; intro ⟨⟩ hPair _; rw [hDimsMk, hSrcBaseEq, hSrcExtEq]
      exact l2Range_disjoint_symm_sd <| checkL2Pairwise_elim_sd hPair { range := r, isWrite := true }
        (by rcases mem_stage_l2Access hrMem with hm | hm
            · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hm))
            · exact List.mem_append_right _ hm) (Or.inr rfl)
  | false =>
    have hOne := validateDagViewCopy_neAct_oneSrc hView hCopy; dsimp only [validateDagOneSrc] at hOne
    apply stripDag_ebind_d2 hOne; clear hOne; rintro _ ⟨c, h, w⟩ hOne; dsimp only at hOne
    apply stripDag_ebind_g hOne; clear hOne; intro hDimEq hOne; simp only [Bool.and_eq_true, beq_iff_eq] at hDimEq
    rcases hDimEq with ⟨⟨hcEq, hhEq⟩, hwEq⟩
    have hDimsMk : dims = ⟨c, h, w⟩ := by cases dims; dsimp only at hcEq hhEq hwEq; subst hcEq; subst hhEq; subst hwEq; rfl
    apply stripDag_ebind_d2 hOne; clear hOne; intro _ _ hOne; apply stripDag_ebind hOne; clear hOne; intro src hDecSrc hOne
    apply stripDag_ebind_g hOne; clear hOne; intro hSrcEq hOne; apply stripDag_ebind_d3 hOne; clear hOne; intro _ _ _ hOne
    apply stripDag_ebind_d2 hOne; clear hOne; intro srcStage? dstStage? hOne; apply stripDag_ebind hOne; clear hOne; intro ⟨⟩ hIntra hPure; cases hPure
    have hDisj : regionDisjointFromWrite packDst dims src dims = true := by
      unfold regionDisjointFromWrite targetsAlias; rw [hPackTgt, (memRegionEquiv_elim hSrcEq).1]
      cases hdt : dst.target with | outputSurf a sp => exact absurd hdt (hDstNotOut a sp) | _ => rfl
    have hSrcV : RegionValid src dims := by rw [hDimsMk]; have hP := hDimsMk ▸ hPos; exact ⟨hP.1, hP.2.1, hP.2.2, (decodeSrcMemPort_props hDecSrc).1⟩
    refine ⟨src, hSrcV, hSrcEq, hDisj, fun hSrcL2 r hrMem => ?_⟩
    unfold oneSrcL2Accesses l2AccessOfRegion at hIntra; rw [hSrcL2] at hIntra; dsimp only [Option.toList, List.cons_append] at hIntra
    apply stripDag_ebind hIntra; clear hIntra; intro ⟨⟩ hPair _; rw [hDimsMk]
    exact l2Range_disjoint_symm_sd <| checkL2Pairwise_elim_sd hPair { range := r, isWrite := true }
      (by rcases mem_stage_l2Access hrMem with hm | hm
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hm))
          · exact List.mem_append_right _ hm) (Or.inr rfl)

/-- Extent and base properties of any region `memRegionEquiv` to `outputStripSurfRegionAt`. -/
private theorem outputStripAt_extent_bound
    {out0 : ValidatedSurface} {d : TensorDims} {dst : MemRegion} {slotOff y0 y1 : Nat}
    (hcPos : 0 < d.c) (hy01 : y0 < y1) (hy1 : y1 ≤ d.h)
    (hEquiv : memRegionEquiv { d with h := y1 - y0 } dst (outputStripSurfRegionAt out0 d slotOff y0) = true) :
    dst.port.base = slotOff + y0 * surfRow d ∧
    dst.port.layout = .chw ∧
    (1 < y1 - y0 → dst.port.rowStride = surfRow d) ∧
    (1 < d.c → dst.port.chanStride = surfPlane d) ∧
    dst.port.extent d.c (y1 - y0) d.w = (d.c - 1) * dst.port.chanStride + (y1 - y0) * surfRow d ∧
    dst.port.base + dst.port.extent d.c (y1 - y0) d.w ≤ slotOff + surfSpan d := by
  rcases memRegionEquiv_elim hEquiv with ⟨_, hLay, hBase, hRow, hChan⟩
  dsimp only [outputStripSurfRegionAt] at hLay hBase hRow hChan
  have hSubPos : 0 < y1 - y0 := Nat.sub_pos_of_lt hy01
  have hRowGt1 : 1 < y1 - y0 → dst.port.rowStride = surfRow d := fun hgt => hRow.resolve_left (Nat.ne_of_gt hgt)
  have hChanGt1 : 1 < d.c → dst.port.chanStride = surfPlane d := fun hgt => hChan.resolve_left (Nat.ne_of_gt hgt)
  have hr64 : surfRow d % 64 = 0 := alignUp64_dvd _
  have hp64 : surfPlane d % 64 = 0 := mul_mod_zero_of_right hr64
  have hRowTerm : (y1 - y0 - 1) * dst.port.rowStride + surfRow d = (y1 - y0) * surfRow d := by
    rw [pred_mul_eq_of_eq_one_or_eq hRow, pred_mul_add hSubPos]
  have hRowDvd : ((y1 - y0 - 1) * dst.port.rowStride) % 64 = 0 := by
    rw [pred_mul_eq_of_eq_one_or_eq hRow]; exact mul_mod_zero_of_right hr64
  have hChanDvd : ((d.c - 1) * dst.port.chanStride) % 64 = 0 := by
    rw [pred_mul_eq_of_eq_one_or_eq hChan]; exact mul_mod_zero_of_right hp64
  have hExtEq : dst.port.extent d.c (y1 - y0) d.w =
      (d.c - 1) * dst.port.chanStride + (y1 - y0) * surfRow d := by
    unfold MemPort.extent; rw [hLay]
    have hComm : 2 * d.w + (y1 - y0 - 1) * dst.port.rowStride + (d.c - 1) * dst.port.chanStride =
        ((d.c - 1) * dst.port.chanStride + (y1 - y0 - 1) * dst.port.rowStride) + 2 * d.w := by
      rw [Nat.add_comm (2 * d.w), Nat.add_comm _ ((d.c - 1) * _), Nat.add_assoc]
    rw [hComm, alignUp64_add_mul64 _ _ (add_mod_zero_of_both hChanDvd hRowDvd), Nat.add_assoc]
    exact congrArg _ hRowTerm
  have hExtLe : y0 * surfRow d + dst.port.extent d.c (y1 - y0) d.w ≤ surfSpan d := by
    rw [hExtEq, pred_mul_eq_of_eq_one_or_eq hChan, Nat.add_left_comm, ← Nat.add_mul,
        Nat.add_sub_of_le (Nat.le_of_lt hy01), surfSpan, ← pred_mul_add hcPos]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hy1) _
  exact ⟨hBase, hLay, hRowGt1, hChanGt1, hExtEq,
    by rw [hBase, Nat.add_assoc]; exact Nat.add_le_add_left hExtLe slotOff⟩

/-- Writing a packed H-strip `[y0, y1)` into slot `slotOff` via any `dst` equivalent to
    `outputStripSurfRegionAt out0 d slotOff y0` leaves EVERY byte outside `[slotOff, slotOff + surfSpan d)`
    untouched. -/
private theorem outputStripAt_outside_slot
    {out0 : ValidatedSurface} {d : TensorDims} {dst : MemRegion} {slotOff y0 y1 b : Nat}
    (hy01 : y0 < y1) (hy1 : y1 ≤ d.h)
    (hDstV : RegionValid dst { d with h := y1 - y0 })
    (hEquiv : memRegionEquiv { d with h := y1 - y0 } dst (outputStripSurfRegionAt out0 d slotOff y0) = true)
    (hOut : b < slotOff ∨ slotOff + surfSpan d ≤ b) :
    dst.port.coordOf d.c (y1 - y0) d.w b = none ∧
    dst.port.inWrittenRow d.c (y1 - y0) d.w (dst.port.extent d.c (y1 - y0) d.w) b = false := by
  dsimp only [RegionValid] at hDstV
  rcases outputStripAt_extent_bound hDstV.1 hy01 hy1 hEquiv with ⟨hBase, _, _, _, _, hHi⟩
  exact memPort_outside_of_slot_bounds hDstV.2.2.2 hDstV.1 (Nat.sub_pos_of_lt hy01) hDstV.2.2.1
    (hBase ▸ Nat.le_add_right _ _) hHi hOut

/-- Writing a packed H-strip `[y0, y1)` into slot `slotOff` via any `dst` equivalent to
    `outputStripSurfRegionAt out0 d slotOff y0` preserves EVERY row `r < y0 ∨ y1 ≤ r`
    of that same output slot across ALL channels. -/
private theorem outputStripAt_outside_row
    {out0 : ValidatedSurface} {d : TensorDims} {dst : MemRegion} {slotOff y0 y1 ch r col : Nat}
    (hy01 : y0 < y1) (hy1 : y1 ≤ d.h)
    (hDstV : RegionValid dst { d with h := y1 - y0 })
    (hEquiv : memRegionEquiv { d with h := y1 - y0 } dst (outputStripSurfRegionAt out0 d slotOff y0) = true)
    (hch : ch < d.c) (hr : r < d.h) (hcol : col < d.w)
    (hOther : r < y0 ∨ y1 ≤ r) :
    let b := slotOff + surfOffset d ch r col
    dst.port.coordOf d.c (y1 - y0) d.w b = none ∧
    dst.port.inWrittenRow d.c (y1 - y0) d.w (dst.port.extent d.c (y1 - y0) d.w) b = false := by
  intro b
  dsimp only [RegionValid] at hDstV
  rcases outputStripAt_extent_bound hDstV.1 hy01 hy1 hEquiv with ⟨hBase, hLay, hRowGt1, hChanGt1, hExtEq, _⟩
  have hSubPos : 0 < y1 - y0 := Nat.sub_pos_of_lt hy01
  by_cases hltBase : b < dst.port.base
  · exact ⟨by unfold MemPort.coordOf; exact ite_eq_left hltBase,
           by unfold MemPort.inWrittenRow; rw [hLay]; simp only [hltBase, decide_true, Bool.true_or, ↓reduceIte]⟩
  · have hgeBase : dst.port.base ≤ b := Nat.le_of_not_lt hltBase
    by_cases hc1 : d.c = 1
    · have hch0 : ch = 0 := Nat.lt_one_iff.mp (hc1 ▸ hch); subst hch0
      have hbEq : b = slotOff + (r * surfRow d + 2 * col) := by simp only [b, surfOffset, Nat.zero_mul, Nat.zero_add]
      rcases hOther with hrLt | hrGe
      · exact absurd (hbEq.symm ▸ Nat.add_lt_add_left (mul_add_lt_mul hrLt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hcol Nat.two_pos) (alignUp64_ge _))) slotOff)
          (Nat.not_lt.mpr (hBase ▸ hgeBase))
      · have hDisj : dst.port.base + dst.port.extent d.c (y1 - y0) d.w ≤ b := by
          rw [hBase, hExtEq, hc1, Nat.sub_self, Nat.zero_mul, Nat.zero_add, hbEq, Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt hy01)]
          exact Nat.add_le_add_left (Nat.le_trans (Nat.mul_le_mul_right _ hrGe) (Nat.le_add_right _ _)) slotOff
        exact ⟨memPort_coordOf_disjoint hDstV.2.2.2 hDstV.1 hSubPos hDstV.2.2.1 (Or.inr hDisj),
          memPort_inWrittenRow_false_of_disjoint dst.port d.c (y1 - y0) d.w _ b (Or.inr hDisj)⟩
    · have hRemGe : (y1 - y0) * surfRow d ≤ (b - dst.port.base) % dst.port.chanStride := by
        rw [hChanGt1 (Nat.lt_of_le_of_ne hDstV.1 (Ne.symm hc1)), hBase]
        change (y1 - y0) * surfRow d ≤ (slotOff + surfOffset d ch r col - (slotOff + y0 * surfRow d)) % surfPlane d
        rw [Nat.add_sub_add_left]
        exact stripDag_surfOffset_sub_mod_ge d hy01 hy1 hr hcol hOther (Nat.le_of_add_le_add_left (hBase ▸ hgeBase))
      refine chw_outside_of_not_both hLay hltBase fun ⟨hy, hxb⟩ => ?_
      by_cases h1 : y1 - y0 = 1
      · have hdm := Nat.div_add_mod ((b - dst.port.base) % dst.port.chanStride) dst.port.rowStride
        have hhy0 : (b - dst.port.base) % dst.port.chanStride / dst.port.rowStride = 0 := Nat.lt_one_iff.mp (h1 ▸ hy)
        rw [hhy0, Nat.mul_zero, Nat.zero_add] at hdm
        rw [h1, Nat.one_mul, ← hdm] at hRemGe; exact Nat.not_lt.mpr hRemGe hxb
      · rw [hRowGt1 (Nat.lt_of_le_of_ne hSubPos (Ne.symm h1))] at hy
        exact Nat.not_lt.mpr ((Nat.le_div_iff_mul_le (Nat.lt_of_lt_of_le (Nat.mul_pos Nat.two_pos hDstV.2.2.1) (alignUp64_ge _))).mpr hRemGe) hy

/-- Multi-output H-strip invariant: every logical output `oi` already matches on all rows `< y0`,
    and every logical output whose producer node has ALREADY run in the current strip
    (`(lookupDagVal vEnvCur outputs[oi].id).isSome = true`) ALSO matches on `[y0, y1)`. -/
@[expose] def MultiOutputBandMatch (out0 : ValidatedSurface) (outputs : Array DagAneOutput)
    (vEnvFull vEnvCur : DagEnv) (y0 y1 : Nat) (st : ProgState) : Prop :=
  ∃ y, st.outputs = #[(out0, y)] ∧
    ∀ (oi : Fin outputs.size) (t : Tensor UInt16 (outputs[oi]'oi.isLt).dims),
      lookupDagVal vEnvFull (outputs[oi]'oi.isLt).id = some ⟨(outputs[oi]'oi.isLt).dims, t⟩ →
      ∀ (ch : Fin (outputs[oi]'oi.isLt).dims.c) (r : Fin (outputs[oi]'oi.isLt).dims.h) (col : Fin (outputs[oi]'oi.isLt).dims.w),
        (r.val < y0 ∨ ((lookupDagVal vEnvCur (outputs[oi]'oi.isLt).id).isSome = true ∧ r.val < y1)) →
        elemAt (outputs[oi]'oi.isLt).dims (packedOutOffset outputs oi.val) y ch r col = some (t ch r col)

/-- Updating `MultiOutputBandMatch` after a task writes `outT` for output slot `oi` on `[y0, y1)`
    through any region `wDst` `memRegionEquiv` to `outputStripSurfRegionAt out0 outSpec.dims slotOff y0`. -/
private theorem multiOutputBandMatch_after_write
    {out0 : ValidatedSurface} {outputs : Array DagAneOutput}
    {vEnvFull vEnvCur : DagEnv} {y0 y1 hFull oi : Nat}
    {outSpec : DagAneOutput} {outId : ValueId} {outDims : TensorDims}
    {outT : Tensor UInt16 outDims} {wDst : MemRegion} {stPrev stNext : ProgState}
    (hOutNd : (outputs.toList.map (·.id)).Nodup)
    (hAllOutsH : ∀ j : Fin outputs.size, (outputs[j]'j.isLt).dims.h = hFull)
    (hY01 : y0 < y1) (hY1Le : y1 ≤ hFull) (hOiLt : oi < outputs.size)
    (hSpecEq : outputs[oi]'hOiLt = outSpec) (hIdEq : outSpec.id = outId)
    (hDimsEq : { outDims with h := y1 - y0 } = { outSpec.dims with h := y1 - y0 })
    (hOutFullH : outDims.h = hFull)
    (hSubFull : lookupDagVal vEnvFull outId = some ⟨outDims, outT⟩)
    (hPrevM : MultiOutputBandMatch out0 outputs vEnvFull vEnvCur y0 y1 stPrev)
    (hOutsNext : ∃ y', stNext.outputs = #[(out0, y')])
    (hDstV : RegionValid wDst { outDims with h := y1 - y0 })
    (hDstM : RegionMatches stNext wDst { outDims with h := y1 - y0 }
      (sliceTensor outDims outT y0 y1 (hOutFullH.symm ▸ hY1Le)))
    (hEquiv : memRegionEquiv { outDims with h := y1 - y0 } wDst
      (outputStripSurfRegionAt out0 outSpec.dims (packedOutOffset outputs oi) y0) = true)
    (hOutPres : OutputsPreservedOutside out0 wDst { outDims with h := y1 - y0 } stPrev stNext) :
    MultiOutputBandMatch out0 outputs vEnvFull ((outId, ⟨outDims, outT⟩) :: vEnvCur) y0 y1 stNext := by
  have hSpecH : outSpec.dims.h = hFull := hSpecEq ▸ hAllOutsH ⟨oi, hOiLt⟩
  rcases stripDag_tensorDims_eq_of_with_h hDimsEq (hOutFullH.trans hSpecH.symm) with rfl
  rcases hPrevM with ⟨y, hy, hCells⟩
  rcases hOutsNext with ⟨y', hy'⟩
  refine ⟨y', hy', fun j tj htjLu ch r col hCond => ?_⟩
  have hEvenB : (packedOutOffset outputs j.val + surfOffset (outputs[j]'j.isLt).dims ch.val r.val col.val) % 2 = 0 :=
    add_mod_zero_of_both (StripHelpers.mod2_of_mod64 (packedOutOffset_dvd_64 outputs j.val))
      (surfOffset_even (outputs[j]'j.isLt).dims ch.val r.val col.val)
  by_cases hjEq : j.val = oi
  · let oiFin : Fin outputs.size := ⟨oi, hOiLt⟩
    have hjFin : j = oiFin := Fin.ext hjEq; subst hjFin
    have hDimEq : (outputs[oiFin]'oiFin.isLt).dims = outSpec.dims := congrArg DagAneOutput.dims hSpecEq
    have hIdJ : (outputs[oiFin]'oiFin.isLt).id = outId := (congrArg DagAneOutput.id hSpecEq).trans hIdEq
    by_cases hrLt0 : r.val < y0
    · rcases outputStripAt_outside_row (out0 := out0) (d := outSpec.dims)
          (ch := ch.val) (r := r.val) (col := col.val) hY01 (hSpecH.symm ▸ hY1Le) hDstV hEquiv
          (hDimEq ▸ ch.isLt) (hDimEq ▸ r.isLt) (hDimEq ▸ col.isLt) (Or.inl hrLt0) with ⟨hCoord, hRow⟩
      have hBEq : packedOutOffset outputs oi + surfOffset (outputs[oiFin]'oiFin.isLt).dims ch.val r.val col.val =
          packedOutOffset outputs oi + surfOffset outSpec.dims ch.val r.val col.val :=
        congrArg (fun d => packedOutOffset outputs oi + surfOffset d ch.val r.val col.val) hDimEq
      have hPres := hOutPres.2.2 y y' hy hy' _ hEvenB; rw [hBEq] at hPres
      unfold elemAt; rw [hBEq, hPres hCoord hRow, ← hBEq]; exact hCells oiFin tj htjLu ch r col (Or.inl hrLt0)
    · have hGe0 : y0 ≤ r.val := Nat.le_of_not_lt hrLt0
      rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hEquiv) hDstM with ⟨bufOut, hReadOut, hElemsOut⟩
      simp only [outputStripSurfRegionAt, ProgState.readBuf, hy', beq_self_eq_true, Array.find?_singleton, ↓reduceIte, Except.ok.injEq] at hReadOut
      subst hReadOut
      have hOffEq : (outputStripSurfRegionAt out0 outSpec.dims (packedOutOffset outputs oi) y0).port.offset ch.val (r.val - y0) col.val =
          packedOutOffset outputs oi + surfOffset (outputs[oiFin]'oiFin.isLt).dims ch.val r.val col.val := by
        simp only [outputStripSurfRegionAt, MemPort.offset, surfOffset, hDimEq]
        rw [Nat.add_assoc (packedOutOffset outputs oi) (y0 * _), Nat.add_comm (y0 * surfRow outSpec.dims) (ch.val * surfPlane outSpec.dims),
            Nat.add_assoc (packedOutOffset outputs oi), Nat.add_assoc (packedOutOffset outputs oi),
            Nat.add_assoc (ch.val * surfPlane outSpec.dims), ← Nat.add_mul, Nat.add_sub_of_le hGe0]
      have hSubLt : r.val - y0 < y1 - y0 := StripHelpers.sub_lt_of_le_of_lt hGe0 (hCond.elim (fun h => absurd h hrLt0) And.right)
      unfold elemAt; rw [← hOffEq, hElemsOut ⟨ch.val, hDimEq ▸ ch.isLt⟩ ⟨r.val - y0, hSubLt⟩ ⟨col.val, hDimEq ▸ col.isLt⟩]
      rw [hIdJ] at htjLu
      have hSigEq : (⟨outSpec.dims, outT⟩ : DagVal) = ⟨(outputs[oiFin]'oiFin.isLt).dims, tj⟩ := Option.some.inj (hSubFull.symm.trans htjLu)
      have hSub : ∀ (d1 d2 : TensorDims) (hd : d1 = d2) (t1 : Tensor UInt16 d1) (t2 : Tensor UInt16 d2),
          (⟨d1, t1⟩ : DagVal) = ⟨d2, t2⟩ → ∀ c' r' x', t1 ⟨c'.val, hd ▸ c'.isLt⟩ ⟨r'.val, hd ▸ r'.isLt⟩ ⟨x'.val, hd ▸ x'.isLt⟩ = t2 c' r' x' := by
        intro _ _ rfl _ _ hS _ _ _; cases eq_of_heq (Sigma.mk.inj hS).2; rfl
      rw [← hSub outSpec.dims (outputs[oiFin]'oiFin.isLt).dims hDimEq.symm outT tj hSigEq ch r col]
      exact congrArg (fun y => some (outT ⟨ch.val, hDimEq ▸ ch.isLt⟩ y ⟨col.val, hDimEq ▸ col.isLt⟩)) (Fin.ext (Nat.add_sub_of_le hGe0))
  · have hOutSlot := hSpecEq ▸ packedOutOffset_outside_slot (outs := outputs) (j := j) hOiLt hjEq (ch := ch) (r := r) (col := col)
    rcases outputStripAt_outside_slot (out0 := out0) (d := outSpec.dims) hY01 (hSpecH.symm ▸ hY1Le) hDstV hEquiv hOutSlot with ⟨hCoord, hRow⟩
    unfold elemAt; rw [hOutPres.2.2 y y' hy hy' _ hEvenB hCoord hRow]
    have hIdNe : outId ≠ (outputs[j]'j.isLt).id := fun hEq => hjEq <|
      list_nodup_getElem_inj hOutNd (i := j.val) (j := oi)
        (by simp only [List.length_map, Array.length_toList]; exact j.isLt)
        (by simp only [List.length_map, Array.length_toList]; exact hOiLt)
        (by simp only [List.getElem_map, Array.getElem_toList, hSpecEq, hIdEq, hEq, Fin.getElem_fin])
    exact hCells j tj htjLu ch r col <| hCond.imp id fun ⟨hSome, h1⟩ => by
      unfold lookupDagVal at hSome; simp only [beq_eq_false_iff_ne.mpr hIdNe, Bool.false_eq_true, ↓reduceIte] at hSome; exact ⟨hSome, h1⟩

private theorem validateMultiStripStep_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {outputs : Array DagAneOutput} {inMap : StripInputMap} {lastUse : ValueId → Nat}
    {hFull wFull y0 y1 totalTasks taskId localIdx nextTaskId : Nat}
    {sEnv sEnvOut : List (ValueId × TensorDims)} {vEnv vEnvFull : DagEnv}
    {nd : DagAneNode} {nds : List DagAneNode} {task : DecodedTask}
    {restTasks remTasks : List DecodedTask} {outLo outHi inLo inHi : Nat}
    {ivs : List ((Nat × Nat) × (Nat × Nat))} {stripLoc : StripLiveLocMap} {st : ProgState}
    (hFullGt1 : 1 < hFull) (hY01 : y0 < y1) (hY1Le : y1 ≤ hFull)
    (hOutNd : (outputs.toList.map (·.id)).Nodup)
    (hAllOutsH : ∀ j : Fin outputs.size, (outputs[j]'j.isLt).dims.h = hFull)
    (hNdV : nd.Valid sEnv) (hRestV : DagNodesValid ((nd.outId, nd.outDims) :: sEnv) nds sEnvOut)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome)
    (hEvFull : evalDagNodes vEnv (nd :: nds) = some vEnvFull)
    (hInv : StripLiveStateMatch out0 hFull wFull vEnv inMap stripLoc st)
    (hOutM : MultiOutputBandMatch out0 outputs vEnvFull vEnv y0 y1 st)
    (hVal : validateMultiStripSteps hwx info out0 outputs inMap lastUse hFull wFull y0 y1 totalTasks
      taskId localIdx (nd :: nds) (task :: restTasks) (((outLo, outHi), (inLo, inHi)) :: ivs) stripLoc =
      .ok (nextTaskId, remTasks)) :
    ∃ (vEnv1 : DagEnv) (stMid : ProgState) (tsStep restAfter : List DecodedTask) (stripLocNext : StripLiveLocMap),
      task :: restTasks = tsStep ++ restAfter ∧
      evalDagNodes vEnv1 nds = some vEnvFull ∧
      (∀ k, (lookupDagVal vEnv1 k).isSome = (lookupShape ((nd.outId, nd.outDims) :: sEnv) k).isSome) ∧
      Machine.runTasksFrom hwx info totalTasks taskId tsStep st = .ok stMid ∧
      stMid.inputs = st.inputs ∧
      StripLiveStateMatch out0 hFull wFull vEnv1 inMap stripLocNext stMid ∧
      MultiOutputBandMatch out0 outputs vEnvFull vEnv1 y0 y1 stMid ∧
      validateMultiStripSteps hwx info out0 outputs inMap lastUse hFull wFull y0 y1 totalTasks
        (taskId + tsStep.length) (localIdx + 1) nds restAfter ivs stripLocNext =
        .ok (nextTaskId, remTasks) := by
  apply stripDag_ebind_g hVal; clear hVal; intro hNodupB hVal
  apply stripDag_ebind hVal; clear hVal; intro res hBody hVal
  rcases res with ⟨dst, stages⟩; dsimp only at hVal
  apply stripDag_ebind2 hVal; clear hVal; intro ⟨⟩ ⟨⟩ hDisjAll hStageAll hVal
  rcases stripDag_validateStripNodeTask_sound hFullGt1 hNodupB hNdV hInv hBody with
    ⟨outT, st1, hOutLoHi, hOutHiLe, hOutH, hEv1, hStep1, hDstV, hOuts1, hDstM1, hNorm1, hOutPres1, hFrame1⟩
  have hFreshV := lookupDagVal_none_of_shape_none hDom hNdV.fresh
  let vEnv1 : DagEnv := (nd.outId, ⟨nd.outDims, outT⟩) :: vEnv
  have hEvRest : evalDagNodes vEnv1 nds = some vEnvFull := by unfold evalDagNodes at hEvFull; rw [hEv1] at hEvFull; exact hEvFull
  have hDom1 := domExt_cons hDom nd.outId nd.outDims outT
  have hFullLookupNd : lookupDagVal vEnvFull nd.outId = some ⟨nd.outDims, outT⟩ :=
    evalDagNodes_preserves_lookup_sd hRestV hDom1 hEvRest nd.outId ⟨nd.outDims, outT⟩
      (by simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte])
  have hInv1WithNd := stripDag_stripLiveStateMatch_after_step (lastUse := lastUse) (localIdx := localIdx)
    hInv hFreshV hOutH hOutLoHi hOutHiLe hOuts1 hOutPres1.1 hDstV hDstM1 hFrame1 hDisjAll hStageAll
  cases hFind : outputs.findIdx? (fun o => o.id == nd.outId) with
  | none =>
    rw [hFind] at hVal; dsimp only at hVal
    apply stripDag_ebind_g hVal; clear hVal; intro hNotOutB hRestVal
    have hOutEq1 : st1.outputs = st.outputs := hOutPres1.2.1 fun a sp hEq => by rw [hEq] at hNotOutB; cases hNotOutB
    have hOutM1 : MultiOutputBandMatch out0 outputs vEnvFull vEnv1 y0 y1 st1 := by
      rcases hOutM with ⟨y, hy, hCells⟩
      refine ⟨y, hOutEq1.trans hy, fun j tj htjLu ch r col hCond => ?_⟩
      have hNoId : ((outputs[j]'j.isLt).id == nd.outId) = false :=
        Array.findIdx?_eq_none_iff.mp hFind (outputs[j]'j.isLt) (Array.getElem_mem j.isLt)
      have hNe : nd.outId ≠ (outputs[j]'j.isLt).id := fun hEq => by rw [hEq, beq_self_eq_true] at hNoId; cases hNoId
      exact hCells j tj htjLu ch r col <| hCond.imp id fun ⟨hSome, h1⟩ => by
        unfold vEnv1 lookupDagVal at hSome; simp only [beq_eq_false_iff_ne.mpr hNe, Bool.false_eq_true, ↓reduceIte] at hSome
        exact ⟨hSome, h1⟩
    exact ⟨vEnv1, st1, [task], restTasks, _, rfl, hEvRest, hDom1,
      by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind], hOutPres1.1, hInv1WithNd, hOutM1, hRestVal⟩
  | some oi =>
    rw [hFind] at hVal; dsimp only at hVal
    apply stripDag_ebind_some hVal; clear hVal; intro outSpec hSpecReq hVal
    apply stripDag_ebind_g hVal; clear hVal; intro hBand hVal
    simp only [Bool.and_eq_true, beq_iff_eq] at hBand
    rcases hBand with ⟨hLoEq, hHiEq⟩; subst outLo; subst outHi
    apply stripDag_ebind_g hVal; clear hVal; intro hDimsEqB hVal; have hDimsEq := of_decide_eq_true hDimsEqB
    rcases Array.findIdx?_eq_some_iff_getElem.mp hFind with ⟨hOiLt, hOiIdB, _⟩
    have hSpecEq : outputs[oi]'hOiLt = outSpec := by rw [Array.getElem?_eq_getElem hOiLt] at hSpecReq; exact Option.some.inj hSpecReq
    have hIdEq : outSpec.id = nd.outId := by rw [← hSpecEq]; exact beq_iff_eq.mp hOiIdB
    by_cases hDir : memRegionEquiv { nd.outDims with h := y1 - y0 } dst
        (outputStripSurfRegionAt out0 outSpec.dims (packedOutOffset outputs oi) y0) = true
    · simp only [hDir, ↓reduceIte] at hVal
      have hOutM1 := multiOutputBandMatch_after_write hOutNd hAllOutsH hY01 hY1Le hOiLt hSpecEq hIdEq
        hDimsEq hOutH hFullLookupNd hOutM hOuts1 hDstV hDstM1 hDir hOutPres1
      have hNextInv : StripLiveStateMatch out0 hFull wFull vEnv1 inMap
          (if lastUse nd.outId > localIdx then
            (nd.outId, dst, { nd.outDims with h := y1 - y0 }, y0, y1) :: (stripLoc.filter fun e => lastUse e.1 > localIdx)
          else stripLoc.filter fun e => lastUse e.1 > localIdx) st1 := by
        by_cases hLast : lastUse nd.outId > localIdx
        · rw [ite_eq_left hLast]; exact hInv1WithNd
        · rw [ite_eq_right hLast]
          exact ⟨hInv1WithNd.1, hInv1WithNd.2.1, fun v reg d lo hi hm => hInv1WithNd.2.2 v reg d lo hi (List.mem_cons_of_mem _ hm)⟩
      exact ⟨vEnv1, st1, [task], restTasks, _, rfl, hEvRest, hDom1,
        by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind], hOutPres1.1, hNextInv, hOutM1, hVal⟩
    · simp only [hDir, Bool.false_eq_true, ↓reduceIte] at hVal
      apply stripDag_ebind_g hVal; clear hVal; intro hNotOutB hVal
      have hNotOut : ∀ a sp, dst.target ≠ .outputSurf a sp := fun a sp hEq => by rw [hEq] at hNotOutB; cases hNotOutB
      cases restTasks with
      | nil => cases hVal
      | cons packTask restAfterPack =>
        dsimp only at hVal
        apply stripDag_ebind hVal; clear hVal; rintro ⟨packDst, packStages⟩ hPackCopy hVal; dsimp only at hVal
        apply stripDag_ebind_g hVal; clear hVal; intro hPackEquiv hVal
        apply stripDag_ebind2 hVal; clear hVal; intro ⟨⟩ ⟨⟩ hPackDisj hPackStage hRestVal
        have hPosStrip : 0 < ({ nd.outDims with h := y1 - y0 } : TensorDims).c ∧
            0 < ({ nd.outDims with h := y1 - y0 } : TensorDims).h ∧
            0 < ({ nd.outDims with h := y1 - y0 } : TensorDims).w := ⟨hDstV.1, hDstV.2.1, hDstV.2.2.1⟩
        rcases validateDagViewCopy_sound (hwx := hwx) (totalTasks := totalTasks) hPosStrip hNorm1 hOuts1 hDstM1 hPackCopy with
          ⟨hPackDstV, st2, hStep2, hOuts2, hPackDstM, hOutPres2, hFrame2⟩
        have hOutM_st1 : MultiOutputBandMatch out0 outputs vEnvFull vEnv y0 y1 st1 := by
          rcases hOutM with ⟨y, hy, hCells⟩; exact ⟨y, (hOutPres1.2.1 hNotOut).trans hy, hCells⟩
        have hOutM2 := multiOutputBandMatch_after_write hOutNd hAllOutsH hY01 hY1Le hOiLt hSpecEq hIdEq
          hDimsEq hOutH hFullLookupNd hOutM_st1 hOuts2 hPackDstV hPackDstM hPackEquiv hOutPres2
        rcases validateDagViewCopy_preserves_src hPosStrip hDstV hPackCopy hNotOut hPackEquiv with
          ⟨packSrc, hPackSrcV, hPackSrcEq, hSrcDisj, hSrcStDisj⟩
        have hNextInv : StripLiveStateMatch out0 hFull wFull vEnv1 inMap
            (if lastUse nd.outId > localIdx then
              (nd.outId, dst, { nd.outDims with h := y1 - y0 }, y0, y1) :: (stripLoc.filter fun e => lastUse e.1 > localIdx)
            else stripLoc.filter fun e => lastUse e.1 > localIdx) st2 := by
          refine ⟨hOuts2, fun v surf inD hm => ?_, fun v reg d lo hi hm => ?_⟩
          · rcases hInv1WithNd.2.1 v surf inD hm with ⟨hc, hh, hw, t, htLu, hRead⟩
            exact ⟨hc, hh, hw, t, htLu, by simpa only [ProgState.readBuf, hOutPres2.1] using hRead⟩
          · have hCase : (v = nd.outId ∧ reg = dst ∧ d = { nd.outDims with h := y1 - y0 } ∧ lo = y0 ∧ hi = y1) ∨
                (v, reg, d, lo, hi) ∈ stripLoc.filter (fun e => lastUse e.1 > localIdx) := by
              by_cases hLast : lastUse nd.outId > localIdx
              · rw [ite_eq_left hLast] at hm
                rcases List.mem_cons.mp hm with hEq | hm'
                · cases hEq; exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩
                · exact Or.inr hm'
              · rw [ite_eq_right hLast] at hm; exact Or.inr hm
            rcases hCase with ⟨hv, hreg, hd, hlo, hhi⟩ | hmPruned
            · subst v; subst reg; subst d; subst lo; subst hi
              have hSrcM2 := hFrame2 packSrc { nd.outDims with h := y1 - y0 }
                (sliceTensor nd.outDims outT y0 y1 (hOutH.symm ▸ hOutHiLe))
                hPackSrcV (memRegionEquiv_regionMatches hPackSrcEq hDstM1) hSrcDisj hSrcStDisj
              exact ⟨hOutLoHi, hOutHiLe, hDstV, nd.outDims, hOutH.symm ▸ hOutHiLe, outT, hOutH, rfl,
                by simp only [vEnv1, lookupDagVal, beq_self_eq_true, ↓reduceIte],
                memRegionEquiv_regionMatches (memRegionEquiv_symm hPackSrcEq) hSrcM2⟩
            · rcases hInv1WithNd.2.2 v reg d lo hi (List.mem_cons_of_mem _ hmPruned) with
                ⟨hlo, hhi, hRegV, fullD', hHi', t', hFull'H, hDEq, htLu, hRegM⟩
              have hMemLive : (v, reg, d, false) ∈ stripLocToLiveLoc (stripLoc.filter fun e => lastUse e.1 > localIdx) :=
                List.mem_map.mpr ⟨(v, reg, d, lo, hi), hmPruned, rfl⟩
              refine ⟨hlo, hhi, hRegV, fullD', hHi', t', hFull'H, hDEq, htLu, ?_⟩; subst hDEq
              exact hFrame2 reg { fullD' with h := hi - lo } (sliceTensor fullD' t' lo hi hHi') hRegV hRegM
                (checkDisjointAll_elim hPackDisj v reg _ false hMemLive)
                (checkStageDisjointAll_elim hPackStage v reg _ false hMemLive)
        exact ⟨vEnv1, st2, [task, packTask], restAfterPack, _, rfl, hEvRest, hDom1,
          by simp only [Machine.runTasksFrom, hStep1, hStep2, bind, Except.bind],
          hOutPres2.1.trans hOutPres1.1, hNextInv, hOutM2, hRestVal⟩

private theorem validateMultiStripSteps_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {outputs : Array DagAneOutput} {inMap : StripInputMap} {lastUse : ValueId → Nat}
    {hFull wFull y0 y1 totalTasks : Nat} {vEnvFull : DagEnv}
    (hFullGt1 : 1 < hFull) (hY01 : y0 < y1) (hY1Le : y1 ≤ hFull)
    (hOutNd : (outputs.toList.map (·.id)).Nodup)
    (hAllOutsH : ∀ j : Fin outputs.size, (outputs[j]'j.isLt).dims.h = hFull)
    {taskId localIdx nextTaskId : Nat} {sEnv sEnvOut : List (ValueId × TensorDims)}
    {vEnv : DagEnv} {nodes : List DagAneNode} {tasks remTasks : List DecodedTask}
    {ivs : List ((Nat × Nat) × (Nat × Nat))} {stripLoc : StripLiveLocMap} {st : ProgState}
    (hNodesV : DagNodesValid sEnv nodes sEnvOut)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome)
    (hEvFull : evalDagNodes vEnv nodes = some vEnvFull)
    (hInv : StripLiveStateMatch out0 hFull wFull vEnv inMap stripLoc st)
    (hOutM : MultiOutputBandMatch out0 outputs vEnvFull vEnv y0 y1 st)
    (hVal : validateMultiStripSteps hwx info out0 outputs inMap lastUse
      hFull wFull y0 y1 totalTasks taskId localIdx nodes tasks ivs stripLoc = .ok (nextTaskId, remTasks)) :
    ∃ stFinal tsConsumed, tasks = tsConsumed ++ remTasks ∧ nextTaskId = taskId + tsConsumed.length ∧
      Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧ stFinal.inputs = st.inputs ∧
      MultiOutputBandMatch out0 outputs vEnvFull vEnvFull y0 y1 stFinal := by
  induction nodes generalizing taskId localIdx nextTaskId sEnv vEnv tasks remTasks ivs stripLoc st with
  | nil => cases ivs with | cons _ _ => cases hVal | nil => cases hVal; cases hEvFull; exact ⟨st, [], rfl, rfl, rfl, rfl, hOutM⟩
  | cons nd nds ih =>
    cases tasks with | nil => cases hVal | cons task restTasks =>
    cases ivs with | nil => cases hVal | cons iv ivs =>
    rcases iv with ⟨⟨outLo, outHi⟩, ⟨inLo, inHi⟩⟩; rcases hNodesV with ⟨hNdV, hRestV⟩
    rcases validateMultiStripStep_sound hFullGt1 hY01 hY1Le hOutNd hAllOutsH hNdV hRestV hDom hEvFull hInv hOutM hVal with
      ⟨vEnv1, stMid, tsStep, restAfter, stripLocNext, hSplit1, hEvRest, hDom1, hRun1, hIn1, hInv1, hOutM1, hRestVal⟩
    rcases ih hRestV hDom1 hEvRest hInv1 hOutM1 hRestVal with ⟨stFinal, tsRest, hSplitRest, hNextId, hRunRest, hInRest, hOutF⟩
    refine ⟨stFinal, tsStep ++ tsRest, by rw [hSplit1, hSplitRest, List.append_assoc],
      by rw [hNextId, List.length_append, Nat.add_assoc], ?_, hInRest.trans hIn1, hOutF⟩
    rw [runTasksFrom_append_dag, hRun1]; simp only [bind, Except.bind]; exact hRunRest

theorem stripDag_validateMultiStripLoop_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {desc : MultiDagAneDesc} {radii : Array Nat} {inMap : StripInputMap}
    {lastUse : ValueId → Nat} {hFull wFull hOut sCount totalTasks : Nat}
    {xs : desc.Inputs} {envFinal : List (ValueId × TensorDims)} {vEnvOut : DagEnv}
    (hFullGt1 : 1 < hFull) (hOutGe1 : 1 ≤ hOut) (hSCountEq : sCount = ceilDiv hFull hOut)
    (hOutNd : (desc.outputs.toList.map (·.id)).Nodup)
    (hAllOutsH : ∀ j : Fin desc.outputs.size, (desc.outputs[j]'j.isLt).dims.h = hFull)
    (hOutsNone0 : ∀ j : Fin desc.outputs.size, lookupShape (dagInputShapeEnv desc.inputs.toList) (desc.outputs[j]'j.isLt).id = none)
    (hNodesV : DagNodesValid (dagInputShapeEnv desc.inputs.toList) desc.nodes.toList envFinal)
    (hEvOut : evalDagNodes (initMultiDagEnv desc xs) desc.nodes.toList = some vEnvOut) :
    ∀ (rem s taskId : Nat) (tasks : List DecodedTask) (st : ProgState),
      rem = sCount - s → StripInputMatch hFull wFull (initMultiDagEnv desc xs) inMap st →
      MultiOutputBandMatch out0 desc.outputs vEnvOut (initMultiDagEnv desc xs) (min hFull (s * hOut)) (min hFull (s * hOut)) st →
      validateMultiStripLoop hwx info out0 desc radii inMap lastUse hFull wFull hOut sCount totalTasks s taskId tasks = .ok () →
      ∃ stFinal, Machine.runTasksFrom hwx info totalTasks taskId tasks st = .ok stFinal ∧
        MultiOutputBandMatch out0 desc.outputs vEnvOut vEnvOut (min hFull (sCount * hOut)) (min hFull (sCount * hOut)) stFinal := by
  intro rem; induction rem with
  | zero =>
    intro s _ tasks st hRem _ hOutM hLoop
    have hsGe : sCount ≤ s := Nat.le_of_sub_eq_zero hRem.symm
    unfold validateMultiStripLoop at hLoop; simp only [hsGe, ↓reduceIte] at hLoop
    have hEmpty := guardOk_ok_dag hLoop
    have hNil : tasks = [] := by cases tasks with | nil => rfl | cons _ _ => cases hEmpty
    subst hNil; have hMinEq := StripHelpers.min_eq_of_ge_left (hSCountEq ▸ ceilDiv_mul_ge hOutGe1) (Nat.mul_le_mul_right hOut hsGe)
    rcases hOutM with ⟨y, hy, hCells⟩
    exact ⟨st, rfl, y, hy, fun oi t htLu ch r col hCond => hCells oi t htLu ch r col (Or.inl (hMinEq.symm ▸ hCond.elim id And.right))⟩
  | succ rem ih =>
    intro s taskId tasks st hRem hInM hOutM hLoop
    rcases StripHelpers.sub_eq_succ_lt hRem with ⟨hsLt, hRemNext⟩
    unfold validateMultiStripLoop at hLoop; simp only [Nat.not_le.mpr hsLt, ↓reduceIte] at hLoop
    apply stripDag_ebind_g hLoop; clear hLoop; intro hBandOk hLoop; simp only [Bool.and_eq_true, decide_eq_true_eq] at hBandOk
    apply stripDag_ebind_d hLoop; clear hLoop; intro _ hLoop; apply stripDag_ebind_g hLoop; clear hLoop; intro _ hLoop
    apply stripDag_ebind hLoop; clear hLoop; rintro ⟨nextTaskId, remTasks⟩ hStripSteps hRestLoop; dsimp only at hRestLoop
    let y0 := (stripOutBand hFull hOut s).1; let y1 := (stripOutBand hFull hOut s).2
    have hMinPrev : min hFull (s * hOut) = y0 := Nat.min_eq_right (Nat.le_of_lt (stripOutBand_lt_full hOutGe1 (hSCountEq ▸ hsLt)))
    rcases hOutM with ⟨y0Buf, hy0Buf, hCells0⟩
    have hOutM0 : MultiOutputBandMatch out0 desc.outputs vEnvOut (initMultiDagEnv desc xs) y0 y1 st := by
      refine ⟨y0Buf, hy0Buf, fun oi t htLu ch r col hCond => hCond.elim (fun hLt0 => hCells0 oi t htLu ch r col (Or.inl (hMinPrev.symm ▸ hLt0))) fun ⟨hSome0, _⟩ => ?_⟩
      have hDom0 := initMultiDagEnv_dom desc xs (desc.outputs[oi]'oi.isLt).id; rw [hOutsNone0 oi, hSome0] at hDom0; cases hDom0
    rcases validateMultiStripSteps_sound hFullGt1 hBandOk.1 hBandOk.2 hOutNd hAllOutsH hNodesV (initMultiDagEnv_dom desc xs) hEvOut
        (⟨⟨y0Buf, hy0Buf⟩, hInM, fun _ _ _ _ _ hm => by cases hm⟩ : StripLiveStateMatch out0 hFull wFull (initMultiDagEnv desc xs) inMap [] st) hOutM0 hStripSteps with
      ⟨stAfter, tsConsumed, hSplit, hNextEq, hRunStrip, hInAfter, hOutAfter⟩
    have hInNext : StripInputMatch hFull wFull (initMultiDagEnv desc xs) inMap stAfter := fun v surf inD hm => by
      rcases hInM v surf inD hm with ⟨hc, hh, hw, t, htLu, hRead⟩
      exact ⟨hc, hh, hw, t, htLu, by simpa only [ProgState.readBuf, hInAfter] using hRead⟩
    have hMinNext : min hFull ((s + 1) * hOut) = y1 := by rw [Nat.add_mul, Nat.one_mul]; rfl
    have hOutNext : MultiOutputBandMatch out0 desc.outputs vEnvOut (initMultiDagEnv desc xs) (min hFull ((s + 1) * hOut)) (min hFull ((s + 1) * hOut)) stAfter := by
      rcases hOutAfter with ⟨y', hy', hCells'⟩
      exact ⟨y', hy', fun oi t htLu ch r col hCond => hCells' oi t htLu ch r col (Or.inr ⟨by rw [htLu]; rfl, by rw [hMinNext] at hCond; exact hCond.elim id And.right⟩)⟩
    rcases ih (s + 1) nextTaskId remTasks stAfter hRemNext hInNext hOutNext hRestLoop with ⟨stFinal, hRunRest, hOutFinal⟩
    refine ⟨stFinal, ?_, hOutFinal⟩
    rw [hSplit, runTasksFrom_append_dag, hRunStrip]; simp only [bind, Except.bind, ← hNextEq]; exact hRunRest

theorem stripDag_multiStrip_unpack_header
    {aneIn aneOut : AneProgram} {hwx : ByteArray} {info : HwxInfo} {strict : Bool} {desc : MultiDagAneDesc}
    (hNo2D : ¬(aneOut.stripWidth > 0))
    (hDesc : extractMultiDagAne? aneIn = some desc)
    (hVal : validateMultiStripDagHwx aneIn aneOut hwx info strict = .ok ()) :
    ∃ (out0Spec : DagAneOutput) (text : ByteArray) (tasks : Array DecodedTask) (out0 : ValidatedSurface)
      (inMap : StripInputMap) (radii : Array Nat),
      desc.staticInputs.isEmpty = true ∧ desc.inputs.size ≤ 3 ∧
      1 ≤ aneOut.stripHeight ∧ 1 < out0Spec.dims.h ∧
      aneOut.stripCount = ceilDiv out0Spec.dims.h aneOut.stripHeight ∧
      (desc.outputs.toList.map (·.id)).Nodup ∧
      (∀ oi : Fin desc.outputs.size, (desc.outputs[oi]'oi.isLt).dims.h = out0Spec.dims.h ∧ (desc.outputs[oi]'oi.isLt).dims.w = out0Spec.dims.w) ∧
      readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat = .ok text ∧
      decodeTaskStream info.target text = .ok tasks ∧ 1 ≤ tasks.size ∧
      (info.surfaces.filter (·.direction == .input)).size = desc.inputs.size ∧
      info.surfaces.filter (·.direction == .output) = #[out0] ∧
      decide ((info.surfaces.filter (·.direction == .input)).map (·.sect.addr)).toList.Nodup = true ∧
      decide ((info.surfaces.filter (·.direction == .output)).map (·.sect.addr)).toList.Nodup = true ∧
      initStripInputMap out0Spec.dims.h out0Spec.dims.w (info.surfaces.filter (·.direction == .input)).toList desc.inputs.toList = .ok inMap ∧
      validateMultiStripLoop hwx info out0 desc radii inMap (lastInStripUseOf desc.nodes.toList)
        out0Spec.dims.h out0Spec.dims.w aneOut.stripHeight aneOut.stripCount tasks.size 0 0 tasks.toList = .ok () := by
  unfold validateMultiStripDagHwx at hVal; simp only [hNo2D, ↓reduceIte, hDesc] at hVal
  apply stripDag_ebind_g hVal; clear hVal; intro hNoSt hVal
  apply stripDag_ebind_g hVal; clear hVal; intro hInLe3B hVal
  apply stripDag_ebind_g3 hVal; clear hVal; intro _ _ hOutGe1B hVal; apply stripDag_ebind_g hVal; clear hVal; intro hOutNdB hVal
  have hOutNd := of_decide_eq_true hOutNdB
  apply stripDag_ebind_some hVal; clear hVal; intro out0Spec _ hVal; apply stripDag_ebind_g hVal; clear hVal; intro hFullOk hVal
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hFullOk
  apply stripDag_ebind hVal; clear hVal; intro _ hOutsLoop hVal; rw [← Array.forIn_toList] at hOutsLoop
  have hAllOutsHW : ∀ oi : Fin desc.outputs.size, (desc.outputs[oi]'oi.isLt).dims.h = out0Spec.dims.h ∧ (desc.outputs[oi]'oi.isLt).dims.w = out0Spec.dims.w := fun oi => by
    simpa only [Bool.and_eq_true, beq_iff_eq] using guardOk_ok_dag (forIn_list_except_unit hOutsLoop (desc.outputs[oi]'oi.isLt) (Array.getElem_mem_toList oi.isLt))
  apply stripDag_ebind_eq hVal; clear hVal; intro hSCountEq hVal
  apply stripDag_ebind2 hVal; clear hVal; intro text tasks hSlice hDecode hVal
  apply stripDag_ebind_g3 hVal; clear hVal; intro hTGeB hInSzB hOutSzB hVal; apply stripDag_ebind_g2 hVal; clear hVal; intro hInNdB hOutNdSB hVal
  apply stripDag_ebind_some hVal; clear hVal; intro out0 hOut0 hVal
  have hAfterSpan : (do
      let inMap ← initStripInputMap out0Spec.dims.h out0Spec.dims.w
        (info.surfaces.filter (fun s : ValidatedSurface => s.direction == SurfaceDirection.input)).toList desc.inputs.toList
      let radii ← collectStripRadii out0Spec.dims.h out0Spec.dims.w desc.nodes
      validateMultiStripLoop hwx info out0 desc radii inMap (lastInStripUseOf desc.nodes.toList)
        out0Spec.dims.h out0Spec.dims.w aneOut.stripHeight aneOut.stripCount tasks.size 0 0 tasks.toList) = .ok () := by
    cases h1 : (desc.outputs.size == 1) <;> (rw [h1] at hVal; simp only [Bool.false_eq_true, ↓reduceIte] at hVal; exact stripDag_ebind_g hVal fun _ h => h)
  clear hVal; apply stripDag_ebind hAfterSpan; clear hAfterSpan; intro inMap hInMap hAfterSpan; apply stripDag_ebind_d hAfterSpan; clear hAfterSpan; intro radii hLoop
  exact ⟨out0Spec, text, tasks, out0, inMap, radii, hNoSt, of_decide_eq_true hInLe3B, of_decide_eq_true hOutGe1B, hFullOk.1, hSCountEq,
    hOutNd, hAllOutsHW, hSlice, hDecode, of_decide_eq_true hTGeB, beq_iff_eq.mp hInSzB,
    array_eq_singleton_of_size_one (beq_iff_eq.mp hOutSzB) hOut0, hInNdB, hOutNdSB, hInMap, hLoop⟩

end Vane.Proofs
