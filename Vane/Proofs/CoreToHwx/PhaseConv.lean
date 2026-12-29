module

import Vane.Proofs.MachinePortHelpers
import Vane.Proofs.ProofHelpers
public import Vane.Proofs.CoreToHwx.Common.DagInvariants

public section

/-!
# SOK Phase-Conv Group Soundness (`Vane.Proofs.CoreToHwx.PhaseConv`)

Proves 0-ULP semantic equivalence between a CoreIR dense `.neConv` node (supporting arbitrary
`hx, vy ∈ {1, 2}` and `edgePad : Bool`) and its SOK output-channel split in `AneProgram`
(`k ≥ 2` dense `.neConv` slice nodes followed by a `.cConcat` join node), validated by
`Vane.Backend.ValidateCoreToAne.splitSokNeConvGroup` and `matchesCoreSokNeConv`.
-/

namespace Vane.Proofs

open Vane.Float16
open Vane.Pe
open Vane.IR
open Vane.Backend.ValidateCoreToAne
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs.MachinePortHelpers
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 1. Pure Array / BEq / Effective-Bias Slicing Lemmas
-- ============================================================================

private theorem array_extract_add_bound {α : Type} {arr : Array α} {start len : Nat}
    (hPos : 0 < len) (hSz : (arr.extract start (start + len)).size = len) :
    start + len ≤ arr.size := by
  rw [Array.size_extract] at hSz; omega

private theorem array_extract_add_getD_pc {α : Type} (arr : Array α) (d : α) {start len i : Nat}
    (hBound : start + len ≤ arr.size) (hi : i < len) :
    (arr.extract start (start + len)).getD i d = arr.getD (start + i) d := by
  have h1 : i < (arr.extract start (start + len)).size := by
    rw [Array.size_extract]; omega
  have h2 : start + i < arr.size := by omega
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem h2,
    Option.getD_some, Array.getElem_extract]

private theorem array_extract_3d_getD_pc {α : Type} (arr : Array α) (d : α)
    {cOff dc inC taps lane ci tp : Nat}
    (hBound : (cOff + dc) * inC * taps ≤ arr.size)
    (hLane : lane < dc) (hCi : ci < inC) (hTp : tp < taps) :
    (arr.extract (cOff * inC * taps) ((cOff + dc) * inC * taps)).getD ((lane * inC + ci) * taps + tp) d =
    arr.getD (((cOff + lane) * inC + ci) * taps + tp) d := by
  have hIdxLt : (lane * inC + ci) * taps + tp < dc * inC * taps :=
    mul_add_lt_mul (mul_add_lt_mul hLane hCi) hTp
  have hStopEq : (cOff + dc) * inC * taps = cOff * inC * taps + dc * inC * taps := by
    simp only [Nat.add_mul]
  have hIdxEq : cOff * inC * taps + ((lane * inC + ci) * taps + tp) = ((cOff + lane) * inC + ci) * taps + tp := by
    simp only [Nat.add_mul, Nat.add_assoc]
  rw [hStopEq] at hBound ⊢
  rw [array_extract_add_getD_pc arr d hBound hIdxLt, hIdxEq]

private theorem lutTable_eq_of_beq {a b : LutTable} (h : (a == b) = true) : a = b := by
  rcases a with ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩
  rcases b with ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩
  change (f1 == g1 && (f2 == g2 && (f3 == g3 && (f4 == g4 && (f5 == g5 &&
    (f6 == g6 && (f7 == g7 && (f8 == g8 && (f9 == g9 && (f10 == g10 && f11 == g11)))))))))) = true at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl

private theorem convActDesc_eq_of_beq {a b : ConvActDesc} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first
    | rfl | cases h
    | (rename_i x y; cases x <;> cases y <;> first
        | rfl | cases h
        | exact congrArg _ (congrArg _ (beq_iff_eq.mp h))
        | (change (_ == _ && _ == _) = true at h; simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, rfl⟩; rfl)
        | (change (_ == _ && (_ == _ && _ == _)) = true at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
           rcases h with ⟨ht, rfl, rfl⟩; exact congrArg _ (congrArg (fun t => NeActOpDesc.generalLut t _ _) (lutTable_eq_of_beq ht))))

private theorem listTensorDims_eq_of_beq :
    ∀ {xs ys : List TensorDims}, (xs == ys) = true → xs = ys
  | [], [], _ => rfl
  | _ :: _, [], h => by cases h
  | [], _ :: _, h => by cases h
  | x :: xs, y :: ys, h => by
    change (x == y && xs == ys) = true at h
    simp only [Bool.and_eq_true] at h
    rw [tensorDims_eq_of_beq h.1, listTensorDims_eq_of_beq h.2]

private theorem shiftBiasWordsList?_len {sh : UInt16} :
    ∀ {xs us : List UInt16}, shiftBiasWordsList? sh xs = some us → us.length = xs.length
  | [], _, h => by cases h; rfl
  | x :: rest, _, h => by
    unfold shiftBiasWordsList? at h
    cases hW : shiftBiasWord? sh x with
    | none => rw [hW] at h; cases h
    | some y =>
      rw [hW] at h
      cases hR : shiftBiasWordsList? sh rest with
      | none => rw [hR] at h; cases h
      | some ys =>
        rw [hR] at h; cases h
        exact congrArg Nat.succ (shiftBiasWordsList?_len hR)

private theorem shiftBiasWordsList?_extract {sh : UInt16} :
    ∀ {xs fullUs : List UInt16} {start len : Nat},
      (hSh : shiftBiasWordsList? sh xs = some fullUs) →
      (hBnd : start + len ≤ xs.length) →
      ∃ sliceUs, shiftBiasWordsList? sh ((xs.drop start).take len) = some sliceUs ∧
        ∃ (hSlLen : sliceUs.length = len),
        ∀ i (hi : i < len),
          sliceUs[i]'(hSlLen.symm ▸ hi) = fullUs[start + i]'(by
            have hL := shiftBiasWordsList?_len hSh; omega) := by
  intro xs; induction xs with
  | nil =>
    intro fullUs start len hSh hBnd
    have h0 : start = 0 ∧ len = 0 := by simp at hBnd; omega
    rcases h0 with ⟨rfl, rfl⟩
    cases hSh
    exact ⟨[], rfl, rfl, fun _ hi => by cases hi⟩
  | cons x rest ih =>
    intro fullUs start len hSh hBnd
    unfold shiftBiasWordsList? at hSh
    cases hW : shiftBiasWord? sh x with
    | none => rw [hW] at hSh; cases hSh
    | some y =>
      rw [hW] at hSh
      cases hR : shiftBiasWordsList? sh rest with
      | none => rw [hR] at hSh; cases hSh
      | some ys =>
        rw [hR] at hSh; cases hSh
        cases start with
        | zero =>
          cases len with
          | zero => exact ⟨[], rfl, rfl, fun _ hi => by cases hi⟩
          | succ len' =>
            simp only [List.drop_zero, List.take_succ_cons]
            have hBnd' : 0 + len' ≤ rest.length := by simp only [List.length_cons] at hBnd; omega
            obtain ⟨slRest, hSlR, hSlLen, hSlGet⟩ := ih hR hBnd'
            simp only [List.drop_zero] at hSlR
            refine ⟨y :: slRest, ?_, by simp [hSlLen], fun i hi => ?_⟩
            · unfold shiftBiasWordsList?; rw [hW, hSlR]
            · cases i with
              | zero => rfl
              | succ i' => simpa only [Nat.zero_add, List.getElem_cons_succ] using hSlGet i' (Nat.lt_of_succ_lt_succ hi)
        | succ start' =>
          simp only [List.drop_succ_cons]
          have hBnd' : start' + len ≤ rest.length := by simp only [List.length_cons] at hBnd; omega
          obtain ⟨slRest, hSlR, hSlLen, hSlGet⟩ := ih hR hBnd'
          exact ⟨slRest, hSlR, hSlLen, fun i hi => by
            simpa only [Nat.succ_add, List.getElem_cons_succ] using hSlGet i hi⟩

private theorem effectiveConvBias?_slice_pc {fullLanes start len : Nat}
    {bias? : Option (Array UInt16)} {act : ConvActDesc} {effBias? : Option (Array UInt16)}
    (hEff : effectiveConvBias? fullLanes bias? act = some effBias?)
    (hBound : start + len ≤ fullLanes)
    (hBSz : ∀ b, bias? = some b → start + len ≤ b.size) :
    ∃ sliceEffBias?,
      effectiveConvBias? len (bias?.map fun b => b.extract start (start + len)) act = some sliceEffBias? ∧
      ∀ lane < len,
        (match (generalizing := false) sliceEffBias? with | none => 0x0000 | some b => b.getD lane 0x0000) =
        (match (generalizing := false) effBias? with | none => 0x0000 | some b => b.getD (start + lane) 0x0000) := by
  unfold effectiveConvBias? at hEff ⊢
  cases hSh : act.inputShift? with
  | none =>
    rw [hSh] at hEff; dsimp only at hEff ⊢; cases hEff
    refine ⟨bias?.map fun b => b.extract start (start + len), rfl, fun lane hLane => ?_⟩
    cases hbi : bias? with
    | none => rfl
    | some b => exact array_extract_add_getD_pc b 0x0000 (hBSz b hbi) hLane
  | some shiftBits =>
    rw [hSh] at hEff; dsimp only at hEff ⊢
    cases hFin : f16IsFinite shiftBits with
    | false => simp only [hFin, Bool.not_false, ↓reduceIte] at hEff; cases hEff
    | true =>
      simp only [hFin, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEff ⊢
      cases hbi : bias? with
      | none =>
        rw [hbi] at hEff; cases hEff
        refine ⟨some (Array.replicate len shiftBits), rfl, fun lane hLane => ?_⟩
        have h1 : lane < (Array.replicate len shiftBits).size := by simp [hLane]
        have h2 : start + lane < (Array.replicate fullLanes shiftBits).size := by simp; omega
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem h2,
          Option.getD_some, Array.getElem_replicate]
      | some b =>
        rw [hbi] at hEff; dsimp only at hEff ⊢
        have hSzB : b.size = fullLanes := by
          cases hNe : (b.size != fullLanes) with
          | true => rw [hNe] at hEff; cases hEff
          | false =>
            have : (b.size == fullLanes) = true := by
              cases hq : (b.size == fullLanes) <;> simp_all [bne]
            exact beq_iff_eq.mp this
        rw [show (b.size != fullLanes) = false from by simp [hSzB]] at hEff
        simp only [Bool.false_eq_true, ↓reduceIte] at hEff
        cases hSw : shiftBiasWordsList? shiftBits b.toList with
        | none => rw [hSw] at hEff; cases hEff
        | some fullUs =>
          rw [hSw] at hEff; cases hEff
          have hExSz : (b.extract start (start + len)).size = len := by
            rw [Array.size_extract]; omega
          simp only [Option.map_some]
          rw [show ((b.extract start (start + len)).size != len) = false from by simp [hExSz]]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hToList : (b.extract start (start + len)).toList = (b.toList.drop start).take len := by
            rw [Array.toList_extract]; simp [Nat.add_sub_cancel_left]
          rw [hToList]
          have hBndList : start + len ≤ b.toList.length := by rw [Array.length_toList, hSzB]; exact hBound
          obtain ⟨sliceUs, hSlSw, hSlLen, hSlGet⟩ := shiftBiasWordsList?_extract hSw hBndList
          rw [hSlSw]
          refine ⟨some sliceUs.toArray, rfl, fun lane hLane => ?_⟩
          have hFullLen : fullUs.length = fullLanes :=
            (shiftBiasWordsList?_len hSw).trans (by rw [Array.length_toList, hSzB])
          have h1 : lane < sliceUs.toArray.size := by simp [hSlLen, hLane]
          have h2 : start + lane < fullUs.toArray.size := by simp [hFullLen]; omega
          simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem h2,
            Option.getD_some]
          exact hSlGet lane hLane

-- ============================================================================
-- 2. Structural Unpacking of `splitSokNeConvGroup`
-- ============================================================================

private theorem foldl_add_init (xs : List Nat) (acc : Nat) :
    xs.foldl (· + ·) acc = acc + xs.foldl (· + ·) 0 := by
  induction xs generalizing acc with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (acc + x), ih x, Nat.add_assoc]

private theorem splitSokNeConvGroupLoop_spec (aIn : ValueId) (aInDims : TensorDims)
    (kh kw sy sx pt pl : Nat) (act : ConvActDesc) (hx vy : Nat) (edgePad : Bool)
    (expH expW : Nat) :
    ∀ {acc : List SokConvSlice} {nds rem : List DagAneNode}
      {slices : List SokConvSlice} {joinOutId : ValueId} {fullOutDims : TensorDims},
      splitSokNeConvGroupLoop aIn aInDims kh kw sy sx pt pl act hx vy edgePad expH expW acc nds =
        some (slices, joinOutId, fullOutDims, rem) →
      ∃ suf,
        slices = acc.reverse ++ suf ∧
        nds = (suf.map fun s => DagAneNode.neConv aIn s.outId aInDims s.dims kh kw sy sx pt pl false s.weights s.bias? act hx vy edgePad) ++
              [.cConcat (slices.map (·.outId)) joinOutId (slices.map (·.dims)) fullOutDims] ++ rem ∧
        (∀ s ∈ suf, s.dims.h = expH ∧ s.dims.w = expW) ∧
        fullOutDims.h = expH ∧ fullOutDims.w = expW ∧
        (slices.map (fun s => s.dims.c)).foldl (· + ·) 0 = fullOutDims.c := by
  intro acc nds; induction nds generalizing acc with
  | nil => intro _ _ _ _ h; simp [splitSokNeConvGroupLoop] at h
  | cons nd rest ih =>
    intro rem slices joinOutId fullOutDims h
    cases nd with
    | neConv aIn' sOutId aInDims' sDims kh' kw' sy' sx' pt' pl' isDw sW sB? act' hx' vy' ep' =>
      cases isDw with
      | true => simp [splitSokNeConvGroupLoop] at h
      | false =>
        unfold splitSokNeConvGroupLoop at h
        split at h
        · rename_i hCond
          simp only [Bool.and_eq_true, beq_iff_eq] at hCond
          rcases hCond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, hInD⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hAct⟩, rfl⟩, rfl⟩, rfl⟩, hH⟩, hW⟩
          have hInDEq : aInDims' = aInDims := tensorDims_eq_of_beq hInD
          have hActEq : act' = act := convActDesc_eq_of_beq hAct
          subst hInDEq; subst hActEq
          obtain ⟨suf, hSl, hRest, hSufDims, hFH, hFW, hSum⟩ := ih h
          let s0 : SokConvSlice := { outId := sOutId, dims := sDims, weights := sW, bias? := sB? }
          refine ⟨s0 :: suf, ?_, ?_, ?_, hFH, hFW, hSum⟩
          · rw [hSl]; simp [s0]
          · simp only [List.map_cons, List.cons_append, hRest]; rfl
          · intro s hs; rcases List.mem_cons.mp hs with rfl | hs'; exact ⟨hH, hW⟩; exact hSufDims s hs'
        · cases h
    | cConcat jInIds jOutId jInDims jOutDims =>
      unfold splitSokNeConvGroupLoop at h
      dsimp only at h
      split at h
      · rename_i hCond
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
        rcases hCond with ⟨⟨⟨⟨⟨_, hIds⟩, hDims⟩, hH⟩, hW⟩, hSum⟩
        have hDimsEq : jInDims = acc.reverse.map (·.dims) := listTensorDims_eq_of_beq hDims
        subst hIds; subst hDimsEq
        exact ⟨[], by simp, by simp, (fun _ hm => by cases hm), hH, hW, hSum⟩
      · cases h
    | _ => simp [splitSokNeConvGroupLoop] at h

theorem splitSokNeConvGroup_spec {an : DagAneNode} {rest rem : List DagAneNode}
    {aIn joinOutId : ValueId} {aInDims fullOutDims : TensorDims}
    {kh kw sy sx pt pl hx vy : Nat} {act : ConvActDesc} {edgePad : Bool}
    {slices : List SokConvSlice}
    (h : splitSokNeConvGroup an rest =
      some (aIn, aInDims, kh, kw, sy, sx, pt, pl, act, hx, vy, edgePad, slices, joinOutId, fullOutDims, rem)) :
    an :: rest =
      (slices.map fun s => DagAneNode.neConv aIn s.outId aInDims s.dims kh kw sy sx pt pl false s.weights s.bias? act hx vy edgePad) ++
      [.cConcat (slices.map (·.outId)) joinOutId (slices.map (·.dims)) fullOutDims] ++ rem ∧
    (∀ s ∈ slices, s.dims.h = fullOutDims.h ∧ s.dims.w = fullOutDims.w) ∧
    (slices.map (fun s => s.dims.c)).foldl (· + ·) 0 = fullOutDims.c := by
  cases an with
  | neConv aIn' sOutId aInDims' sDims kh' kw' sy' sx' pt' pl' isDw sW sB? act' hx' vy' ep' =>
    cases isDw with
    | true => simp [splitSokNeConvGroup] at h
    | false =>
      unfold splitSokNeConvGroup at h; dsimp only at h
      split at h
      · rename_i hLoop
        cases h
        obtain ⟨suf, hSl, hRest, hSufDims, hFH, hFW, hSum⟩ := splitSokNeConvGroupLoop_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ hLoop
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append] at hSl
        refine ⟨?_, ?_, hSum⟩
        · rw [hRest, hSl]; simp
        · intro s hs; rw [hSl] at hs
          rcases List.mem_cons.mp hs with rfl | hs'
          · exact ⟨hFH.symm, hFW.symm⟩
          · obtain ⟨hh, hw⟩ := hSufDims s hs'; exact ⟨hh.trans hFH.symm, hw.trans hFW.symm⟩
      · cases h
  | _ => simp [splitSokNeConvGroup] at h

-- ============================================================================
-- 3. Evaluation & Preservation Through Slice / Concat Sequences
-- ============================================================================

private theorem dagNodesValid_append_pc :
    ∀ {nds1 nds2 : List DagAneNode} {sEnv sEnvOut : List (ValueId × TensorDims)},
      DagNodesValid sEnv (nds1 ++ nds2) sEnvOut →
      ∃ sEnvMid, DagNodesValid sEnv nds1 sEnvMid ∧ DagNodesValid sEnvMid nds2 sEnvOut
  | [], _, sEnv, _, h => ⟨sEnv, rfl, h⟩
  | _ :: _, _, _, _, ⟨h1, h2⟩ =>
    let ⟨sMid, hA, hB⟩ := dagNodesValid_append_pc h2
    ⟨sMid, ⟨h1, hA⟩, hB⟩

private theorem evalDagNodes_append_pc :
    ∀ {nds1 nds2 : List DagAneNode} {vEnv vEnvFinal : DagEnv},
      evalDagNodes vEnv (nds1 ++ nds2) = some vEnvFinal →
      ∃ vEnvMid, evalDagNodes vEnv nds1 = some vEnvMid ∧ evalDagNodes vEnvMid nds2 = some vEnvFinal
  | [], _, vEnv, _, h => ⟨vEnv, rfl, h⟩
  | nd :: _, _, vEnv, _, h => by
    simp only [List.cons_append, evalDagNodes] at h
    cases h1 : evalDagNode vEnv nd with
    | none => rw [h1] at h; cases h
    | some vMid1 =>
      rw [h1] at h
      obtain ⟨vMid, hA, hB⟩ := evalDagNodes_append_pc h
      exact ⟨vMid, by simp only [evalDagNodes, h1, hA], hB⟩

private theorem evalDagNode_neConv_preserves_old
    {sEnv : List (ValueId × TensorDims)} {vEnv vEnv' : DagEnv}
    {aIn sOut : ValueId} {inD outD : TensorDims}
    {kh kw sy sx pt pl hx vy : Nat} {isDw edgePad : Bool}
    {w : Array UInt16} {b? : Option (Array UInt16)} {act : ConvActDesc}
    (hV : (DagAneNode.neConv aIn sOut inD outD kh kw sy sx pt pl isDw w b? act hx vy edgePad).Valid sEnv)
    (hEv : evalDagNode vEnv (.neConv aIn sOut inD outD kh kw sy sx pt pl isDw w b? act hx vy edgePad) = some vEnv') :
    ∀ k, (lookupShape sEnv k).isSome = true →
      (lookupShape ((sOut, outD) :: sEnv) k).isSome = true ∧
      lookupDagVal vEnv' k = lookupDagVal vEnv k := by
  have hFresh : lookupShape sEnv sOut = none := hV.2.2.2.1
  intro k hk
  have hNe : sOut ≠ k := fun h => by rw [h] at hFresh; rw [hFresh] at hk; cases hk
  refine ⟨by dsimp only [lookupShape]; rw [beq_false_of_ne hNe]; exact hk, ?_⟩
  dsimp only [evalDagNode] at hEv
  cases hlu : lookupDagVal vEnv aIn with
  | none => rw [hlu] at hEv; cases hEv
  | some dv =>
    rcases dv with ⟨d', t⟩
    cases heff : effectiveConvBias? (outD.c * (hx * vy)) b? act with
    | none => rw [hlu, heff] at hEv; cases hEv
    | some eff =>
      rw [hlu, heff] at hEv; dsimp only at hEv
      by_cases hd : d' = inD
      · subst hd; simp only [↓reduceDIte] at hEv; cases hEv
        simp only [lookupDagVal, beq_false_of_ne hNe, Bool.false_eq_true, ↓reduceIte]
      · simp only [hd, ↓reduceDIte] at hEv; cases hEv

private theorem evalDagNodes_sokSlices_preserves_old
    {aIn : ValueId} {aInDims : TensorDims}
    {kh kw sy sx pt pl hx vy : Nat} {act : ConvActDesc} {edgePad : Bool} :
    ∀ {slices : List SokConvSlice} {sEnv sEnvOut : List (ValueId × TensorDims)} {vEnv vEnvOut : DagEnv},
      let nds := slices.map fun s =>
        DagAneNode.neConv aIn s.outId aInDims s.dims kh kw sy sx pt pl false s.weights s.bias? act hx vy edgePad
      DagNodesValid sEnv nds sEnvOut →
      evalDagNodes vEnv nds = some vEnvOut →
      ∀ k, (lookupShape sEnv k).isSome = true →
        (lookupShape sEnvOut k).isSome = true ∧
        lookupDagVal vEnvOut k = lookupDagVal vEnv k
  | [], _, _, _, _, hV, hEv, k, hk => by
    cases hV; cases hEv; exact ⟨hk, rfl⟩
  | s :: _, sEnv, _, vEnv, _, ⟨hndV, hrestV⟩, hEv, k, hk => by
    simp only [List.map_cons, evalDagNodes] at hEv
    cases h1 : evalDagNode vEnv (.neConv aIn s.outId aInDims s.dims kh kw sy sx pt pl false s.weights s.bias? act hx vy edgePad) with
    | none => rw [h1] at hEv; cases hEv
    | some v1 =>
      rw [h1] at hEv
      obtain ⟨hk1, hEq1⟩ := evalDagNode_neConv_preserves_old hndV h1 k hk
      obtain ⟨hk2, hEq2⟩ := evalDagNodes_sokSlices_preserves_old hrestV hEv k hk1
      exact ⟨hk2, hEq2.trans hEq1⟩

-- ============================================================================
-- 4. SOK Phase-Conv Slice-Group Evaluation Soundness
-- ============================================================================

private theorem evalDagNodes_sokSlices_concat
    {aIn : ValueId} {aInDims fullOutDims : TensorDims}
    {kh kw sy sx pt pl hx vy : Nat} {act : ConvActDesc} {edgePad : Bool}
    {cWeights : Array UInt16} {cBias? : Option (Array UInt16)} {fullEffBias? : Option (Array UInt16)}
    {tIn : Tensor UInt16 aInDims}
    (hInPos : 0 < aInDims.c ∧ 0 < aInDims.h ∧ 0 < aInDims.w)
    (hKPos : 0 < kh ∧ 0 < kw)
    (hHx : hx = 1 ∨ hx = 2) (hVy : vy = 1 ∨ vy = 2)
    (hFullEff : effectiveConvBias? (fullOutDims.c * (hx * vy)) cBias? act = some fullEffBias?) :
    let taps := kh * kw
    let readIn (c y x : Nat) : UInt16 :=
      if hc : c < aInDims.c ∧ y < aInDims.h ∧ x < aInDims.w then tIn ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000
    let weightAt (lane ci tp : Nat) : UInt16 := cWeights.getD ((lane * aInDims.c + ci) * taps + tp) 0x0000
    let biasAt (lane : Nat) : UInt16 := match (generalizing := false) fullEffBias? with | none => 0x0000 | some b => b.getD lane 0x0000
    let fullOutT : Tensor UInt16 fullOutDims := fun ch r col =>
      let lane := (ch.val * vy + r.val % vy) * hx + col.val % hx
      act.eval (evalNeConvPixel aInDims.h aInDims.w aInDims.c kh kw sy sx pt pl false readIn
        (fun _ ci tp => weightAt lane ci tp) (fun _ => biasAt lane) ch.val (r.val / vy) (col.val / hx) edgePad)
    ∀ (slices : List SokConvSlice) {cOff : Nat} {sEnv sEnvMid : List (ValueId × TensorDims)}
      {vEnv vEnvMid : DagEnv},
      DagNodesValid sEnv (slices.map fun s =>
        DagAneNode.neConv aIn s.outId aInDims s.dims kh kw sy sx pt pl false s.weights s.bias? act hx vy edgePad) sEnvMid →
      evalDagNodes vEnv (slices.map fun s =>
        DagAneNode.neConv aIn s.outId aInDims s.dims kh kw sy sx pt pl false s.weights s.bias? act hx vy edgePad) = some vEnvMid →
      (lookupShape sEnv aIn).isSome = true →
      lookupDagVal vEnv aIn = some ⟨aInDims, tIn⟩ →
      (∀ s ∈ slices, s.dims.h = fullOutDims.h ∧ s.dims.w = fullOutDims.w) →
      (hSumBnd : cOff + (slices.map (fun s => s.dims.c)).foldl (· + ·) 0 ≤ fullOutDims.c) →
      sokSlicesMatchWeights aInDims.c kh kw hx vy cWeights cBias? cOff slices = true →
      ∃ ts,
        lookupDagConcatInputs vEnvMid fullOutDims.h fullOutDims.w (slices.map (·.outId)) (slices.map (·.dims)) = some ts ∧
        ∀ (ch : Nat) (hCh : ch < (slices.map (fun s => s.dims.c)).foldl (· + ·) 0)
          (r : Fin fullOutDims.h) (col : Fin fullOutDims.w),
          evalConcatPixel fullOutDims.h fullOutDims.w ts ch r col =
            fullOutT ⟨cOff + ch, Nat.lt_of_lt_of_le (Nat.add_lt_add_left hCh cOff) hSumBnd⟩ r col := by
  intro taps readIn weightAt biasAt fullOutT slices
  induction slices with
  | nil =>
    intro cOff sEnv sEnvMid vEnv vEnvMid hV hEv _ _ _ _ _
    cases hV; cases hEv
    exact ⟨[], rfl, fun _ hCh _ _ => by simp at hCh⟩
  | cons s rest ih =>
    intro cOff sEnv sEnvMid vEnv vEnvMid hV hEv hInS hInV hDimsEq hSumBnd hMatchW
    simp only [List.map_cons] at hV hEv hSumBnd ⊢
    rcases hV with ⟨hsV, hRestV⟩
    dsimp only [evalDagNodes] at hEv
    cases hEv1 : evalDagNode vEnv (.neConv aIn s.outId aInDims s.dims kh kw sy sx pt pl false s.weights s.bias? act hx vy edgePad) with
    | none => rw [hEv1] at hEv; cases hEv
    | some v1 =>
      rw [hEv1] at hEv
      unfold sokSlicesMatchWeights at hMatchW
      simp only [Bool.and_eq_true, beq_iff_eq] at hMatchW
      rcases hMatchW with ⟨⟨hWEq, hBEq⟩, hMatchRest⟩
      have hRestSum : (rest.map (fun x => x.dims.c)).foldl (· + ·) s.dims.c =
          s.dims.c + (rest.map (fun x => x.dims.c)).foldl (· + ·) 0 := foldl_add_init _ _
      have hSumBnd' : cOff + (s.dims.c + (rest.map (fun x => x.dims.c)).foldl (· + ·) 0) ≤ fullOutDims.c := by
        simpa only [List.foldl_cons, Nat.zero_add, hRestSum] using hSumBnd
      have hDcBound : cOff + s.dims.c ≤ fullOutDims.c := by omega
      have hDcPos : 0 < s.dims.c := hsV.1
      have hsFresh : lookupShape sEnv s.outId = none := hsV.2.2.2.1
      have hsWSz : s.weights.size = s.dims.c * (hx * vy) * aInDims.c * (kh * kw) := by
        have h := hsV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        simpa only [Bool.false_eq_true, ↓reduceIte] using h
      have hsBSz : ∀ b, s.bias? = some b → b.size = s.dims.c * (hx * vy) :=
        hsV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      let phases := hx * vy
      have hHxPos : 0 < hx := by rcases hHx with rfl | rfl <;> decide
      have hVyPos : 0 < vy := by rcases hVy with rfl | rfl <;> decide
      have hPhPos : 0 < phases := Nat.mul_pos hHxPos hVyPos
      have hTapsPos : 0 < taps := Nat.mul_pos hKPos.1 hKPos.2
      have hPhaseBound : cOff * phases + s.dims.c * phases ≤ fullOutDims.c * phases := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right phases hDcBound
      have hWBound : (cOff + s.dims.c) * phases * aInDims.c * taps ≤ cWeights.size := by
        have hStopEq : (cOff + s.dims.c) * phases * aInDims.c * taps =
            cOff * phases * aInDims.c * taps + s.dims.c * phases * aInDims.c * taps := by
          simp only [Nat.add_mul]
        have hLenPos : 0 < s.dims.c * phases * aInDims.c * taps :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hDcPos hPhPos) hInPos.1) hTapsPos
        have hExSz : (cWeights.extract (cOff * phases * aInDims.c * taps)
            (cOff * phases * aInDims.c * taps + s.dims.c * phases * aInDims.c * taps)).size =
            s.dims.c * phases * aInDims.c * taps := by
          rw [← hStopEq, ← hWEq]; exact hsWSz
        rw [hStopEq]; exact array_extract_add_bound hLenPos hExSz
      have hBBound : ∀ b, cBias? = some b → cOff * phases + s.dims.c * phases ≤ b.size := by
        intro b hb
        have hSB : s.bias? = some (b.extract (cOff * phases) ((cOff + s.dims.c) * phases)) := by
          rw [hBEq, hb]; rfl
        have hExSz := hsBSz _ hSB
        rw [Nat.add_mul] at hExSz
        exact array_extract_add_bound (Nat.mul_pos hDcPos hPhPos) hExSz
      obtain ⟨sliceEffBias?, hSliceEff, hSliceLaneEq⟩ :=
        effectiveConvBias?_slice_pc hFullEff hPhaseBound hBBound
      have hSliceEff' : effectiveConvBias? (s.dims.c * (hx * vy)) s.bias? act = some sliceEffBias? := by
        rw [hBEq, Nat.add_mul cOff s.dims.c phases]; exact hSliceEff
      have hSNeIn : s.outId ≠ aIn := fun h => by rw [h] at hsFresh; rw [hsFresh] at hInS; cases hInS
      have hInS1 : (lookupShape ((s.outId, s.dims) :: sEnv) aIn).isSome = true := by
        dsimp only [lookupShape]; rw [beq_false_of_ne hSNeIn]; exact hInS
      dsimp only [evalDagNode] at hEv1
      rw [hInV, hSliceEff'] at hEv1
      simp only [↓reduceDIte] at hEv1
      cases hEv1
      let sliceT : Tensor UInt16 s.dims := fun ch r col =>
        act.eval (evalNeConvPixel aInDims.h aInDims.w (if false = true then 1 else aInDims.c) kh kw sy sx pt pl false
          (fun c y x => if h : c < aInDims.c ∧ y < aInDims.h ∧ x < aInDims.w then tIn ⟨c, h.1⟩ ⟨y, h.2.1⟩ ⟨x, h.2.2⟩ else 0x0000)
          (fun _ ci tp => s.weights.getD (((((ch.val * vy + r.val % vy) * hx + col.val % hx) * (if false = true then 1 else aInDims.c)) + ci) * (kh * kw) + tp) 0x0000)
          (fun _ => match (generalizing := false) sliceEffBias? with | none => 0x0000 | some b => b.getD ((ch.val * vy + r.val % vy) * hx + col.val % hx) 0x0000)
          ch.val (r.val / vy) (col.val / hx) edgePad)
      have hInV1 : lookupDagVal ((s.outId, ⟨s.dims, sliceT⟩) :: vEnv) aIn = some ⟨aInDims, tIn⟩ := by
        simp only [lookupDagVal, beq_false_of_ne hSNeIn, Bool.false_eq_true, ↓reduceIte]; exact hInV
      obtain ⟨hSH, hSW⟩ := hDimsEq s (List.mem_cons_self ..)
      obtain ⟨tsRest, hLuRest, hPixRest⟩ := ih (cOff := cOff + s.dims.c) hRestV hEv hInS1 hInV1
        (fun x hx => hDimsEq x (List.mem_cons_of_mem _ hx))
        (by omega) hMatchRest
      have hSInS1 : (lookupShape ((s.outId, s.dims) :: sEnv) s.outId).isSome = true := by
        simp only [lookupShape, beq_self_eq_true, ↓reduceIte]; rfl
      have hSLuMid := (evalDagNodes_sokSlices_preserves_old hRestV hEv s.outId hSInS1).2
      simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte] at hSLuMid
      refine ⟨⟨s.dims, sliceT⟩ :: tsRest, ?_, ?_⟩
      · simp only [lookupDagConcatInputs, hSLuMid, hLuRest, hSH, hSW, and_self, ↓reduceDIte]; rfl
      · intro ch hCh r col
        dsimp only [evalConcatPixel]
        by_cases hLt : ch < s.dims.c
        · have hCond : ch < s.dims.c ∧ s.dims.h = fullOutDims.h ∧ s.dims.w = fullOutDims.w :=
            ⟨hLt, hSH, hSW⟩
          simp only [hCond]
          dsimp only [fullOutT, sliceT]
          have hPyLt : r.val % vy < vy := Nat.mod_lt r.val hVyPos
          have hPxLt : col.val % hx < hx := Nat.mod_lt col.val hHxPos
          have hSLaneLt : (ch * vy + r.val % vy) * hx + col.val % hx < s.dims.c * phases := by
            have h1 : (ch * vy + r.val % vy) * hx + col.val % hx < (s.dims.c * vy) * hx :=
              mul_add_lt_mul (mul_add_lt_mul hLt hPyLt) hPxLt
            simpa only [phases, Nat.mul_assoc, Nat.mul_comm vy hx] using h1
          have hLaneEq : cOff * phases + ((ch * vy + r.val % vy) * hx + col.val % hx) =
              ((cOff + ch) * vy + r.val % vy) * hx + col.val % hx := by
            simp only [phases, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm hx vy, Nat.add_assoc]
          apply congrArg act.eval
          refine evalNeConvPixel_congr_gen (isDw := false) (edgePad := edgePad)
            (weightAt2 := fun _ ci tp => weightAt (((cOff + ch) * vy + r.val % vy) * hx + col.val % hx) ci tp)
            (biasAt2 := fun _ => biasAt (((cOff + ch) * vy + r.val % vy) * hx + col.val % hx))
            ?_ ?_ (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ => ⟨rfl, rfl⟩)
            (fun _ _ _ _ _ _ => rfl)
          · dsimp only [biasAt]
            exact (hSliceLaneEq _ hSLaneLt).trans (by rw [hLaneEq])
          · intro ci hci tp htp x
            dsimp only [weightAt]
            simp only [Bool.false_eq_true, ↓reduceIte] at hci ⊢
            have hWSl : s.weights.getD ((((ch * vy + r.val % vy) * hx + col.val % hx) * aInDims.c + ci) * taps + tp) 0x0000 =
                cWeights.getD (((cOff * phases + ((ch * vy + r.val % vy) * hx + col.val % hx)) * aInDims.c + ci) * taps + tp) 0x0000 := by
              rw [hWEq, Nat.add_mul cOff s.dims.c phases]
              have hWBound' : (cOff * phases + s.dims.c * phases) * aInDims.c * taps ≤ cWeights.size := by
                rw [← Nat.add_mul]; exact hWBound
              exact array_extract_3d_getD_pc cWeights 0x0000 hWBound' hSLaneLt hci htp
            exact congrArg (macProd x) (hWSl.trans (by rw [hLaneEq]))
        · have hNotCond : ¬(ch < s.dims.c ∧ s.dims.h = fullOutDims.h ∧ s.dims.w = fullOutDims.w) :=
            fun h => hLt h.1
          simp only [hNotCond, ↓reduceDIte]
          have hCh' : ch < s.dims.c + (rest.map (fun x => x.dims.c)).foldl (· + ·) 0 := by
            simpa only [List.foldl_cons, Nat.zero_add, hRestSum] using hCh
          have hSubLt : ch - s.dims.c < (rest.map (fun x => x.dims.c)).foldl (· + ·) 0 := by omega
          have hRec := hPixRest (ch - s.dims.c) hSubLt r col
          have hIdxEq : (cOff + s.dims.c) + (ch - s.dims.c) = cOff + ch := by omega
          simpa only [hIdxEq] using hRec

-- ============================================================================
-- 5. Top-Level SOK Group Step Soundness for `validateDagNodes`
-- ============================================================================

/-- Soundness of one SOK-split dense `.neConv` group (`k ≥ 2` slices + `.cConcat`) recognized
    by `splitSokNeConvGroup` and matched by `matchesCoreSokNeConv`. -/
theorem validateDagNodes_sokGroup_step
    {an : DagAneNode} {rest rem : List DagAneNode}
    {sEnv sEnvOut : List (ValueId × TensorDims)}
    {vEnv vEnvFinal : DagEnv} {cEnvFinal : Env UInt16} {rel : List (ValueId × ValueId)}
    {aIn joinOutId : ValueId} {aInDims fullOutDims : TensorDims}
    {kh kw sy sx pt pl hx vy : Nat} {act : ConvActDesc} {edgePad : Bool}
    {slices : List SokConvSlice}
    (hSplit : splitSokNeConvGroup an rest =
      some (aIn, aInDims, kh, kw, sy, sx, pt, pl, act, hx, vy, edgePad, slices, joinOutId, fullOutDims, rem))
    (hV : DagNodesValid sEnv (an :: rest) sEnvOut)
    (hEv : evalDagNodes vEnv (an :: rest) = some vEnvFinal) :
    ∃ (sEnvAfter : List (ValueId × TensorDims)) (vEnvAfter : DagEnv) (outT : Tensor UInt16 fullOutDims),
      DagNodesValid sEnvAfter rem sEnvOut ∧
      evalDagNodes vEnvAfter rem = some vEnvFinal ∧
      lookupShape sEnv joinOutId = none ∧
      lookupShape sEnvAfter joinOutId = some fullOutDims ∧
      lookupDagVal vEnvAfter joinOutId = some ⟨fullOutDims, outT⟩ ∧
      (∀ k, (lookupShape sEnv k).isSome = true →
        (lookupShape sEnvAfter k).isSome = true ∧ lookupDagVal vEnvAfter k = lookupDagVal vEnv k) ∧
      (∀ cn,
        matchesCoreSokNeConv rel aIn aInDims fullOutDims kh kw sy sx pt pl act hx vy edgePad slices cn = true →
        CoreNodeSatisfied cEnvFinal cn →
        (∀ aVid cVid, isRelated rel aVid cVid = true →
          ∀ d t, lookupDagVal vEnv aVid = some ⟨d, t⟩ →
            ∃ (cVal : TensorVal UInt16) (hsh : logicalToDims? cVal.shape = some d),
              cEnvFinal cVid = some cVal ∧
              ∀ ch r col, t ch r col = tensorValToTensorLogical d cVal hsh ch r col) →
        ∃ (cVal : TensorVal UInt16) (hsh : logicalToDims? cVal.shape = some fullOutDims),
          cEnvFinal cn.outId = some cVal ∧
          ∀ ch r col, outT ch r col = tensorValToTensorLogical fullOutDims cVal hsh ch r col) := by
  obtain ⟨hEqNds, hSliceDims, hSumC⟩ := splitSokNeConvGroup_spec hSplit
  rw [hEqNds] at hV hEv
  obtain ⟨sEnvAfter, hGroupV, hRemV⟩ := dagNodesValid_append_pc hV
  obtain ⟨sEnvMid, hSlV, hJoinV⟩ := dagNodesValid_append_pc hGroupV
  obtain ⟨vEnvAfter, hEvGroup, hEvRem⟩ := evalDagNodes_append_pc hEv
  obtain ⟨vEnvMid, hEvSl, hEvJoin⟩ := evalDagNodes_append_pc hEvGroup
  rcases hJoinV with ⟨hCatV, hAfterEq⟩
  dsimp only [DagAneNode.outId, DagAneNode.outDims] at hAfterEq
  subst hAfterEq
  dsimp only [evalDagNodes] at hEvJoin
  cases hEvCat : evalDagNode vEnvMid (.cConcat (slices.map (·.outId)) joinOutId (slices.map (·.dims)) fullOutDims) with
  | none => rw [hEvCat] at hEvJoin; cases hEvJoin
  | some vAfter' =>
    rw [hEvCat] at hEvJoin; cases hEvJoin
    dsimp only [evalDagNode] at hEvCat
    cases hLuCat : lookupDagConcatInputs vEnvMid fullOutDims.h fullOutDims.w (slices.map (·.outId)) (slices.map (·.dims)) with
    | none => rw [hLuCat] at hEvCat; cases hEvCat
    | some tsCat =>
      rw [hLuCat] at hEvCat; cases hEvCat
      let outT : Tensor UInt16 fullOutDims := fun ch r col => evalConcatPixel fullOutDims.h fullOutDims.w tsCat ch.val r col
      have hJoinFreshMid : lookupShape sEnvMid joinOutId = none := hCatV.2.2.2.1
      have hJoinFresh0 : lookupShape sEnv joinOutId = none := by
        cases h0 : lookupShape sEnv joinOutId with
        | none => rfl
        | some d =>
          have hSomeMid := (evalDagNodes_sokSlices_preserves_old hSlV hEvSl joinOutId (by rw [h0]; rfl)).1
          rw [hJoinFreshMid] at hSomeMid; cases hSomeMid
      have hPresAll : ∀ k, (lookupShape sEnv k).isSome = true →
          (lookupShape ((joinOutId, fullOutDims) :: sEnvMid) k).isSome = true ∧
          lookupDagVal ((joinOutId, ⟨fullOutDims, outT⟩) :: vEnvMid) k = lookupDagVal vEnv k := by
        intro k hk
        obtain ⟨hkMid, hEqMid⟩ := evalDagNodes_sokSlices_preserves_old hSlV hEvSl k hk
        have hNeJoin : joinOutId ≠ k := fun h => by rw [h] at hJoinFreshMid; rw [hJoinFreshMid] at hkMid; cases hkMid
        exact ⟨by dsimp only [lookupShape]; rw [beq_false_of_ne hNeJoin]; exact hkMid,
          by dsimp only [lookupDagVal]; rw [beq_false_of_ne hNeJoin]; exact hEqMid⟩
      refine ⟨(joinOutId, fullOutDims) :: sEnvMid, (joinOutId, ⟨fullOutDims, outT⟩) :: vEnvMid, outT,
        hRemV, hEvRem, hJoinFresh0,
        by simp only [lookupShape, beq_self_eq_true, ↓reduceIte],
        by simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte], hPresAll, ?_⟩
      intro cn hMatch hSatCn hRel
      cases cn with
      | neConv cIn cOut cInD cOutD cKh cKw cSy cSx cPt cPl cIsDw cW cB? cAct cHx cVy cEp =>
        cases cIsDw with
        | true => simp [matchesCoreSokNeConv] at hMatch
        | false =>
          unfold matchesCoreSokNeConv at hMatch
          simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
          rcases hMatch with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hInRel, hInDEqB⟩, hOutDEqB⟩, hKhEq⟩, hKwEq⟩, hSyEq⟩, hSxEq⟩, hPtEq⟩, hPlEq⟩, hActEqB⟩, hHxEq⟩, hVyEq⟩, hEpEq⟩, hMatchW⟩
          have hInDEq : cInD = aInDims := tensorDims_eq_of_beq hInDEqB
          have hOutDEq : cOutD = fullOutDims := tensorDims_eq_of_beq hOutDEqB
          have hActEq : cAct = act := convActDesc_eq_of_beq hActEqB
          subst cInD cOutD cKh cKw cSy cSx cPt cPl cAct cHx cVy cEp
          rcases hSatCn with ⟨fullEffBias?, hFullEff, txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCorePix⟩
          cases hSlNil : slices with
          | nil =>
            rw [hSlNil] at hSumC; simp at hSumC
            have hPos := hCatV.1; omega
          | cons s0 rest0 =>
            rw [hSlNil] at hSlV hEvSl hSliceDims hSumC hMatchW hLuCat
            rcases hSlV with ⟨hs0V, hRestSlV⟩
            have hInSomeS : lookupShape sEnv aIn = some aInDims := hs0V.2.2.2.2.1
            have hInPos : 0 < aInDims.c ∧ 0 < aInDims.h ∧ 0 < aInDims.w :=
              ⟨hs0V.2.2.2.2.2.1, hs0V.2.2.2.2.2.2.1, hs0V.2.2.2.2.2.2.2.1⟩
            have hKPos : 0 < kh ∧ 0 < kw :=
              ⟨Nat.lt_of_lt_of_le Nat.zero_lt_one hs0V.2.2.2.2.2.2.2.2.1,
               Nat.lt_of_lt_of_le Nat.zero_lt_one hs0V.2.2.2.2.2.2.2.2.2.2.1⟩
            have hHx : hx = 1 ∨ hx = 2 := hs0V.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            have hVy : vy = 1 ∨ vy = 2 := hs0V.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            have hEvSl0 := hEvSl
            simp only [List.map_cons, evalDagNodes] at hEvSl0
            cases hEvS0 : evalDagNode vEnv (.neConv aIn s0.outId aInDims s0.dims kh kw sy sx pt pl false s0.weights s0.bias? act hx vy edgePad) with
            | none => rw [hEvS0] at hEvSl0; cases hEvSl0
            | some _ =>
              dsimp only [evalDagNode] at hEvS0
              cases hLuIn : lookupDagVal vEnv aIn with
              | none => rw [hLuIn] at hEvS0; cases hEvS0
              | some dvIn =>
                rcases dvIn with ⟨dIn', tIn⟩
                cases hEffS0 : effectiveConvBias? (s0.dims.c * (hx * vy)) s0.bias? act with
                | none => rw [hLuIn, hEffS0] at hEvS0; cases hEvS0
                | some _ =>
                  rw [hLuIn, hEffS0] at hEvS0; dsimp only at hEvS0
                  have hDInEq : dIn' = aInDims := by
                    by_cases he : dIn' = aInDims
                    · exact he
                    · simp only [he, ↓reduceDIte] at hEvS0; cases hEvS0
                  subst dIn'
                  obtain ⟨txVal', hxSh', hTxEnv', hInPixEq⟩ := hRel aIn cIn hInRel aInDims tIn hLuIn
                  cases some_eq_of_eq_some hTxEnv' hTxEnv
                  have hTInEq : tIn = tensorValToTensorLogical aInDims txVal hxSh :=
                    funext fun ch => funext fun r => funext fun col => hInPixEq ch r col
                  obtain ⟨ts', hLuTs', hPixTs'⟩ :=
                    evalDagNodes_sokSlices_concat hInPos hKPos hHx hVy hFullEff (s0 :: rest0) (cOff := 0)
                      ⟨hs0V, hRestSlV⟩ hEvSl
                      (by rw [hInSomeS]; rfl) hLuIn hSliceDims
                      (by rw [Nat.zero_add, hSumC]; exact Nat.le_refl _) hMatchW
                  rw [hLuCat] at hLuTs'; cases hLuTs'
                  refine ⟨tyVal, hySh, hTyEnv, fun ch r col => ?_⟩
                  dsimp only [outT]
                  have hChLt : ch.val < ((s0 :: rest0).map (fun s => s.dims.c)).foldl (· + ·) 0 := by
                    rw [hSumC]; exact ch.isLt
                  rw [hPixTs' ch.val hChLt r col, hTInEq]
                  dsimp only
                  simp only [Nat.zero_add]
                  exact (hCorePix ch r col).symm
      | _ => simp [matchesCoreSokNeConv] at hMatch

end Vane.Proofs
