module

import all Vane.Backend.ValidateDag
import Vane.Proofs.ProofHelpers
public import Vane.Proofs.BackendDag.Shared
import Vane.Proofs.BackendDag.Core

public section

/-!
# BackendDag `Concat`

Zero-copy subview and concat soundness: `validateDagCSliceSubview_sound`, `validateDagZeroCopyReshape_sound`, `validateDagHSliceSubview_sound`, C-concat and H/W-concat rest soundness.
-/

namespace Vane.Proofs

open Vane.Binary Vane.Float16 Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify
open Vane.Lut Vane.Pe Vane.Pool Vane.IR Vane.Ane Vane.Spec Vane.Spec.Machine
open Vane.Backend.ValidatePe Vane.Backend.ValidateNeAct Vane.Backend.ValidateDag
open Vane.Proofs.ProofHelpers

theorem runTasksFrom_append_dag (hwx : ByteArray) (info : HwxInfo) (totalTasks : Nat) :
    ∀ (start : Nat) (ts1 ts2 : List DecodedTask) (st : ProgState),
      Machine.runTasksFrom hwx info totalTasks start (ts1 ++ ts2) st =
      (Machine.runTasksFrom hwx info totalTasks start ts1 st >>=
        Machine.runTasksFrom hwx info totalTasks (start + ts1.length) ts2) := by
  intro start ts1
  induction ts1 generalizing start with
  | nil => intro ts2 st; rfl
  | cons t ts1 ih =>
    intro ts2 st
    simp only [List.cons_append, Machine.runTasksFrom, bind, Except.bind]
    cases Machine.stepTask hwx info totalTasks start t st with
    | error _ => rfl
    | ok st' => rw [add_len_cons]; exact ih (start + 1) ts2 st'

theorem validateDagCSliceSubview_sound
    {out0 : ValidatedSurface} {vEnv : DagEnv} {loc : LiveLocMap} {st : ProgState}
    {inId : ValueId} {inDims outDims : TensorDims} {cStart taskId : Nat}
    {subReg : MemRegion} {srcNorm : Bool}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hH : outDims.h = inDims.h) (hW : outDims.w = inDims.w) (hCB : cStart + outDims.c ≤ inDims.c)
    (hInv : LiveStateMatch out0 vEnv loc st)
    (hVal : validateDagCSliceSubview loc inId inDims outDims cStart taskId = .ok (subReg, srcNorm)) :
    RegionValid subReg outDims ∧
    ∃ t : Tensor UInt16 inDims, lookupDagVal vEnv inId = some ⟨inDims, t⟩ ∧
      let outT : Tensor UInt16 outDims := fun ch r col =>
        t ⟨cStart + ch.val, add_lt_of_lt_bound ch.isLt hCB⟩ ⟨r.val, hH ▸ r.isLt⟩ ⟨col.val, hW ▸ col.isLt⟩
      RegionMatches st subReg outDims outT ∧
      (srcNorm = true → TensorNormed outDims outT) := by
  unfold validateDagCSliceSubview at hVal; dsimp only at hVal
  refine ebindLive hInv hVal fun srcReg srcNorm' _ hSrcV t htLookup hSrcM hSrcN hV2 =>
    eguardLayout hV2 fun hLay hV3 => bd_ebind hV3 fun _ _ hV4 => eguard hV4 fun hCanonEq hPure => ?_
  cases hPure; clear hVal hV2 hV3 hV4
  have hp64 : surfPlane inDims % 64 = 0 := surfPlane_dvd_64 inDims
  have hSubV : RegionValid
      { target := srcReg.target
        port := { layout := .chw, base := srcReg.port.base + cStart * surfPlane inDims,
                  chanStride := surfPlane inDims, rowStride := surfRow inDims } } outDims :=
    ⟨hOutPos.1, hOutPos.2.1, hOutPos.2.2,
      ⟨base_add_mul_dvd_64 (regionValid_base_dvd_64 hSrcV hLay) hp64,
       surfRow_dvd_64 inDims, hp64, hW ▸ alignUp64_ge (2 * inDims.w),
       by unfold surfPlane; rw [hH]; exact Nat.le_refl _⟩⟩
  refine ⟨hSubV, t, htLookup, ?_, fun hN ch r col => hSrcN hN _ _ _⟩
  rcases hSrcM with ⟨buf, hRead, hElem⟩
  refine ⟨buf, hRead, fun ch r col => ?_⟩
  have hOffEq : (MemPort.mk .chw (srcReg.port.base + cStart * surfPlane inDims)
      (surfPlane inDims) (surfRow inDims)).offset ch.val r.val col.val =
      srcReg.port.offset (cStart + ch.val) r.val col.val := by
    rw [memRegionEquiv_offset hCanonEq (add_lt_of_lt_bound ch.isLt hCB) (hH ▸ r.isLt) (x := col.val)]
    exact (memPort_chw_offset_cShift srcReg.port.base cStart ch.val r.val col.val inDims).symm
  rw [hOffEq]
  exact hElem ⟨cStart + ch.val, add_lt_of_lt_bound ch.isLt hCB⟩ ⟨r.val, hH ▸ r.isLt⟩ ⟨col.val, hW ▸ col.isLt⟩

private theorem checkStridedDisjointAll_elim {dst : MemRegion} {d : TensorDims} {tid : Nat} {loc : LiveLocMap}
    (h : checkStridedDisjointAll dst d tid loc = .ok ()) :
    ∀ v reg dk nk, (v, reg, dk, nk) ∈ loc → regionDisjointFromStridedWrite dst d reg dk = true := by
  induction loc with
  | nil => intro _ _ _ _ hm; cases hm
  | cons hd tl ih =>
    rcases hd with ⟨k, r, dk, nk⟩; unfold checkStridedDisjointAll at h
    cases hD : regionDisjointFromStridedWrite dst d r dk with
    | false => rw [hD] at h; cases h
    | true =>
      rw [hD] at h; dsimp only [guardOk, bind, Except.bind] at h
      intro v reg d' n' hm; rcases List.mem_cons.mp hm with heq | htl
      · cases heq; exact hD
      · exact ih h v reg d' n' htl

theorem liveStateMatch_after_strided_step
    {out0 : ValidatedSurface} {vEnv : DagEnv} {loc : LiveLocMap} {st st' : ProgState}
    {lastUse : ValueId → Nat} {nodeIdx taskId : Nat}
    {outId : ValueId} {dst : MemRegion} {outDims : TensorDims} {outT : Tensor UInt16 outDims}
    {stages : List L2Range}
    (hInv : LiveStateMatch out0 vEnv loc st) (hFresh : lookupDagVal vEnv outId = none)
    (hOuts' : ∃ y', st'.outputs = #[(out0, y')]) (hDstV : RegionValid dst outDims)
    (hDstM : RegionMatches st' dst outDims outT) (hDstN : TensorNormed outDims outT)
    (hFrame : ∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
      regionDisjointFromStridedWrite dst outDims liveReg liveD = true →
      (liveReg.target = .l2 → ∀ r ∈ stages,
        r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
      RegionMatches st' liveReg liveD liveT)
    (hDisjAll : checkStridedDisjointAll dst outDims taskId loc = .ok ())
    (hStageAll : checkStageDisjointAll stages taskId loc = .ok ()) :
    LiveStateMatch out0 ((outId, ⟨outDims, outT⟩) :: vEnv)
      ((outId, dst, outDims, true) :: loc.filter (fun e => lastUse e.1 > nodeIdx)) st' := by
  refine ⟨hOuts', fun v reg d normed hm => ?_⟩
  rcases List.mem_cons.mp hm with heq | hm'
  · cases heq; exact ⟨hDstV, outT, by simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte], hDstM, fun _ => hDstN⟩
  · rcases List.mem_filter.mp hm' with ⟨hmLoc, _⟩
    obtain ⟨hV, t, htLu, hM, hN⟩ := hInv.2 v reg d normed hmLoc
    have hNe : (outId == v) = false := beq_eq_false_iff_ne.mpr fun hEq => by subst hEq; rw [hFresh] at htLu; cases htLu
    exact ⟨hV, t, by simp only [lookupDagVal, hNe, Bool.false_eq_true, ↓reduceIte]; exact htLu,
      hFrame reg d t hV hM (checkStridedDisjointAll_elim hDisjAll v reg d normed hmLoc)
        (checkStageDisjointAll_elim hStageAll v reg d normed hmLoc), hN⟩

theorem validateDagZeroCopyReshape_sound
    {out0 : ValidatedSurface} {vEnv : DagEnv} {loc : LiveLocMap} {st : ProgState}
    {inId : ValueId} {inDims outDims : TensorDims} {applyNorm : Bool} {taskId : Nat}
    {outReg : MemRegion} {srcNorm : Bool}
    (hInPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w)
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hCount : inDims.c * inDims.h * inDims.w = outDims.c * outDims.h * outDims.w)
    (hInv : LiveStateMatch out0 vEnv loc st)
    (hVal : validateDagZeroCopyReshape loc inId inDims outDims applyNorm taskId = .ok (outReg, srcNorm)) :
    RegionValid outReg outDims ∧
    ∃ t : Tensor UInt16 inDims, lookupDagVal vEnv inId = some ⟨inDims, t⟩ ∧
      let inHw := inDims.h * inDims.w
      let outT : Tensor UInt16 outDims := fun ch r col =>
        let flat := (ch.val * outDims.h + r.val) * outDims.w + col.val
        let ic := flat / inHw
        let rem := flat % inHw
        let ir := rem / inDims.w
        let iw := rem % inDims.w
        let raw := t ⟨ic, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← Nat.mul_assoc, hCount]; exact mul_add_lt_mul (mul_add_lt_mul ch.isLt r.isLt) col.isLt)⟩
          ⟨ir, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.mod_lt _ (Nat.mul_pos hInPos.2.1 hInPos.2.2))⟩
          ⟨iw, Nat.mod_lt _ hInPos.2.2⟩
        if applyNorm then neNorm raw else raw
      RegionMatches st outReg outDims outT ∧
      (srcNorm = true → TensorNormed outDims outT) := by
  unfold validateDagZeroCopyReshape at hVal; dsimp only at hVal
  refine ebindLive hInv hVal fun srcReg srcNorm' _ hSrcV t htLookup hSrcM hSrcN hV2 =>
    eguard hV2 fun hNormG hV3 => eguardLayout hV3 fun hLay hV4 =>
    bd_ebind hV4 fun _ _ hV5 => eguard hV5 fun hGeom hV6 => eguard hV6 fun hCanonEq hPure => ?_
  cases hPure; clear hVal hV2 hV3 hV4 hV5 hV6
  simp only [Bool.and_eq_true, beq_iff_eq] at hGeom
  rcases hGeom with ⟨hWEq, hCHEq⟩
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hNormG
  have hOutV : RegionValid
      { target := srcReg.target
        port := { layout := .chw, base := srcReg.port.base,
                  chanStride := surfPlane outDims, rowStride := surfRow outDims } } outDims :=
    regionValid_canonChw hOutPos (regionValid_base_dvd_64 hSrcV hLay)
  have hElemNorm : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      let inHw := inDims.h * inDims.w
      let flat := (ch.val * outDims.h + r.val) * outDims.w + col.val
      let raw := t ⟨flat / inHw, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← Nat.mul_assoc, hCount]; exact mul_add_lt_mul (mul_add_lt_mul ch.isLt r.isLt) col.isLt)⟩
        ⟨(flat % inHw) / inDims.w, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.mod_lt _ (Nat.mul_pos hInPos.2.1 hInPos.2.2))⟩
        ⟨(flat % inHw) % inDims.w, Nat.mod_lt _ hInPos.2.2⟩
      (if applyNorm then neNorm raw else raw) = raw := fun ch r col => by
    cases hAN : applyNorm with
    | false => rfl
    | true =>
      have hSN : srcNorm' = true := hNormG.resolve_left (by simp [hAN])
      exact hSrcN hSN _ _ _
  refine ⟨hOutV, t, htLookup, ?_, fun hN ch r col => by dsimp only; rw [hElemNorm ch r col]; exact hSrcN hN _ _ _⟩
  rcases hSrcM with ⟨buf, hRead, hElem⟩
  refine ⟨buf, hRead, fun ch r col => ?_⟩
  dsimp only
  rw [hElemNorm ch r col]
  let inHw := inDims.h * inDims.w
  let flat := (ch.val * outDims.h + r.val) * outDims.w + col.val
  let ic := flat / inHw
  let ir := (flat % inHw) / inDims.w
  let iw := (flat % inHw) % inDims.w
  have hicLt : ic < inDims.c := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← Nat.mul_assoc, hCount]; exact mul_add_lt_mul (mul_add_lt_mul ch.isLt r.isLt) col.isLt)
  have hirLt : ir < inDims.h := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.mod_lt _ (Nat.mul_pos hInPos.2.1 hInPos.2.2))
  have hRowEq : surfRow outDims = surfRow inDims := by unfold surfRow; rw [hWEq]
  have hFlatEq : flat = (ch.val * outDims.h + r.val) * inDims.w + col.val := by
    dsimp only [flat]; rw [hWEq]
  have hFMod : flat % inDims.w = col.val := by
    rw [hFlatEq]; exact (div_mod_linear (a := ch.val * outDims.h + r.val) (hWEq.symm ▸ col.isLt)).2
  have hIwEq : iw = col.val := by
    dsimp only [iw, inHw]; rw [Nat.mod_mul_left_mod, hFMod]
  have hIcIr : ic * inDims.h + ir = ch.val * outDims.h + r.val := by
    have h1 : ic * inHw + flat % inHw = flat := by
      dsimp only [ic]; rw [Nat.mul_comm]; exact Nat.div_add_mod flat inHw
    have h2 : ir * inDims.w + iw = flat % inHw := by
      dsimp only [ir, iw]; rw [Nat.mul_comm]; exact Nat.div_add_mod (flat % inHw) inDims.w
    have h3 : (ic * inDims.h + ir) * inDims.w + iw = (ch.val * outDims.h + r.val) * inDims.w + col.val := by
      calc (ic * inDims.h + ir) * inDims.w + iw
          = ic * inHw + (ir * inDims.w + iw) := by dsimp only [inHw]; rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
        _ = flat := by rw [h2, h1]
        _ = (ch.val * outDims.h + r.val) * inDims.w + col.val := hFlatEq
    rw [hIwEq] at h3
    exact Nat.eq_of_mul_eq_mul_right hInPos.2.2 (Nat.add_right_cancel h3)
  have hOffEq : (MemPort.mk .chw srcReg.port.base (surfPlane outDims) (surfRow outDims)).offset ch.val r.val col.val =
      srcReg.port.offset ic ir iw := by
    rw [memRegionEquiv_offset hCanonEq hicLt hirLt (x := iw)]
    unfold MemPort.offset surfPlane
    have hL : ch.val * (outDims.h * surfRow inDims) + r.val * surfRow inDims = (ch.val * outDims.h + r.val) * surfRow inDims := by
      rw [Nat.add_mul, Nat.mul_assoc]
    have hR : ic * (inDims.h * surfRow inDims) + ir * surfRow inDims = (ic * inDims.h + ir) * surfRow inDims := by
      rw [Nat.add_mul, Nat.mul_assoc]
    rw [hIcIr] at hR
    dsimp only; rw [hRowEq, hIwEq]; omega
  rw [hOffEq]
  exact hElem ⟨ic, hicLt⟩ ⟨ir, hirLt⟩ ⟨iw, Nat.mod_lt _ hInPos.2.2⟩

theorem validateDagHSliceSubview_sound
    {out0 : ValidatedSurface} {vEnv : DagEnv} {loc : LiveLocMap} {st : ProgState}
    {inId : ValueId} {inDims outDims : TensorDims} {c0 h0 w0 cStep hStep taskId : Nat}
    {subReg : MemRegion} {srcNorm : Bool}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hCB : c0 + (outDims.c - 1) * cStep < inDims.c)
    (hHB : h0 + (outDims.h - 1) * hStep < inDims.h)
    (hWB : w0 + outDims.w ≤ inDims.w)
    (hInv : LiveStateMatch out0 vEnv loc st)
    (hVal : validateDagHSliceSubview loc inId inDims outDims c0 h0 w0 cStep hStep taskId = .ok (subReg, srcNorm)) :
    RegionValid subReg outDims ∧
    ∃ t : Tensor UInt16 inDims, lookupDagVal vEnv inId = some ⟨inDims, t⟩ ∧
      let outT : Tensor UInt16 outDims := fun ch r col =>
        t ⟨c0 + ch.val * cStep, add_mul_lt_of_pred_lt ch.isLt hCB⟩
          ⟨h0 + r.val * hStep, add_mul_lt_of_pred_lt r.isLt hHB⟩
          ⟨w0 + col.val, add_lt_of_lt_bound col.isLt hWB⟩
      RegionMatches st subReg outDims outT ∧
      (srcNorm = true → TensorNormed outDims outT) := by
  unfold validateDagHSliceSubview at hVal; dsimp only at hVal
  refine ebindLive hInv hVal fun srcReg srcNorm' _ hSrcV t htLookup hSrcM hSrcN hV2 =>
    eguard hV2 fun hGeom hV3 => eguardLayout hV3 fun hLay hV4 =>
    bd_ebind hV4 fun _ _ hV5 => eguard hV5 fun hCanonEq hPure => ?_
  cases hPure; clear hVal hV2 hV3 hV4 hV5
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hGeom
  rcases hGeom with ⟨⟨⟨⟨⟨⟨_, hOutC1⟩, hC0⟩, hW0⟩, hWEq⟩, hHSt1⟩, _⟩
  subst hC0 hW0 hHSt1
  have hSubV : RegionValid
      { target := srcReg.target
        port := { layout := .chw, base := srcReg.port.base + h0 * surfRow inDims,
                  chanStride := surfPlane outDims, rowStride := surfRow outDims } } outDims :=
    regionValid_canonChw hOutPos (base_add_mul_dvd_64 (regionValid_base_dvd_64 hSrcV hLay) (surfRow_dvd_64 inDims))
  refine ⟨hSubV, t, htLookup, ?_, fun hN ch r col => hSrcN hN _ _ _⟩
  rcases hSrcM with ⟨buf, hRead, hElem⟩
  refine ⟨buf, hRead, fun ch r col => ?_⟩
  have hCh0 : ch.val = 0 := Nat.lt_one_iff.mp (hOutC1 ▸ ch.isLt)
  have hRowEq : surfRow outDims = surfRow inDims := by unfold surfRow; rw [hWEq]
  have hOffEq : (MemPort.mk .chw (srcReg.port.base + h0 * surfRow inDims) (surfPlane outDims) (surfRow outDims)).offset ch.val r.val col.val =
      srcReg.port.offset (0 + ch.val * cStep) (h0 + r.val * 1) (0 + col.val) := by
    rw [memRegionEquiv_offset hCanonEq (add_mul_lt_of_pred_lt ch.isLt hCB) (add_mul_lt_of_pred_lt r.isLt hHB) (x := 0 + col.val)]
    unfold MemPort.offset
    simp only [hCh0, hRowEq, Nat.zero_mul, Nat.add_zero, Nat.mul_one, Nat.zero_add, Nat.add_mul, Nat.add_assoc]
  rw [hOffEq]
  exact hElem ⟨0 + ch.val * cStep, add_mul_lt_of_pred_lt ch.isLt hCB⟩
    ⟨h0 + r.val * 1, add_mul_lt_of_pred_lt r.isLt hHB⟩ ⟨0 + col.val, add_lt_of_lt_bound col.isLt hWB⟩

theorem checkZeroCopyCConcatSlices_sound
    {out0 : ValidatedSurface} {vEnv : DagEnv} {loc : LiveLocMap} {st : ProgState}
    {outDims : TensorDims} {parentTgt : MemTarget} {parentBase taskId : Nat}
    {buf : Surface UInt16}
    (hInv : LiveStateMatch out0 vEnv loc st)
    (hRead : st.readBuf parentTgt = .ok buf) :
    ∀ {inIds : List ValueId} {inDims : List TensorDims} {cOff : Nat}
      {allNorm : Bool},
      inIds.length = inDims.length →
      (∀ d ∈ inDims, 0 < d.c ∧ d.h = outDims.h ∧ d.w = outDims.w) →
      checkZeroCopyCConcatSlices loc outDims parentTgt parentBase taskId cOff inIds inDims = .ok allNorm →
      ∃ ts, lookupDagConcatInputs vEnv outDims.h outDims.w inIds inDims = some ts ∧
        (∀ (ch : Nat) (_hch : ch < cConcatSumC inDims) (r : Fin outDims.h) (col : Fin outDims.w),
          let parentPort : MemPort :=
            { layout := .chw, base := parentBase, chanStride := surfPlane outDims, rowStride := surfRow outDims }
          buf.getD (parentPort.offset (cOff + ch) r.val col.val / 2) none =
            some (evalConcatPixel outDims.h outDims.w ts ch r col) ∧
          (allNorm = true → neNorm (evalConcatPixel outDims.h outDims.w ts ch r col) =
            evalConcatPixel outDims.h outDims.w ts ch r col)) := by
  intro inIds; induction inIds with
  | nil =>
    intro inDims cOff allNorm hlen _ hVal; cases inDims with
    | cons _ _ => cases hlen | nil => cases hVal; exact ⟨[], rfl, fun _ hch => absurd hch (Nat.not_lt_zero _)⟩
  | cons v vs ih =>
    intro inDims cOff allNorm hlen hAllD hVal; cases inDims with | nil => cases hlen | cons d ds =>
    unfold checkZeroCopyCConcatSlices at hVal; dsimp only at hVal
    refine ebindLive hInv hVal fun reg normed _ _ t htLookup hRegM hRegN hV2 =>
      eguard hV2 fun hRegEq hV3 => bd_ebind hV3 fun restNorm hRestVal hPure => ?_; cases hPure; clear hVal hV2 hV3
    rcases hAllD d (List.mem_cons_self ..) with ⟨_, hhD, hwD⟩
    obtain ⟨tsRest, hTsRest, hRestElems⟩ := ih (Nat.succ.inj hlen) (fun x hx => hAllD x (List.mem_cons_of_mem _ hx)) hRestVal
    rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hRegEq) hRegM with ⟨buf', hRead', hElem'⟩
    have hBufEq := ok_eq_of_eq_ok hRead' hRead; subst hBufEq
    refine ⟨⟨d, t⟩ :: tsRest, by unfold lookupDagConcatInputs; rw [htLookup, hTsRest]; simp only [hhD, hwD, and_self, ↓reduceDIte], ?_⟩
    intro ch hch r col; dsimp only [cConcatSumC] at hch
    by_cases hlt : ch < d.c
    · rw [evalConcatPixel_cons_lt hlt hhD hwD]; dsimp only; rw [memPort_chw_offset_cShift]
      exact ⟨hElem' ⟨ch, hlt⟩ ⟨r.val, hhD.symm ▸ r.isLt⟩ ⟨col.val, hwD.symm ▸ col.isLt⟩, fun hAN => hRegN (Bool.and_eq_true .. |>.mp hAN).1 _ _ _⟩
    · have hge := Nat.le_of_not_lt hlt; rw [evalConcatPixel_cons_ge hlt]
      rcases hRestElems (ch - d.c) (Nat.sub_lt_left_of_lt_add hge hch) r col with ⟨hE, hN⟩
      rw [Nat.add_assoc, Nat.add_sub_cancel' hge] at hE; exact ⟨hE, fun hAN => hN (Bool.and_eq_true .. |>.mp hAN).2⟩

@[expose]
def MatCConcatPost (hwx : ByteArray) (info : HwxInfo) (out0 : ValidatedSurface) (totalTasks : Nat) (vEnv : DagEnv) (loc : LiveLocMap)
    (outDims : TensorDims) (dstTgt : MemTarget) (dstBase : Nat) (inIds : List ValueId) (inDims : List TensorDims)
    (taskId cOff nextTaskId : Nat) (tasks restTasks : List DecodedTask) (st : ProgState) (prevVal : Nat → Fin outDims.h → Fin outDims.w → UInt16) : Prop :=
  ∃ (ts : List ((d : TensorDims) × Tensor UInt16 d)) (tsConsumed : List DecodedTask) (stFinal : ProgState) (bufF : Surface UInt16),
    lookupDagConcatInputs vEnv outDims.h outDims.w inIds inDims = some ts ∧ tasks = tsConsumed ++ restTasks ∧ nextTaskId = taskId + tsConsumed.length ∧
    Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧ LiveStateMatch out0 vEnv loc stFinal ∧ stFinal.readBuf dstTgt = .ok bufF ∧
    (∀ ch' < cOff, ∀ (r : Fin outDims.h) (col : Fin outDims.w), bufF.getD ((MemPort.mk .chw dstBase (surfPlane outDims) (surfRow outDims)).offset ch' r.val col.val / 2) none = some (prevVal ch' r col)) ∧
    (∀ ch < cConcatSumC inDims, ∀ (r : Fin outDims.h) (col : Fin outDims.w), bufF.getD ((MemPort.mk .chw dstBase (surfPlane outDims) (surfRow outDims)).offset (cOff + ch) r.val col.val / 2) none = some (evalConcatPixel outDims.h outDims.w ts ch r col)) ∧
    (∀ ch (r : Fin outDims.h) (col : Fin outDims.w), neNorm (evalConcatPixel outDims.h outDims.w ts ch r col) = evalConcatPixel outDims.h outDims.w ts ch r col) ∧
    stFinal.inputs = st.inputs ∧ ((∀ a sp, dstTgt ≠ .outputSurf a sp) → stFinal.outputs = st.outputs)

theorem validateDagMatCConcatRest_sound {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks : Nat}
    {vEnv : DagEnv} {loc : LiveLocMap} {outDims : TensorDims} {dstTgt : MemTarget} {dstBase : Nat}
    (hNotL2 : dstTgt ≠ .l2) (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) :
    ∀ {inIds : List ValueId} {inDims : List TensorDims} {taskId cOff nextTaskId : Nat} {tasks restTasks : List DecodedTask}
      {st : ProgState} {buf0 : Surface UInt16} {prevVal : Nat → Fin outDims.h → Fin outDims.w → UInt16},
      inIds.length = inDims.length → (∀ d ∈ inDims, 0 < d.c ∧ d.h = outDims.h ∧ d.w = outDims.w) →
      LiveStateMatch out0 vEnv loc st → st.readBuf dstTgt = .ok buf0 →
      (∀ ch' < cOff, ∀ (r : Fin outDims.h) (col : Fin outDims.w), buf0.getD ((MemPort.mk .chw dstBase (surfPlane outDims) (surfRow outDims)).offset ch' r.val col.val / 2) none = some (prevVal ch' r col)) →
      validateDagMatCConcatRest info out0 loc outDims dstTgt dstBase taskId cOff inIds inDims tasks = .ok (nextTaskId, restTasks) →
      MatCConcatPost hwx info out0 totalTasks vEnv loc outDims dstTgt dstBase inIds inDims taskId cOff nextTaskId tasks restTasks st prevVal := by
  intro inIds; induction inIds with
  | nil =>
    intro inDims taskId cOff nextTaskId tasks restTasks st buf0 prevVal hlen _ hInv hRead0 hPrev hVal
    cases inDims with | cons _ _ => cases hlen | nil => cases hVal; exact ⟨[], [], st, buf0, rfl, rfl, rfl, rfl, hInv, hRead0, hPrev, fun _ hch => absurd hch (Nat.not_lt_zero _), fun _ _ _ => neNorm_zero, rfl, fun _ => rfl⟩
  | cons v vs ih =>
    intro inDims taskId cOff nextTaskId tasks restTasks st buf0 prevVal hlen hAllD hInv hRead0 hPrev hVal
    cases inDims with | nil => cases hlen | cons d ds =>
    cases tasks with | nil => cases hVal | cons task tasks =>
    unfold validateDagMatCConcatRest at hVal; dsimp only at hVal
    refine ebindLive hInv hVal fun srcReg _ _ _ t htLookup hSrcM hSrcN hV2 => eguard hV2 fun hNormOk hV3 =>
      ebindPair hV3 fun dst stages hViewCopy hV4 => eguard hV4 fun hDstEq hV5 => ebindDisj hV5 fun hDisjAll hStageAll hRestVal => ?_
    clear hVal hV2 hV3 hV4 hV5; rcases hAllD d (List.mem_cons_self ..) with ⟨hcD, hhD, hwD⟩
    obtain ⟨hDstV, st1, hStep1, hOuts1, hDstM1, hOutPres1, hFrame1⟩ := validateDagViewCopy_sound (hwx := hwx) (totalTasks := totalTasks) ⟨hcD, hhD ▸ hOutPos.2.1, hwD ▸ hOutPos.2.2⟩ (hSrcN hNormOk) hInv.1 hSrcM hViewCopy
    rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hDstEq) hDstM1 with ⟨buf1, hRead1, hElem1⟩
    have hInv1 := liveStateMatch_frame hInv hOuts1 (fun _ h => h) hDisjAll hStageAll hFrame1
    let nextPrev : Nat → Fin outDims.h → Fin outDims.w → UInt16 := fun ch' r col =>
      if ch' < cOff then prevVal ch' r col else if h2 : ch' - cOff < d.c then t ⟨ch' - cOff, h2⟩ ⟨r.val, hhD.symm ▸ r.isLt⟩ ⟨col.val, hwD.symm ▸ col.isLt⟩ else 0x0000
    have hNextPrev : ∀ ch' < cOff + d.c, ∀ (r : Fin outDims.h) (col : Fin outDims.w),
        buf1.getD ((MemPort.mk .chw dstBase (surfPlane outDims) (surfRow outDims)).offset ch' r.val col.val / 2) none = some (nextPrev ch' r col) := fun ch' hch' r col => by
      by_cases hlt : ch' < cOff
      · simp only [nextPrev, hlt, ↓reduceIte]; exact chw_earlier_chan_preserved hNotL2 hOutPos hDstV hDstEq hRead0 hRead1 hFrame1 hlt (hPrev ch' hlt) r col
      · have hge := Nat.le_of_not_lt hlt; have hlt2 := Nat.sub_lt_left_of_lt_add hge hch'
        simp only [nextPrev, hlt, hlt2, ↓reduceIte, ↓reduceDIte]; rw [memPort_chw_offset_cSub (cOff := cOff) (hge := hge)]
        exact hElem1 ⟨ch' - cOff, hlt2⟩ ⟨r.val, hhD.symm ▸ r.isLt⟩ ⟨col.val, hwD.symm ▸ col.isLt⟩
    rcases ih (Nat.succ.inj hlen) (fun x hx => hAllD x (List.mem_cons_of_mem _ hx)) hInv1 hRead1 hNextPrev hRestVal with
      ⟨tsRest, tsConsumedRest, stFinal, bufF, hTsRest, hTasksRest, hNextId, hRunRest, hInvF, hReadF, hPrevF, hRestF, hNormRest, hInF, hOutF⟩
    refine ⟨⟨d, t⟩ :: tsRest, task :: tsConsumedRest, stFinal, bufF,
      by unfold lookupDagConcatInputs; rw [htLookup, hTsRest]; simp only [hhD, hwD, and_self, ↓reduceDIte],
      by rw [hTasksRest]; rfl, by rw [hNextId, add_len_cons], by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]; exact hRunRest,
      hInvF, hReadF, fun ch' hch' r col => by simpa only [nextPrev, hch', ↓reduceIte] using hPrevF ch' (Nat.lt_of_lt_of_le hch' (Nat.le_add_right _ _)) r col,
      ?_, ?_, hInF.trans hOutPres1.1, fun hNoOut => (hOutF hNoOut).trans (hOutPres1.2.1 (fun a sp => (memRegionEquiv_elim hDstEq).1.symm ▸ hNoOut a sp))⟩
    · intro ch hch r col; dsimp only [cConcatSumC] at hch
      by_cases hlt : ch < d.c
      · rw [evalConcatPixel_cons_lt hlt hhD hwD]; simpa only [nextPrev, Nat.not_lt.mpr (Nat.le_add_right cOff ch), ↓reduceIte, Nat.add_sub_cancel_left, hlt, ↓reduceDIte] using hPrevF (cOff + ch) (Nat.add_lt_add_left hlt cOff) r col
      · have hge := Nat.le_of_not_lt hlt; rw [evalConcatPixel_cons_ge hlt]; have h1 := hRestF (ch - d.c) (Nat.sub_lt_left_of_lt_add hge hch) r col; rwa [Nat.add_assoc, Nat.add_sub_cancel' hge] at h1
    · intro ch r col; by_cases hlt : ch < d.c
      · rw [evalConcatPixel_cons_lt hlt hhD hwD]; exact hSrcN hNormOk _ _ _
      · rw [evalConcatPixel_cons_ge hlt]; exact hNormRest (ch - d.c) r col

theorem evalHwConcatPixel_cons_step {axis : Nat} {outDims d : TensorDims}
    {t : Tensor UInt16 d} {ts : List ((d : TensorDims) × Tensor UInt16 d)}
    (hAxis : axis = 2 ∨ axis = 3) (hDC : d.c = outDims.c)
    (hDW2 : axis = 2 → d.w = outDims.w) (hDH3 : axis = 3 → d.h = outDims.h)
    (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w) (coord : Nat) :
    evalHwConcatPixel axis outDims (⟨d, t⟩ :: ts) ch r col coord =
    if h2 : axis = 2 then
      if hlt : coord < d.h then
        t ⟨ch.val, hDC.symm ▸ ch.isLt⟩ ⟨coord, hlt⟩ ⟨col.val, (hDW2 h2).symm ▸ col.isLt⟩
      else evalHwConcatPixel axis outDims ts ch r col (coord - d.h)
    else
      have h3 : axis = 3 := hAxis.resolve_left h2
      if hlt : coord < d.w then
        t ⟨ch.val, hDC.symm ▸ ch.isLt⟩ ⟨r.val, (hDH3 h3).symm ▸ r.isLt⟩ ⟨coord, hlt⟩
      else evalHwConcatPixel axis outDims ts ch r col (coord - d.w) := by
  conv => lhs; unfold evalHwConcatPixel
  rcases hAxis with rfl | rfl
  · simp only [↓reduceIte, ↓reduceDIte]
    by_cases hlt : coord < d.h
    · simp only [hlt, hDC, hDW2 rfl, and_self, ↓reduceDIte]
    · simp only [hlt, false_and, ↓reduceDIte]
  · simp only [↓reduceIte, eq_false bd_three_ne_two, ↓reduceDIte]
    by_cases hlt : coord < d.w
    · simp only [hlt, hDC, hDH3 rfl, and_self, ↓reduceDIte]
    · simp only [hlt, false_and, ↓reduceDIte]

theorem lookupDagHwConcatInputs_cons {vEnv : DagEnv} {axis : Nat} {outDims d : TensorDims}
    {v : ValueId} {vs : List ValueId} {ds : List TensorDims}
    {t : Tensor UInt16 d} {tsRest : List ((d : TensorDims) × Tensor UInt16 d)}
    (hAxis : axis = 2 ∨ axis = 3) (hDC : d.c = outDims.c)
    (hDW2 : axis = 2 → d.w = outDims.w) (hDH3 : axis = 3 → d.h = outDims.h)
    (htLu : lookupDagVal vEnv v = some ⟨d, t⟩)
    (hTsRest : lookupDagHwConcatInputs vEnv axis outDims vs ds = some tsRest) :
    lookupDagHwConcatInputs vEnv axis outDims (v :: vs) (d :: ds) = some (⟨d, t⟩ :: tsRest) := by
  unfold lookupDagHwConcatInputs; rw [htLu, hTsRest]; dsimp only
  rcases hAxis with rfl | rfl
  · exact dite_eq_left_of_eq_true (eq_true ⟨rfl, hDC, by simpa only [↓reduceIte] using hDW2 rfl⟩)
  · exact dite_eq_left_of_eq_true (eq_true ⟨rfl, hDC, by simpa only [eq_false bd_three_ne_two, ↓reduceIte] using hDH3 rfl⟩)

theorem neNorm_evalHwConcatPixel_cons {axis : Nat} {outDims d : TensorDims}
    {t : Tensor UInt16 d} {ts : List ((d : TensorDims) × Tensor UInt16 d)}
    (hAxis : axis = 2 ∨ axis = 3) (hDC : d.c = outDims.c)
    (hDW2 : axis = 2 → d.w = outDims.w) (hDH3 : axis = 3 → d.h = outDims.h)
    (hNormT : TensorNormed d t)
    (hNormR : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w) (coord : Nat),
      neNorm (evalHwConcatPixel axis outDims ts ch r col coord) = evalHwConcatPixel axis outDims ts ch r col coord)
    (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w) (coord : Nat) :
    neNorm (evalHwConcatPixel axis outDims (⟨d, t⟩ :: ts) ch r col coord) =
    evalHwConcatPixel axis outDims (⟨d, t⟩ :: ts) ch r col coord := by
  rw [evalHwConcatPixel_cons_step hAxis hDC hDW2 hDH3]
  rcases hAxis with rfl | rfl
  · simp only [↓reduceDIte]; by_cases hlt : coord < d.h <;> simp only [hlt, ↓reduceDIte]
    · exact hNormT _ _ _
    · exact hNormR ch r col _
  · simp only [eq_false bd_three_ne_two, ↓reduceDIte]; by_cases hlt : coord < d.w <;> simp only [hlt, ↓reduceDIte]
    · exact hNormT _ _ _
    · exact hNormR ch r col _

private theorem hwConcat_slice_outside_earlier
    {outDims d : TensorDims} {axis dstBase axOff ch' r' col' : Nat} {dst : MemRegion}
    (hAxis : axis = 2 ∨ axis = 3) (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hDPos : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w) (hDC : d.c = outDims.c)
    (hAx2 : axis = 2 → d.w = outDims.w ∧ axOff + d.h ≤ outDims.h)
    (hAx3 : axis = 3 → d.h = outDims.h ∧ axOff % 32 = 0 ∧ axOff + d.w ≤ outDims.w)
    (hBase64 : dstBase % 64 = 0)
    (hSingStr : (d.h = 1 → dst.port.rowStride = alignUp (2 * d.w) 64) ∧
      (d.c = 1 → dst.port.chanStride = d.h * dst.port.rowStride))
    (hDstEq : memRegionEquiv d dst ⟨dst.target, ⟨.chw, dstBase + (if axis == 2 then axOff * surfRow outDims else 2 * axOff),
      surfPlane outDims, surfRow outDims⟩⟩ = true)
    (hCh' : ch' < outDims.c) (hR' : r' < outDims.h) (hCol' : col' < outDims.w)
    (hEarlier : (if axis = 2 then r' else col') < axOff) :
    let b := (MemPort.mk .chw dstBase (surfPlane outDims) (surfRow outDims)).offset ch' r' col'
    b % 2 = 0 ∧ dst.port.coordOf d.c d.h d.w b = none ∧
    dst.port.inWrittenRow d.c d.h d.w (dst.port.extent d.c d.h d.w) b = false := by
  intro b
  rcases memRegionEquiv_elim hDstEq with ⟨_, hDstLay, hDstBase, hDstRowOr, hDstChanOr⟩
  dsimp only at hDstLay hDstBase hDstRowOr hDstChanOr
  have hRowGe : 2 * outDims.w ≤ surfRow outDims := alignUp64_ge _
  have hColLt : 2 * col' < surfRow outDims := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hCol' Nat.two_pos) hRowGe
  refine ⟨add_mod_zero_of_both (add_mod_zero_of_both (add_mod_zero_of_both (mod_eq_zero_of_dvd_mod (d := 64) rfl hBase64)
    (mul_mod_zero_of_right (surfPlane_dvd_2 outDims))) (mul_mod_zero_of_right (surfRow_dvd_2 outDims))) (Nat.mul_mod_right 2 col'), ?_⟩
  have hOfLtBase : b < dst.port.base → dst.port.coordOf d.c d.h d.w b = none ∧
      dst.port.inWrittenRow d.c d.h d.w (dst.port.extent d.c d.h d.w) b = false := fun hlt =>
    ⟨by unfold MemPort.coordOf; simp only [hlt, ↓reduceIte],
     by unfold MemPort.inWrittenRow; rw [hDstLay]; simp only [hlt, decide_true, Bool.true_or, ↓reduceIte]⟩
  have hOfYGe : ¬(b < dst.port.base) → d.h ≤ (b - dst.port.base) % dst.port.chanStride / dst.port.rowStride →
      dst.port.coordOf d.c d.h d.w b = none ∧
      dst.port.inWrittenRow d.c d.h d.w (dst.port.extent d.c d.h d.w) b = false := fun hGeB hYGe => by
    have hNotY := Nat.not_lt.mpr hYGe
    refine ⟨by unfold MemPort.coordOf; rw [hDstLay]; simp only [hGeB, ↓reduceIte, hNotY, false_and, and_false], ?_⟩
    unfold MemPort.inWrittenRow; rw [hDstLay]; dsimp only
    by_cases hExt : b ≥ dst.port.base + dst.port.extent d.c d.h d.w
    · simp only [hExt, decide_true, Bool.or_true, ↓reduceIte]
    · simp only [decide_eq_false hGeB, decide_eq_false hExt, Bool.false_or, Bool.false_eq_true, ↓reduceIte, decide_eq_false hNotY, Bool.and_false, Bool.false_and]
  have hOfXbGe : ¬(b < dst.port.base) → alignUp (2 * d.w) 64 ≤ (b - dst.port.base) % dst.port.chanStride % dst.port.rowStride →
      dst.port.coordOf d.c d.h d.w b = none ∧
      dst.port.inWrittenRow d.c d.h d.w (dst.port.extent d.c d.h d.w) b = false := fun hGeB hXbGe => by
    have hNotX : ¬((b - dst.port.base) % dst.port.chanStride % dst.port.rowStride / 2 < d.w) :=
      Nat.not_lt.mpr ((Nat.le_div_iff_mul_le Nat.two_pos).mpr (by rw [Nat.mul_comm]; exact Nat.le_trans (alignUp64_ge _) hXbGe))
    refine ⟨by unfold MemPort.coordOf; rw [hDstLay]; simp only [hGeB, ↓reduceIte, hNotX, and_false], ?_⟩
    unfold MemPort.inWrittenRow; rw [hDstLay]; dsimp only
    by_cases hExt : b ≥ dst.port.base + dst.port.extent d.c d.h d.w
    · simp only [hExt, decide_true, Bool.or_true, ↓reduceIte]
    · simp only [decide_eq_false hGeB, decide_eq_false hExt, Bool.false_or, Bool.false_eq_true, ↓reduceIte, decide_eq_false (Nat.not_lt.mpr hXbGe), Bool.and_false]
  rcases hAxis with rfl | rfl
  · rcases hAx2 rfl with ⟨hDW, hAxBound⟩
    have hrLt : r' < axOff := by simpa only [↓reduceIte] using hEarlier
    have hBaseEq : dst.port.base = dstBase + axOff * surfRow outDims := by simpa only [beq_self_eq_true, ↓reduceIte] using hDstBase
    by_cases hCh0 : ch' = 0
    · apply hOfLtBase; rw [hBaseEq]; dsimp only [b, MemPort.offset]; rw [hCh0, Nat.zero_mul, Nat.add_zero, Nat.add_assoc]
      exact Nat.add_lt_add_left (mul_add_lt_mul hrLt hColLt) dstBase
    · have hChPos := Nat.pos_of_ne_zero hCh0
      have hChanEq := hDstChanOr.resolve_left (fun hc1 => hCh0 (Nat.lt_one_iff.mp (hc1 ▸ hDC.symm ▸ hCh')))
      have hRowEq := hDstRowOr.elim (fun hh1 => by rw [hSingStr.1 hh1, hDW]; rfl) id
      have hChMul : ch' * surfPlane outDims = (ch' - 1) * surfPlane outDims + outDims.h * surfRow outDims := (pred_mul_add hChPos).symm
      have hAxLeOutH := Nat.le_trans (Nat.le_add_right axOff d.h) hAxBound
      have hBDecomp : b = (dstBase + axOff * surfRow outDims) +
          ((ch' - 1) * surfPlane outDims + ((outDims.h + r' - axOff) * surfRow outDims + 2 * col')) := by
        have hmul : axOff * surfRow outDims + (outDims.h + r' - axOff) * surfRow outDims =
            outDims.h * surfRow outDims + r' * surfRow outDims := by
          rw [← Nat.add_mul, Nat.add_sub_cancel' (Nat.le_trans hAxLeOutH (Nat.le_add_right _ _)), Nat.add_mul]
        dsimp only [b, MemPort.offset]; rw [hChMul]
        simp only [Nat.add_assoc, ← hmul]; rw [Nat.add_left_comm (axOff * surfRow outDims) ((ch' - 1) * surfPlane outDims)]
      apply hOfYGe (Nat.not_lt.mpr (by rw [hBaseEq, hBDecomp]; exact Nat.le_add_right _ _))
      rw [hBaseEq, hChanEq, hRowEq, hBDecomp, Nat.add_sub_cancel_left]
      have hRowLt := Nat.sub_lt_left_of_lt_add (Nat.le_trans hAxLeOutH (Nat.le_add_right _ _))
        (by rw [Nat.add_comm]; exact Nat.add_lt_add_right hrLt outDims.h)
      have hRemLt : (outDims.h + r' - axOff) * surfRow outDims + 2 * col' < surfPlane outDims := mul_add_lt_mul hRowLt hColLt
      rw [(div_mod_linear (a := ch' - 1) hRemLt).2, (div_mod_linear (a := outDims.h + r' - axOff) hColLt).1]
      exact Nat.le_sub_of_add_le (Nat.le_trans (Nat.add_comm d.h axOff ▸ hAxBound) (Nat.le_add_right _ _))
  · rcases hAx3 rfl with ⟨hDH, hAxMod, hAxBound⟩
    have hcolLt : col' < axOff := by simpa only [eq_false bd_three_ne_two, ↓reduceIte] using hEarlier
    have hBaseEq : dst.port.base = dstBase + 2 * axOff := by simpa only [three_beq_two, Bool.false_eq_true, ↓reduceIte] using hDstBase
    have h2AxMod64 : (2 * axOff) % 64 = 0 := by
      have hdm := Nat.div_add_mod axOff 32; rw [hAxMod, Nat.add_zero] at hdm
      rw [← hdm, ← Nat.mul_assoc]; exact Nat.mul_mod_right 64 _
    have h2AxLeRow := Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.le_add_right axOff d.w) hAxBound)) hRowGe
    let xb := surfRow outDims - 2 * axOff + 2 * col'
    have hXbGe : alignUp (2 * d.w) 64 ≤ xb := Nat.le_trans (alignUp64_le_of_le_dvd
      (Nat.le_sub_of_add_le (by rw [← Nat.mul_add, Nat.add_comm d.w axOff]; exact Nat.le_trans (Nat.mul_le_mul_left 2 hAxBound) hRowGe))
      (sub_dvd_64_of_both (surfRow_dvd_64 outDims) h2AxMod64 h2AxLeRow)) (Nat.le_add_right _ _)
    have h2AxXb : 2 * axOff + xb = surfRow outDims + 2 * col' := by dsimp only [xb]; rw [← Nat.add_assoc, Nat.add_sub_cancel' h2AxLeRow]
    have hXbLt : xb < surfRow outDims := Nat.lt_of_add_lt_add_left (n := 2 * axOff)
      (by rw [h2AxXb, Nat.add_comm (2 * axOff)]; exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hcolLt Nat.two_pos) _)
    by_cases hBoth0 : ch' = 0 ∧ r' = 0
    · apply hOfLtBase; rw [hBaseEq]; dsimp only [b, MemPort.offset]; rw [hBoth0.1, hBoth0.2]
      simp only [Nat.zero_mul, Nat.add_zero]; exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hcolLt Nat.two_pos) dstBase
    · by_cases hrPos : 0 < r'
      · have hRowEq := hDstRowOr.resolve_left (fun hh1 => Nat.ne_of_gt hrPos (Nat.lt_one_iff.mp (by rw [← hDH, hh1] at hR'; exact hR')))
        have hChanEq := hDstChanOr.elim (fun hc1 => by rw [hSingStr.2 hc1, hDH, hRowEq]; rfl) id
        have hBDecomp : b = (dstBase + 2 * axOff) + (ch' * surfPlane outDims + ((r' - 1) * surfRow outDims + xb)) := by
          dsimp only [b, MemPort.offset]; rw [(pred_mul_add (s := surfRow outDims) hrPos).symm]
          simp only [Nat.add_assoc, ← h2AxXb]
          rw [Nat.add_left_comm ((r' - 1) * surfRow outDims) (2 * axOff), Nat.add_left_comm (ch' * surfPlane outDims) (2 * axOff), ← Nat.add_assoc]
        apply hOfXbGe (Nat.not_lt.mpr (by rw [hBaseEq, hBDecomp]; exact Nat.le_add_right _ _))
        rw [hBaseEq, hChanEq, hRowEq, hBDecomp, Nat.add_sub_cancel_left]
        have hRemLt : (r' - 1) * surfRow outDims + xb < surfPlane outDims :=
          mul_add_lt_mul (Nat.lt_of_lt_of_le (Nat.sub_lt hrPos Nat.zero_lt_one) (Nat.le_of_lt hR')) hXbLt
        rw [(div_mod_linear (a := ch') hRemLt).2, (div_mod_linear (a := r' - 1) hXbLt).2]; exact hXbGe
      · have hr0 := Nat.eq_zero_of_not_pos hrPos
        have hChPos := Nat.pos_of_ne_zero (fun hc0 => hBoth0 ⟨hc0, hr0⟩)
        have hChanEq := hDstChanOr.resolve_left (fun hc1 => Nat.ne_of_gt hChPos (Nat.lt_one_iff.mp (hc1 ▸ hDC.symm ▸ hCh')))
        have hChMul : ch' * surfPlane outDims = (ch' - 1) * surfPlane outDims + ((outDims.h - 1) * surfRow outDims + surfRow outDims) := by
          rw [← pred_mul_add hChPos]; unfold surfPlane; rw [← pred_mul_add hOutPos.2.1]
        have hBDecomp : b = (dstBase + 2 * axOff) + ((ch' - 1) * surfPlane outDims + ((outDims.h - 1) * surfRow outDims + xb)) := by
          dsimp only [b, MemPort.offset]; rw [hr0, Nat.zero_mul, Nat.add_zero, hChMul]
          simp only [Nat.add_assoc, ← h2AxXb]
          rw [Nat.add_left_comm ((outDims.h - 1) * surfRow outDims) (2 * axOff), Nat.add_left_comm ((ch' - 1) * surfPlane outDims) (2 * axOff), ← Nat.add_assoc]
        have hGeB : ¬(b < dst.port.base) := Nat.not_lt.mpr (by rw [hBaseEq, hBDecomp]; exact Nat.le_add_right _ _)
        have hRemLt : (outDims.h - 1) * surfRow outDims + xb < surfPlane outDims :=
          mul_add_lt_mul (Nat.sub_lt hOutPos.2.1 Nat.zero_lt_one) hXbLt
        have hmC := (div_mod_linear (a := ch' - 1) hRemLt).2
        by_cases hH1 : d.h = 1
        · apply hOfYGe hGeB; rw [hBaseEq, hChanEq, hBDecomp, Nat.add_sub_cancel_left, hmC, hSingStr.1 hH1, ← hDH, hH1, Nat.sub_self, Nat.zero_mul, Nat.zero_add]
          exact (Nat.le_div_iff_mul_le (Nat.lt_of_lt_of_le (Nat.mul_pos Nat.two_pos hDPos.2.2) (alignUp64_ge _))).mpr (by rw [Nat.one_mul]; exact hXbGe)
        · apply hOfXbGe hGeB
          rw [hBaseEq, hChanEq, hDstRowOr.resolve_left hH1, hBDecomp, Nat.add_sub_cancel_left, hmC, (div_mod_linear (a := outDims.h - 1) hXbLt).2]
          exact hXbGe

@[expose]
def MatHwConcatPost (hwx : ByteArray) (info : HwxInfo) (out0 : ValidatedSurface)
    (totalTasks : Nat) (vEnv : DagEnv) (loc : LiveLocMap) (outDims : TensorDims) (axis : Nat)
    (dstTgt : MemTarget) (dstBase : Nat) (inIds : List ValueId) (inDims : List TensorDims)
    (taskId axOff nextTaskId : Nat) (tasks restTasks : List DecodedTask) (st : ProgState)
    (prevVal : Fin outDims.c → Fin outDims.h → Fin outDims.w → UInt16) : Prop :=
  ∃ (ts : List ((d : TensorDims) × Tensor UInt16 d)) (tsConsumed : List DecodedTask)
    (stFinal : ProgState) (bufF : Surface UInt16),
    lookupDagHwConcatInputs vEnv axis outDims inIds inDims = some ts ∧
    tasks = tsConsumed ++ restTasks ∧ nextTaskId = taskId + tsConsumed.length ∧
    Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
    LiveStateMatch out0 vEnv loc stFinal ∧ stFinal.readBuf dstTgt = .ok bufF ∧
    (∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      (if axis = 2 then r.val else col.val) < axOff →
      bufF.getD ((MemPort.mk .chw dstBase (surfPlane outDims) (surfRow outDims)).offset ch.val r.val col.val / 2) none =
        some (prevVal ch r col)) ∧
    (∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      axOff ≤ (if axis = 2 then r.val else col.val) →
      (if axis = 2 then r.val else col.val) < axOff + hwConcatSumAxis axis inDims →
      bufF.getD ((MemPort.mk .chw dstBase (surfPlane outDims) (surfRow outDims)).offset ch.val r.val col.val / 2) none =
        some (evalHwConcatPixel axis outDims ts ch r col ((if axis = 2 then r.val else col.val) - axOff))) ∧
    (∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w) (coord : Nat),
      neNorm (evalHwConcatPixel axis outDims ts ch r col coord) = evalHwConcatPixel axis outDims ts ch r col coord) ∧
    stFinal.inputs = st.inputs ∧ ((∀ a sp, dstTgt ≠ .outputSurf a sp) → stFinal.outputs = st.outputs)

private theorem hwConcat_off_r (dstBase axOff ch r col : Nat) (d : TensorDims) (hge : axOff ≤ r) :
    (MemPort.mk .chw dstBase (surfPlane d) (surfRow d)).offset ch r col =
    (MemPort.mk .chw (dstBase + axOff * surfRow d) (surfPlane d) (surfRow d)).offset ch (r - axOff) col := by
  simp only [MemPort.offset, Nat.add_assoc]
  rw [Nat.add_left_comm (axOff * surfRow d) (ch * surfPlane d),
      ← Nat.add_assoc (axOff * surfRow d), ← Nat.add_mul, Nat.add_sub_cancel' hge]

private theorem hwConcat_off_col (dstBase axOff ch r col : Nat) (d : TensorDims) (hge : axOff ≤ col) :
    (MemPort.mk .chw dstBase (surfPlane d) (surfRow d)).offset ch r col =
    (MemPort.mk .chw (dstBase + 2 * axOff) (surfPlane d) (surfRow d)).offset ch r (col - axOff) := by
  simp only [MemPort.offset, Nat.add_assoc]
  rw [Nat.add_left_comm (2 * axOff) (ch * surfPlane d),
      Nat.add_left_comm (2 * axOff) (r * surfRow d), ← Nat.mul_add, Nat.add_sub_cancel' hge]

theorem checkZeroCopyWConcatSlices_sound
    {out0 : ValidatedSurface} {vEnv : DagEnv} {loc : LiveLocMap} {st : ProgState}
    {outDims : TensorDims} {parentTgt : MemTarget} {parentBase taskId : Nat}
    {buf : Surface UInt16}
    (hInv : LiveStateMatch out0 vEnv loc st)
    (hRead : st.readBuf parentTgt = .ok buf) :
    ∀ {inIds : List ValueId} {inDims : List TensorDims} {wOff : Nat}
      {allNorm : Bool},
      inIds.length = inDims.length →
      (∀ d ∈ inDims, 0 < d.c ∧ 0 < d.h ∧ 0 < d.w ∧ d.c = outDims.c ∧ d.h = outDims.h) →
      checkZeroCopyWConcatSlices loc outDims parentTgt parentBase taskId wOff inIds inDims = .ok allNorm →
      ∃ ts, lookupDagHwConcatInputs vEnv 3 outDims inIds inDims = some ts ∧
        (∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
          wOff ≤ col.val → col.val < wOff + hwConcatSumAxis 3 inDims →
          let parentPort : MemPort :=
            { layout := .chw, base := parentBase, chanStride := surfPlane outDims, rowStride := surfRow outDims }
          buf.getD (parentPort.offset ch.val r.val col.val / 2) none =
            some (evalHwConcatPixel 3 outDims ts ch r col (col.val - wOff)) ∧
          (allNorm = true → neNorm (evalHwConcatPixel 3 outDims ts ch r col (col.val - wOff)) =
            evalHwConcatPixel 3 outDims ts ch r col (col.val - wOff))) := by
  intro inIds; induction inIds with
  | nil =>
    intro inDims wOff allNorm hlen _ hVal; cases inDims with
    | cons _ _ => cases hlen | nil =>
      cases hVal; exact ⟨[], rfl, fun _ _ _ hGe hLt => absurd (Nat.lt_of_le_of_lt hGe hLt) (by simp [hwConcatSumAxis])⟩
  | cons v vs ih =>
    intro inDims wOff allNorm hlen hAllD hVal; cases inDims with | nil => cases hlen | cons d ds =>
    unfold checkZeroCopyWConcatSlices at hVal; dsimp only at hVal
    refine ebindLive hInv hVal fun reg normed _ _ t htLookup hRegM hRegN hV2 =>
      eguard hV2 fun hRegEq hV3 => bd_ebind hV3 fun restNorm hRestVal hPure => ?_; cases hPure; clear hVal hV2 hV3
    rcases hAllD d (List.mem_cons_self ..) with ⟨_, _, _, hDC, hDH⟩
    obtain ⟨tsRest, hTsRest, hRestElems⟩ := ih (Nat.succ.inj hlen) (fun x hx => hAllD x (List.mem_cons_of_mem _ hx)) hRestVal
    rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hRegEq) hRegM with ⟨buf', hRead', hElem'⟩
    have hBufEq := ok_eq_of_eq_ok hRead' hRead; subst hBufEq
    have hTsCons := lookupDagHwConcatInputs_cons (Or.inr rfl) hDC (fun h => absurd h bd_three_ne_two) (fun _ => hDH) htLookup hTsRest
    refine ⟨⟨d, t⟩ :: tsRest, hTsCons, fun ch r col hGe hLt => ?_⟩
    have hSum : hwConcatSumAxis 3 (d :: ds) = d.w + hwConcatSumAxis 3 ds := by
      simp only [hwConcatSumAxis, three_beq_two, Bool.false_eq_true, ↓reduceIte]
    rw [hSum] at hLt
    rw [evalHwConcatPixel_cons_step (Or.inr rfl) hDC (fun h => absurd h bd_three_ne_two) (fun _ => hDH)]
    simp only [eq_false bd_three_ne_two, ↓reduceDIte]
    by_cases hInD : col.val - wOff < d.w
    · simp only [hInD, ↓reduceDIte]
      rw [hwConcat_off_col parentBase wOff ch.val r.val col.val outDims hGe]
      exact ⟨hElem' ⟨ch.val, hDC.symm ▸ ch.isLt⟩ ⟨r.val, hDH.symm ▸ r.isLt⟩ ⟨col.val - wOff, hInD⟩,
        fun hAN => hRegN (Bool.and_eq_true .. |>.mp hAN).1 _ _ _⟩
    · have hGeNext : wOff + d.w ≤ col.val := by omega
      simp only [hInD, ↓reduceDIte]
      rw [Nat.sub_sub]
      rcases hRestElems ch r col hGeNext (by omega) with ⟨hE, hN⟩
      exact ⟨hE, fun hAN => hN (Bool.and_eq_true .. |>.mp hAN).2⟩

theorem validateDagMatHwConcatRest_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks : Nat}
    {vEnv : DagEnv} {loc : LiveLocMap} {outDims : TensorDims} {axis : Nat}
    {dstTgt : MemTarget} {dstBase : Nat}
    (hAxis : axis = 2 ∨ axis = 3) (hNotL2 : dstTgt ≠ .l2)
    (hBase64 : dstBase % 64 = 0) (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) :
    ∀ {inIds : List ValueId} {inDims : List TensorDims} {taskId axOff nextTaskId : Nat}
      {tasks restTasks : List DecodedTask} {st : ProgState}
      {buf0 : Surface UInt16} {prevVal : Fin outDims.c → Fin outDims.h → Fin outDims.w → UInt16},
      inIds.length = inDims.length →
      (∀ d ∈ inDims, 0 < d.c ∧ 0 < d.h ∧ 0 < d.w ∧ d.c = outDims.c ∧
        (axis = 2 → d.w = outDims.w) ∧ (axis = 3 → d.h = outDims.h)) →
      axOff + hwConcatSumAxis axis inDims ≤ (if axis = 2 then outDims.h else outDims.w) →
      (axis = 3 → wConcatPrefixAligned axOff inDims = true) →
      LiveStateMatch out0 vEnv loc st → st.readBuf dstTgt = .ok buf0 →
      (∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        (if axis = 2 then r.val else col.val) < axOff →
        buf0.getD ((MemPort.mk .chw dstBase (surfPlane outDims) (surfRow outDims)).offset ch.val r.val col.val / 2) none =
          some (prevVal ch r col)) →
      validateDagMatHwConcatRest info out0 loc outDims axis dstTgt dstBase taskId axOff inIds inDims tasks =
        .ok (nextTaskId, restTasks) →
      MatHwConcatPost hwx info out0 totalTasks vEnv loc outDims axis dstTgt dstBase
        inIds inDims taskId axOff nextTaskId tasks restTasks st prevVal := by
  intro inIds
  induction inIds with
  | nil =>
    intro inDims taskId axOff nextTaskId tasks restTasks st buf0 prevVal hlen _ _ _ hInv hRead0 hPrev hVal
    cases inDims with
    | cons _ _ => cases hlen
    | nil =>
      cases hVal
      exact ⟨[], [], st, buf0, rfl, rfl, rfl, rfl, hInv, hRead0, hPrev,
        fun _ _ _ h1 h2 => absurd (Nat.lt_of_le_of_lt h1 (by simpa only [hwConcatSumAxis, Nat.add_zero] using h2)) (Nat.lt_irrefl _),
        fun _ _ _ _ => neNorm_zero, rfl, fun _ => rfl⟩
  | cons v vs ih =>
    intro inDims taskId axOff nextTaskId tasks restTasks st buf0 prevVal
      hlen hAllD hSumLe hWAlign hInv hRead0 hPrev hVal
    cases inDims with | nil => cases hlen | cons d ds =>
    cases tasks with | nil => cases hVal | cons task tasks =>
    unfold validateDagMatHwConcatRest at hVal; dsimp only at hVal
    refine ebindLive hInv hVal fun srcReg _ _ _ t htLookup hSrcM hSrcN hV2 =>
      eguard hV2 fun hNormOk hV3 => eguard hV3 fun hNodupB hV4 =>
      eguardKind hV4 fun hCls hV5 => ebindPair hV5 fun dst stages hViewCopy hV6 =>
      eguard hV6 fun hDstEq hV7 => ebindDisj hV7 fun hDisjAll hStageAll hRestVal => ?_
    clear hVal hV2 hV3 hV4 hV5 hV6 hV7
    rcases hAllD d (List.mem_cons_self ..) with ⟨hcD, hhD, hwD, hDC, hDW2, hDH3⟩
    obtain ⟨hDstV, hSingStr, st1, hStepNe, hOuts1, hDstM1, hOutPres1, hTgtPres1, hFrame1⟩ :=
      validateDagNeViewCopy_sound_exact ⟨hcD, hhD, hwD⟩ hInv.1 hSrcM hViewCopy
    rw [show (fun ch r col => neNorm (t ch r col)) = t from
      funext fun ch => funext fun r => funext fun col => hSrcN hNormOk ch r col] at hDstM1
    have hStep1 : Machine.stepTask hwx info totalTasks taskId task st = .ok st1 := by rw [stepTask_of_nodup hNodupB, hCls]; exact hStepNe
    have hDstTgtEq : dst.target = dstTgt := (memRegionEquiv_elim hDstEq).1
    rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hDstEq) hDstM1 with ⟨buf1, hRead1, hElem1⟩
    have hInv1 := liveStateMatch_frame hInv hOuts1 (fun _ h => h) hDisjAll hStageAll hFrame1
    have hAx2B : axis = 2 → d.w = outDims.w ∧ axOff + d.h ≤ outDims.h := fun h2 => by
      subst h2
      simp only [hwConcatSumAxis, beq_self_eq_true, ↓reduceIte] at hSumLe
      exact ⟨hDW2 rfl, Nat.le_trans (Nat.le_add_right _ _) (Nat.add_assoc axOff d.h _ ▸ hSumLe)⟩
    have hAx3B : axis = 3 → d.h = outDims.h ∧ axOff % 32 = 0 ∧ axOff + d.w ≤ outDims.w := fun h3 => by
      subst h3; have hWA := hWAlign rfl; unfold wConcatPrefixAligned at hWA; simp only [Bool.and_eq_true, beq_iff_eq] at hWA
      simp only [hwConcatSumAxis, three_beq_two, Bool.false_eq_true, eq_false bd_three_ne_two, ↓reduceIte] at hSumLe
      exact ⟨hDH3 rfl, hWA.1, Nat.le_trans (Nat.le_add_right _ _) (Nat.add_assoc axOff d.w _ ▸ hSumLe)⟩
    let step := if axis == 2 then d.h else d.w
    let nextPrev : Fin outDims.c → Fin outDims.h → Fin outDims.w → UInt16 := fun ch r col =>
      if (if axis = 2 then r.val else col.val) < axOff then prevVal ch r col
      else if h2 : axis = 2 then
        if hlt : r.val - axOff < d.h then t ⟨ch.val, hDC.symm ▸ ch.isLt⟩ ⟨r.val - axOff, hlt⟩ ⟨col.val, (hDW2 h2).symm ▸ col.isLt⟩ else 0x0000
      else
        if hlt : col.val - axOff < d.w then t ⟨ch.val, hDC.symm ▸ ch.isLt⟩ ⟨r.val, (hDH3 (hAxis.resolve_left h2)).symm ▸ r.isLt⟩ ⟨col.val - axOff, hlt⟩ else 0x0000
    have hNextPrev : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        (if axis = 2 then r.val else col.val) < axOff + step →
        buf1.getD ((MemPort.mk .chw dstBase (surfPlane outDims) (surfRow outDims)).offset ch.val r.val col.val / 2) none =
          some (nextPrev ch r col) := fun ch r col hLtStep => by
      by_cases hEar : (if axis = 2 then r.val else col.val) < axOff
      · simp only [nextPrev, hEar, ↓reduceIte]
        rcases hwConcat_slice_outside_earlier hAxis hOutPos ⟨hcD, hhD, hwD⟩ hDC
          hAx2B hAx3B hBase64 (hSingStr (hDstTgtEq.symm ▸ hNotL2)) (hDstTgtEq ▸ hDstEq) ch.isLt r.isLt col.isLt hEar with ⟨hbEv, hCoord, hRow⟩
        rw [hTgtPres1 buf0 buf1 (hDstTgtEq.symm ▸ hRead0) (hDstTgtEq.symm ▸ hRead1) (hDstTgtEq.symm ▸ hNotL2) _ hbEv hCoord hRow]
        exact hPrev ch r col hEar
      · simp only [nextPrev, hEar, ↓reduceIte]
        rcases hAxis with rfl | rfl
        · simp only [↓reduceDIte, step, beq_self_eq_true, ↓reduceIte] at hEar hLtStep ⊢
          have hge := Nat.le_of_not_lt hEar; have hlt := Nat.sub_lt_left_of_lt_add hge hLtStep
          simp only [hlt, ↓reduceDIte]; rw [hwConcat_off_r dstBase axOff ch.val r.val col.val outDims hge]
          exact hElem1 ⟨ch.val, hDC.symm ▸ ch.isLt⟩ ⟨r.val - axOff, hlt⟩ ⟨col.val, (hDW2 rfl).symm ▸ col.isLt⟩
        · simp only [eq_false bd_three_ne_two, ↓reduceDIte, step, three_beq_two, Bool.false_eq_true, ↓reduceIte] at hEar hLtStep ⊢
          have hge := Nat.le_of_not_lt hEar; have hlt := Nat.sub_lt_left_of_lt_add hge hLtStep
          simp only [hlt, ↓reduceDIte]; rw [hwConcat_off_col dstBase axOff ch.val r.val col.val outDims hge]
          exact hElem1 ⟨ch.val, hDC.symm ▸ ch.isLt⟩ ⟨r.val, (hDH3 rfl).symm ▸ r.isLt⟩ ⟨col.val - axOff, hlt⟩
    have hSumEq : axOff + hwConcatSumAxis axis (d :: ds) = axOff + step + hwConcatSumAxis axis ds := by
      rcases hAxis with rfl | rfl
      · simp only [hwConcatSumAxis, step, beq_self_eq_true, ↓reduceIte, Nat.add_assoc]
      · simp only [hwConcatSumAxis, step, three_beq_two, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc]
    have hWAlignRest : axis = 3 → wConcatPrefixAligned (axOff + step) ds = true := fun h3 => by
      subst h3; have hWA := hWAlign rfl; unfold wConcatPrefixAligned at hWA; simp only [Bool.and_eq_true] at hWA
      simpa only [step, three_beq_two, Bool.false_eq_true, ↓reduceIte] using hWA.2
    rcases ih (Nat.succ.inj hlen) (fun x hx => hAllD x (List.mem_cons_of_mem _ hx)) (hSumEq ▸ hSumLe) hWAlignRest hInv1 hRead1 hNextPrev hRestVal with
      ⟨tsRest, tsConsumedRest, stFinal, bufF, hTsRest, hTasksRest, hNextId, hRunRest, hInvF,
        hReadF, hPrevF, hRestF, hNormRest, hInF, hOutF⟩
    clear hViewCopy hDstV hSingStr hStepNe hOuts1 hDstM1 hTgtPres1 hFrame1 hElem1 hInv1 hNextPrev hRestVal hDisjAll hStageAll
    refine ⟨⟨d, t⟩ :: tsRest, task :: tsConsumedRest, stFinal, bufF,
      lookupDagHwConcatInputs_cons hAxis hDC hDW2 hDH3 htLookup hTsRest, by rw [hTasksRest]; rfl,
      by rw [hNextId, add_len_cons], by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]; exact hRunRest,
      hInvF, hReadF,
      fun ch r col hEar => by simpa only [nextPrev, hEar, ↓reduceIte] using hPrevF ch r col (Nat.lt_of_lt_of_le hEar (Nat.le_add_right _ _)),
      ?_, neNorm_evalHwConcatPixel_cons hAxis hDC hDW2 hDH3 (hSrcN hNormOk) hNormRest,
      hInF.trans hOutPres1.1, fun hNoOut => (hOutF hNoOut).trans (hOutPres1.2.1 (fun a sp => hDstTgtEq.symm ▸ hNoOut a sp))⟩
    intro ch r col hGe hLt; rw [evalHwConcatPixel_cons_step hAxis hDC hDW2 hDH3]
    by_cases hInCur : (if axis = 2 then r.val else col.val) < axOff + step
    · have h1 := hPrevF ch r col hInCur; have hNotEar := Nat.not_lt.mpr hGe
      rcases hAxis with rfl | rfl
      · simp only [↓reduceDIte, ↓reduceIte, step, beq_self_eq_true] at hGe hInCur hNotEar h1 ⊢
        simpa only [nextPrev, hNotEar, ↓reduceIte, ↓reduceDIte, Nat.sub_lt_left_of_lt_add hGe hInCur] using h1
      · simp only [eq_false bd_three_ne_two, ↓reduceDIte, step, three_beq_two, Bool.false_eq_true, ↓reduceIte] at hGe hInCur hNotEar h1 ⊢
        simpa only [nextPrev, hNotEar, eq_false bd_three_ne_two, ↓reduceIte, ↓reduceDIte, Nat.sub_lt_left_of_lt_add hGe hInCur] using h1
    · have h2 := hRestF ch r col (Nat.le_of_not_lt hInCur) (hSumEq ▸ hLt)
      rcases hAxis with rfl | rfl
      · simp only [↓reduceDIte, ↓reduceIte, step, beq_self_eq_true] at hGe hInCur h2 ⊢
        simpa only [Nat.not_lt.mpr (Nat.le_sub_of_add_le (Nat.add_comm d.h axOff ▸ Nat.le_of_not_lt hInCur)), ↓reduceDIte, Nat.sub_sub] using h2
      · simp only [eq_false bd_three_ne_two, ↓reduceDIte, step, three_beq_two, Bool.false_eq_true, ↓reduceIte] at hGe hInCur h2 ⊢
        simpa only [Nat.not_lt.mpr (Nat.le_sub_of_add_le (Nat.add_comm d.w axOff ▸ Nat.le_of_not_lt hInCur)), ↓reduceDIte, Nat.sub_sub] using h2

end Vane.Proofs
