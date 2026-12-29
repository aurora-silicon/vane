module
public import Vane.Proofs.BackendDag.Core.NeNorm
public import Vane.Proofs.BackendDag.View.Helpers

import Vane.Proofs.ProofHelpers
import Vane.Proofs.WordLayout
import all Vane.Backend.ValidateDag
import Vane.Proofs.MachinePortHelpers.Arith
import Vane.Proofs.MachinePortHelpers.NeView

public section

/-!
# BackendDag View — 4D DMA `NeViewDstPort` Geometry
-/

namespace Vane.Proofs

open Vane.Binary Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify Vane.Pe Vane.IR
open Vane.Backend.ValidatePe Vane.Backend.ValidateDag Vane.Spec Vane.Spec.Machine
open Vane.Proofs.MachinePortHelpers Vane.Proofs.ProofHelpers

-- ============================================================================
-- 1. General 4D DMA `NeViewDstPort` Geometry & Write Lemmas
-- ============================================================================

private theorem decodeNeViewDstPort_dma_props {info : HwxInfo} {ws : Array DecodedWrite}
    {batchN c h w : Nat} {transposeCW : Bool} {dst : NeViewDstPort}
    (hOk : decodeNeViewDstPort info ws batchN c h w transposeCW = .ok dst) (hDma : dst.isL2 = false) :
    let (outC, outW) := if transposeCW then (w, c) else (c, w)
    let (da, sa, db, sb, dc, sc) := dst.orderedAxes batchN outC h
    dst.base % 64 = 0 ∧ dst.hStride % 64 = 0 ∧ dst.cStride % 64 = 0 ∧ dst.nStride % 64 = 0 ∧
    dst.target ≠ .l2 ∧ (∀ a sp, dst.target ≠ .inputSurf a sp) ∧
    neViewAxisOrderOk (alignUp (2 * outW) 64) da sa db sb dc sc = true := by
  rcases decodeNeViewDstPort_props hOk with ⟨⟨hBase, hRest⟩, hNotIn⟩
  simp only [hDma, Bool.false_eq_true, ↓reduceIte] at hRest
  rcases hRest with ⟨hNotL2, hH, hC, hN, hAx⟩
  exact ⟨hBase, hH, hC, hN, hNotL2, hNotIn, hAx⟩

private theorem decodeAxis_encode {d s v rem bound : Nat}
    (hOk : d ≤ 1 ∨ bound ≤ s) (hv : v < d) (hrem : rem < bound) : decodeAxis d s (v * s + rem) = (v, rem) := by
  unfold decodeAxis; by_cases hd : d > 1
  · simp only [hd, ↓reduceIte]
    rcases div_mod_linear (a := v) (Nat.lt_of_lt_of_le hrem (hOk.resolve_left (Nat.not_le_of_gt hd))) with ⟨hdv, hmd⟩
    rw [hdv, hmd]
  · simp only [hd, ↓reduceIte, Nat.lt_one_iff.mp (Nat.lt_of_lt_of_le hv (Nat.not_lt.mp hd)), Nat.zero_mul, Nat.zero_add]

private theorem axis_bound_lt {d s v rem bound : Nat}
    (hOk : d ≤ 1 ∨ bound ≤ s) (hv : v < d) (hrem : rem < bound) :
    v * s + rem < (if d > 1 then d * s else bound) := by
  by_cases hd : d > 1
  · simp only [hd, ↓reduceIte]
    exact mul_add_lt_mul hv (Nat.lt_of_lt_of_le hrem (hOk.resolve_left (Nat.not_le_of_gt hd)))
  · simp only [hd, ↓reduceIte, Nat.lt_one_iff.mp (Nat.lt_of_lt_of_le hv (Nat.not_lt.mp hd)), Nat.zero_mul, Nat.zero_add]
    exact hrem

private theorem decode3Axes_encode {rowW da sa db sb dc sc va vb vc xb : Nat}
    (hAx : neViewAxisOrderOk rowW da sa db sb dc sc = true)
    (hva : va < da) (hvb : vb < db) (hvc : vc < dc) (hxb : xb < rowW) :
    decode3Axes da sa db sb dc sc (vc * sc + vb * sb + va * sa + xb) = (vc, vb, va, xb) := by
  unfold neViewAxisOrderOk at hAx; simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hAx
  rcases hAx with ⟨⟨hOkA, hOkB⟩, hOkC⟩
  have h1 := axis_bound_lt hOkA hva hxb; have h2 := axis_bound_lt hOkB hvb h1
  unfold decode3Axes
  rw [Nat.add_assoc (vc * sc + vb * sb), Nat.add_assoc (vc * sc), decodeAxis_encode hOkC hvc h2]
  dsimp only; rw [decodeAxis_encode hOkB hvb h1]; dsimp only; rw [decodeAxis_encode hOkA hva hxb]

private theorem orderedAxes_perm_elim {P : Prop} {dst : NeViewDstPort} {batchN outC h ni oc y : Nat}
    (hni : ni < batchN) (hoc : oc < outC) (hy : y < h)
    (cont : let (da, sa, db, sb, dc, sc) := dst.orderedAxes batchN outC h
      ∀ va vb vc, va < da → vb < db → vc < dc → dst.axisOrder.unpack vc vb va = (ni, oc, y) →
        ni * dst.nStride + oc * dst.cStride + y * dst.hStride = vc * sc + vb * sb + va * sa → P) : P := by
  rcases dst with ⟨_, _, nSt, cSt, hSt, _, ord⟩
  cases ord
  · exact cont y oc ni hy hoc hni rfl rfl
  · exact cont oc y ni hoc hy hni rfl (Nat.add_right_comm _ _ _)
  · exact cont y ni oc hy hni hoc rfl (congrArg (· + _) (Nat.add_comm _ _))
  · exact cont ni y oc hni hy hoc rfl (by rw [Nat.add_comm (ni * nSt), Nat.add_right_comm])
  · exact cont oc ni y hoc hni hy rfl (by rw [Nat.add_right_comm, Nat.add_comm (ni * nSt)])
  · exact cont ni oc y hni hoc hy rfl (by rw [Nat.add_comm (ni * nSt), Nat.add_right_comm, Nat.add_comm (oc * cSt)])

private theorem neViewDstPort_coordOf_offset_dma {dst : NeViewDstPort} {batchN outC h outW ni oc y ox : Nat}
    (hDma : dst.isL2 = false) (hBase : dst.base % 64 = 0)
    (hHSt : dst.hStride % 64 = 0) (hCSt : dst.cStride % 64 = 0) (hNSt : dst.nStride % 64 = 0)
    (hAx : let (da, sa, db, sb, dc, sc) := dst.orderedAxes batchN outC h
      neViewAxisOrderOk (alignUp (2 * outW) 64) da sa db sb dc sc = true)
    (hni : ni < batchN) (hoc : oc < outC) (hy : y < h) (hox : ox < outW) :
    dst.offset ni oc y ox % 2 = 0 ∧ dst.offset ni oc y ox + 1 < dst.base + dst.extent batchN outC h outW ∧
    dst.coordOf batchN outC h outW (dst.offset ni oc y ox) = some (ni, oc, y, ox) := by
  have hOffEv : dst.offset ni oc y ox % 2 = 0 := by
    unfold NeViewDstPort.offset
    exact add_mod_zero_of_both (add_mod_zero_of_both (add_mod_zero_of_both (add_mod_zero_of_both (mod2_of_mod64 hBase)
      (mul_mod_zero_of_right (mod2_of_mod64 hNSt))) (mul_mod_zero_of_right (mod2_of_mod64 hCSt)))
      (mul_mod_zero_of_right (mod2_of_mod64 hHSt))) (Nat.mul_mod_right 2 ox)
  have hOffLt : dst.offset ni oc y ox + 1 < dst.base + dst.extent batchN outC h outW := by
    unfold NeViewDstPort.offset NeViewDstPort.extent; simp only [hDma, Bool.false_eq_true, ↓reduceIte]
    have hS : ni * dst.nStride + oc * dst.cStride + y * dst.hStride + (2 * ox + 1) <
        2 * outW + (h - 1) * dst.hStride + (outC - 1) * dst.cStride + (batchN - 1) * dst.nStride := by
      have hC := Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right dst.nStride (Nat.le_sub_one_of_lt hni))
        (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right dst.cStride (Nat.le_sub_one_of_lt hoc))
          (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right dst.hStride (Nat.le_sub_one_of_lt hy)) (two_mul_add_one_lt hox)))
      rw [Nat.add_comm ((h - 1) * dst.hStride), Nat.add_comm ((outC - 1) * dst.cStride),
          Nat.add_comm ((batchN - 1) * dst.nStride)] at hC
      simpa only [Nat.add_assoc] using hC
    simpa only [Nat.add_assoc] using Nat.add_lt_add_left (Nat.lt_of_lt_of_le hS (alignUp64_ge _)) dst.base
  refine ⟨hOffEv, hOffLt, ?_⟩
  apply orderedAxes_perm_elim (dst := dst) hni hoc hy
  unfold NeViewDstPort.coordOf NeViewDstPort.offset
  have hAssoc : dst.base + ni * dst.nStride + oc * dst.cStride + y * dst.hStride + 2 * ox =
      dst.base + (ni * dst.nStride + oc * dst.cStride + y * dst.hStride + 2 * ox) := by simp only [Nat.add_assoc]
  rw [hAssoc, ite_eq_right (fun hlt => absurd hlt (Nat.not_lt_of_ge (Nat.le_add_right _ _))), Nat.add_sub_cancel_left]
  generalize dst.orderedAxes batchN outC h = ax at hAx ⊢; rcases ax with ⟨da, sa, db, sb, dc, sc⟩
  intro va vb vc hva hvb hvc hUnpack hSum
  dsimp only at hAx ⊢; rw [hSum, decode3Axes_encode hAx hva hvb hvc (Nat.lt_of_lt_of_le (mul2_lt_mul2 hox) (alignUp64_ge _))]
  simp only [hvc, hvb, hva, Nat.mul_mod_right, Nat.mul_div_right _ Nat.two_pos, hox, and_self, ↓reduceIte, hUnpack]

private theorem read_writeNeViewDstRegion_same (buf : Surface UInt16) {dst : NeViewDstPort}
    {batchN outC h outW ni oc y ox : Nat} (hDma : dst.isL2 = false) (hBase : dst.base % 64 = 0)
    (hHSt : dst.hStride % 64 = 0) (hCSt : dst.cStride % 64 = 0) (hNSt : dst.nStride % 64 = 0)
    (hAx : let (da, sa, db, sb, dc, sc) := dst.orderedAxes batchN outC h
      neViewAxisOrderOk (alignUp (2 * outW) 64) da sa db sb dc sc = true)
    (hni : ni < batchN) (hoc : oc < outC) (hy : y < h) (hox : ox < outW)
    (val : Nat → Nat → Nat → Nat → Option UInt16) :
    (writeNeViewDstRegion buf dst batchN outC h outW (dst.extent batchN outC h outW) val).getD
      (dst.offset ni oc y ox / 2) none = val ni oc y ox := by
  rcases neViewDstPort_coordOf_offset_dma hDma hBase hHSt hCSt hNSt hAx hni hoc hy hox with ⟨hEv, hLt, hCo⟩
  have hExtEv : (dst.base + dst.extent batchN outC h outW) % 2 = 0 :=
    add_mod_zero_of_both (mod2_of_mod64 hBase) (mod2_of_mod64 (by unfold NeViewDstPort.extent; simp only [hDma, Bool.false_eq_true, ↓reduceIte]; exact alignUp64_dvd _))
  have hIdxLt := Nat.lt_of_lt_of_le (div2_lt_of_lt_even hExtEv (Nat.lt_of_succ_lt hLt)) (Nat.le_max_right buf.size _)
  rw [Array.getD_eq_getD_getElem?]
  simp only [writeNeViewDstRegion, Array.getElem?_ofFn, hIdxLt, ↓reduceDIte, Option.getD_some, two_mul_div_two hEv, hCo]

private theorem read_writeNeViewDstRegion_disjoint (buf : Surface UInt16) {dst : NeViewDstPort} {batchN outC h outW b : Nat}
    (hDma : dst.isL2 = false) (hBase : dst.base % 64 = 0) (hNotL2 : dst.target ≠ .l2)
    (hHSt : dst.hStride % 64 = 0) (hCSt : dst.cStride % 64 = 0) (hNSt : dst.nStride % 64 = 0)
    (hAx : let (da, sa, db, sb, dc, sc) := dst.orderedAxes batchN outC h
      neViewAxisOrderOk (alignUp (2 * outW) 64) da sa db sb dc sc = true)
    (hbEv : b % 2 = 0) (hDisj : b < dst.base ∨ dst.base + dst.extent batchN outC h outW ≤ b)
    (val : Nat → Nat → Nat → Nat → Option UInt16) :
    (writeNeViewDstRegion buf dst batchN outC h outW (dst.extent batchN outC h outW) val).getD (b / 2) none = buf.getD (b / 2) none :=
  writeNeViewDstRegion_getD_outside buf
    ⟨hBase, by simp only [hDma, Bool.false_eq_true, ↓reduceIte]; exact ⟨hNotL2, hHSt, hCSt, hNSt, hAx⟩⟩
    (by rwa [two_mul_div_two hbEv]) val

private theorem canonChw_inWrittenRow_false_imp_disjoint {base : Nat} {d : TensorDims} {b : Nat}
    (hdPos : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w)
    (hRowF : (canonChwPort base d).inWrittenRow d.c d.h d.w ((canonChwPort base d).extent d.c d.h d.w) b = false) :
    b < base ∨ base + (canonChwPort base d).extent d.c d.h d.w ≤ b := by
  by_cases hlt : b < base; · exact Or.inl hlt
  · right; by_cases hGe : base + (canonChwPort base d).extent d.c d.h d.w ≤ b; · exact hGe
    · exfalso
      have hRowDvd : surfRow d % 64 = 0 := alignUp64_dvd _
      have hRowPos : 0 < surfRow d := Nat.lt_of_lt_of_le (Nat.mul_pos Nat.two_pos hdPos.2.2) (alignUp64_ge _)
      have hPlanePos : 0 < surfPlane d := Nat.mul_pos hdPos.2.1 hRowPos
      have hExtEq : (canonChwPort base d).extent d.c d.h d.w = d.c * surfPlane d := by
        unfold canonChwPort MemPort.extent; dsimp only
        have hM64 : ((d.h - 1) * surfRow d + (d.c - 1) * surfPlane d) % 64 = 0 :=
          add_mod_zero_of_both (mul_mod_zero_of_right hRowDvd) (mul_mod_zero_of_right (mul_mod_zero_of_right (a := d.h) hRowDvd))
        rw [Nat.add_assoc (2 * d.w), alignUp_add_dvd _ _ 64 hM64]
        change surfRow d + ((d.h - 1) * surfRow d + (d.c - 1) * (d.h * surfRow d)) = d.c * (d.h * surfRow d)
        rw [← Nat.add_assoc, add_pred_mul hdPos.2.1, add_pred_mul hdPos.1]
      have hjLt : b - base < d.c * surfPlane d := hExtEq ▸ Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hlt) (Nat.not_le.mp hGe)
      have hchLt : (b - base) / surfPlane d < d.c := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hyLt : (b - base) % surfPlane d / surfRow d < d.h :=
        Nat.div_lt_of_lt_mul (by have := Nat.mod_lt (b - base) hPlanePos; unfold surfPlane at this; rwa [Nat.mul_comm])
      have hxbLt : (b - base) % surfPlane d % surfRow d < alignUp (2 * d.w) 64 := Nat.mod_lt _ hRowPos
      unfold canonChwPort MemPort.inWrittenRow at hRowF
      simp only [hlt, hGe, hchLt, hyLt, hxbLt, decide_true, Bool.and_self] at hRowF; cases hRowF

private theorem view_singleton_out_any (out0 : ValidatedSurface) (y : Surface UInt16) :
    (#[(out0, y)] : Array (ValidatedSurface × Surface UInt16)).any
      (fun p => p.1.sect.addr == out0.sect.addr) = true := by
  rw [← Array.any_toList]
  exact List.any_eq_true.mpr ⟨(out0, y), List.mem_singleton_self _, beq_self_eq_true _⟩

private theorem writeNeViewBuf_step_canonChw
    {st : ProgState} {out0 : ValidatedSurface} {dst : NeViewDstPort} {batchN outC h outW : Nat} {outDims : TensorDims}
    (hOuts : ∃ y, st.outputs = #[(out0, y)]) (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hDma : dst.isL2 = false) (hBase : dst.base % 64 = 0)
    (hHSt : dst.hStride % 64 = 0) (hCSt : dst.cStride % 64 = 0) (hNSt : dst.nStride % 64 = 0)
    (hNotL2 : dst.target ≠ .l2) (hNotIn : ∀ a sp, dst.target ≠ .inputSurf a sp)
    (hOutMatch : (match dst.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true) = true)
    (hAx : let (da, sa, db, sb, dc, sc) := dst.orderedAxes batchN outC h
      neViewAxisOrderOk (alignUp (2 * outW) 64) da sa db sb dc sc = true)
    (hExtEq : dst.extent batchN outC h outW = (canonChwPort dst.base outDims).extent outDims.c outDims.h outDims.w)
    (outT : Tensor UInt16 outDims) (val : Nat → Nat → Nat → Nat → Option UInt16)
    (hMatch : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      ∃ ni oc y ox, ni < batchN ∧ oc < outC ∧ y < h ∧ ox < outW ∧
        dst.offset ni oc y ox = (canonChwPort dst.base outDims).offset ch.val r.val col.val ∧
        val ni oc y ox = some (outT ch r col)) :
    let dstReg : MemRegion := MemRegion.mk dst.target (canonChwPort dst.base outDims)
    RegionValid dstReg outDims ∧
    ∃ st', st.writeNeViewBuf dst batchN outC h outW val = .ok st' ∧ (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dstReg outDims outT ∧ OutputsPreservedOutside out0 dstReg outDims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dstReg outDims liveReg liveD = true → RegionMatches st' liveReg liveD liveT) := by
  intro dstReg
  have hr64 : surfRow outDims % 64 = 0 := alignUp64_dvd _
  have hDstV : RegionValid dstReg outDims :=
    ⟨hOutPos.1, hOutPos.2.1, hOutPos.2.2, ⟨hBase, hr64, mul_mod_zero_of_right hr64, alignUp64_ge _, Nat.le_refl _⟩⟩
  have hReadSame : ∀ buf (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      (writeNeViewDstRegion buf dst batchN outC h outW (dst.extent batchN outC h outW) val).getD
        (dstReg.port.offset ch.val r.val col.val / 2) none = some (outT ch r col) := fun buf ch r col => by
    obtain ⟨ni, oc, y, ox, hni, hoc, hy, hox, hOff, hVal⟩ := hMatch ch r col
    rw [← hOff, read_writeNeViewDstRegion_same buf hDma hBase hHSt hCSt hNSt hAx hni hoc hy hox val, hVal]
  have hReadLive : ∀ buf (liveReg : MemRegion) (liveD : TensorDims) (liveT : Tensor UInt16 liveD),
      RegionValid liveReg liveD →
      (∀ (ch : Fin liveD.c) (r : Fin liveD.h) (col : Fin liveD.w),
        buf.getD (liveReg.port.offset ch.val r.val col.val / 2) none = some (liveT ch r col)) →
      targetsAlias dst.target liveReg.target = true →
      regionDisjointFromWrite dstReg outDims liveReg liveD = true →
      ∀ (ch : Fin liveD.c) (r : Fin liveD.h) (col : Fin liveD.w),
        (writeNeViewDstRegion buf dst batchN outC h outW (dst.extent batchN outC h outW) val).getD
          (liveReg.port.offset ch.val r.val col.val / 2) none = some (liveT ch r col) := by
    intro buf liveReg liveD liveT hLiveV hLiveElem hAlias hDisj ch r col
    dsimp only [regionDisjointFromWrite, dstReg] at hDisj
    simp only [hAlias, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hDisj
    have hbEv := memPort_offset_even hLiveV.2.2.2 ch.val r.val col.val
    rcases memPort_offset_bounds hLiveV.2.2.2 ch.isLt r.isLt col.isLt with ⟨hbLo, hbHi⟩
    have hDisjB : liveReg.port.offset ch.val r.val col.val < dst.base ∨
        dst.base + dst.extent batchN outC h outW ≤ liveReg.port.offset ch.val r.val col.val := by
      change dst.base + _ ≤ _ ∨ _ ≤ dst.base at hDisj; rw [← hExtEq] at hDisj
      rcases hDisj with h1 | h2
      · exact Or.inr (Nat.le_trans h1 hbLo)
      · exact Or.inl (Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hbHi) h2)
    rw [read_writeNeViewDstRegion_disjoint buf hDma hBase hNotL2 hHSt hCSt hNSt hAx hbEv hDisjB val]; exact hLiveElem ch r col
  rcases hOuts with ⟨y0, hy0⟩
  refine ⟨hDstV, ?_⟩
  cases ht : dst.target with
  | inputSurf a sp => exact absurd ht (hNotIn a sp)
  | l2 => exact absurd ht hNotL2
  | outputSurf addr sp =>
    simp only [ht, beq_iff_eq] at hOutMatch; subst hOutMatch
    let y' := writeNeViewDstRegion y0 dst batchN outC h outW (dst.extent batchN outC h outW) val
    let st' : ProgState := { st with outputs := #[(out0, y')] }
    refine ⟨st', by
        unfold ProgState.writeNeViewBuf; rw [ht, hy0]; dsimp only
        rw [view_singleton_out_any out0 y0]; simp only [↓reduceIte, Array.map_singleton, beq_self_eq_true, st', y'],
      ⟨y', rfl⟩, ⟨y', by simp only [dstReg, ProgState.readBuf, ht, st', beq_self_eq_true, Array.find?_singleton, ↓reduceIte], hReadSame y0⟩,
      ⟨rfl, fun hne => absurd ht (hne _ _), fun y1 y2 hy1 hy2 b hbEv _ hRowF => by
        rw [hy0] at hy1; simp only [st', Array.mk.injEq, List.cons.injEq, Prod.mk.injEq] at hy1 hy2
        rw [← hy1.1.2, ← hy2.1.2]
        have hDisj0 := canonChw_inWrittenRow_false_imp_disjoint hOutPos hRowF; rw [← hExtEq] at hDisj0
        exact read_writeNeViewDstRegion_disjoint y0 hDma hBase hNotL2 hHSt hCSt hNSt hAx hbEv hDisj0 val⟩,
      fun liveReg liveD liveT hLiveV ⟨buf, hRead, hElem⟩ hDisj => ?_⟩
    cases hlt : liveReg.target with
    | inputSurf _ _ | l2 | scratch _ => exact ⟨buf, by simpa only [ProgState.readBuf, hlt, st'] using hRead, hElem⟩
    | outputSurf a2 sp2 =>
      by_cases ha : a2 = out0.sect.addr
      · subst ha; simp only [ProgState.readBuf, hlt, hy0, beq_self_eq_true, Array.find?_singleton, ↓reduceIte, Except.ok.injEq] at hRead; subst hRead
        exact ⟨y', by simp only [ProgState.readBuf, hlt, st', beq_self_eq_true, Array.find?_singleton, ↓reduceIte],
          hReadLive y0 liveReg liveD liveT hLiveV hElem (by rw [ht, hlt]; exact beq_self_eq_true _) hDisj⟩
      · simp only [ProgState.readBuf, hlt, hy0, Array.find?_singleton, beq_eq_false_iff_ne.mpr (Ne.symm ha)] at hRead; cases hRead
  | scratch scSz =>
    let sc' := writeNeViewDstRegion st.scratch dst batchN outC h outW (dst.extent batchN outC h outW) val
    let st' : ProgState := { st with scratch := sc' }
    refine ⟨st', by unfold ProgState.writeNeViewBuf; rw [ht], ⟨y0, hy0⟩,
      ⟨sc', by simp only [dstReg, ProgState.readBuf, ht, st'], hReadSame st.scratch⟩,
      ⟨rfl, fun _ => rfl, fun y1 y2 hy1 hy2 _ _ _ _ => by
        rw [hy0] at hy1; simp only [st', hy0, Array.mk.injEq, List.cons.injEq, Prod.mk.injEq] at hy1 hy2; rw [← hy1.1.2, ← hy2.1.2]⟩,
      fun liveReg liveD liveT hLiveV ⟨buf, hRead, hElem⟩ hDisj => by
        cases hlt : liveReg.target with
        | scratch _ => simp only [ProgState.readBuf, hlt, Except.ok.injEq] at hRead; subst hRead
                       exact ⟨sc', by simp only [ProgState.readBuf, hlt, st'], hReadLive st.scratch liveReg liveD liveT hLiveV hElem (by rw [ht, hlt]; rfl) hDisj⟩
        | _ => exact ⟨buf, by simpa only [ProgState.readBuf, hlt, st'] using hRead, hElem⟩⟩

/-- Shared final assembly for DMA `.neView` tasks writing canonical CHW `outDims`. -/
theorem neView_dma_step_sound
    {info : HwxInfo} {out0 : ValidatedSurface} {ws : Array DecodedWrite} {st : ProgState}
    {batchN c h w th : Nat} {ctrl : NeViewCtrl} {src : NeViewSrcPort} {dst : NeViewDstPort}
    {srcStage? dstStage? : Option L2Range} {srcBuf : Surface UInt16}
    {outDims : TensorDims} {outT : Tensor UInt16 outDims}
    (hOuts : ∃ y, st.outputs = #[(out0, y)]) (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hOutNorm : TensorNormed outDims outT)
    (hKnown : ws.find? (fun w => !neViewRegs.contains w.byteAddr) = none)
    (hDims : decodeNeViewDims ws = .ok (batchN, c, h, w)) (hTh : decodeTh ws h = .ok th)
    (hCtrl : decodeNeViewCtrl info.target ws c w = .ok ctrl) (hSrc2 : checkDisabledSrc2 ws = .ok ())
    (hDecSrc : decodeNeViewSrcPort info ws batchN c h w = .ok src)
    (hDecDst : decodeNeViewDstPort info ws batchN c h w ctrl.transposeCW = .ok dst)
    (hDstDma : dst.isL2 = false)
    (hOutMatch : (match dst.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true) = true)
    (hSrcDstDisj : checkNeViewSrcDstDisjoint src batchN c h w dst (if ctrl.transposeCW then w else c) (if ctrl.transposeCW then c else w) = .ok ())
    (hDecSrcSt : decodeNeViewSrcStage ws src c w th ctrl = .ok srcStage?)
    (hDecDstSt : decodeNeViewDstStage info.target ws dst c w th ctrl = .ok dstStage?)
    (hL2Ok : checkIntraTaskL2 (neViewL2Accesses src dst batchN c h w (if ctrl.transposeCW then w else c) (if ctrl.transposeCW then c else w) srcStage? dstStage?) = .ok ())
    (hReadSrc : st.readBuf src.target = .ok srcBuf)
    (hExtEq : dst.extent batchN (if ctrl.transposeCW then w else c) h (if ctrl.transposeCW then c else w) =
      (canonChwPort dst.base outDims).extent outDims.c outDims.h outDims.w)
    (hAllRead : ∀ ni < batchN, ∀ ch < c, ∀ y < h, ∀ x < w, (srcBuf.getD (src.offset ni ch y x / 2) none).isSome = true)
    (hMatch : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      ∃ ni oc y ox, ni < batchN ∧ oc < (if ctrl.transposeCW then w else c) ∧ y < h ∧
        ox < (if ctrl.transposeCW then c else w) ∧
        dst.offset ni oc y ox = (canonChwPort dst.base outDims).offset ch.val r.val col.val ∧
        (let (ic, ix) := if ctrl.transposeCW then (ox, oc) else (oc, ox)
         (srcBuf.getD (src.offset ni ic y ix / 2) none).map neNorm = some (outT ch r col))) :
    let dstReg := MemRegion.mk dst.target (canonChwPort dst.base outDims)
    let stages := srcStage?.toList ++ dstStage?.toList
    RegionValid dstReg outDims ∧ TensorNormed outDims outT ∧
    ∃ st', Machine.stepNeView info ws st = .ok st' ∧ (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dstReg outDims outT ∧ OutputsPreservedOutside out0 dstReg outDims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dstReg outDims liveReg liveD = true →
        (liveReg.target = .l2 → ∀ r ∈ stages,
          r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  have hDmaProps := decodeNeViewDstPort_dma_props hDecDst hDstDma
  simp only [ite_pair_eq ctrl.transposeCW w c c w] at hDmaProps
  rcases hDmaProps with ⟨hBase64, hH64, hC64, hN64, hNotL2, hNotIn, hAx⟩
  obtain ⟨hDstV, st', hWb, hOuts', hDstM, hOutPres, hFrame⟩ :=
    writeNeViewBuf_step_canonChw hOuts hOutPos hDstDma hBase64 hH64 hC64 hN64 hNotL2 hNotIn hOutMatch hAx hExtEq outT
      (fun ni oc y ox => let (ic, ix) := if ctrl.transposeCW then (ox, oc) else (oc, ox)
        (srcBuf.getD (src.offset ni ic y ix / 2) none).map neNorm) hMatch
  refine ⟨hDstV, hOutNorm, { st' with l2 := poisonRanges st'.l2 (srcStage?.toList ++ dstStage?.toList) },
    stepNeView_eq_ok hKnown hDims hTh hCtrl hSrc2 hDecSrc hDecDst hSrcDstDisj hDecSrcSt hDecDstSt hL2Ok hReadSrc hAllRead hWb,
    hOuts', regionMatches_poisonL2 hDstV hDstM (fun hL2 => absurd hL2 hNotL2), hOutPres,
    fun liveReg liveD liveT hLiveV hLiveM hDisj hStDisj =>
      regionMatches_poisonL2 hLiveV (hFrame liveReg liveD liveT hLiveV hLiveM hDisj) hStDisj⟩

private theorem decodeAxis_recombine (d s rem : Nat) :
    (decodeAxis d s rem).1 * s + (decodeAxis d s rem).2 = rem := by
  unfold decodeAxis
  by_cases hd : d > 1
  · simp only [hd, ↓reduceIte]; rw [Nat.mul_comm]; exact Nat.div_add_mod rem s
  · simp only [hd, ↓reduceIte, Nat.zero_mul, Nat.zero_add]

private theorem decode3Axes_recombine (da sa db sb dc sc j : Nat) :
    let t := decode3Axes da sa db sb dc sc j
    t.1 * sc + t.2.1 * sb + t.2.2.1 * sa + t.2.2.2 = j := by
  unfold decode3Axes; dsimp only
  have h3 := decodeAxis_recombine da sa (decodeAxis db sb (decodeAxis dc sc j).2).2
  have h2 := decodeAxis_recombine db sb (decodeAxis dc sc j).2
  have h1 := decodeAxis_recombine dc sc j
  omega

private theorem unpack_orderedAxes_sum (dst : NeViewDstPort) (batchN outC h vc vb va : Nat) :
    let (da, sa, db, sb, dc, sc) := dst.orderedAxes batchN outC h
    let (ni, oc, y) := dst.axisOrder.unpack vc vb va
    (vc < dc ∧ vb < db ∧ va < da → ni < batchN ∧ oc < outC ∧ y < h) ∧
    ni * dst.nStride + oc * dst.cStride + y * dst.hStride = vc * sc + vb * sb + va * sa := by
  rcases dst with ⟨_, _, nSt, cSt, hSt, _, ord⟩
  cases ord <;> dsimp only [NeViewDstPort.orderedAxes, NeViewAxisOrder.unpack] <;>
    exact ⟨fun ⟨h1, h2, h3⟩ => by exact ⟨by assumption, by assumption, by assumption⟩, by omega⟩

private theorem neView_written_elim {dst : NeViewDstPort} {batchN outC h outW b : Nat}
    (hDma : dst.isL2 = false)
    (hW : dst.coordOf batchN outC h outW b ≠ none ∨ dst.inWrittenRow batchN outC h outW b = true) :
    ∃ ni oc y xb, ni < batchN ∧ oc < outC ∧ y < h ∧ xb < alignUp (2 * outW) 64 ∧
      b = dst.base + ni * dst.nStride + oc * dst.cStride + y * dst.hStride + xb := by
  have hRec := decode3Axes_recombine
  have hGeo : ¬(b < dst.base) ∧
      let (da, sa, db, sb, dc, sc) := dst.orderedAxes batchN outC h
      let (vc, vb, va, xb) := decode3Axes da sa db sb dc sc (b - dst.base)
      vc < dc ∧ vb < db ∧ va < da ∧ xb < alignUp (2 * outW) 64 := by
    rcases hW with hCo | hRow
    · unfold NeViewDstPort.coordOf at hCo
      by_cases hlt : b < dst.base
      · simp only [hlt, ↓reduceIte, ne_eq, not_true_eq_false] at hCo
      · simp only [hlt, ↓reduceIte] at hCo
        generalize hAx : dst.orderedAxes batchN outC h = ax at hCo ⊢
        rcases ax with ⟨da, sa, db, sb, dc, sc⟩; dsimp only at hCo ⊢
        generalize hDec : decode3Axes da sa db sb dc sc (b - dst.base) = t at hCo ⊢
        rcases t with ⟨vc, vb, va, xb⟩; dsimp only at hCo ⊢
        by_cases hc : vc < dc ∧ vb < db ∧ va < da ∧ xb % 2 = 0 ∧ xb / 2 < outW
        · rcases hc with ⟨h1, h2, h3, h4, h5⟩
          exact ⟨hlt, h1, h2, h3, Nat.lt_of_lt_of_le (by omega) (alignUp64_ge _)⟩
        · simp only [hc, ↓reduceIte, ne_eq, not_true_eq_false] at hCo
    · unfold NeViewDstPort.inWrittenRow at hRow
      by_cases hlt : b < dst.base
      · simp only [hlt, ↓reduceIte, Bool.false_eq_true] at hRow
      · simp only [hlt, hDma, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hRow
        exact ⟨hlt, hRow.1.1.1, hRow.1.1.2, hRow.1.2, hRow.2⟩
  rcases hGeo with ⟨hNotLt, hG⟩
  generalize hAx : dst.orderedAxes batchN outC h = ax at hG
  rcases ax with ⟨da, sa, db, sb, dc, sc⟩; dsimp only at hG
  generalize hDec : decode3Axes da sa db sb dc sc (b - dst.base) = t at hG
  rcases t with ⟨vc, vb, va, xb⟩; dsimp only at hG
  have hSum := hRec da sa db sb dc sc (b - dst.base)
  rw [hDec] at hSum; dsimp only at hSum
  have hUnp := unpack_orderedAxes_sum dst batchN outC h vc vb va
  rw [hAx] at hUnp; dsimp only at hUnp
  rcases hU : dst.axisOrder.unpack vc vb va with ⟨ni, oc, y⟩
  rw [hU] at hUnp; dsimp only at hUnp
  rcases hUnp with ⟨hBnds, hEq⟩
  rcases hBnds ⟨hG.1, hG.2.1, hG.2.2.1⟩ with ⟨hni, hoc, hy⟩
  refine ⟨ni, oc, y, xb, hni, hoc, hy, hG.2.2.2, ?_⟩
  omega

private theorem read_writeNeViewDstRegion_unwritten (buf : Surface UInt16) {dst : NeViewDstPort}
    {batchN outC h outW ext b : Nat} (hbEv : b % 2 = 0)
    (hCo : dst.coordOf batchN outC h outW b = none)
    (hRow : dst.inWrittenRow batchN outC h outW b = false)
    (val : Nat → Nat → Nat → Nat → Option UInt16) :
    (writeNeViewDstRegion buf dst batchN outC h outW ext val).getD (b / 2) none = buf.getD (b / 2) none := by
  by_cases hLt : b / 2 < max buf.size ((dst.base + ext) / 2)
  · rw [Array.getD_eq_getD_getElem?]
    simp only [writeNeViewDstRegion, Array.getElem?_ofFn, hLt, ↓reduceDIte, Option.getD_some,
      two_mul_div_two hbEv, hCo, hRow, Bool.false_eq_true, ↓reduceIte]
  · have hGeBuf : buf.size ≤ b / 2 := Nat.le_trans (Nat.le_max_left _ _) (Nat.not_lt.mp hLt)
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?]
    simp only [writeNeViewDstRegion, Array.getElem?_ofFn, hLt, ↓reduceDIte, Array.getElem?_eq_none hGeBuf]

private theorem strided_cyclic_disjoint {R liveBase resBase kL rL kR rR liveW resW64 : Nat}
    (hrL : rL < liveW) (hrR : rR < resW64)
    (hCyc : if liveBase ≤ resBase then
        liveW ≤ (resBase - liveBase) % R ∧ (resBase - liveBase) % R + resW64 ≤ R
      else
        resW64 ≤ (liveBase - resBase) % R ∧ (liveBase - resBase) % R + liveW ≤ R)
    (hEq : liveBase + kL * R + rL = resBase + kR * R + rR) : False := by
  by_cases hLe : liveBase ≤ resBase
  · simp only [hLe, ↓reduceIte] at hCyc
    have hDiff : kL * R + rL = (resBase - liveBase) + kR * R + rR := by omega
    have hMod := congrArg (· % R) hDiff
    have hL : (kL * R + rL) % R = rL := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hR : ((resBase - liveBase) + kR * R + rR) % R = (resBase - liveBase) % R + rR := by
      rw [show (resBase - liveBase) + kR * R + rR = kR * R + ((resBase - liveBase) + rR) by omega,
        Nat.mul_add_mod_self_right, Nat.add_mod,
        Nat.mod_eq_of_lt (show rR < R by omega),
        Nat.mod_eq_of_lt (show (resBase - liveBase) % R + rR < R by omega)]
    rw [hL, hR] at hMod; omega
  · simp only [hLe, ↓reduceIte] at hCyc
    have hDiff : (liveBase - resBase) + kL * R + rL = kR * R + rR := by omega
    have hMod := congrArg (· % R) hDiff
    have hR : (kR * R + rR) % R = rR := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hL : ((liveBase - resBase) + kL * R + rL) % R = (liveBase - resBase) % R + rL := by
      rw [show (liveBase - resBase) + kL * R + rL = kL * R + ((liveBase - resBase) + rL) by omega,
        Nat.mul_add_mod_self_right, Nat.add_mod,
        Nat.mod_eq_of_lt (show rL < R by omega),
        Nat.mod_eq_of_lt (show (liveBase - resBase) % R + rL < R by omega)]
    rw [hL, hR] at hMod; omega

private theorem stridedChw_inWrittenRow_true {base outRowSt ch r xb : Nat} {d : TensorDims}
    (hRowGe : surfRow d ≤ outRowSt) (hRow64 : outRowSt % 64 = 0)
    (hch : ch < d.c) (hr : r < d.h) (hxb : xb < alignUp (2 * d.w) 64) :
    (stridedChwPort base d outRowSt).inWrittenRow d.c d.h d.w
      ((stridedChwPort base d outRowSt).extent d.c d.h d.w)
      (base + ch * (d.h * outRowSt) + r * outRowSt + xb) = true := by
  have hxbLtR : xb < outRowSt := Nat.lt_of_lt_of_le hxb hRowGe
  have hRowPlaneLt : r * outRowSt + xb < d.h * outRowSt := mul_add_lt_mul hr hxbLtR
  have hExt : (stridedChwPort base d outRowSt).extent d.c d.h d.w =
      alignUp (2 * d.w) 64 + ((d.h - 1) * outRowSt + (d.c - 1) * (d.h * outRowSt)) := by
    unfold stridedChwPort MemPort.extent; dsimp only
    have hM64 : ((d.h - 1) * outRowSt + (d.c - 1) * (d.h * outRowSt)) % 64 = 0 :=
      add_mod_zero_of_both (mul_mod_zero_of_right hRow64) (mul_mod_zero_of_right (mul_mod_zero_of_right (a := d.h) hRow64))
    rw [Nat.add_assoc (2 * d.w), alignUp_add_dvd _ _ 64 hM64]
  have hSumLt : ch * (d.h * outRowSt) + r * outRowSt + xb < (stridedChwPort base d outRowSt).extent d.c d.h d.w := by
    rw [hExt]
    have h1 := Nat.mul_le_mul_right (d.h * outRowSt) (Nat.le_sub_one_of_lt hch)
    have h2 := Nat.mul_le_mul_right outRowSt (Nat.le_sub_one_of_lt hr)
    omega
  unfold stridedChwPort MemPort.inWrittenRow; dsimp only
  have hNotLt : ¬(base + ch * (d.h * outRowSt) + r * outRowSt + xb < base) := by omega
  have hNotGe : ¬(base + (stridedChwPort base d outRowSt).extent d.c d.h d.w ≤
      base + ch * (d.h * outRowSt) + r * outRowSt + xb) := by omega
  have hSub : base + ch * (d.h * outRowSt) + r * outRowSt + xb - base =
      ch * (d.h * outRowSt) + (r * outRowSt + xb) := by omega
  simp only [hNotLt, hNotGe, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hSub]
  rw [(div_mod_linear (a := ch) hRowPlaneLt).1, (div_mod_linear (a := ch) hRowPlaneLt).2,
    (div_mod_linear (a := r) hxbLtR).1, (div_mod_linear (a := r) hxbLtR).2]
  simp only [hch, hr, hxb, decide_true, Bool.and_self]

private theorem writeNeViewBuf_step_stridedChw
    {st : ProgState} {out0 : ValidatedSurface} {dst : NeViewDstPort}
    {batchN outC h outW outRowSt : Nat} {outDims : TensorDims}
    (hOuts : ∃ y, st.outputs = #[(out0, y)]) (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hDma : dst.isL2 = false) (hBase : dst.base % 64 = 0)
    (hHSt : dst.hStride % 64 = 0) (hCSt : dst.cStride % 64 = 0) (hNSt : dst.nStride % 64 = 0)
    (hNotL2 : dst.target ≠ .l2) (hNotIn : ∀ a sp, dst.target ≠ .inputSurf a sp)
    (hOutMatch : (match dst.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true) = true)
    (hAx : let (da, sa, db, sb, dc, sc) := dst.orderedAxes batchN outC h
      neViewAxisOrderOk (alignUp (2 * outW) 64) da sa db sb dc sc = true)
    (hOutW : outW = outDims.w) (hRowGe : surfRow outDims ≤ outRowSt) (hRow64 : outRowSt % 64 = 0)
    (hExtEq : dst.extent batchN outC h outW = (stridedChwPort dst.base outDims outRowSt).extent outDims.c outDims.h outDims.w)
    (hCoordMap : ∀ ni < batchN, ∀ oc < outC, ∀ y < h,
      ∃ ch < outDims.c, ∃ r < outDims.h,
        ni * dst.nStride + oc * dst.cStride + y * dst.hStride = ch * (outDims.h * outRowSt) + r * outRowSt)
    (outT : Tensor UInt16 outDims) (val : Nat → Nat → Nat → Nat → Option UInt16)
    (hMatch : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      ∃ ni oc y ox, ni < batchN ∧ oc < outC ∧ y < h ∧ ox < outW ∧
        dst.offset ni oc y ox = (stridedChwPort dst.base outDims outRowSt).offset ch.val r.val col.val ∧
        val ni oc y ox = some (outT ch r col)) :
    let dstReg : MemRegion := MemRegion.mk dst.target (stridedChwPort dst.base outDims outRowSt)
    RegionValid dstReg outDims ∧
    ∃ st', st.writeNeViewBuf dst batchN outC h outW val = .ok st' ∧ (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dstReg outDims outT ∧ OutputsPreservedOutside out0 dstReg outDims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromStridedWrite dstReg outDims liveReg liveD = true → RegionMatches st' liveReg liveD liveT) := by
  intro dstReg
  have hRow2W : 2 * outDims.w ≤ outRowSt := Nat.le_trans (alignUp64_ge _) hRowGe
  have hDstV : RegionValid dstReg outDims :=
    ⟨hOutPos.1, hOutPos.2.1, hOutPos.2.2, ⟨hBase, hRow64, mul_mod_zero_of_right hRow64, hRow2W, Nat.le_refl _⟩⟩
  have hReadSame : ∀ buf (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      (writeNeViewDstRegion buf dst batchN outC h outW (dst.extent batchN outC h outW) val).getD
        (dstReg.port.offset ch.val r.val col.val / 2) none = some (outT ch r col) := fun buf ch r col => by
    obtain ⟨ni, oc, y, ox, hni, hoc, hy, hox, hOff, hVal⟩ := hMatch ch r col
    rw [← hOff, read_writeNeViewDstRegion_same buf hDma hBase hHSt hCSt hNSt hAx hni hoc hy hox val, hVal]
  have hReadOutsideRow : ∀ buf b, b % 2 = 0 →
      (stridedChwPort dst.base outDims outRowSt).inWrittenRow outDims.c outDims.h outDims.w
        ((stridedChwPort dst.base outDims outRowSt).extent outDims.c outDims.h outDims.w) b = false →
      (writeNeViewDstRegion buf dst batchN outC h outW (dst.extent batchN outC h outW) val).getD (b / 2) none =
        buf.getD (b / 2) none := fun buf b hbEv hRowF => by
    have hNotW : dst.coordOf batchN outC h outW b = none ∧ dst.inWrittenRow batchN outC h outW b = false := by
      have hContra : ¬(dst.coordOf batchN outC h outW b ≠ none ∨ dst.inWrittenRow batchN outC h outW b = true) := by
        intro hOr
        obtain ⟨ni, oc, y, xb, hni, hoc, hy, hxb, hbEq⟩ := neView_written_elim hDma hOr
        obtain ⟨ch, hch, r, hr, hSumEq⟩ := hCoordMap ni hni oc hoc y hy
        have hbEq' : b = dst.base + ch * (outDims.h * outRowSt) + r * outRowSt + xb := by omega
        rw [hbEq', stridedChw_inWrittenRow_true hRowGe hRow64 hch hr (hOutW ▸ hxb)] at hRowF
        cases hRowF
      cases hc : dst.coordOf batchN outC h outW b with
      | some _ => exact absurd (Or.inl (by rw [hc]; simp)) hContra
      | none =>
        cases hr : dst.inWrittenRow batchN outC h outW b with
        | true => exact absurd (Or.inr hr) hContra
        | false => exact ⟨rfl, rfl⟩
    exact read_writeNeViewDstRegion_unwritten buf hbEv hNotW.1 hNotW.2 val
  have hReadLive : ∀ buf (liveReg : MemRegion) (liveD : TensorDims) (liveT : Tensor UInt16 liveD),
      RegionValid liveReg liveD →
      (∀ (ch : Fin liveD.c) (r : Fin liveD.h) (col : Fin liveD.w),
        buf.getD (liveReg.port.offset ch.val r.val col.val / 2) none = some (liveT ch r col)) →
      targetsAlias dst.target liveReg.target = true →
      regionDisjointFromStridedWrite dstReg outDims liveReg liveD = true →
      ∀ (ch : Fin liveD.c) (r : Fin liveD.h) (col : Fin liveD.w),
        (writeNeViewDstRegion buf dst batchN outC h outW (dst.extent batchN outC h outW) val).getD
          (liveReg.port.offset ch.val r.val col.val / 2) none = some (liveT ch r col) := by
    intro buf liveReg liveD liveT hLiveV hLiveElem hAlias hDisj ch r col
    have hbEv := memPort_offset_even hLiveV.2.2.2 ch.val r.val col.val
    unfold regionDisjointFromStridedWrite at hDisj
    cases hRegD : regionDisjointFromWrite dstReg outDims liveReg liveD with
    | true =>
      dsimp only [regionDisjointFromWrite, dstReg] at hRegD
      simp only [hAlias, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hRegD
      rcases memPort_offset_bounds hLiveV.2.2.2 ch.isLt r.isLt col.isLt with ⟨hbLo, hbHi⟩
      have hDisjB : liveReg.port.offset ch.val r.val col.val < dst.base ∨
          dst.base + dst.extent batchN outC h outW ≤ liveReg.port.offset ch.val r.val col.val := by
        change dst.base + _ ≤ _ ∨ _ ≤ dst.base at hRegD; rw [← hExtEq] at hRegD
        rcases hRegD with h1 | h2
        · exact Or.inr (Nat.le_trans h1 hbLo)
        · exact Or.inl (Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt hbHi) h2)
      rw [read_writeNeViewDstRegion_disjoint buf hDma hBase hNotL2 hHSt hCSt hNSt hAx hbEv hDisjB val]
      exact hLiveElem ch r col
    | false =>
      simp only [hRegD, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hDisj
      rcases hDisj with ⟨⟨⟨⟨⟨⟨_, hLiveLay⟩, _⟩, hLiveH⟩, _⟩, hLiveC⟩, hCyc⟩
      have hNotW : dst.coordOf batchN outC h outW (liveReg.port.offset ch.val r.val col.val) = none ∧
          dst.inWrittenRow batchN outC h outW (liveReg.port.offset ch.val r.val col.val) = false := by
        have hContra : ¬(dst.coordOf batchN outC h outW (liveReg.port.offset ch.val r.val col.val) ≠ none ∨
            dst.inWrittenRow batchN outC h outW (liveReg.port.offset ch.val r.val col.val) = true) := by
          intro hOr
          obtain ⟨ni, oc, y, xb, hni, hoc, hy, hxb, hbEq⟩ := neView_written_elim hDma hOr
          obtain ⟨ch', _, r', _, hSumEq⟩ := hCoordMap ni hni oc hoc y hy
          have hResForm : liveReg.port.offset ch.val r.val col.val = dst.base + (ch' * outDims.h + r') * outRowSt + xb := by
            have : ch' * (outDims.h * outRowSt) + r' * outRowSt = (ch' * outDims.h + r') * outRowSt := by
              rw [Nat.add_mul, Nat.mul_assoc]
            omega
          have hLiveCmul : ∃ qc, ch.val * liveReg.port.chanStride = qc * outRowSt := by
            rcases hLiveC with hc1 | hmod
            · exact ⟨0, by rw [Nat.lt_one_iff.mp (hc1 ▸ ch.isLt : ch.val < 1)]; simp⟩
            · refine ⟨ch.val * (liveReg.port.chanStride / outRowSt), ?_⟩
              have hdiv := Nat.div_add_mod liveReg.port.chanStride outRowSt
              rw [hmod, Nat.add_zero, Nat.mul_comm] at hdiv
              rw [Nat.mul_assoc, hdiv]
          have hLiveHmul : ∃ qh, r.val * liveReg.port.rowStride = qh * outRowSt := by
            rcases hLiveH with hh1 | hEqR
            · exact ⟨0, by rw [Nat.lt_one_iff.mp (hh1 ▸ r.isLt : r.val < 1)]; simp⟩
            · exact ⟨r.val, by rw [hEqR]⟩
          rcases hLiveCmul with ⟨qc, hqc⟩
          rcases hLiveHmul with ⟨qh, hqh⟩
          have hLiveForm : liveReg.port.offset ch.val r.val col.val = liveReg.port.base + (qc + qh) * outRowSt + 2 * col.val := by
            unfold MemPort.offset; rw [hqc, hqh, Nat.add_mul]; omega
          have hCyc' : if liveReg.port.base ≤ dst.base then
              2 * liveD.w ≤ (dst.base - liveReg.port.base) % outRowSt ∧
              (dst.base - liveReg.port.base) % outRowSt + alignUp (2 * outDims.w) 64 ≤ outRowSt
            else
              alignUp (2 * outDims.w) 64 ≤ (liveReg.port.base - dst.base) % outRowSt ∧
              (liveReg.port.base - dst.base) % outRowSt + 2 * liveD.w ≤ outRowSt := by
            by_cases hLe : liveReg.port.base ≤ dst.base
            · simp only [dstReg, hLe, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hCyc ⊢
              exact hCyc
            · simp only [dstReg, hLe, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hCyc ⊢
              exact hCyc
          exact strided_cyclic_disjoint (mul2_lt_mul2 col.isLt) (hOutW ▸ hxb) hCyc' (hLiveForm.symm.trans hResForm)
        cases hc : dst.coordOf batchN outC h outW (liveReg.port.offset ch.val r.val col.val) with
        | some _ => exact absurd (Or.inl (by rw [hc]; simp)) hContra
        | none =>
          cases hr : dst.inWrittenRow batchN outC h outW (liveReg.port.offset ch.val r.val col.val) with
          | true => exact absurd (Or.inr hr) hContra
          | false => exact ⟨rfl, rfl⟩
      rw [read_writeNeViewDstRegion_unwritten buf hbEv hNotW.1 hNotW.2 val]
      exact hLiveElem ch r col
  rcases hOuts with ⟨y0, hy0⟩
  refine ⟨hDstV, ?_⟩
  cases ht : dst.target with
  | inputSurf a sp => exact absurd ht (hNotIn a sp)
  | l2 => exact absurd ht hNotL2
  | outputSurf addr sp =>
    simp only [ht, beq_iff_eq] at hOutMatch; subst hOutMatch
    let y' := writeNeViewDstRegion y0 dst batchN outC h outW (dst.extent batchN outC h outW) val
    let st' : ProgState := { st with outputs := #[(out0, y')] }
    refine ⟨st', by
        unfold ProgState.writeNeViewBuf; rw [ht, hy0]; dsimp only
        rw [view_singleton_out_any out0 y0]; simp only [↓reduceIte, Array.map_singleton, beq_self_eq_true, st', y'],
      ⟨y', rfl⟩, ⟨y', by simp only [dstReg, ProgState.readBuf, ht, st', beq_self_eq_true, Array.find?_singleton, ↓reduceIte], hReadSame y0⟩,
      ⟨rfl, fun hne => absurd ht (hne _ _), fun y1 y2 hy1 hy2 b hbEv _ hRowF => by
        rw [hy0] at hy1; simp only [st', Array.mk.injEq, List.cons.injEq, Prod.mk.injEq] at hy1 hy2
        rw [← hy1.1.2, ← hy2.1.2]
        exact hReadOutsideRow y0 b hbEv hRowF⟩,
      fun liveReg liveD liveT hLiveV ⟨buf, hRead, hElem⟩ hDisj => ?_⟩
    cases hlt : liveReg.target with
    | inputSurf _ _ | l2 | scratch _ => exact ⟨buf, by simpa only [ProgState.readBuf, hlt, st'] using hRead, hElem⟩
    | outputSurf a2 sp2 =>
      by_cases ha : a2 = out0.sect.addr
      · subst ha; simp only [ProgState.readBuf, hlt, hy0, beq_self_eq_true, Array.find?_singleton, ↓reduceIte, Except.ok.injEq] at hRead; subst hRead
        exact ⟨y', by simp only [ProgState.readBuf, hlt, st', beq_self_eq_true, Array.find?_singleton, ↓reduceIte],
          hReadLive y0 liveReg liveD liveT hLiveV hElem (by rw [ht, hlt]; exact beq_self_eq_true _) hDisj⟩
      · simp only [ProgState.readBuf, hlt, hy0, Array.find?_singleton, beq_eq_false_iff_ne.mpr (Ne.symm ha)] at hRead; cases hRead
  | scratch scSz =>
    let sc' := writeNeViewDstRegion st.scratch dst batchN outC h outW (dst.extent batchN outC h outW) val
    let st' : ProgState := { st with scratch := sc' }
    refine ⟨st', by unfold ProgState.writeNeViewBuf; rw [ht], ⟨y0, hy0⟩,
      ⟨sc', by simp only [dstReg, ProgState.readBuf, ht, st'], hReadSame st.scratch⟩,
      ⟨rfl, fun _ => rfl, fun y1 y2 hy1 hy2 _ _ _ _ => by
        rw [hy0] at hy1; simp only [st', hy0, Array.mk.injEq, List.cons.injEq, Prod.mk.injEq] at hy1 hy2; rw [← hy1.1.2, ← hy2.1.2]⟩,
      fun liveReg liveD liveT hLiveV ⟨buf, hRead, hElem⟩ hDisj => by
        cases hlt : liveReg.target with
        | scratch _ => simp only [ProgState.readBuf, hlt, Except.ok.injEq] at hRead; subst hRead
                       exact ⟨sc', by simp only [ProgState.readBuf, hlt, st'], hReadLive st.scratch liveReg liveD liveT hLiveV hElem (by rw [ht, hlt]; rfl) hDisj⟩
        | _ => exact ⟨buf, by simpa only [ProgState.readBuf, hlt, st'] using hRead, hElem⟩⟩

/-- Shared final assembly for DMA `.neView` tasks writing strided CHW `outDims` with explicit `outRowSt`. -/
theorem neView_dma_step_strided_sound
    {info : HwxInfo} {out0 : ValidatedSurface} {ws : Array DecodedWrite} {st : ProgState}
    {batchN c h w th outRowSt : Nat} {ctrl : NeViewCtrl} {src : NeViewSrcPort} {dst : NeViewDstPort}
    {srcStage? dstStage? : Option L2Range} {srcBuf : Surface UInt16}
    {outDims : TensorDims} {outT : Tensor UInt16 outDims}
    (hOuts : ∃ y, st.outputs = #[(out0, y)]) (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hOutNorm : TensorNormed outDims outT)
    (hKnown : ws.find? (fun w => !neViewRegs.contains w.byteAddr) = none)
    (hDims : decodeNeViewDims ws = .ok (batchN, c, h, w)) (hTh : decodeTh ws h = .ok th)
    (hCtrl : decodeNeViewCtrl info.target ws c w = .ok ctrl) (hSrc2 : checkDisabledSrc2 ws = .ok ())
    (hDecSrc : decodeNeViewSrcPort info ws batchN c h w = .ok src)
    (hDecDst : decodeNeViewDstPort info ws batchN c h w ctrl.transposeCW = .ok dst)
    (hDstDma : dst.isL2 = false)
    (hOutMatch : (match dst.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true) = true)
    (hSrcDstDisj : checkNeViewSrcDstDisjoint src batchN c h w dst (if ctrl.transposeCW then w else c) (if ctrl.transposeCW then c else w) = .ok ())
    (hDecSrcSt : decodeNeViewSrcStage ws src c w th ctrl = .ok srcStage?)
    (hDecDstSt : decodeNeViewDstStage info.target ws dst c w th ctrl = .ok dstStage?)
    (hL2Ok : checkIntraTaskL2 (neViewL2Accesses src dst batchN c h w (if ctrl.transposeCW then w else c) (if ctrl.transposeCW then c else w) srcStage? dstStage?) = .ok ())
    (hReadSrc : st.readBuf src.target = .ok srcBuf)
    (hOutW : (if ctrl.transposeCW then c else w) = outDims.w)
    (hRowGe : surfRow outDims ≤ outRowSt) (hRow64 : outRowSt % 64 = 0)
    (hExtEq : dst.extent batchN (if ctrl.transposeCW then w else c) h (if ctrl.transposeCW then c else w) =
      (stridedChwPort dst.base outDims outRowSt).extent outDims.c outDims.h outDims.w)
    (hCoordMap : ∀ ni < batchN, ∀ oc < (if ctrl.transposeCW then w else c), ∀ y < h,
      ∃ ch < outDims.c, ∃ r < outDims.h,
        ni * dst.nStride + oc * dst.cStride + y * dst.hStride = ch * (outDims.h * outRowSt) + r * outRowSt)
    (hAllRead : ∀ ni < batchN, ∀ ch < c, ∀ y < h, ∀ x < w, (srcBuf.getD (src.offset ni ch y x / 2) none).isSome = true)
    (hMatch : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      ∃ ni oc y ox, ni < batchN ∧ oc < (if ctrl.transposeCW then w else c) ∧ y < h ∧
        ox < (if ctrl.transposeCW then c else w) ∧
        dst.offset ni oc y ox = (stridedChwPort dst.base outDims outRowSt).offset ch.val r.val col.val ∧
        (let (ic, ix) := if ctrl.transposeCW then (ox, oc) else (oc, ox)
         (srcBuf.getD (src.offset ni ic y ix / 2) none).map neNorm = some (outT ch r col))) :
    let dstReg := MemRegion.mk dst.target (stridedChwPort dst.base outDims outRowSt)
    let stages := srcStage?.toList ++ dstStage?.toList
    RegionValid dstReg outDims ∧ TensorNormed outDims outT ∧
    ∃ st', Machine.stepNeView info ws st = .ok st' ∧ (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dstReg outDims outT ∧ OutputsPreservedOutside out0 dstReg outDims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromStridedWrite dstReg outDims liveReg liveD = true →
        (liveReg.target = .l2 → ∀ r ∈ stages,
          r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  have hDmaProps := decodeNeViewDstPort_dma_props hDecDst hDstDma
  simp only [ite_pair_eq ctrl.transposeCW w c c w] at hDmaProps
  rcases hDmaProps with ⟨hBase64, hH64, hC64, hN64, hNotL2, hNotIn, hAx⟩
  obtain ⟨hDstV, st', hWb, hOuts', hDstM, hOutPres, hFrame⟩ :=
    writeNeViewBuf_step_stridedChw hOuts hOutPos hDstDma hBase64 hH64 hC64 hN64 hNotL2 hNotIn hOutMatch hAx
      hOutW hRowGe hRow64 hExtEq hCoordMap outT
      (fun ni oc y ox => let (ic, ix) := if ctrl.transposeCW then (ox, oc) else (oc, ox)
        (srcBuf.getD (src.offset ni ic y ix / 2) none).map neNorm) hMatch
  refine ⟨hDstV, hOutNorm, { st' with l2 := poisonRanges st'.l2 (srcStage?.toList ++ dstStage?.toList) },
    stepNeView_eq_ok hKnown hDims hTh hCtrl hSrc2 hDecSrc hDecDst hSrcDstDisj hDecSrcSt hDecDstSt hL2Ok hReadSrc hAllRead hWb,
    hOuts', regionMatches_poisonL2 hDstV hDstM (fun hL2 => absurd hL2 hNotL2), hOutPres,
    fun liveReg liveD liveT hLiveV hLiveM hDisj hStDisj =>
      regionMatches_poisonL2 hLiveV (hFrame liveReg liveD liveT hLiveV hLiveM hDisj) hStDisj⟩


end Vane.Proofs
