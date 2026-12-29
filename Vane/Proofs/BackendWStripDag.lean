module
public import Vane.Proofs.BackendDag.Core.MemPort
public import Vane.Proofs.BackendWStripDag.Helpers
public import Vane.Proofs.BackendWStripDag.NeNorm
public import Vane.Proofs.BackendWStripDag.Strip

public import Vane.Backend.ValidateWStripDag
public import Vane.Spec.CoreFp16Sem
import Vane.Proofs.BackendDag
import Vane.Proofs.ProofHelpers
import Vane.Proofs.StripHelpers
import Vane.Proofs.WordLayout

public section

/-!
# Verified W/Sequence-Strip (`stripAxis == 3`) Multi-Output DAG Soundness Proof

Proves:
1. Non-NaN `neNorm` invariance (`neNorm_eq_of_not_nan`, `evalDagUnaryOp_neNorm`,
   `peF16Binary_neNorm_left`, `peF16Binary_neNorm_right`, `macProd_neNorm`,
   `evalDagNodes_wStrip_neNorm`): for every non-NaN fp16 input, `w_slice`'s `neNorm`
   normalization produces the exact same output tensor across all W-strip-eligible
   `DagAneNode`s (`unary`, non-broadcast `binary`, dense `1x1` `s=(1,1)` `pad=(0,0)` `neConv`).
2. Pointwise W-strip evaluation equivalence (`evalDagNodes_stripNodeW`).
3. `outputWStripSurfRegionAt` column-band & packed-slot disjointness preservation under
   `memRegionEquiv` (`outputWStrip_outside_slot`, `outputWStrip_outside_col`).
4. Strip-level and full-program soundness:
   - `validateWSliceTasks_sound`
   - `validateWStitchTasks_sound`
   - `validateWStripLoop_sound`
   - `validateWStripDagHwx_sound`
   - `validateWStripDagHwx_strict_extract`
-/

namespace Vane.Proofs

open Vane.Binary Vane.Float16 Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify
open Vane.Lut Vane.Pe Vane.Tiling Vane.IR Vane.Ane
open Vane.Backend.Cascade Vane.Backend.ValidatePe Vane.Backend.ValidateNeAct
open Vane.Backend.ValidateDag Vane.Backend.ValidateWStripDag
open Vane.Spec Vane.Spec.Machine Vane.Proofs Vane.Proofs.ProofHelpers

-- ============================================================================
-- 5. `outputWStripSurfRegionAt` Column-Band & Packed-Slot Preservation
-- ============================================================================

private theorem alignUp64_wStrip_le {d : TensorDims} {w0 w1 : Nat}
    (hw032 : w0 % 32 = 0) (hw01 : w0 ≤ w1) (hw1 : w1 ≤ d.w) :
    2 * w0 + alignUp (2 * (w1 - w0)) 64 ≤ surfRow d := by
  rw [← alignUp64_add_mul64 (2 * w0) (2 * (w1 - w0)) (mod64_of_two_mul_mod32 hw032),
      ← Nat.mul_add, Nat.add_sub_of_le hw01]
  exact alignUp_mono (Nat.mul_le_mul_left 2 hw1)

private theorem outputWStrip_extent_bound
    {out0 : ValidatedSurface} {d : TensorDims} {dst : MemRegion} {slotOff w0 w1 : Nat}
    (hH1 : d.h = 1) (hcPos : 0 < d.c)
    (hw032 : w0 % 32 = 0) (hw01 : w0 < w1) (hw1 : w1 ≤ d.w)
    (hEquiv : memRegionEquiv { d with w := w1 - w0 } dst (outputWStripSurfRegionAt out0 d slotOff w0) = true) :
    dst.port.base = slotOff + 2 * w0 ∧ dst.port.layout = .chw ∧
    (d.c > 1 → dst.port.chanStride = surfRow d) ∧
    dst.port.base + dst.port.extent d.c 1 (w1 - w0) ≤ slotOff + surfSpan d := by
  rcases memRegionEquiv_elim hEquiv with ⟨_, hLay, hBase, _, hChan⟩
  dsimp only [outputWStripSurfRegionAt] at hLay hBase hChan
  have hPlaneEq : surfPlane d = surfRow d := by unfold surfPlane; rw [hH1, Nat.one_mul]
  have hSpanEq : surfSpan d = d.c * surfRow d := by unfold surfSpan; rw [hPlaneEq]
  have hSumAlign := alignUp64_wStrip_le hw032 (Nat.le_of_lt hw01) hw1
  have hChanGt1 : d.c > 1 → dst.port.chanStride = surfRow d := fun hc1 =>
    (hChan.resolve_left (Nat.ne_of_gt hc1)).trans hPlaneEq
  refine ⟨hBase, hLay, hChanGt1, ?_⟩
  unfold MemPort.extent; rw [hLay, hBase]; dsimp only; simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero]
  by_cases hc1 : d.c = 1
  · rw [hSpanEq, hc1]; simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero, Nat.one_mul, Nat.add_assoc]
    exact Nat.add_le_add_left hSumAlign slotOff
  · have hMulDvd : ((d.c - 1) * surfRow d) % 64 = 0 := mul_mod_zero_of_right (alignUp64_dvd _)
    rw [hChanGt1 (Nat.lt_of_le_of_ne hcPos (Ne.symm hc1)), hSpanEq,
        Nat.add_comm (2 * (w1 - w0)), alignUp64_add_mul64 _ _ hMulDvd,
        ← pred_mul_add hcPos, Nat.add_assoc, Nat.add_left_comm (2 * w0), ← Nat.add_assoc, Nat.add_assoc slotOff]
    exact Nat.add_le_add_left (Nat.add_le_add_left hSumAlign _) slotOff

theorem chw_outside_of_not_both {p : MemPort} {c h w b : Nat}
    (hLay : p.layout = .chw) (hltBase : ¬ b < p.base)
    (hNotBoth : let rem := (b - p.base) % p.chanStride
      ¬(rem / p.rowStride < h ∧ rem % p.rowStride < alignUp (2 * w) 64)) :
    p.coordOf c h w b = none ∧ p.inWrittenRow c h w (p.extent c h w) b = false := by
  let rem := (b - p.base) % p.chanStride
  constructor
  · unfold MemPort.coordOf; simp only [hltBase, ↓reduceIte, hLay]
    exact ite_eq_right fun ⟨_, hy, _, hx⟩ => hNotBoth ⟨hy, Nat.lt_of_lt_of_le (lt_two_mul_of_div2_lt_wstrip hx) (alignUp64_ge _)⟩
  · unfold MemPort.inWrittenRow; rw [hLay]; dsimp only
    cases hOut : (b < p.base || b ≥ p.base + p.extent c h w)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hy : (b - p.base) % p.chanStride / p.rowStride < h
      · simp only [decide_eq_false (show ¬((b - p.base) % p.chanStride % p.rowStride < alignUp (2 * w) 64) from fun h => hNotBoth ⟨hy, h⟩), Bool.and_false]
      · simp only [decide_eq_false hy, Bool.and_false, Bool.false_and]
    · simp only [↓reduceIte]

theorem memPort_outside_of_slot_bounds {p : MemPort} {c h w slotOff slotEnd b : Nat}
    (hs : memPortStridesOk p c h w) (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (hBase : slotOff ≤ p.base) (hEnd : p.base + p.extent c h w ≤ slotEnd)
    (hOut : b < slotOff ∨ slotEnd ≤ b) :
    p.coordOf c h w b = none ∧ p.inWrittenRow c h w (p.extent c h w) b = false :=
  let hDisj := hOut.imp (fun h => Nat.lt_of_lt_of_le h hBase) (Nat.le_trans hEnd)
  ⟨memPort_coordOf_disjoint hs hc hh hw hDisj,
   memPort_inWrittenRow_false_of_disjoint p c h w _ b hDisj⟩

/-- Writing W-strip `[w0, w1)` of output slot `slotOff` through any `dst` equivalent to
    `outputWStripSurfRegionAt out0 d slotOff w0` leaves every byte outside
    `[slotOff, slotOff + surfSpan d)` completely untouched. -/
theorem outputWStrip_outside_slot
    {out0 : ValidatedSurface} {d : TensorDims} {dst : MemRegion} {slotOff w0 w1 b : Nat}
    (hH1 : d.h = 1) (hw032 : w0 % 32 = 0) (hw01 : w0 < w1) (hw1 : w1 ≤ d.w)
    (hDstV : RegionValid dst { d with w := w1 - w0 })
    (hEquiv : memRegionEquiv { d with w := w1 - w0 } dst (outputWStripSurfRegionAt out0 d slotOff w0) = true)
    (hOutSlot : b < slotOff ∨ slotOff + surfSpan d ≤ b) :
    dst.port.coordOf d.c 1 (w1 - w0) b = none ∧
    dst.port.inWrittenRow d.c 1 (w1 - w0) (dst.port.extent d.c 1 (w1 - w0)) b = false := by
  rcases outputWStrip_extent_bound hH1 hDstV.1 hw032 hw01 hw1 hEquiv with ⟨hBase, _, _, hEndLe⟩
  exact memPort_outside_of_slot_bounds (hH1 ▸ hDstV.2.2.2) hDstV.1 Nat.zero_lt_one (Nat.sub_pos_of_lt hw01)
    (hBase ▸ Nat.le_add_right _ _) hEndLe hOutSlot

/-- Writing W-strip `[w0, w1)` of output slot `slotOff` preserves every column `col < w0`
    and (when `w1 < d.w → (w1 - w0) % 32 = 0`) every column `col ≥ w1` across all channels. -/
theorem outputWStrip_outside_col
    {out0 : ValidatedSurface} {d : TensorDims} {dst : MemRegion} {slotOff w0 w1 ch col : Nat}
    (hH1 : d.h = 1) (hw032 : w0 % 32 = 0) (hw01 : w0 < w1) (hw1 : w1 ≤ d.w)
    (hTail32 : w1 < d.w → (w1 - w0) % 32 = 0)
    (hDstV : RegionValid dst { d with w := w1 - w0 })
    (hEquiv : memRegionEquiv { d with w := w1 - w0 } dst (outputWStripSurfRegionAt out0 d slotOff w0) = true)
    (hch : ch < d.c) (hcol : col < d.w) (hOther : col < w0 ∨ w1 ≤ col) :
    let b := slotOff + surfOffset d ch 0 col
    dst.port.coordOf d.c 1 (w1 - w0) b = none ∧
    dst.port.inWrittenRow d.c 1 (w1 - w0) (dst.port.extent d.c 1 (w1 - w0)) b = false := by
  intro b
  rcases outputWStrip_extent_bound hH1 hDstV.1 hw032 hw01 hw1 hEquiv with ⟨hBase, hLay, hChanGt1, _⟩
  have hs : memPortStridesOk dst.port d.c 1 (w1 - w0) := hH1 ▸ hDstV.2.2.2
  have hPlaneEq : surfPlane d = surfRow d := by unfold surfPlane; rw [hH1, Nat.one_mul]
  have hbEq : b = slotOff + ch * surfRow d + 2 * col := by
    simp only [b, surfOffset, hPlaneEq, Nat.zero_mul, Nat.add_zero, Nat.add_assoc]
  have hSumAlign := alignUp64_wStrip_le hw032 (Nat.le_of_lt hw01) hw1
  have h2w0Le : 2 * w0 ≤ surfRow d := Nat.le_trans (Nat.le_add_right _ _) hSumAlign
  by_cases hltBase : b < dst.port.base
  · exact ⟨by unfold MemPort.coordOf; exact ite_eq_left hltBase,
      by unfold MemPort.inWrittenRow; rw [hLay]; simp only [hltBase, decide_true, Bool.true_or, ↓reduceIte]⟩
  · have hgeBase : dst.port.base ≤ b := Nat.le_of_not_lt hltBase
    by_cases hc1 : d.c = 1
    · obtain rfl : ch = 0 := Nat.lt_one_iff.mp (hc1 ▸ hch); rw [Nat.zero_mul, Nat.add_zero] at hbEq
      rcases hOther with hLt | hGe
      · exact absurd (hbEq.symm ▸ Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hLt Nat.two_pos) slotOff)
          (Nat.not_lt.mpr (hBase ▸ hgeBase))
      · have hAlignEq : alignUp (2 * (w1 - w0)) 64 = 2 * (w1 - w0) :=
          alignUp_of_dvd (mod64_of_two_mul_mod32 (hTail32 (Nat.lt_of_le_of_lt hGe hcol)))
        have hExtEq : dst.port.extent d.c 1 (w1 - w0) = 2 * (w1 - w0) := by
          unfold MemPort.extent; rw [hLay, hc1]; simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero, hAlignEq]
        have hDisj : dst.port.base + dst.port.extent d.c 1 (w1 - w0) ≤ b := by
          rw [hBase, hExtEq, hbEq, Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le (Nat.le_of_lt hw01)]
          exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 hGe) slotOff
        exact ⟨memPort_coordOf_disjoint hs hDstV.1 Nat.zero_lt_one (Nat.sub_pos_of_lt hw01) (Or.inr hDisj),
          memPort_inWrittenRow_false_of_disjoint dst.port d.c 1 (w1 - w0) _ b (Or.inr hDisj)⟩
    · have hRemGe : alignUp (2 * (w1 - w0)) 64 ≤ (b - dst.port.base) % dst.port.chanStride := by
        rw [hChanGt1 (Nat.lt_of_le_of_ne hDstV.1 (Ne.symm hc1)), hBase, hbEq]
        rcases hOther with hLt | hGe
        · have hchPos : 0 < ch := Nat.pos_of_ne_zero fun hc0 => by
            subst hc0; rw [Nat.zero_mul, Nat.add_zero] at hbEq
            exact Nat.not_lt.mpr (hBase ▸ hgeBase) (hbEq.symm ▸ Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hLt Nat.two_pos) slotOff)
          have hDiff : slotOff + ch * surfRow d + 2 * col - (slotOff + 2 * w0) = (ch - 1) * surfRow d + (surfRow d - 2 * w0 + 2 * col) := by
            rw [Nat.add_assoc, Nat.add_sub_add_left, ← pred_mul_add hchPos, Nat.add_assoc,
                Nat.add_sub_assoc (Nat.le_trans h2w0Le (Nat.le_add_right _ _)), Nat.sub_add_comm h2w0Le]
          have hRemLt : surfRow d - 2 * w0 + 2 * col < surfRow d := by
            have h1 := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hLt Nat.two_pos) (surfRow d - 2 * w0)
            rwa [Nat.sub_add_cancel h2w0Le] at h1
          rw [hDiff, (div_mod_linear (a := ch - 1) hRemLt).2]
          exact Nat.le_trans (Nat.le_sub_of_add_le' hSumAlign) (Nat.le_add_right _ _)
        · have hDiff : slotOff + ch * surfRow d + 2 * col - (slotOff + 2 * w0) = ch * surfRow d + (2 * col - 2 * w0) := by
            rw [Nat.add_assoc, Nat.add_sub_add_left, Nat.add_sub_assoc (Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.le_of_lt hw01) hGe))]
          have hRemLt : 2 * col - 2 * w0 < surfRow d :=
            Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hcol Nat.two_pos) (alignUp64_ge _))
          rw [hDiff, (div_mod_linear (a := ch) hRemLt).2,
              alignUp_of_dvd (mod64_of_two_mul_mod32 (hTail32 (Nat.lt_of_le_of_lt hGe hcol))), ← Nat.mul_sub]
          exact Nat.mul_le_mul_left 2 (Nat.sub_le_sub_right hGe w0)
      refine chw_outside_of_not_both hLay hltBase fun ⟨hy, hxb⟩ => ?_
      have hdm := Nat.div_add_mod ((b - dst.port.base) % dst.port.chanStride) dst.port.rowStride
      rw [Nat.lt_one_iff.mp hy, Nat.mul_zero, Nat.zero_add] at hdm
      rw [← hdm] at hRemGe; exact Nat.not_lt.mpr hRemGe hxb

-- ============================================================================
-- 6. Raw `validateDagViewCopy` Soundness (Producing `neNorm`-ed Output)
-- ============================================================================

private theorem validateDagViewCopy_sound_neNorm
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks taskId : Nat}
    {task : DecodedTask} {dims : TensorDims} {srcReg dst : MemRegion} {stages : List L2Range}
    {st : ProgState} {t : Tensor UInt16 dims}
    (hPos : 0 < dims.c ∧ 0 < dims.h ∧ 0 < dims.w)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg dims t)
    (hVal : validateDagViewCopy info out0 task dims srcReg taskId = .ok (dst, stages)) :
    RegionValid dst dims ∧
    ∃ st', Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst dims (fun ch r col => neNorm (t ch r col)) ∧
      OutputsPreservedOutside out0 dst dims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst dims liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  unfold validateDagViewCopy at hVal
  obtain ⟨hNodupB, hVal⟩ := bind_guard_ok hVal
  by_cases hView : (classifyTask task == .neView) = true
  · simp only [hView, ↓reduceIte] at hVal
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagNeViewCopy_sound hPos hOuts hSrcM hVal
    refine ⟨hDstV, st', ?_, hOuts', hDstM, hOutPres, hFrame⟩
    unfold Machine.stepTask
    simp only [hNodupB, taskKind_eq_of_beq hView, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact hStep
  · simp only [hView] at hVal
    refine ebind4_wstrip hVal fun _ _ _ _ hCls hDwReg hDwDec hPgi hVal1 => ?_; clear hVal
    have hCls := taskKind_eq_of_beq (guardOk_ok_dag hCls); have hPgi := beq_iff_eq.mp (guardOk_ok_dag hPgi)
    refine ebind5_wstrip hVal1 fun _ _ _ _ _ hNcReg hKindDec hWideDec hNcOk hNtReg hVal2 => ?_; clear hVal1
    have hNcOk := guardOk_ok_dag hNcOk; simp only [Bool.and_eq_true, beq_iff_eq] at hNcOk
    refine ebind5_wstrip hVal2 fun _ _ _ _ _ hOcgDec hOcg hOpReg hNoShDec hReluDec hVal3 => ?_; clear hVal2
    have hOcg := beq_iff_eq.mp (guardOk_ok_dag hOcg)
    refine ebind5_wstrip hVal3 fun _ _ _ _ _ hLutDec hBits hScReg hScDec hSc hOne => ?_; clear hVal3
    have hBits := guardOk_ok_dag hBits; simp only [Bool.and_eq_true, beq_iff_eq] at hBits
    have hSc := beq_iff_eq.mp (guardOk_ok_dag hSc)
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagOneSrc_sound hPos hOuts hSrcM hOne neNorm
    refine ⟨hDstV, st', ?_, hOuts', hDstM, hOutPres, hFrame⟩
    unfold Machine.stepTask
    simp only [hNodupB, hCls, hDwReg, hDwDec, hPgi, hNcReg, hKindDec, hWideDec,
      hNcOk.1, hNcOk.2, hNtReg, hOcgDec, hOcg, hOpReg, hNoShDec, hBits.1.1, hReluDec,
      hLutDec, hBits.1.2, hBits.2, hScReg, hScDec, hSc, bne_self_eq_false, beq_self_eq_true,
      Bool.not_true, Bool.or_self, Bool.and_self, Bool.false_eq_true,
      show ((0 : UInt32) == 1) = false from rfl, ↓reduceIte, bind, Except.bind]; exact hStep

-- ============================================================================
-- 7. `validateWSliceTasks_sound`, `validateWStitchTasks_sound`, & Loop Induction
-- ============================================================================

theorem surfaceOf_getD_subWindow (fullD : TensorDims) (t : Tensor UInt16 fullD)
    {y0 x0 : Nat} {ch : Fin fullD.c} {oy ox : Nat}
    (hy : y0 + oy < fullD.h) (hx : x0 + ox < fullD.w) :
    (surfaceOf fullD t).getD
      (({ layout := .chw, base := y0 * surfRow fullD + 2 * x0,
          chanStride := surfPlane fullD, rowStride := surfRow fullD } : MemPort).offset ch.val oy ox / 2) none =
    some (t ch ⟨y0 + oy, hy⟩ ⟨x0 + ox, hx⟩) := by
  let p : MemPort := { layout := .chw, base := y0 * surfRow fullD + 2 * x0, chanStride := surfPlane fullD, rowStride := surfRow fullD }
  have hOffEq : p.offset ch.val oy ox =
      ({ layout := .chw, base := 0, chanStride := surfPlane fullD, rowStride := surfRow fullD } : MemPort).offset
        ch.val (y0 + oy) (x0 + ox) := by
    simp only [p, MemPort.offset, Nat.zero_add, Nat.add_mul, Nat.mul_add,
      Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  change (surfaceOf fullD t).getD (p.offset ch.val oy ox / 2) none = _
  rw [hOffEq]
  exact surfaceOf_getD_inputPort fullD t ch ⟨y0 + oy, hy⟩ ⟨x0 + ox, hx⟩

private theorem regionMatches_inputWStripRegionFromBase
    {st : ProgState} {reg : MemRegion} {fullD : TensorDims} {t : Tensor UInt16 fullD}
    {w0 w1 : Nat} (hLay : reg.port.layout = .chw) (hW1 : w1 ≤ fullD.w)
    (hM : RegionMatches st reg fullD t) :
    RegionMatches st (inputWStripRegionFromBase reg w0)
      { fullD with w := w1 - w0 } (sliceTensorW fullD t w0 w1 hW1) := by
  rcases hM with ⟨buf, hRead, hEl⟩
  refine ⟨buf, hRead, fun ch r dx => ?_⟩
  have hOff : (inputWStripRegionFromBase reg w0).port.offset ch.val r.val dx.val =
      reg.port.offset ch.val r.val (w0 + dx.val) := by
    simp only [inputWStripRegionFromBase, MemPort.offset, hLay, Nat.mul_add,
      Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  rw [hOff]; exact hEl ch r ⟨w0 + dx.val, StripHelpers.add_lt_of_sub_lt dx.isLt hW1⟩

private theorem regionMatches_of_inputSurf_inputs_eq
    {st0 st : ProgState} {reg : MemRegion} {d : TensorDims} {t : Tensor UInt16 d}
    (hInp : st.inputs = st0.inputs)
    (hTgt : ∃ addr span, reg.target = .inputSurf addr span)
    (hM : RegionMatches st0 reg d t) :
    RegionMatches st reg d t := by
  rcases hTgt with ⟨addr, span, hTgtEq⟩
  rcases hM with ⟨buf, hRead, hEl⟩
  refine ⟨buf, ?_, hEl⟩
  simpa only [hTgtEq, ProgState.readBuf, hInp] using hRead

private theorem validateWSliceTasks_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks wFull w0 w1 : Nat} (hW01 : w0 < w1) (hW1 : w1 ≤ wFull)
    {vEnvFull vEnvStrip : DagEnv}
    (hSliceNorm : ∀ v d t, lookupDagVal vEnvFull v = some ⟨d, t⟩ →
      (hdw : d.w = wFull) →
      lookupDagVal vEnvStrip v =
        some ⟨{ d with w := w1 - w0 }, fun ch r dx => neNorm (sliceTensorW d t w0 w1 (hdw.symm ▸ hW1) ch r dx)⟩) :
    ∀ {slicedBase : LiveLocMap} {taskId : Nat}
      {tasks remTasks : List DecodedTask} {nextTaskId : Nat}
      {loc locFinal : LiveLocMap} {st : ProgState},
      (∀ v reg d n, (v, reg, d, n) ∈ slicedBase →
        RegionValid reg d ∧ d.h = 1 ∧ d.w = wFull ∧
        (∃ addr span, reg.target = .inputSurf addr span) ∧
        ∃ t : Tensor UInt16 d, lookupDagVal vEnvFull v = some ⟨d, t⟩ ∧ RegionMatches st reg d t) →
      LiveStateMatch out0 vEnvStrip loc st →
      validateWSliceTasks info out0 w0 (w1 - w0) slicedBase taskId tasks loc =
        .ok (locFinal, nextTaskId, remTasks) →
      ∃ stFinal tsConsumed,
        tasks = tsConsumed ++ remTasks ∧
        nextTaskId = taskId + tsConsumed.length ∧
        Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
        stFinal.inputs = st.inputs ∧
        stFinal.outputs = st.outputs ∧
        LiveStateMatch out0 vEnvStrip locFinal stFinal
  | [], _, _, _, _, _, _, st, _, hInv, hVal => by
    cases hVal; exact ⟨st, [], rfl, rfl, rfl, rfl, rfl, hInv⟩
  | (vIn, baseReg, fullDims, normedIn) :: restIns, taskId, task :: restTasks, remTasks, nextTaskId, loc, locFinal, st,
      hSlM, hInv, hVal => by
    unfold validateWSliceTasks at hVal
    refine ebind5_wstrip hVal fun _ p _ _ _ hLayB hCopy hNotOutB hDisjAll hStageAll hRestVal => ?_; clear hVal
    rcases p with ⟨dst, stages⟩; dsimp only at hCopy hNotOutB hDisjAll hStageAll hRestVal
    have hLay : baseReg.port.layout = .chw := by
      have hB := guardOk_ok_dag hLayB
      cases hL : baseReg.port.layout <;> rw [hL] at hB <;> first | rfl | cases hB
    have hNotOutB := guardOk_ok_dag hNotOutB
    have hNotOut : ∀ a sp, dst.target ≠ .outputSurf a sp := fun a sp hEq => by rw [hEq] at hNotOutB; cases hNotOutB
    obtain ⟨hRegV, hH1, hWF, _, t, htLookup, hRegM⟩ := hSlM vIn baseReg fullDims normedIn (List.mem_cons_self ..)
    have hSrcM : RegionMatches st (inputWStripRegionFromBase baseReg w0)
        { fullDims with w := w1 - w0 } (sliceTensorW fullDims t w0 w1 (hWF.symm ▸ hW1)) :=
      regionMatches_inputWStripRegionFromBase hLay (hWF.symm ▸ hW1) hRegM
    have hPosStrip : 0 < fullDims.c ∧ 0 < fullDims.h ∧ 0 < w1 - w0 :=
      ⟨hRegV.1, hH1.symm ▸ Nat.zero_lt_one, Nat.sub_pos_of_lt hW01⟩
    obtain ⟨hDstV, st1, hStep1, hOuts1, hDstM1, hOutPres1, hFrame1⟩ :=
      validateDagViewCopy_sound_neNorm (hwx := hwx) (totalTasks := totalTasks)
        hPosStrip hInv.1 hSrcM hCopy
    have hSlM1 : ∀ v' reg' d' n', (v', reg', d', n') ∈ restIns →
        RegionValid reg' d' ∧ d'.h = 1 ∧ d'.w = wFull ∧
        (∃ addr span, reg'.target = .inputSurf addr span) ∧
        ∃ t' : Tensor UInt16 d', lookupDagVal vEnvFull v' = some ⟨d', t'⟩ ∧ RegionMatches st1 reg' d' t' := by
      intro v' reg' d' n' hm
      obtain ⟨hrv, hh, hw, htgt, t', hl, hrm⟩ := hSlM v' reg' d' n' (List.mem_cons_of_mem _ hm)
      exact ⟨hrv, hh, hw, htgt, t', hl, regionMatches_of_inputSurf_inputs_eq hOutPres1.1 htgt hrm⟩
    have hInv1 : LiveStateMatch out0 vEnvStrip
        ((vIn, dst, { fullDims with w := w1 - w0 }, true) :: loc) st1 := by
      refine ⟨hOuts1, fun v reg d normed hm => ?_⟩
      rcases List.mem_cons.mp hm with hEq | hm'
      · cases hEq
        exact ⟨hDstV, _, hSliceNorm vIn fullDims t htLookup hWF, hDstM1, fun _ _ _ _ => neNorm_neNorm _⟩
      · obtain ⟨hRegV', tv, htvLu, hRegM', hRegN'⟩ := hInv.2 v reg d normed hm'
        exact ⟨hRegV', tv, htvLu,
          hFrame1 reg d tv hRegV' hRegM' (checkDisjointAll_elim hDisjAll v reg d normed hm')
            (checkStageDisjointAll_elim hStageAll v reg d normed hm'), hRegN'⟩
    obtain ⟨stFinal, tsRest, hSplitRest, hNextId, hRunRest, hInRest, hOutRest, hInvF⟩ :=
      validateWSliceTasks_sound (hwx := hwx) (totalTasks := totalTasks) hW01 hW1 hSliceNorm hSlM1 hInv1 hRestVal
    exact ⟨stFinal, task :: tsRest, by rw [hSplitRest]; rfl,
      by rw [hNextId, List.length_cons, ← add_succ_eq_succ_add],
      by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]; exact hRunRest,
      hInRest.trans hOutPres1.1, hOutRest.trans (hOutPres1.2.1 hNotOut), hInvF⟩
  | _ :: _, _, [], _, _, _, _, _, _, _, hVal => by cases hVal

/-- Multi-output W-strip progress invariant: every logical output `j` already matches on all
    columns `col < w0`, and every logical output `j < curOi` also matches on `[w0, w1)`. -/
private def WOutputsMatch (out0 : ValidatedSurface) (allOuts : Array DagAneOutput)
    (vEnvFull : DagEnv) (w0 w1 curOi : Nat) (st : ProgState) : Prop :=
  ∃ y, st.outputs = #[(out0, y)] ∧
    ∀ (j : Fin allOuts.size) (t : Tensor UInt16 (allOuts[j]'j.isLt).dims),
      lookupDagVal vEnvFull (allOuts[j]'j.isLt).id = some ⟨(allOuts[j]'j.isLt).dims, t⟩ →
      ∀ (ch : Fin (allOuts[j]'j.isLt).dims.c) (r : Fin (allOuts[j]'j.isLt).dims.h) (col : Fin (allOuts[j]'j.isLt).dims.w),
        (col.val < w0 ∨ (j.val < curOi ∧ col.val < w1)) →
        elemAt (allOuts[j]'j.isLt).dims (packedOutOffset allOuts j.val) y ch r col = some (t ch r col)

private theorem dagVal_sigma_app {d1 d2 : TensorDims} {curW : Nat} (hd : d1 = d2)
    {t1 : Tensor UInt16 { d1 with w := curW }} {t2 : Tensor UInt16 { d2 with w := curW }}
    (hS : (⟨{ d1 with w := curW }, t1⟩ : DagVal) = ⟨{ d2 with w := curW }, t2⟩)
    (c' : Fin d2.c) (r' : Fin d2.h) (x' : Fin curW) :
    t1 ⟨c'.val, hd ▸ c'.isLt⟩ ⟨r'.val, hd ▸ r'.isLt⟩ x' = t2 c' r' x' := by
  subst hd; have := eq_of_heq (Sigma.mk.inj hS).2; subst this; rfl

private theorem wOutputsMatch_after_stitch
    {out0 : ValidatedSurface} {allOuts : Array DagAneOutput}
    {vEnvFull vEnvStrip : DagEnv} {wFull w0 w1 oi : Nat}
    {outSpec : DagAneOutput} {dst : MemRegion} {st st1 : ProgState}
    {tStrip : Tensor UInt16 { outSpec.dims with w := w1 - w0 }}
    (hGt1 : 1 < wFull) (hw032 : w0 % 32 = 0) (hw01 : w0 < w1) (hw1 : w1 ≤ wFull)
    (hTail32 : w1 < wFull → (w1 - w0) % 32 = 0)
    (hAllOutsH : ∀ k : Fin allOuts.size, (allOuts[k]'k.isLt).dims.h = 1 ∧ (allOuts[k]'k.isLt).dims.w = wFull)
    (hSliceM : WEnvSliceMatch wFull w0 w1 hw1 vEnvFull vEnvStrip)
    (hOiLt : oi < allOuts.size) (hSpecEq : outSpec = allOuts[oi]'hOiLt)
    (htStripLu : lookupDagVal vEnvStrip outSpec.id = some ⟨{ outSpec.dims with w := w1 - w0 }, tStrip⟩)
    (hDstV : RegionValid dst { outSpec.dims with w := w1 - w0 })
    (hEquiv : memRegionEquiv { outSpec.dims with w := w1 - w0 } dst
      (outputWStripSurfRegionAt out0 outSpec.dims (packedOutOffset allOuts oi) w0) = true)
    (hOuts1 : ∃ y1, st1.outputs = #[(out0, y1)])
    (hDstM1 : RegionMatches st1 dst { outSpec.dims with w := w1 - w0 } tStrip)
    (hOutPres1 : OutputsPreservedOutside out0 dst { outSpec.dims with w := w1 - w0 } st st1)
    (hOutM : WOutputsMatch out0 allOuts vEnvFull w0 w1 oi st) :
    WOutputsMatch out0 allOuts vEnvFull w0 w1 (oi + 1) st1 := by
  obtain ⟨hOutH, hOutW⟩ : outSpec.dims.h = 1 ∧ outSpec.dims.w = wFull := hSpecEq ▸ hAllOutsH ⟨oi, hOiLt⟩
  rcases hOutM with ⟨y, hy, hOutCells⟩
  rcases hOuts1 with ⟨y1, hy1⟩
  refine ⟨y1, hy1, fun j tj htjLu ch r col hColCond => ?_⟩
  rcases hAllOutsH j with ⟨hjH, _⟩
  have hr0 : r.val = 0 := Nat.lt_one_iff.mp (hjH ▸ r.isLt)
  have hEvenB : (packedOutOffset allOuts j.val + surfOffset (allOuts[j]'j.isLt).dims ch.val r.val col.val) % 2 = 0 :=
    add_mod_zero_of_both (StripHelpers.mod2_of_mod64 (packedOutOffset_dvd_64 allOuts j.val))
      (surfOffset_even (allOuts[j]'j.isLt).dims ch.val r.val col.val)
  by_cases hjEq : j.val = oi
  · let oiFin : Fin allOuts.size := ⟨oi, hOiLt⟩
    obtain rfl : j = oiFin := Fin.ext hjEq
    have hDimEq : (allOuts[oiFin]'oiFin.isLt).dims = outSpec.dims := congrArg DagAneOutput.dims hSpecEq.symm
    by_cases hLt0 : col.val < w0
    · rcases outputWStrip_outside_col (out0 := out0) (d := outSpec.dims) (ch := ch.val) (col := col.val)
        hOutH hw032 hw01 (hOutW.symm ▸ hw1) (hOutW.symm ▸ hTail32) hDstV hEquiv (hDimEq ▸ ch.isLt) (hDimEq ▸ col.isLt) (Or.inl hLt0) with ⟨hCoord, hRow⟩
      have hBEq : packedOutOffset allOuts oi + surfOffset (allOuts[oiFin]'oiFin.isLt).dims ch.val r.val col.val =
          packedOutOffset allOuts oi + surfOffset outSpec.dims ch.val 0 col.val := by
        rw [hr0]; exact congrArg (fun d => packedOutOffset allOuts oi + surfOffset d ch.val 0 col.val) hDimEq
      have hPres := hOutPres1.2.2 y y1 hy hy1 _ hEvenB; rw [hBEq] at hPres
      unfold elemAt; rw [hBEq, hPres (by simpa only [hOutH] using hCoord) (by simpa only [hOutH] using hRow), ← hBEq]
      exact hOutCells oiFin tj htjLu ch r col (Or.inl hLt0)
    · have hGe0 : w0 ≤ col.val := Nat.le_of_not_lt hLt0
      rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hEquiv) hDstM1 with ⟨bufOut, hReadOut, hElemsOut⟩
      simp only [outputWStripSurfRegionAt, ProgState.readBuf, hy1, beq_self_eq_true, Array.find?_singleton, ↓reduceIte, Except.ok.injEq] at hReadOut
      subst hReadOut
      have hStripLu' := wEnvSliceMatch_lookup_full hGt1 ((congrArg TensorDims.w hDimEq).trans hOutW) hSliceM htjLu
      rw [congrArg DagAneOutput.id hSpecEq] at htStripLu
      have hOffEq : (outputWStripSurfRegionAt out0 outSpec.dims (packedOutOffset allOuts oi) w0).port.offset ch.val r.val (col.val - w0) =
          packedOutOffset allOuts oi + surfOffset (allOuts[oiFin]'oiFin.isLt).dims ch.val r.val col.val := by
        simp only [outputWStripSurfRegionAt, MemPort.offset, surfOffset, hDimEq, hr0, Nat.zero_mul, Nat.add_zero]
        rw [Nat.add_assoc, Nat.add_assoc, Nat.add_left_comm (2 * w0), ← Nat.mul_add, Nat.add_sub_of_le hGe0]
      have hSubLt : col.val - w0 < w1 - w0 := StripHelpers.sub_lt_of_le_of_lt hGe0 (hColCond.elim (fun h => absurd h hLt0) And.right)
      unfold elemAt
      rw [← hOffEq, hElemsOut ⟨ch.val, hDimEq ▸ ch.isLt⟩ ⟨r.val, hDimEq ▸ r.isLt⟩ ⟨col.val - w0, hSubLt⟩,
          dagVal_sigma_app hDimEq.symm (Option.some.inj (htStripLu.symm.trans hStripLu')) ch r ⟨col.val - w0, hSubLt⟩]
      exact congrArg (fun x => some (tj ch r x)) (Fin.ext (Nat.add_sub_of_le hGe0))
  · have hOutSlot := hSpecEq.symm ▸ packedOutOffset_outside_slot (outs := allOuts) (j := j) hOiLt hjEq (ch := ch) (r := r) (col := col)
    rcases outputWStrip_outside_slot (out0 := out0) (d := outSpec.dims) hOutH hw032 hw01 (hOutW.symm ▸ hw1) hDstV hEquiv hOutSlot with ⟨hCoord, hRow⟩
    unfold elemAt; rw [hOutPres1.2.2 y y1 hy hy1 _ hEvenB (by simpa only [hOutH] using hCoord) (by simpa only [hOutH] using hRow)]
    exact hOutCells j tj htjLu ch r col (hColCond.imp id fun ⟨hLt, h1⟩ => ⟨Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hLt) hjEq, h1⟩)

private theorem validateWStitchTasks_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks wFull w0 w1 : Nat} (hGt1 : 1 < wFull) (hw032 : w0 % 32 = 0) (hw01 : w0 < w1) (hw1 : w1 ≤ wFull)
    (hTail32 : w1 < wFull → (w1 - w0) % 32 = 0)
    {allOuts : Array DagAneOutput} {vEnvFull vEnvStrip : DagEnv}
    (hAllOutsH : ∀ oi : Fin allOuts.size, (allOuts[oi]'oi.isLt).dims.h = 1 ∧ (allOuts[oi]'oi.isLt).dims.w = wFull)
    (hSliceM : WEnvSliceMatch wFull w0 w1 hw1 vEnvFull vEnvStrip) :
    ∀ {oi taskId nextTaskId : Nat} {remOuts : List DagAneOutput}
      {tasks remTasks : List DecodedTask} {loc : LiveLocMap} {st : ProgState}
      (hLen : oi + remOuts.length = allOuts.size),
      (∀ k (hk : k < remOuts.length), remOuts[k]'hk = allOuts[oi + k]'(hLen ▸ Nat.add_lt_add_left hk oi)) →
      LiveStateMatch out0 vEnvStrip loc st →
      WOutputsMatch out0 allOuts vEnvFull w0 w1 oi st →
      validateWStitchTasks info out0 allOuts w0 (w1 - w0) oi remOuts taskId tasks loc =
        .ok (nextTaskId, remTasks) →
      ∃ stFinal tsConsumed,
        tasks = tsConsumed ++ remTasks ∧
        nextTaskId = taskId + tsConsumed.length ∧
        Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
        stFinal.inputs = st.inputs ∧
        WOutputsMatch out0 allOuts vEnvFull w0 w1 allOuts.size stFinal
  | oi, _, _, [], _, _, _, st, hLen, _, _, hOutM, hVal => by
    cases hVal; obtain rfl : oi = allOuts.size := Nat.add_zero oi ▸ hLen
    exact ⟨st, [], rfl, rfl, rfl, rfl, hOutM⟩
  | oi, taskId, nextTaskId, outSpec :: restOuts, task :: restTasks, remTasks, loc, st,
      hLen, hIdxEq, hInv, hOutM, hVal => by
    unfold validateWStitchTasks at hVal
    refine ebind4_wstrip hVal fun locT _ _ p hLocOut hDimsB hNormOk hCopy hVal4 => ?_; clear hVal
    rcases locT with ⟨srcReg, srcD, srcNorm⟩; rcases p with ⟨dst, stages⟩
    dsimp only at hDimsB hNormOk hCopy hVal4
    have hLocOut := requireSome_ok_dag hLocOut
    obtain rfl : srcD = { outSpec.dims with w := w1 - w0 } := of_decide_eq_true (guardOk_ok_dag hDimsB)
    have hNormOk := guardOk_ok_dag hNormOk
    refine ebind3_wstrip hVal4 fun _ _ _ hEquiv hDisjAll hStageAll hRestVal => ?_; clear hVal4
    have hEquiv := guardOk_ok_dag hEquiv
    have hOiLt : oi < allOuts.size := hLen ▸ Nat.add_lt_add_left (Nat.zero_lt_succ restOuts.length) oi
    have hSpecEq : outSpec = allOuts[oi]'hOiLt := hIdxEq 0 (Nat.zero_lt_succ _)
    rcases hInv.2 outSpec.id srcReg { outSpec.dims with w := w1 - w0 } srcNorm (lookupLoc_mem hLocOut) with
      ⟨hSrcV, tStrip, htStripLu, hSrcM, hSrcN⟩
    obtain ⟨hDstV, st1, hStep1, hOuts1, hDstM1, hOutPres1, hFrame1⟩ :=
      validateDagViewCopy_sound (hwx := hwx) (totalTasks := totalTasks)
        ⟨hSrcV.1, hSrcV.2.1, hSrcV.2.2.1⟩ (hSrcN hNormOk) hInv.1 hSrcM hCopy
    let loc' := if restOuts.any (·.id == outSpec.id) then loc else loc.filter fun e => e.1 != outSpec.id
    have hInv1 : LiveStateMatch out0 vEnvStrip loc' st1 := by
      refine ⟨hOuts1, fun v r d n hm => ?_⟩
      have hmLoc : (v, r, d, n) ∈ loc := by
        dsimp only [loc'] at hm
        cases hAny : restOuts.any (·.id == outSpec.id)
        · simp only [hAny, Bool.false_eq_true, ↓reduceIte] at hm; exact (List.mem_filter.mp hm).1
        · simp only [hAny, ↓reduceIte] at hm; exact hm
      rcases hInv.2 v r d n hmLoc with ⟨hrv, tv, htvLu, hrm, hrn⟩
      exact ⟨hrv, tv, htvLu,
        hFrame1 r d tv hrv hrm (checkDisjointAll_elim hDisjAll v r d n hmLoc)
          (checkStageDisjointAll_elim hStageAll v r d n hmLoc), hrn⟩
    have hOutM1 := wOutputsMatch_after_stitch hGt1 hw032 hw01 hw1 hTail32 hAllOutsH hSliceM
      hOiLt hSpecEq htStripLu hDstV hEquiv hOuts1 hDstM1 hOutPres1 hOutM
    have hLen' : oi + 1 + restOuts.length = allOuts.size := by
      rw [← add_succ_eq_succ_add, ← List.length_cons]; exact hLen
    obtain ⟨stFinal, tsRest, hSplitRest, hNextId, hRunRest, hInRest, hOutF⟩ :=
      validateWStitchTasks_sound (hwx := hwx) (totalTasks := totalTasks)
        hGt1 hw032 hw01 hw1 hTail32 hAllOutsH hSliceM hLen'
        (fun k hk => by
          have hk1 := hIdxEq (k + 1) (Nat.succ_lt_succ hk)
          have hIdx : oi + (k + 1) = oi + 1 + k := add_succ_eq_succ_add oi k
          simpa only [List.getElem_cons_succ, hIdx] using hk1)
        hInv1 hOutM1 hRestVal
    exact ⟨stFinal, task :: tsRest, by rw [hSplitRest]; rfl,
      by rw [hNextId, List.length_cons, ← add_succ_eq_succ_add],
      by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]; exact hRunRest,
      hInRest.trans hOutPres1.1, hOutF⟩
  | _, _, _, _ :: _, [], _, _, _, _, _, _, _, hVal => by cases hVal

/-- Synchronized `lookupDagVal` / `lookupShape` characterization across `List.ofFn` tables
    sharing the same key sequence. -/
private theorem lookup_ofFn_sync {n : Nat} (k : Fin n → ValueId)
    (val1 val2 : Fin n → DagVal) (sh : Fin n → TensorDims) (v : ValueId) :
    (lookupDagVal (List.ofFn fun i => (k i, val1 i)) v = none ∧
     lookupDagVal (List.ofFn fun i => (k i, val2 i)) v = none ∧
     lookupShape (List.ofFn fun i => (k i, sh i)) v = none) ∨
    ∃ i : Fin n, k i = v ∧
     lookupDagVal (List.ofFn fun i => (k i, val1 i)) v = some (val1 i) ∧
     lookupDagVal (List.ofFn fun i => (k i, val2 i)) v = some (val2 i) ∧
     lookupShape (List.ofFn fun i => (k i, sh i)) v = some (sh i) := by
  induction n with
  | zero => exact Or.inl ⟨rfl, rfl, rfl⟩
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, lookupDagVal, lookupDagVal, lookupShape]
    by_cases hEq : k 0 == v
    · right; refine ⟨0, beq_iff_eq.mp hEq, ite_eq_left hEq, ite_eq_left hEq, ite_eq_left hEq⟩
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
      rcases ih (fun i => k i.succ) (fun i => val1 i.succ) (fun i => val2 i.succ) (fun i => sh i.succ) with
        hNone | ⟨i, hki, h1, h2, h3⟩
      · exact Or.inl hNone
      · exact Or.inr ⟨i.succ, hki, h1, h2, h3⟩

private theorem f16NotNaN_iff {u : UInt16} : f16NotNaN u = true ↔ isF16NaN u = false := by
  unfold f16NotNaN isF16NaN; simp only [Bool.not_eq_true']

private theorem dagInputTensor_nonNaN {desc : MultiDagAneDesc} {xs : desc.Inputs}
    {wFull : Nat}
    (hNonNaN : ∀ (ii : Fin desc.runtimeInputs.size)
      (ch : Fin (desc.runtimeInputs[ii]'ii.isLt).dims.c) (r : Fin (desc.runtimeInputs[ii]'ii.isLt).dims.h)
      (col : Fin (desc.runtimeInputs[ii]'ii.isLt).dims.w), isF16NaN (xs ii ch r col) = false)
    (hStNonNaN : ∀ inp ∈ desc.inputs.toList, inp.isStatic = true → inp.dims.w = wFull →
      ∃ ws, inp.staticData? = some ws ∧ ws.all f16NotNaN = true)
    (i : Fin desc.inputs.size) (hW : (desc.inputs[i]'i.isLt).dims.w = wFull)
    (ch : Fin (desc.inputs[i]'i.isLt).dims.c) (r : Fin (desc.inputs[i]'i.isLt).dims.h)
    (col : Fin (desc.inputs[i]'i.isLt).dims.w) :
    isF16NaN (dagInputTensor desc.inputs xs i ch r col) = false := by
  have hAux : ∀ (t : Tensor UInt16 (desc.inputs[i]'i.isLt).dims),
      t = dagInputTensor desc.inputs xs i → isF16NaN (t ch r col) = false := by
    intro t ht
    unfold dagInputTensor at ht
    split at ht
    · rename_i ws hWs
      subst ht
      have hMem : desc.inputs[i]'i.isLt ∈ desc.inputs.toList := Array.getElem_mem_toList i.isLt
      have hSt : (desc.inputs[i]'i.isLt).isStatic = true := by simp only [DagAneInput.isStatic, hWs, Option.isSome_some]
      obtain ⟨ws', hWs', hAll⟩ := hStNonNaN _ hMem hSt hW
      obtain rfl : ws' = ws := Option.some.inj (hWs'.symm.trans hWs)
      unfold wordsToTensor Array.getD
      split
      · rename_i hLt
        exact f16NotNaN_iff.mp ((Array.all_eq_true.mp hAll) _ hLt)
      · rfl
    · subst ht
      dsimp only
      have hCast : ∀ {x y : DagAneInput} (he : x = y) (u : Tensor UInt16 x.dims)
          (c' : Fin y.dims.c) (r' : Fin y.dims.h) (col' : Fin y.dims.w),
          isF16NaN ((he ▸ u) c' r' col') = isF16NaN (u ⟨c'.val, he ▸ c'.isLt⟩ ⟨r'.val, he ▸ r'.isLt⟩ ⟨col'.val, he ▸ col'.isLt⟩) := by
        intro _ _ he _ _ _ _; subst he; rfl
      exact (hCast _ _ ch r col).trans (hNonNaN _ _ _ _)
  exact hAux _ rfl

/-- Full-width input environment where full-width (`w = wFull`) inputs are `neNorm`-normalized
    (matching `w_slice`), while W-broadcast (`w = 1`) inputs are kept exact (read directly). -/
private def wStripNormVal (desc : MultiDagAneDesc) (wFull : Nat) (xs : desc.Inputs)
    (i : Fin desc.inputs.size) : DagVal :=
  ⟨(desc.inputs[i]'i.isLt).dims,
    if (desc.inputs[i]'i.isLt).dims.w == wFull then
      fun ch r col => neNorm (dagInputTensor desc.inputs xs i ch r col)
    else
      dagInputTensor desc.inputs xs i⟩

private def wStripNormEnv (desc : MultiDagAneDesc) (wFull : Nat) (xs : desc.Inputs) : DagEnv :=
  List.ofFn fun i : Fin desc.inputs.size => ((desc.inputs[i]'i.isLt).id, wStripNormVal desc wFull xs i)

private theorem lookup_initMultiDagEnv_sync (desc : MultiDagAneDesc) (xs : desc.Inputs)
    (val2 : Fin desc.inputs.size → DagVal) {v : ValueId} {d : TensorDims} {t : Tensor UInt16 d}
    (hl : lookupDagVal (initMultiDagEnv desc xs) v = some ⟨d, t⟩) :
    ∃ i : Fin desc.inputs.size,
      (⟨(desc.inputs[i]'i.isLt).dims, dagInputTensor desc.inputs xs i⟩ : DagVal) = ⟨d, t⟩ ∧
      lookupDagVal (List.ofFn fun j : Fin desc.inputs.size => ((desc.inputs[j]'j.isLt).id, val2 j)) v = some (val2 i) ∧
      lookupShape (List.ofFn fun j : Fin desc.inputs.size => ((desc.inputs[j]'j.isLt).id, (desc.inputs[j]'j.isLt).dims)) v = some (desc.inputs[i]'i.isLt).dims := by
  rcases lookup_ofFn_sync (fun i : Fin desc.inputs.size => (desc.inputs[i]'i.isLt).id)
      (fun i => ⟨(desc.inputs[i]'i.isLt).dims, dagInputTensor desc.inputs xs i⟩) val2 (fun i => (desc.inputs[i]'i.isLt).dims) v with
      ⟨hN, _, _⟩ | ⟨i, _, h1, h2, h3⟩
  · rw [initMultiDagEnv, hN] at hl; cases hl
  · rw [initMultiDagEnv, h1, Option.some.injEq] at hl; exact ⟨i, hl, h2, h3⟩

private theorem dagInputShapeEnv_toList_ofFn (desc : MultiDagAneDesc) :
    dagInputShapeEnv desc.inputs.toList = List.ofFn fun i : Fin desc.inputs.size => ((desc.inputs[i]'i.isLt).id, (desc.inputs[i]'i.isLt).dims) := by
  have haux : ∀ (l : List DagAneInput), dagInputShapeEnv l = l.map fun inp => (inp.id, inp.dims) := by
    intro l; induction l with | nil => rfl | cons _ _ ih => exact congrArg _ ih
  rw [haux]
  exact List.ext_getElem (by rw [List.length_map, List.length_ofFn, Array.length_toList])
    fun i _ _ => by simp only [List.getElem_map, List.getElem_ofFn, Array.getElem_toList]; rfl

private theorem wStrip_init_norm_rel
    {desc : MultiDagAneDesc} {xs : desc.Inputs} {wFull : Nat}
    (hNonNaN : ∀ (ii : Fin desc.runtimeInputs.size)
      (ch : Fin (desc.runtimeInputs[ii]'ii.isLt).dims.c) (r : Fin (desc.runtimeInputs[ii]'ii.isLt).dims.h)
      (col : Fin (desc.runtimeInputs[ii]'ii.isLt).dims.w), isF16NaN (xs ii ch r col) = false)
    (hStNonNaN : ∀ inp ∈ desc.inputs.toList, inp.isStatic = true → inp.dims.w = wFull →
      ∃ ws, inp.staticData? = some ws ∧ ws.all f16NotNaN = true) :
    WEnvNormRel (dagInputShapeEnv desc.inputs.toList)
      (initMultiDagEnv desc xs)
      (wStripNormEnv desc wFull xs) := by
  intro v d t1 hl
  rw [dagInputShapeEnv_toList_ofFn]
  obtain ⟨i, hEq, h2, h3⟩ := lookup_initMultiDagEnv_sync desc xs (wStripNormVal desc wFull xs) hl
  cases hEq
  refine ⟨_, h2, (fun hContra => by rw [h3] at hContra; cases hContra), fun ch r col => ?_⟩
  cases hW : ((desc.inputs[i]'i.isLt).dims.w == wFull)
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact Or.inl rfl
  · simp only [↓reduceIte]
    exact Or.inr ⟨dagInputTensor_nonNaN hNonNaN hStNonNaN i (beq_iff_eq.mp hW) ch r col, rfl⟩

private theorem validateWStripLoop_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {desc : MultiDagAneDesc} {baseLoc : LiveLocMap}
    {lastUse : ValueId → Nat} {wFull stripW sCount totalTasks : Nat}
    {xs : desc.Inputs} {envFinal : List (ValueId × TensorDims)} {vEnvNormOut : DagEnv}
    {st0 : ProgState}
    (hGt1 : 1 < wFull) (hStripWPos : 0 < stripW) (hStripW32 : stripW % 32 = 0)
    (hSCountEq : sCount = ceilDiv wFull stripW)
    (hAllInsH : ∀ inp ∈ desc.inputs.toList, inp.dims.h = 1 ∧ (inp.dims.w = wFull ∨ inp.dims.w = 1))
    (hAllOutsH : ∀ oi : Fin desc.outputs.size, (desc.outputs[oi]'oi.isLt).dims.h = 1 ∧ (desc.outputs[oi]'oi.isLt).dims.w = wFull)
    (hEligAll : ∀ nd ∈ desc.nodes.toList, checkWStripNodeEligible wFull nd = .ok ())
    (hNodesV : DagNodesValid (dagInputShapeEnv desc.inputs.toList) desc.nodes.toList envFinal)
    (hBaseInputSurf : ∀ v reg d n, (v, reg, d, n) ∈ baseLoc → ∃ addr span, reg.target = .inputSurf addr span)
    (hBaseMatch0 : LiveStateMatch out0 (initMultiDagEnv desc xs) baseLoc st0)
    (hEvNorm : evalDagNodes (wStripNormEnv desc wFull xs) desc.nodes.toList = some vEnvNormOut) :
    ∀ (rem s taskId : Nat) (tasks : List DecodedTask) (st : ProgState),
      rem = sCount - s →
      st.inputs = st0.inputs →
      WOutputsMatch out0 desc.outputs vEnvNormOut (min wFull (s * stripW)) (min wFull (s * stripW)) 0 st →
      validateWStripLoop hwx info out0 desc
        (baseLoc.filter fun e => e.2.2.1.w == wFull)
        (baseLoc.filter fun e => e.2.2.1.w == 1)
        lastUse wFull stripW sCount totalTasks
        s taskId tasks = .ok () →
      ∃ stFinal,
        Machine.runTasksFrom hwx info totalTasks taskId tasks st = .ok stFinal ∧
        WOutputsMatch out0 desc.outputs vEnvNormOut
          (min wFull (sCount * stripW)) (min wFull (sCount * stripW)) 0 stFinal
  | 0, s, _, tasks, st, hRem, _, hOutM, hLoop => by
    have hsGe : sCount ≤ s := Nat.le_of_sub_eq_zero hRem.symm
    unfold validateWStripLoop at hLoop; simp only [hsGe, ↓reduceIte] at hLoop
    have hEmpty := guardOk_ok_dag hLoop
    obtain rfl : tasks = [] := by cases tasks with | nil => rfl | cons _ _ => cases hEmpty
    have hMinEq := StripHelpers.min_eq_of_ge_left (hSCountEq ▸ StripHelpers.ceilDiv_mul_ge hStripWPos) (Nat.mul_le_mul_right stripW hsGe)
    exact ⟨st, rfl, hMinEq ▸ hOutM⟩
  | rem + 1, s, taskId, tasks, st, hRem, hStIn, hOutM, hLoop => by
    obtain ⟨hsLt, hRemNext⟩ := StripHelpers.sub_eq_succ_lt hRem
    unfold validateWStripLoop at hLoop; simp only [Nat.not_le.mpr hsLt, ↓reduceIte] at hLoop
    obtain ⟨hBandOk, hLoop1⟩ := bind_guard_ok hLoop
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hBandOk
    obtain ⟨⟨locAfterSlice, afterSliceId, afterSliceTasks⟩, ⟨afterStitchId, remTasks⟩, hSliceVal, hStepsVal, hRestLoop⟩ :=
      except_bind_2 hLoop1
    dsimp only at hStepsVal hRestLoop
    let w0 := (stripOutBand wFull stripW s).1; let w1 := (stripOutBand wFull stripW s).2
    have hw01 : w0 < w1 := hBandOk.1; have hw1Le : w1 ≤ wFull := hBandOk.2
    have hNe1 : wFull ≠ 1 := Nat.ne_of_gt hGt1
    have hTail32 : w1 < wFull → (w1 - w0) % 32 = 0 := fun hlt => by
      have hLe : s * stripW + stripW ≤ wFull :=
        (Nat.le_total wFull (s * stripW + stripW)).elim (fun h => absurd (Nat.min_eq_left h ▸ hlt) (Nat.lt_irrefl _)) id
      change (min wFull (s * stripW + stripW) - s * stripW) % 32 = 0
      rw [Nat.min_eq_right hLe, Nat.add_sub_cancel_left]; exact hStripW32
    let hInHW : ∀ i : Fin desc.inputs.size,
        (desc.inputs[i]'i.isLt).dims.h = 1 ∧
        ((desc.inputs[i]'i.isLt).dims.w = wFull ∨ (desc.inputs[i]'i.isLt).dims.w = 1) :=
      fun i => hAllInsH (desc.inputs[i]'i.isLt) (Array.getElem_mem_toList i.isLt)
    let stripVal : Fin desc.inputs.size → DagVal := fun i =>
      if hWf : (desc.inputs[i]'i.isLt).dims.w = wFull then
        ⟨{ (desc.inputs[i]'i.isLt).dims with w := w1 - w0 },
          fun ch r dx => neNorm (sliceTensorW (desc.inputs[i]'i.isLt).dims
            (dagInputTensor desc.inputs xs i) w0 w1 (hWf.symm ▸ hw1Le) ch r dx)⟩
      else
        ⟨(desc.inputs[i]'i.isLt).dims, dagInputTensor desc.inputs xs i⟩
    let vEnvStrip0 : DagEnv := List.ofFn fun i : Fin desc.inputs.size => ((desc.inputs[i]'i.isLt).id, stripVal i)
    have hDomStrip0 : ∀ k, (lookupDagVal vEnvStrip0 k).isSome =
        (lookupShape (stripShapeEnvW wFull (w1 - w0) (dagInputShapeEnv desc.inputs.toList)) k).isSome := fun k => by
      rw [lookupShape_stripShapeEnvW, dagInputShapeEnv_toList_ofFn]
      rcases lookup_ofFn_sync (fun i : Fin desc.inputs.size => (desc.inputs[i]'i.isLt).id)
          stripVal stripVal (fun i => (desc.inputs[i]'i.isLt).dims) k with ⟨h1, _, h3⟩ | ⟨_, _, h1, _, h3⟩ <;>
        rw [h1, h3] <;> rfl
    have hSliceNorm : ∀ v d t, lookupDagVal (initMultiDagEnv desc xs) v = some ⟨d, t⟩ → (hdw : d.w = wFull) →
        lookupDagVal vEnvStrip0 v = some ⟨{ d with w := w1 - w0 }, fun ch r dx => neNorm (sliceTensorW d t w0 w1 (hdw.symm ▸ hw1Le) ch r dx)⟩ := by
      intro v d t hl hdw; obtain ⟨i, hEq, h2, _⟩ := lookup_initMultiDagEnv_sync desc xs stripVal hl; cases hEq
      rw [h2]; dsimp only [stripVal]; simp only [hdw, ↓reduceDIte]
    have hBcastInv : LiveStateMatch out0 vEnvStrip0 (baseLoc.filter fun e => e.2.2.1.w == 1) st := by
      refine ⟨⟨hOutM.choose, hOutM.choose_spec.1⟩, fun v reg d normed hm => ?_⟩
      rcases List.mem_filter.mp hm with ⟨hmBase, hdW1B⟩
      have hdW1 : d.w = 1 := beq_iff_eq.mp hdW1B
      obtain ⟨hRegV, t, htl, hRegM, hRegN⟩ := hBaseMatch0.2 v reg d normed hmBase
      obtain ⟨i, hEq, h2, _⟩ := lookup_initMultiDagEnv_sync desc xs stripVal htl
      cases hEq
      have hNotFull : ¬ (desc.inputs[i]'i.isLt).dims.w = wFull := fun hF => hNe1 (hF.symm.trans hdW1)
      refine ⟨hRegV, _, by rw [h2]; dsimp only [stripVal]; simp only [hNotFull, ↓reduceDIte],
        regionMatches_of_inputSurf_inputs_eq hStIn (hBaseInputSurf v reg _ normed hmBase) hRegM, hRegN⟩
    have hSlM : ∀ v reg d n, (v, reg, d, n) ∈ (baseLoc.filter fun e => e.2.2.1.w == wFull) →
        RegionValid reg d ∧ d.h = 1 ∧ d.w = wFull ∧
        (∃ addr span, reg.target = .inputSurf addr span) ∧
        ∃ t : Tensor UInt16 d, lookupDagVal (initMultiDagEnv desc xs) v = some ⟨d, t⟩ ∧ RegionMatches st reg d t := by
      intro v reg d n hm
      rcases List.mem_filter.mp hm with ⟨hmBase, hdWFB⟩
      obtain ⟨hRegV, t, htl, hRegM, _⟩ := hBaseMatch0.2 v reg d n hmBase
      obtain ⟨i, hEq, _, _⟩ := lookup_initMultiDagEnv_sync desc xs stripVal htl
      cases hEq
      have hTgt := hBaseInputSurf v reg _ n hmBase
      exact ⟨hRegV, (hInHW i).1, beq_iff_eq.mp hdWFB, hTgt, _, htl,
        regionMatches_of_inputSurf_inputs_eq hStIn hTgt hRegM⟩
    obtain ⟨stAfterSlice, tsSlice, hSplitSlice, hAfterSliceId, hRunSlice, hInSlice, hOutSlice, hInvAfterSlice⟩ :=
      validateWSliceTasks_sound (hwx := hwx) (totalTasks := totalTasks) hw01 hw1Le hSliceNorm hSlM hBcastInv hSliceVal
    obtain ⟨vEnvStripF, stAfterNodes, tsNodes, _, _, _,
        hSplitNodes, hAfterNodesId, hEvStrip, hRunNodes, hInvAfterNodes, hContVal, hInNodes, hOutNodes⟩ :=
      validateDagStepsWithCont_sound (forbidOutputSurf := true)
        (dagNodesValid_stripNodeW hGt1 (Nat.sub_pos_of_lt hw01) hNodesV hEligAll) hDomStrip0 hInvAfterSlice hStepsVal
    have hSliceMatch0 : WEnvSliceMatch wFull w0 w1 hw1Le (wStripNormEnv desc wFull xs) vEnvStrip0 := by
      intro v d t hl
      rcases lookup_ofFn_sync (fun i : Fin desc.inputs.size => (desc.inputs[i]'i.isLt).id)
          (wStripNormVal desc wFull xs) stripVal (fun i => (desc.inputs[i]'i.isLt).dims) v with
        ⟨hN, _, _⟩ | ⟨i, _, h1, h2, _⟩
      · rw [wStripNormEnv, hN] at hl; cases hl
      · rw [wStripNormEnv, h1, Option.some.injEq] at hl
        dsimp only [wStripNormVal] at hl; cases hl
        refine ⟨(hInHW i).1, ?_⟩
        rcases (hInHW i).2 with hWf | hW1
        · left
          refine ⟨hWf, ?_⟩
          rw [h2]; dsimp only [stripVal]
          simp only [hWf, beq_self_eq_true, ↓reduceDIte, ↓reduceIte]
          rfl
        · right
          refine ⟨hW1, ?_⟩
          have hNotFull : ¬ (desc.inputs[i]'i.isLt).dims.w = wFull := fun hF => hNe1 (hF.symm.trans hW1)
          rw [h2]; dsimp only [stripVal]
          simp only [hNotFull, beq_eq_false_iff_ne.mpr hNotFull, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
    obtain ⟨vEnvStripF', hEvStrip', hSliceMatchF⟩ := evalDagNodes_stripNodeW hGt1 hw01 hw1Le hEligAll hSliceMatch0 hEvNorm
    obtain rfl : vEnvStripF = vEnvStripF' := Option.some.inj (hEvStrip.symm.trans hEvStrip')
    obtain ⟨_, _, hStitchVal⟩ := except_bind_ok hContVal
    have hMinPrev : min wFull (s * stripW) = w0 :=
      Nat.min_eq_right (Nat.le_of_lt (StripHelpers.stripOutBand_lt_full hStripWPos (hSCountEq ▸ hsLt)))
    have hOutMNodes : WOutputsMatch out0 desc.outputs vEnvNormOut w0 w1 0 stAfterNodes := by
      rcases hOutM with ⟨y, hy, hCells⟩
      exact ⟨y, by rw [hOutNodes rfl, hOutSlice, hy], fun j tj hLu ch r col hCond =>
        hCond.elim (fun hLt0 => hCells j tj hLu ch r col (Or.inl (hMinPrev.symm ▸ hLt0))) (fun h => absurd h.1 (Nat.not_lt_zero _))⟩
    obtain ⟨stAfterStitch, tsStitch, hSplitStitch, hAfterStitchId, hRunStitch, hInStitch, hOutAfterStitch⟩ :=
      validateWStitchTasks_sound (hwx := hwx) (totalTasks := totalTasks)
        hGt1 (mul_mod_zero_of_right hStripW32) hw01 hw1Le hTail32 hAllOutsH hSliceMatchF
        (Nat.zero_add _ ▸ Array.length_toList) (fun _ _ => by simp only [Array.getElem_toList, Nat.zero_add])
        hInvAfterNodes hOutMNodes hStitchVal
    have hInNext : stAfterStitch.inputs = st0.inputs :=
      hInStitch.trans (hInNodes.trans (hInSlice.trans hStIn))
    have hMinNext : min wFull ((s + 1) * stripW) = w1 := by rw [Nat.add_mul, Nat.one_mul]; rfl
    have hOutNext : WOutputsMatch out0 desc.outputs vEnvNormOut
        (min wFull ((s + 1) * stripW)) (min wFull ((s + 1) * stripW)) 0 stAfterStitch := by
      rcases hOutAfterStitch with ⟨y', hy', hCells'⟩
      refine ⟨y', hy', fun j tj hLu ch r col hCond =>
        hCells' j tj hLu ch r col (Or.inr ⟨j.isLt, by rw [hMinNext] at hCond; exact hCond.elim id And.right⟩)⟩
    obtain ⟨stFinal, hRunRest, hOutFinal⟩ :=
      validateWStripLoop_sound hGt1 hStripWPos hStripW32 hSCountEq hAllInsH hAllOutsH hEligAll
        hNodesV hBaseInputSurf hBaseMatch0 hEvNorm rem (s + 1) afterStitchId remTasks stAfterStitch hRemNext hInNext hOutNext hRestLoop
    refine ⟨stFinal, ?_, hOutFinal⟩
    rw [show tasks = tsSlice ++ (tsNodes ++ (tsStitch ++ remTasks)) by rw [hSplitSlice, hSplitNodes, hSplitStitch],
        runTasksFrom_append_dag, hRunSlice]
    simp only [bind, Except.bind, ← hAfterSliceId]
    rw [runTasksFrom_append_dag, hRunNodes]
    simp only [bind, Except.bind, ← hAfterNodesId]
    rw [runTasksFrom_append_dag, hRunStitch]
    simp only [bind, Except.bind, ← hAfterStitchId]; exact hRunRest

-- ============================================================================
-- 8. Top-Level W-Strip Soundness Theorems
-- ============================================================================

private theorem ex_bind_ite_ws {ε α β : Type} {c : Prop} [Decidable c]
    {x y : Except ε α} {f : α → Except ε β} {b : β}
    (h : (if c then x >>= f else y >>= f) = .ok b) : ∃ a, f a = .ok b := by
  by_cases hc : c <;> (simp only [hc, ↓reduceIte] at h; obtain ⟨a, _, hf⟩ := ProofHelpers.except_bind_ok h; exact ⟨a, hf⟩)

/-- Reusable Translation Validator soundness theorem for W/sequence-stripped (`stripAxis = 3`)
    multi-output DAGs (`validateWStripDagHwx`), supporting `[1, C, 1, 1]` / `[1, 1, 1, 1]`
    broadcast inputs and bundled static constants under the non-NaN runtime input precondition
    required by `w_slice` (`neNorm`). -/
theorem validateWStripDagHwx_sound
    (aneIn aneOut : AneProgram) (hwx : ByteArray) (info : HwxInfo)
    (strict : Bool := false)
    (desc : MultiDagAneDesc)
    (hDesc : extractMultiDagAne? aneIn = some desc)
    (hVal : validateWStripDagHwx aneIn aneOut hwx info strict = .ok ())
    (xs : desc.Inputs)
    (hNonNaN : ∀ (ii : Fin desc.runtimeInputs.size)
      (ch : Fin desc.runtimeInputs[ii].dims.c) (r : Fin desc.runtimeInputs[ii].dims.h) (col : Fin desc.runtimeInputs[ii].dims.w),
      isF16NaN (xs ii ch r col) = false) :
    ∃ y, Machine.runProgram hwx info (desc.hwxInputSurfaces xs) = .ok #[y] ∧
      ∀ (oi : Fin desc.outputs.size)
        (ch : Fin desc.outputs[oi].dims.c) (r : Fin desc.outputs[oi].dims.h)
        (col : Fin desc.outputs[oi].dims.w),
        elemAt desc.outputs[oi].dims (packedOutOffset desc.outputs oi.val) y ch r col =
          some (desc.eval (extractMultiDagAne_valid hDesc) xs oi ch r col) := by
  unfold validateWStripDagHwx at hVal; rw [hDesc] at hVal
  refine ebind_wstrip hVal fun _ _ hVal0 => ?_; clear hVal
  refine ebind5_wstrip hVal0 fun _ _ _ _ out0Spec _ _ hStripWOk _ _ hVal1 => ?_; clear hVal0
  have hStripWOk := guardOk_ok_dag hStripWOk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hStripWOk
  refine ebind5_wstrip hVal1 fun _ _ _ _ _ hOut0DimsB hSCountB hInsLoop hOutsLoop hNodesLoop hVal2 => ?_; clear hVal1
  have hOut0Dims := guardOk_ok_dag hOut0DimsB
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hOut0Dims
  have hGt1 : 1 < out0Spec.dims.w := Nat.lt_of_le_of_lt hStripWOk.1 hOut0Dims.2
  refine ebind5_wstrip hVal2 fun text tasks _ _ _ hSlice hDecode hTGe hInSzB hOutSzB hVal3 => ?_; clear hVal2
  refine ebind3_wstrip hVal3 fun _ _ out0 hInNdB hOutNdB hOut0 hVal4 => ?_; clear hVal3
  dsimp only at hVal4; obtain ⟨_, hVal5⟩ := ex_bind_ite_ws hVal4; clear hVal4
  refine ebind_wstrip hVal5 fun baseLoc hBaseLoc hLoop => ?_; clear hVal5
  rw [← Array.forIn_toList] at hInsLoop hOutsLoop hNodesLoop
  have hSCountEq := beq_iff_eq.mp (guardOk_ok_dag hSCountB)
  have hInEach : ∀ inp ∈ desc.inputs.toList,
      (inp.dims.h = 1 ∧ (inp.dims.w = out0Spec.dims.w ∨ inp.dims.w = 1)) ∧
      (inp.isStatic = true → inp.dims.w = out0Spec.dims.w →
        ∃ ws, inp.staticData? = some ws ∧ ws.all f16NotNaN = true) := fun inp hm => by
    have hStep := forIn_list_except_unit hInsLoop inp hm
    unfold checkWStripInputEligible at hStep
    obtain ⟨hD, hRest⟩ := bind_guard_ok hStep
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hD
    refine ⟨hD, fun hSt hW => ?_⟩
    simp only [hSt, hW, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hRest
    obtain ⟨ws, hWs, hRest2⟩ := ProofHelpers.except_bind_ok hRest
    exact ⟨ws, requireSome_ok_dag hWs, guardOk_ok_dag hRest2⟩
  have hAllInsH : ∀ inp ∈ desc.inputs.toList, inp.dims.h = 1 ∧ (inp.dims.w = out0Spec.dims.w ∨ inp.dims.w = 1) :=
    fun inp hm => (hInEach inp hm).1
  have hStNonNaN : ∀ inp ∈ desc.inputs.toList, inp.isStatic = true → inp.dims.w = out0Spec.dims.w →
      ∃ ws, inp.staticData? = some ws ∧ ws.all f16NotNaN = true :=
    fun inp hm => (hInEach inp hm).2
  have hAllOutsH : ∀ oi : Fin desc.outputs.size, (desc.outputs[oi]'oi.isLt).dims.h = 1 ∧ (desc.outputs[oi]'oi.isLt).dims.w = out0Spec.dims.w := fun oi => by
    have := guardOk_ok_dag (forIn_list_except_unit hOutsLoop (desc.outputs[oi]'oi.isLt) (Array.getElem_mem_toList oi.isLt))
    simpa only [Bool.and_eq_true, beq_iff_eq] using this
  have hEligAll := forIn_list_except_unit hNodesLoop
  have hInSz := beq_iff_eq.mp (guardOk_ok_dag hInSzB)
  have hOutsEq := array_eq_singleton_of_size_one (beq_iff_eq.mp (guardOk_ok_dag hOutSzB)) (requireSome_ok_dag hOut0)
  have hInNdB := guardOk_ok_dag hInNdB; have hOutNdB := guardOk_ok_dag hOutNdB
  rcases extractMultiDagAne_valid hDesc with ⟨_, _, _, _, hIdNd, hInPos, envFinal, hNodesV, hOutsSpec⟩
  obtain ⟨hHwxSz, hHwxAllSz, hBaseMatch0⟩ :=
    init_dag_progState xs hInSz hOutsEq hInNdB hIdNd hInPos hBaseLoc (fun hc => by cases hc)
  let st0 : ProgState := {
    inputs := (info.surfaces.filter (·.direction == .input)).zip (desc.hwxInputSurfaces xs)
    outputs := (info.surfaces.filter (·.direction == .output)).map fun s => (s, Array.replicate (s.span.toNat / 2) none)
    l2 := #[], scratch := #[]
  }
  obtain ⟨vEnvRawOut, hEvRaw, hShapesRaw⟩ := evalDagNodes_valid (initMultiDagEnv_shapesMatch desc xs) hNodesV
  obtain ⟨vEnvNormOut, hEvNorm, hRelFinal⟩ :=
    evalDagNodes_wStrip_neNorm hEligAll (wStrip_init_norm_rel hNonNaN hStNonNaN) hEvRaw
  obtain ⟨stFinal, hRunAll, ⟨y, hyEq, hAllCols⟩⟩ :=
    validateWStripLoop_sound (st0 := st0) hGt1 hStripWOk.1 hStripWOk.2 hSCountEq hAllInsH hAllOutsH hEligAll
      hNodesV (initDagLoc_inputSurf hBaseLoc) hBaseMatch0 hEvNorm aneOut.stripCount 0 0 tasks.toList st0 (Nat.sub_zero _).symm rfl
      ⟨Array.replicate (out0.span.toNat / 2) none, by simp only [st0, hOutsEq, Array.map_singleton],
        fun _ _ _ _ _ _ hCond => by
          rcases hCond with h | ⟨h, _⟩
          · rw [Nat.zero_mul, Nat.min_zero] at h; exact absurd h (Nat.not_lt_zero _)
          · exact absurd h (Nat.not_lt_zero _)⟩ hLoop
  rw [Nat.min_eq_left (hSCountEq ▸ StripHelpers.ceilDiv_mul_ge hStripWOk.1)] at hAllCols
  refine ⟨y, runProgram_of_tasks hSlice hDecode (of_decide_eq_true (guardOk_ok_dag hTGe)) hInNdB hOutNdB
      hHwxSz hHwxAllSz hRunAll hyEq, fun oi ch r col => ?_⟩
  rcases hOutsSpec (desc.outputs[oi]'oi.isLt) (Array.getElem_mem_toList oi.isLt) with ⟨hOutNone0, hOutShape⟩
  obtain ⟨tRaw, htRawLu⟩ := hShapesRaw (desc.outputs[oi]'oi.isLt).id (desc.outputs[oi]'oi.isLt).dims hOutShape
  obtain ⟨tNorm, htNormLu, htEqOfNone, _⟩ := hRelFinal (desc.outputs[oi]'oi.isLt).id (desc.outputs[oi]'oi.isLt).dims tRaw htRawLu
  obtain rfl : tNorm = tRaw := htEqOfNone hOutNone0
  have hEvalEq : desc.evalTensor xs oi = some tNorm := by
    unfold MultiDagAneDesc.evalTensor; rw [hEvRaw]; dsimp only; rw [htRawLu]; simp only [↓reduceDIte]
  rw [show desc.eval (extractMultiDagAne_valid hDesc) xs oi = tNorm by unfold MultiDagAneDesc.eval; simp only [hEvalEq, Option.get_some]]
  exact hAllCols oi tNorm htNormLu ch r col (Or.inl ((hAllOutsH oi).2 ▸ col.isLt))

/-- When `validateWStripDagHwx` succeeds with `strict = true`, `aneIn` is guaranteed to be a
    `MultiDagAneProgram`. -/
theorem validateWStripDagHwx_strict_extract
    {aneIn aneOut : AneProgram} {hwx : ByteArray} {info : HwxInfo}
    (hVal : validateWStripDagHwx aneIn aneOut hwx info true = .ok ()) :
    MultiDagAneProgram aneIn := by
  unfold validateWStripDagHwx at hVal
  cases hExt : extractMultiDagAne? aneIn with
  | none => rw [hExt] at hVal; cases hVal
  | some _ => simp only [MultiDagAneProgram, hExt, Option.isSome_some]

end Vane.Proofs
