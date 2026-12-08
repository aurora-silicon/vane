module

public import Vane.Spec.FrozenStripE2E
import all Vane.Backend.SyncAndEmit
import all Vane.Backend.ValidateDag
import Vane.Proofs.CoreIR
import Vane.Proofs.ProofHelpers
import Vane.Proofs.StripHelpers
import Vane.Proofs.BackendDag
import Vane.Proofs.BackendWStripDag
import Vane.Proofs.ConcurrentSync.Core
import Vane.Proofs.CoreToHwx
import Vane.Proofs.DonatedConcurrent
import Vane.Proofs.MachineFootprint.Refinement
public import Vane.Backend.ValidateStripDag
public import Vane.Backend.ValidateWStripDag

public section

/-!
# Verified End-to-End Spatial H-Strip Splitting Soundness Proof

Proves:
1. Row-band coverage (`ceilDiv_mul_ge`, `stripOutBand_lt_full`) and multi-channel strip write
   preservation (`writeRegion_preserves_other_strip_rows`) via `MemPort.inWrittenRow`.
2. Exact 1x1 and 3x3 strip-slice convolution equivalence (`strip_neConv_eval_eq`).
3. Single-strip soundness (`validateStripSteps_sound`) and outer strip induction
   (`validateStripLoop_sound` → `validateStripDagHwx_sound`).
4. Top-level theorems:
   - `backend_strip_dag_sound : Vane.Spec.S_c2_strip_dag`
   - `s_c2_strip_dag_unfolded`
   - `e2e_core_to_hwx_strip_concurrent_sound : Vane.Spec.S_e2e_core_to_hwx_strip_concurrent`
   - `s_e2e_core_to_hwx_strip_concurrent_unfolded`
-/

namespace Vane.Proofs

open Vane.Binary Vane.Float16 Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify
open Vane.Lut Vane.Pe Vane.Tiling Vane.IR Vane.Ane
open Vane.Backend.Cascade Vane.Backend.LayoutSelect Vane.Backend.ValidatePe
open Vane.Backend.ValidateNeAct Vane.Backend.ValidateDag Vane.Backend.ValidateStripDag
open Vane.Backend.ValidateWStripDag Vane.Backend.SyncAndEmit
open Vane.Spec Vane.Spec.Machine Vane.Spec.ConcurrentMachine Vane.Spec.MachineMicroOp
open Vane.Proofs Vane.Proofs.ProofHelpers

-- ============================================================================
-- 0. Compact Zero-Omega Arithmetic Helpers
-- ============================================================================

private theorem mod16_of_two_mul_mod8 {x : Nat} (h : x % 8 = 0) : (2 * x) % 16 = 0 := by
  have hdm := Nat.div_add_mod x 8; rw [h, Nat.add_zero] at hdm; rw [← hdm, ← Nat.mul_assoc, Nat.mul_comm 16]; exact Nat.mul_mod_left _ 16

private theorem bind_guard_ok_3_sd {β : Type} {c1 c2 c3 : Bool} {m1 m2 m3 : String} {k : Except String β} {r : β}
    (h : (guardOk c1 m1 >>= fun _ => guardOk c2 m2 >>= fun _ => guardOk c3 m3 >>= fun _ => k) = .ok r) :
    c1 = true ∧ c2 = true ∧ c3 = true ∧ k = .ok r :=
  let ⟨h1, h2, h⟩ := bind_guard_ok_2 h; let ⟨h3, h⟩ := bind_guard_ok h; ⟨h1, h2, h3, h⟩

private theorem int_sub_toNat_lt {a b n : Nat} (h0 : 0 ≤ (a : Int) - (b : Int)) (hLt : (a : Int) - (b : Int) < (n : Int)) :
    ((a : Int) - (b : Int)).toNat < n := Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg h0]; exact hLt)

-- ============================================================================
-- 1. Row-Band Geometry, Strip Coverage & Multi-Channel Frame Preservation
-- ============================================================================

private theorem tensorDims_eq_of_with_h {d1 d2 : TensorDims} {h' : Nat}
    (h1 : { d1 with h := h' } = { d2 with h := h' }) (hh : d1.h = d2.h) : d1 = d2 := by
  cases d1; cases d2; simp only [TensorDims.mk.injEq] at h1 ⊢; exact ⟨h1.1, hh, h1.2.2⟩

theorem ceilDiv_mul_ge {a b : Nat} (hb : 0 < b) : a ≤ ceilDiv a b * b :=
  StripHelpers.ceilDiv_mul_ge hb

theorem stripOutBand_lt_full {hFull hOut s : Nat} (hb : 0 < hOut)
    (hs : s < ceilDiv hFull hOut) : s * hOut < hFull :=
  StripHelpers.stripOutBand_lt_full hb hs

private theorem surfOffset_sub_mod_ge (d : TensorDims) {y0 y1 ch r col : Nat}
    (hy01 : y0 < y1) (hy1 : y1 ≤ d.h) (hr : r < d.h) (hcol : col < d.w)
    (hOther : r < y0 ∨ y1 ≤ r) (hge : y0 * surfRow d ≤ surfOffset d ch r col) :
    (y1 - y0) * surfRow d ≤ (surfOffset d ch r col - y0 * surfRow d) % surfPlane d := by
  have hcolLt : 2 * col < surfRow d :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hcol Nat.two_pos) (alignUp64_ge _)
  have hFinish : ∀ (q k : Nat), k < d.h → y1 - y0 ≤ k →
      surfOffset d ch r col - y0 * surfRow d = q * (d.h * surfRow d) + (k * surfRow d + 2 * col) →
      (y1 - y0) * surfRow d ≤ (surfOffset d ch r col - y0 * surfRow d) % surfPlane d := by
    intro q k hk hgeK hDiff
    have hRemLt : k * surfRow d + 2 * col < d.h * surfRow d := mul_add_lt_mul hk hcolLt
    change (y1 - y0) * surfRow d ≤ (surfOffset d ch r col - y0 * surfRow d) % (d.h * surfRow d)
    rw [hDiff, (div_mod_linear (a := q) hRemLt).2]
    exact Nat.le_trans (Nat.mul_le_mul_right _ hgeK) (Nat.le_add_right _ _)
  rcases hOther with hrLt | hrGe
  · have hchPos : 0 < ch := Nat.pos_of_ne_zero fun hc0 => by
      have hge0 : y0 * surfRow d ≤ r * surfRow d + 2 * col := by
        simpa only [surfOffset, hc0, Nat.zero_mul, Nat.zero_add] using hge
      exact Nat.not_lt.mpr hge0 (mul_add_lt_mul hrLt hcolLt)
    have hy0LeDh : y0 ≤ d.h := Nat.le_trans (Nat.le_of_lt hy01) hy1
    have hDiff : surfOffset d ch r col - y0 * surfRow d =
        (ch - 1) * (d.h * surfRow d) + ((d.h + r - y0) * surfRow d + 2 * col) := by
      change ch * (d.h * surfRow d) + r * surfRow d + 2 * col - y0 * surfRow d = _
      rw [← pred_mul_add hchPos, Nat.add_assoc ((ch - 1) * _), Nat.add_assoc ((ch - 1) * _),
          Nat.add_sub_assoc (Nat.le_trans (Nat.mul_le_mul_right _ hy0LeDh)
            (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))),
          Nat.sub_add_comm (Nat.le_trans (Nat.mul_le_mul_right _ hy0LeDh) (Nat.le_add_right _ _)),
          ← Nat.add_mul, ← Nat.sub_mul]
    have hkLt : d.h + r - y0 < d.h := by
      have := Nat.add_lt_add_left hrLt d.h
      exact Nat.sub_lt_left_of_lt_add (Nat.le_trans hy0LeDh (Nat.le_add_right _ _)) (Nat.add_comm y0 d.h ▸ this)
    have hkGe : y1 - y0 ≤ d.h + r - y0 := Nat.sub_le_sub_right (Nat.le_trans hy1 (Nat.le_add_right _ _)) y0
    exact hFinish (ch - 1) (d.h + r - y0) hkLt hkGe hDiff
  · have hy0LeR : y0 ≤ r := Nat.le_trans (Nat.le_of_lt hy01) hrGe
    have hDiff : surfOffset d ch r col - y0 * surfRow d =
        ch * (d.h * surfRow d) + ((r - y0) * surfRow d + 2 * col) := by
      change ch * (d.h * surfRow d) + r * surfRow d + 2 * col - y0 * surfRow d = _
      rw [Nat.add_assoc (ch * _),
          Nat.add_sub_assoc (Nat.le_trans (Nat.mul_le_mul_right _ hy0LeR) (Nat.le_add_right _ _)),
          Nat.sub_add_comm (Nat.mul_le_mul_right _ hy0LeR), ← Nat.sub_mul]
    exact hFinish ch (r - y0) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hr) (Nat.sub_le_sub_right hrGe y0) hDiff

private theorem outputStripSurfRegion_other_row_outside
    (out0 : ValidatedSurface) (d : TensorDims)
    {y0 y1 ch r col : Nat}
    (hy01 : y0 < y1) (hy1 : y1 ≤ d.h)
    (hr : r < d.h) (hcol : col < d.w)
    (hOther : r < y0 ∨ y1 ≤ r) :
    let p := (outputStripSurfRegion out0 d y0).port
    let b := surfOffset d ch r col
    p.coordOf d.c (y1 - y0) d.w b = none ∧
    p.inWrittenRow d.c (y1 - y0) d.w (p.extent d.c (y1 - y0) d.w) b = false := by
  intro p b
  by_cases hltBase : b < p.base
  · exact ⟨by unfold MemPort.coordOf; exact ite_eq_left hltBase,
           by unfold MemPort.inWrittenRow; simp [p, outputStripSurfRegion, show b < y0 * surfRow d from hltBase]⟩
  · have hRowPos : 0 < surfRow d :=
      Nat.lt_of_lt_of_le (Nat.mul_pos Nat.two_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hcol)) (alignUp64_ge _)
    have hRemGe := surfOffset_sub_mod_ge d hy01 hy1 hr hcol hOther (Nat.le_of_not_lt hltBase)
    have hNotLt : ¬((b - y0 * surfRow d) % surfPlane d / surfRow d < y1 - y0) :=
      Nat.not_lt.mpr ((Nat.le_div_iff_mul_le hRowPos).mpr hRemGe)
    refine ⟨?_, ?_⟩
    · unfold MemPort.coordOf
      simp only [p, outputStripSurfRegion, show ¬(b < y0 * surfRow d) from hltBase, ↓reduceIte,
        hNotLt, false_and, and_false]
    · dsimp only [MemPort.inWrittenRow, p, outputStripSurfRegion]
      split
      · rfl
      · simp only [decide_eq_false hNotLt, Bool.and_false, Bool.false_and]

/-- Writing a horizontal strip `[y0, y1)` through `outputStripSurfRegion` preserves every element
    at all other rows `r < y0 ∨ y1 ≤ r` across ALL channels `0 .. d.c - 1`. -/
theorem writeRegion_preserves_other_strip_rows
    (buf : Surface UInt16) (out0 : ValidatedSurface) (d : TensorDims)
    {y0 y1 : Nat} (hy01 : y0 < y1) (hy1 : y1 ≤ d.h)
    (val : Nat → Nat → Nat → Option UInt16)
    (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w)
    (hOther : r.val < y0 ∨ y1 ≤ r.val) :
    let p := (outputStripSurfRegion out0 d y0).port
    (writeRegion buf p d.c (y1 - y0) d.w (p.extent d.c (y1 - y0) d.w) val).getD
      (surfOffset d ch.val r.val col.val / 2) none =
    buf.getD (surfOffset d ch.val r.val col.val / 2) none := by
  have ⟨hCoord, hRow⟩ :=
    outputStripSurfRegion_other_row_outside out0 d (ch := ch.val) hy01 hy1 r.isLt col.isLt hOther
  exact read_writeRegion_outside_cell buf (surfOffset_even d ch.val r.val col.val) hCoord hRow val

/-- Slice rows `[lo, hi)` out of a global fp16 tensor `t : Tensor UInt16 fullD`. -/
def sliceTensor (fullD : TensorDims) (t : Tensor UInt16 fullD) (lo hi : Nat)
    (hHi : hi ≤ fullD.h) : Tensor UInt16 { fullD with h := hi - lo } :=
  fun ch oy col => t ch ⟨lo + oy.val, StripHelpers.add_lt_of_sub_lt oy.isLt hHi⟩ col

private theorem surfaceOf_getD_stripInputPort (s : ValidatedSurface) (fullD : TensorDims)
    (t : Tensor UInt16 fullD) {inLo inHi : Nat} (hHi : inHi ≤ fullD.h)
    (ch : Fin fullD.c) (oy : Fin (inHi - inLo)) (col : Fin fullD.w) :
    (surfaceOf fullD t).getD
      ((inputStripSurfRegion s fullD inLo).port.offset ch.val oy.val col.val / 2) none =
    some (sliceTensor fullD t inLo inHi hHi ch oy col) := by
  simpa only [inputStripSurfRegion, Nat.mul_zero, Nat.add_zero, Nat.zero_add, sliceTensor] using
    surfaceOf_getD_subWindow fullD t (y0 := inLo) (x0 := 0) (ch := ch) (oy := oy.val) (ox := col.val)
      (StripHelpers.add_lt_of_sub_lt oy.isLt hHi) (by rw [Nat.zero_add]; exact col.isLt)

-- ============================================================================
-- 2. Strip-Slice 1x1 & 3x3 `neConv` Exact Equivalence
-- ============================================================================

private theorem lt_min_iff_of_lt_right {x a b : Nat} (hb : x < b) : x < min a b ↔ x < a := by
  rcases Nat.le_total a b with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h]; exact ⟨fun _ => Nat.lt_of_lt_of_le hb h, fun _ => hb⟩

private theorem strip_halo_row_bridge
    {hFull outLo outHi inLo inHi kh kw pt pl oy ky : Nat}
    (hOutBounds : outLo < outHi ∧ outHi ≤ hFull)
    (hKernel : (kh = 1 ∧ kw = 1 ∧ pt = 0 ∧ pl = 0) ∨ (kh = 3 ∧ kw = 3 ∧ pt = 1 ∧ pl = 1))
    (hHalo : (inLo, inHi) = haloInBand hFull (if kh == 3 then 1 else 0) outLo outHi)
    (hoy : oy < outHi - outLo) (hky : ky < kh) :
    let stripPt := if kh == 3 then stripPadTop outLo else 0
    ((0 ≤ ((oy + ky : Nat) : Int) - (stripPt : Int) ∧
      ((oy + ky : Nat) : Int) - (stripPt : Int) < ((inHi - inLo : Nat) : Int)) ↔
     (0 ≤ (((outLo + oy) + ky : Nat) : Int) - (pt : Int) ∧
      (((outLo + oy) + ky : Nat) : Int) - (pt : Int) < (hFull : Int))) ∧
    (0 ≤ ((oy + ky : Nat) : Int) - (stripPt : Int) →
      ((oy + ky : Nat) : Int) - (stripPt : Int) < ((inHi - inLo : Nat) : Int) →
      inLo + (((oy + ky : Nat) : Int) - (stripPt : Int)).toNat =
      ((((outLo + oy) + ky : Nat) : Int) - (pt : Int)).toNat) := by
  rcases hKernel with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · simp only [show ((1 : Nat) == 3) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      haloInBand, Nat.sub_zero, Nat.add_zero, Prod.mk.injEq] at hHalo ⊢
    rw [Nat.min_eq_right hOutBounds.2] at hHalo
    rcases hHalo with ⟨rfl, rfl⟩
    rw [Nat.lt_one_iff.mp hky, Nat.add_zero, Nat.add_zero]
    simp only [Int.ofNat_zero, Int.sub_zero, Int.natCast_nonneg, true_and, Int.ofNat_lt, Int.toNat_natCast,
      hoy, StripHelpers.add_lt_of_sub_lt hoy hOutBounds.2]
    exact fun _ _ => trivial
  · simp only [show ((3 : Nat) == 3) = true from rfl, ↓reduceIte, haloInBand, Prod.mk.injEq] at hHalo ⊢
    rcases hHalo with ⟨rfl, rfl⟩
    have hOykLt : outLo + oy + ky < outHi + 2 :=
      Nat.lt_of_succ_lt_succ (by rw [Nat.succ_eq_add_one, Nat.add_right_comm (outLo + oy) ky 1]; exact Nat.add_lt_add_of_le_of_lt (Nat.add_lt_of_lt_sub' hoy) hky)
    unfold stripPadTop
    by_cases h0 : outLo = 0
    · subst h0
      simp only [beq_self_eq_true, ↓reduceIte, Nat.not_le.mpr Nat.zero_lt_one, Nat.zero_add, Nat.sub_zero]
      have hBnd : ∀ (hnn : 0 ≤ ((oy + ky : Nat) : Int) - ((1 : Nat) : Int)),
          ((oy + ky : Nat) : Int) - ((1 : Nat) : Int) < ((min hFull (outHi + 1) : Nat) : Int) ↔
          ((oy + ky : Nat) : Int) - ((1 : Nat) : Int) < (hFull : Int) := fun hnn => by
        have h1Le : 1 ≤ oy + ky := Int.ofNat_le.mp (Int.le_of_sub_nonneg hnn)
        have hSub : ((oy + ky : Nat) : Int) - ((1 : Nat) : Int) = ((oy + ky - 1 : Nat) : Int) := (Int.ofNat_sub h1Le).symm
        rw [hSub, Int.ofNat_lt, Int.ofNat_lt]
        exact lt_min_iff_of_lt_right (Nat.sub_lt_right_of_lt_add h1Le (Nat.zero_add oy ▸ hOykLt))
      exact ⟨⟨fun ⟨h1, h2⟩ => ⟨h1, (hBnd h1).mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, (hBnd h1).mpr h2⟩⟩, fun _ _ => trivial⟩
    · have hGe1 : 1 ≤ outLo := Nat.pos_of_ne_zero h0
      simp only [beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte, hGe1,
        Int.ofNat_zero, Int.sub_zero, Int.natCast_nonneg, true_and, Int.ofNat_lt, Int.toNat_natCast]
      have h1LeSum : 1 ≤ outLo + oy + ky := Nat.le_trans hGe1 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      have hSumEq : outLo - 1 + (oy + ky) = outLo + oy + ky - 1 := by
        rw [← Nat.sub_add_comm hGe1, Nat.add_assoc]
      have hSubInt : (((outLo + oy) + ky : Nat) : Int) - ((1 : Nat) : Int) = ((outLo - 1 + (oy + ky) : Nat) : Int) := by
        rw [← Int.ofNat_sub h1LeSum, hSumEq]
      have hLtRight : outLo - 1 + (oy + ky) < outHi + 1 := by
        rw [hSumEq]; exact Nat.sub_lt_right_of_lt_add h1LeSum hOykLt
      rw [hSubInt, Int.toNat_natCast]
      refine ⟨?_, fun _ _ => rfl⟩
      simp only [Int.natCast_nonneg, true_and, Int.ofNat_lt]
      exact ⟨fun h => (lt_min_iff_of_lt_right hLtRight).mp (Nat.add_lt_of_lt_sub' h),
             fun h => Nat.lt_sub_of_add_lt (Nat.add_comm _ _ ▸ (lt_min_iff_of_lt_right hLtRight).mpr h)⟩

private theorem sliceTensor_read_eq {inDims : TensorDims} {inLo inHi ch yL yG x : Nat}
    (t : Tensor UInt16 inDims) (hInHiLe : inHi ≤ inDims.h)
    (hyL : yL < inHi - inLo) (hyG : yG < inDims.h) (hx : x < inDims.w)
    (hIdx : inLo + yL = yG) :
    (if hc : ch < inDims.c ∧ yL < inHi - inLo ∧ x < inDims.w then
      sliceTensor inDims t inLo inHi hInHiLe ⟨ch, hc.1⟩ ⟨yL, hc.2.1⟩ ⟨x, hc.2.2⟩
     else 0x0000) =
    (if hc : ch < inDims.c ∧ yG < inDims.h ∧ x < inDims.w then
      t ⟨ch, hc.1⟩ ⟨yG, hc.2.1⟩ ⟨x, hc.2.2⟩
     else 0x0000) := by
  by_cases hch : ch < inDims.c
  · simp only [hch, hyL, hyG, hx, and_self, ↓reduceDIte, sliceTensor]
    exact congrArg (fun y => t ⟨ch, hch⟩ y ⟨x, hx⟩) (Fin.ext hIdx)
  · simp only [hch, false_and, ↓reduceDIte]

/-- Exact fp16 MAC equivalence between a locally-padded H-strip convolution (`1x1` or `3x3`,
    `sy = sx = 1`, `inLo/inHi = haloInBand`, `stripPt = stripPadTop outLo`) and the global
    full-frame convolution at output row `outLo + oy`. -/
theorem strip_neConv_eval_eq
    {inDims : TensorDims} {hFull outLo outHi inLo inHi kh kw pt pl cinW : Nat}
    {isDw : Bool} (t : Tensor UInt16 inDims)
    {weightAt : Nat → Nat → Nat → UInt16} {biasAt : Nat → UInt16}
    (hInH : inDims.h = hFull)
    (hOutBounds : outLo < outHi ∧ outHi ≤ hFull)
    (hInHiLe : inHi ≤ inDims.h)
    (hKernel : (kh = 1 ∧ kw = 1 ∧ pt = 0 ∧ pl = 0) ∨ (kh = 3 ∧ kw = 3 ∧ pt = 1 ∧ pl = 1))
    (hHalo : (inLo, inHi) = haloInBand hFull (if kh == 3 then 1 else 0) outLo outHi)
    (oc oy ox : Nat) (hoy : oy < outHi - outLo) :
    let stripPt := if kh == 3 then stripPadTop outLo else 0
    let tSlice := sliceTensor inDims t inLo inHi hInHiLe
    let readLocal (ch y x : Nat) : UInt16 :=
      if hc : ch < inDims.c ∧ y < inHi - inLo ∧ x < inDims.w then
        tSlice ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
      else 0x0000
    let readGlobal (ch y x : Nat) : UInt16 :=
      if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
        t ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
      else 0x0000
    evalNeConvPixel (inHi - inLo) inDims.w cinW kh kw 1 1 stripPt pl isDw
      readLocal weightAt biasAt oc oy ox =
    evalNeConvPixel inDims.h inDims.w cinW kh kw 1 1 pt pl isDw
      readGlobal weightAt biasAt oc (outLo + oy) ox := by
  intro stripPt tSlice readLocal readGlobal
  unfold evalNeConvPixel; dsimp only; apply congrArg q15ToFp16
  apply list_foldl_congr; intro _ ci _
  apply array_foldl_congr; intro _ tpOpt htpMem
  cases tpOpt with
  | none => rfl
  | some tp =>
    have ⟨hky, _, _⟩ := convPhaseTapSlots_mem_lt htpMem
    dsimp only; simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_one]
    have hRowBridge := hInH ▸ strip_halo_row_bridge hOutBounds hKernel hHalo hoy hky
    apply congrArg (macAdd _)
    by_cases h1 : 0 ≤ ((oy + tp / kw : Nat) : Int) - (stripPt : Int) ∧
        ((oy + tp / kw : Nat) : Int) - (stripPt : Int) < ((inHi - inLo : Nat) : Int) ∧
        0 ≤ ((ox + tp % kw : Nat) : Int) - (pl : Int) ∧
        ((ox + tp % kw : Nat) : Int) - (pl : Int) < (inDims.w : Int)
    · have h2y := hRowBridge.1.mp ⟨h1.1, h1.2.1⟩
      have h2 : 0 ≤ (((outLo + oy) + tp / kw : Nat) : Int) - (pt : Int) ∧
          (((outLo + oy) + tp / kw : Nat) : Int) - (pt : Int) < (inDims.h : Int) ∧
          0 ≤ ((ox + tp % kw : Nat) : Int) - (pl : Int) ∧
          ((ox + tp % kw : Nat) : Int) - (pl : Int) < (inDims.w : Int) := ⟨h2y.1, h2y.2, h1.2.2⟩
      simp only [h1, h2]
      exact congrArg (macProd · _) (sliceTensor_read_eq t hInHiLe
        (int_sub_toNat_lt h1.1 h1.2.1) (int_sub_toNat_lt h2y.1 h2y.2)
        (int_sub_toNat_lt h1.2.2.1 h1.2.2.2) (hRowBridge.2 h1.1 h1.2.1))
    · have h2 : ¬(0 ≤ (((outLo + oy) + tp / kw : Nat) : Int) - (pt : Int) ∧
          (((outLo + oy) + tp / kw : Nat) : Int) - (pt : Int) < (inDims.h : Int) ∧
          0 ≤ ((ox + tp % kw : Nat) : Int) - (pl : Int) ∧
          ((ox + tp % kw : Nat) : Int) - (pl : Int) < (inDims.w : Int)) := fun h2' =>
        let h1y := hRowBridge.1.mpr ⟨h2'.1, h2'.2.1⟩; h1 ⟨h1y.1, h1y.2, h2'.2.2⟩
      simp only [h1, h2, ↓reduceIte]

/-- Exact quantized integer MAC equivalence between a locally-padded H-strip convolution (`1x1` or `3x3`,
    `sy = sx = 1`, `inLo/inHi = haloInBand`, `stripPt = stripPadTop outLo`) and the global
    full-frame convolution at output row `outLo + oy`. -/
theorem strip_neConvQuantInt_eval_eq
    {inDims : TensorDims} {hFull outLo outHi inLo inHi kh kw pt pl : Nat}
    {wKind : UInt32} {hasZP biasInKernel : Bool} {scalePexp biasShift : Nat} {relu : Bool}
    (t : Tensor UInt16 inDims)
    {codeAt : Nat → Nat → Nat → UInt8} {zpAt : Nat → UInt8}
    {scAt biasAt : Nat → UInt16}
    (hInH : inDims.h = hFull)
    (hOutBounds : outLo < outHi ∧ outHi ≤ hFull)
    (hInHiLe : inHi ≤ inDims.h)
    (hKernel : (kh = 1 ∧ kw = 1 ∧ pt = 0 ∧ pl = 0) ∨ (kh = 3 ∧ kw = 3 ∧ pt = 1 ∧ pl = 1))
    (hHalo : (inLo, inHi) = haloInBand hFull (if kh == 3 then 1 else 0) outLo outHi)
    (oc oy ox : Nat) (hoy : oy < outHi - outLo) :
    let stripPt := if kh == 3 then stripPadTop outLo else 0
    let tSlice := sliceTensor inDims t inLo inHi hInHiLe
    let readLocal (ch y x : Nat) : UInt16 :=
      if hc : ch < inDims.c ∧ y < inHi - inLo ∧ x < inDims.w then
        tSlice ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
      else 0x0000
    let readGlobal (ch y x : Nat) : UInt16 :=
      if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
        t ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
      else 0x0000
    evalNeConvQuantIntPixel (inHi - inLo) inDims.w inDims.c kh kw stripPt pl
      wKind hasZP biasInKernel scalePexp biasShift relu readLocal codeAt zpAt scAt biasAt oc oy ox =
    evalNeConvQuantIntPixel inDims.h inDims.w inDims.c kh kw pt pl
      wKind hasZP biasInKernel scalePexp biasShift relu readGlobal codeAt zpAt scAt biasAt oc (outLo + oy) ox := by
  intro stripPt tSlice readLocal readGlobal
  apply evalNeConvQuantIntPixel_congr (fun _ => rfl) rfl
  · intro ky hky _ _
    have hb := (hInH ▸ strip_halo_row_bridge hOutBounds hKernel hHalo hoy hky).1
    exact ⟨fun h1 => let hy := hb.mp ⟨h1.1, h1.2.1⟩; ⟨hy.1, hy.2, h1.2.2⟩,
           fun h2 => let hy := hb.mpr ⟨h2.1, h2.2.1⟩; ⟨hy.1, hy.2, h2.2.2⟩⟩
  · intro ci _ ky hky kx _ h1 h2
    have hIdx := (hInH ▸ strip_halo_row_bridge hOutBounds hKernel hHalo hoy hky).2 h1.1 h1.2.1
    dsimp only [readLocal, readGlobal, tSlice]
    rw [sliceTensor_read_eq t hInHiLe
      (int_sub_toNat_lt h1.1 h1.2.1) (int_sub_toNat_lt h2.1 h2.2.1)
      (int_sub_toNat_lt h1.2.2.1 h1.2.2.2) hIdx]

-- ============================================================================
-- 3. Single-Strip Invariant & Step Soundness
-- ============================================================================

/-- Graph inputs in `inMap` hold full-frame `surfaceOf` tensors matching `vEnv`. -/
def StripInputMatch (hFull wFull : Nat) (vEnv : DagEnv) (inMap : StripInputMap)
    (st : ProgState) : Prop :=
  ∀ v surf fullD, (v, surf, fullD) ∈ inMap →
    0 < fullD.c ∧ fullD.h = hFull ∧ fullD.w = wFull ∧
    ∃ t : Tensor UInt16 fullD, lookupDagVal vEnv v = some ⟨fullD, t⟩ ∧
      st.readBuf (.inputSurf surf.sect.addr surf.span.toNat) = .ok (surfaceOf fullD t)

/-- Output surface 0 already matches the final mathematical tensor `tOut` on all rows `r < rowBound`. -/
def OutputRowsMatch (out0 : ValidatedSurface) (outDims : TensorDims)
    (tOut : Tensor UInt16 outDims) (rowBound : Nat) (st : ProgState) : Prop :=
  ∃ y, st.outputs = #[(out0, y)] ∧
    ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      r.val < rowBound →
      elem outDims y ch r col = some (tOut ch r col)

/-- Core single-strip translation-validation invariant over `stripLoc`. -/
def StripLiveStateMatch (out0 : ValidatedSurface) (hFull wFull : Nat)
    (vEnv : DagEnv) (inMap : StripInputMap) (stripLoc : StripLiveLocMap)
    (st : ProgState) : Prop :=
  (∃ y, st.outputs = #[(out0, y)]) ∧
  StripInputMatch hFull wFull vEnv inMap st ∧
  ∀ v reg d lo hi, (v, reg, d, lo, hi) ∈ stripLoc →
    lo < hi ∧ hi ≤ hFull ∧
    RegionValid reg d ∧
    ∃ (fullD : TensorDims) (hHi : hi ≤ fullD.h) (t : Tensor UInt16 fullD),
      fullD.h = hFull ∧
      d = { fullD with h := hi - lo } ∧
      lookupDagVal vEnv v = some ⟨fullD, t⟩ ∧
      RegionMatches st reg { fullD with h := hi - lo } (sliceTensor fullD t lo hi hHi)

private theorem lookupStripInput_mem : ∀ {inMap : StripInputMap} {v : ValueId} {s : ValidatedSurface} {d : TensorDims},
    lookupStripInput inMap v = some (s, d) → (v, s, d) ∈ inMap
  | [], _, _, _, h => nomatch h
  | (_, _, _) :: _, _, _, _, h => by
    unfold lookupStripInput at h; split at h
    · rename_i hEq; cases h; rw [beq_iff_eq.mp hEq]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (lookupStripInput_mem h)

private theorem lookupStripLoc_mem : ∀ {loc : StripLiveLocMap} {v : ValueId} {reg : MemRegion} {d : TensorDims} {lo hi : Nat},
    lookupStripLoc loc v = some (reg, d, lo, hi) → (v, reg, d, lo, hi) ∈ loc
  | [], _, _, _, _, _, h => nomatch h
  | (_, _, _, _, _) :: _, _, _, _, _, _, h => by
    unfold lookupStripLoc at h; split at h
    · rename_i hEq; cases h; rw [beq_iff_eq.mp hEq]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (lookupStripLoc_mem h)

private theorem resolveStripInput_sound
    {out0 : ValidatedSurface} {hFull wFull inLo inHi taskId : Nat}
    {vEnv : DagEnv} {inMap : StripInputMap} {stripLoc : StripLiveLocMap} {st : ProgState}
    {v : ValueId} {fullD : TensorDims} {srcReg : MemRegion}
    (hInv : StripLiveStateMatch out0 hFull wFull vEnv inMap stripLoc st)
    (hInH : fullD.h = hFull)
    (hHi : inHi ≤ fullD.h)
    (hRes : resolveStripInput inMap stripLoc v { fullD with h := inHi - inLo } inLo inHi taskId = .ok srcReg) :
    ∃ t : Tensor UInt16 fullD,
      lookupDagVal vEnv v = some ⟨fullD, t⟩ ∧
      RegionMatches st srcReg { fullD with h := inHi - inLo } (sliceTensor fullD t inLo inHi hHi) := by
  unfold resolveStripInput at hRes
  cases hIn : lookupStripInput inMap v with
  | some pair =>
    rcases pair with ⟨surf, inFullD⟩; simp only [hIn] at hRes
    obtain ⟨hDims, hPure⟩ := bind_guard_decide hRes; cases hPure
    have ⟨_, hInFullH, _, t, htLookup, hRead⟩ := hInv.2.1 v surf inFullD (lookupStripInput_mem hIn)
    rcases tensorDims_eq_of_with_h hDims (hInFullH.trans hInH.symm) with rfl
    exact ⟨t, htLookup, surfaceOf inFullD t, hRead, fun ch oy col =>
      surfaceOf_getD_stripInputPort surf inFullD t hHi ch oy col⟩
  | none =>
    simp only [hIn] at hRes
    obtain ⟨⟨locReg, d, vLo, vHi⟩, hLoc, hRest⟩ := bind_requireSome_ok hRes; dsimp only at hRest
    obtain ⟨hCond, hPure⟩ := bind_guard_ok hRest; cases hPure
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
    rcases hCond with ⟨⟨rfl, rfl⟩, rfl⟩
    have ⟨_, _, _, fullD', _, t, hFull'H, hDEq2, htLookup, hRegM⟩ :=
      hInv.2.2 v srcReg { fullD with h := vHi - vLo } vLo vHi (lookupStripLoc_mem hLoc)
    rcases tensorDims_eq_of_with_h hDEq2.symm (hFull'H.trans hInH.symm) with rfl
    exact ⟨t, htLookup, hRegM⟩

private theorem strip_bcastValid {d outD : TensorDims} {stripH : Nat}
    (hPos : 0 < stripH) (hb : BcastValid d outD) :
    BcastValid { d with h := stripH } { outD with h := stripH } :=
  ⟨hb.1, hPos, hb.2.2.1, hb.2.2.2.1, Or.inr rfl, hb.2.2.2.2.2⟩

private theorem sliceTensor_bget {d outD : TensorDims} {lo hi : Nat}
    (hFullGt1 : 1 < outD.h) (hdH : d.h = outD.h) (hHi : hi ≤ outD.h)
    (hbFull : BcastValid d outD)
    (hbStrip : BcastValid { d with h := hi - lo } { outD with h := hi - lo })
    (t : Tensor UInt16 d)
    (ch : Fin outD.c) (oy : Fin (hi - lo)) (col : Fin outD.w) :
    (sliceTensor d t lo hi (hdH.symm ▸ hHi)).bget hbStrip ch oy col =
      t.bget hbFull ch ⟨lo + oy.val, StripHelpers.add_lt_of_sub_lt oy.isLt hHi⟩ col := by
  unfold Tensor.bget sliceTensor; apply congrArg (fun y => t _ y _); apply Fin.ext; dsimp only
  unfold Machine.bcastIdx
  have hne : (d.h == 1) = false := beq_false_of_ne (Nat.ne_of_gt (hdH.symm ▸ hFullGt1))
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i h1; exact congrArg (lo + ·) (Nat.lt_one_iff.mp (beq_iff_eq.mp h1 ▸ oy.isLt)).symm
  · rfl

private theorem stripLiveStateMatch_after_step
    {out0 : ValidatedSurface} {hFull wFull : Nat}
    {vEnv : DagEnv} {inMap : StripInputMap} {stripLoc : StripLiveLocMap} {st st' : ProgState}
    {lastUse : ValueId → Nat} {taskId localIdx outLo outHi : Nat}
    {outId : ValueId} {fullOutD : TensorDims} {dst : MemRegion} {stages : List L2Range}
    {outT : Tensor UInt16 fullOutD}
    (hInv : StripLiveStateMatch out0 hFull wFull vEnv inMap stripLoc st)
    (hFresh : lookupDagVal vEnv outId = none)
    (hFullH : fullOutD.h = hFull) (hLoHi : outLo < outHi) (hHiLe : outHi ≤ hFull)
    (hOuts' : ∃ y', st'.outputs = #[(out0, y')]) (hInEq : st'.inputs = st.inputs)
    (hDstV : RegionValid dst { fullOutD with h := outHi - outLo })
    (hDstM : RegionMatches st' dst { fullOutD with h := outHi - outLo }
      (sliceTensor fullOutD outT outLo outHi (hFullH.symm ▸ hHiLe)))
    (hFrame : ∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
      regionDisjointFromWrite dst { fullOutD with h := outHi - outLo } liveReg liveD = true →
      (liveReg.target = .l2 →
        ∀ r ∈ stages,
          r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
      RegionMatches st' liveReg liveD liveT)
    (hDisjAll : checkDisjointAll dst { fullOutD with h := outHi - outLo } taskId (stripLocToLiveLoc stripLoc) = .ok ())
    (hStageAll : checkStageDisjointAll stages taskId (stripLocToLiveLoc stripLoc) = .ok ()) :
    StripLiveStateMatch out0 hFull wFull ((outId, ⟨fullOutD, outT⟩) :: vEnv) inMap
      ((outId, dst, { fullOutD with h := outHi - outLo }, outLo, outHi) ::
        (stripLoc.filter fun e => lastUse e.1 > localIdx)) st' := by
  refine ⟨hOuts', ?_, ?_⟩
  · intro v surf inD hm
    have ⟨hc, hh, hw, t, htLookup, hRead⟩ := hInv.2.1 v surf inD hm
    have hNe : outId ≠ v := fun hEq => by subst hEq; rw [hFresh] at htLookup; cases htLookup
    exact ⟨hc, hh, hw, t, by unfold lookupDagVal; simp [beq_eq_false_iff_ne.mpr hNe, htLookup],
      by simpa only [ProgState.readBuf, hInEq] using hRead⟩
  · intro v reg d lo hi hm
    rcases List.mem_cons.mp hm with heq | hm'
    · cases heq
      exact ⟨hLoHi, hHiLe, hDstV, fullOutD, hFullH.symm ▸ hHiLe, outT, hFullH, rfl, by simp [lookupDagVal], hDstM⟩
    · have hmLoc := (List.mem_filter.mp hm').1
      have ⟨hlo, hhi, hRegV, fullD', hHi', t', hFull'H, hDEq, htLookup, hRegM⟩ :=
        hInv.2.2 v reg d lo hi hmLoc
      have hMemLive : (v, reg, d, false) ∈ stripLocToLiveLoc stripLoc :=
        List.mem_map.mpr ⟨(v, reg, d, lo, hi), hmLoc, rfl⟩
      have hNe : outId ≠ v := fun hEq => by subst hEq; rw [hFresh] at htLookup; cases htLookup
      refine ⟨hlo, hhi, hRegV, fullD', hHi', t', hFull'H, hDEq,
        by unfold lookupDagVal; simp [beq_eq_false_iff_ne.mpr hNe, htLookup], ?_⟩
      subst hDEq
      exact hFrame reg { fullD' with h := hi - lo } (sliceTensor fullD' t' lo hi hHi') hRegV hRegM
        (checkDisjointAll_elim hDisjAll v reg _ false hMemLive)
        (checkStageDisjointAll_elim hStageAll v reg _ false hMemLive)

private theorem outputRowsMatch_after_step
    {out0 : ValidatedSurface} {descOutId : ValueId} {fullOutDims : TensorDims}
    {tOut : Tensor UInt16 fullOutDims} {y0 y1 outLo outHi : Nat}
    {nd : DagAneNode} {dst : MemRegion} {st st' : ProgState}
    (hOutPrev : OutputRowsMatch out0 fullOutDims tOut y0 st)
    (hOuts' : ∃ y', st'.outputs = #[(out0, y')])
    (hOutPres : OutputsPreservedOutside out0 dst { nd.outDims with h := outHi - outLo } st st')
    (hY01 : y0 < y1) (hY1Le : y1 ≤ fullOutDims.h)
    (hOutGate :
      if nd.outId == descOutId then
        outLo = y0 ∧ outHi = y1 ∧
        { nd.outDims with h := outHi - outLo } = { fullOutDims with h := y1 - y0 } ∧
        dst = outputStripSurfRegion out0 fullOutDims y0
      else ∀ a sp, dst.target ≠ .outputSurf a sp) :
    OutputRowsMatch out0 fullOutDims tOut y0 st' := by
  rcases hOutPrev with ⟨y, hy, hMatch⟩
  rcases hOuts' with ⟨y', hy'⟩
  by_cases hIsOut : (nd.outId == descOutId) = true
  · simp only [hIsOut, ↓reduceIte] at hOutGate
    rcases hOutGate with ⟨rfl, rfl, hDimsEq, rfl⟩
    refine ⟨y', hy', fun ch r col hrLt => ?_⟩
    have ⟨hCoord, hRow⟩ :=
      outputStripSurfRegion_other_row_outside out0 fullOutDims (ch := ch.val) hY01 hY1Le r.isLt col.isLt (Or.inl hrLt)
    have hPres := hOutPres.2.2 y y' hy hy' (surfOffset fullOutDims ch.val r.val col.val)
      (surfOffset_even fullOutDims ch.val r.val col.val)
    rw [hDimsEq] at hPres
    unfold elem; rw [hPres hCoord hRow]; exact hMatch ch r col hrLt
  · simp only [hIsOut, Bool.false_eq_true, ↓reduceIte] at hOutGate
    exact ⟨y, (hOutPres.2.1 hOutGate).trans hy, hMatch⟩

private theorem unpack_strip_conv_kernel_halo
    {inMap : StripInputMap} {stripLoc : StripLiveLocMap}
    {hFull taskId outLo outHi inLo inHi kh kw pt pl : Nat}
    {inId : ValueId} {inDims : TensorDims} {task : DecodedTask} {β : Type}
    {m1 m2 m3 : String} {k : Bool → MemRegion → Except String β} {res : β}
    (hBody :
      (do
        guardOk ((kh == 1 && kw == 1 && pt == 0 && pl == 0) ||
                 (kh == 3 && kw == 3 && pt == 1 && pl == 1)) m1
        guardOk (decide ((inLo, inHi) =
          haloInBand hFull (if kh == 3 && kw == 3 && pt == 1 && pl == 1 then 1 else 0) outLo outHi)) m2
        let srcReg ← resolveStripInput inMap stripLoc inId { inDims with h := inHi - inLo } inLo inHi taskId
        guardOk (classifyTask task == TaskKind.neConv) m3
        k (kh == 3 && kw == 3 && pt == 1 && pl == 1) srcReg) = .ok res) :
    ∃ srcReg : MemRegion,
      ((kh = 1 ∧ kw = 1 ∧ pt = 0 ∧ pl = 0) ∨ (kh = 3 ∧ kw = 3 ∧ pt = 1 ∧ pl = 1)) ∧
      (inLo, inHi) = haloInBand hFull (if kh == 3 then 1 else 0) outLo outHi ∧
      resolveStripInput inMap stripLoc inId { inDims with h := inHi - inLo } inLo inHi taskId = .ok srcReg ∧
      classifyTask task = .neConv ∧
      k (kh == 3) srcReg = .ok res := by
  obtain ⟨hKOk, hBody⟩ := bind_guard_ok hBody
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hKOk
  have hKernel : (kh = 1 ∧ kw = 1 ∧ pt = 0 ∧ pl = 0) ∨ (kh = 3 ∧ kw = 3 ∧ pt = 1 ∧ pl = 1) :=
    hKOk.imp (fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩) (fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩)
  have hIs3x3 : (kh == 3 && kw == 3 && pt == 1 && pl == 1) = (kh == 3) := by
    rcases hKernel with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> rfl
  obtain ⟨hHalo0, hBody⟩ := bind_guard_decide hBody
  obtain ⟨srcReg, hResIn, hBody⟩ := except_bind_ok_dag hBody
  obtain ⟨hCls, hk⟩ := bind_guard_kind hBody
  exact ⟨srcReg, hKernel, by simpa only [hIs3x3] using hHalo0, hResIn, hCls, by simpa only [hIs3x3] using hk⟩

private theorem evalNeConvQuantTensor_strip_eq
    {inDims outDims : TensorDims} {hFull outLo outHi inLo inHi kh kw pt pl : Nat}
    {qWeights : QuantConvWeights} {bias? : Option (Array UInt16)} {act : ConvActDesc}
    {t : Tensor UInt16 inDims} {outT : Tensor UInt16 outDims}
    (hInH : inDims.h = hFull) (hOutBounds : outLo < outHi ∧ outHi ≤ hFull)
    (hInHiDim : inHi ≤ inDims.h) (hOutHiDim : outHi ≤ outDims.h)
    (hKernel : (kh = 1 ∧ kw = 1 ∧ pt = 0 ∧ pl = 0) ∨ (kh = 3 ∧ kw = 3 ∧ pt = 1 ∧ pl = 1))
    (hHalo : (inLo, inHi) = haloInBand hFull (if kh == 3 then 1 else 0) outLo outHi)
    (hEvalQ : evalNeConvQuantTensor inDims outDims kh kw pt pl qWeights bias? act t = some outT) :
    evalNeConvQuantTensor { inDims with h := inHi - inLo } { outDims with h := outHi - outLo }
      kh kw (if kh == 3 then stripPadTop outLo else 0) pl qWeights bias? act
      (sliceTensor inDims t inLo inHi hInHiDim) =
      some (sliceTensor outDims outT outLo outHi hOutHiDim) :=
  evalNeConvQuantTensor_pointwise_eq (c := inDims.c) (h1 := inDims.h) (w1 := inDims.w)
    (h2 := inHi - inLo) (w2 := inDims.w) (outD1 := outDims) (outD2 := { outDims with h := outHi - outLo })
    (fCh := id) (fRow := fun oy => ⟨outLo + oy.val, StripHelpers.add_lt_of_sub_lt oy.isLt hOutHiDim⟩) (fCol := id)
    (t1 := t) (t2 := sliceTensor inDims t inLo inHi hInHiDim)
    (outT1 := outT) (outT2 := sliceTensor outDims outT outLo outHi hOutHiDim)
    (fun _ _ _ => rfl)
    (fun weightAt biasAt oc oy ox =>
      strip_neConv_eval_eq (isDw := false) (cinW := inDims.c)
        (weightAt := weightAt) (biasAt := biasAt)
        t hInH hOutBounds hInHiDim hKernel hHalo oc.val oy.val ox.val oy.isLt)
    (fun _ _ _ _ _ _ _ _ _ _ oc oy ox =>
      strip_neConvQuantInt_eval_eq t hInH hOutBounds hInHiDim hKernel hHalo oc.val oy.val ox.val oy.isLt)
    hEvalQ

private theorem validateStripNodeTask_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {inMap : StripInputMap}
    {hFull wFull totalTasks taskId outLo outHi inLo inHi : Nat}
    {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {nd : DagAneNode} {task : DecodedTask} {stripLoc : StripLiveLocMap} {st : ProgState}
    {dst : MemRegion} {stages : List L2Range}
    (hFullGt1 : 1 < hFull)
    (hNodupB : decide (task.writes.map (·.byteAddr)).toList.Nodup = true)
    (hNdV : nd.Valid sEnv)
    (hInv : StripLiveStateMatch out0 hFull wFull vEnv inMap stripLoc st)
    (hBody : validateStripNodeTask hwx info out0 inMap hFull wFull totalTasks taskId
      nd task outLo outHi inLo inHi stripLoc = .ok (dst, stages)) :
    ∃ (outT : Tensor UInt16 nd.outDims) (st' : ProgState)
      (_ : outLo < outHi) (hHiLe : outHi ≤ hFull) (hOutH : nd.outDims.h = hFull),
      evalDagNode vEnv nd = some ((nd.outId, ⟨nd.outDims, outT⟩) :: vEnv) ∧
      Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
      RegionValid dst { nd.outDims with h := outHi - outLo } ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst { nd.outDims with h := outHi - outLo }
        (sliceTensor nd.outDims outT outLo outHi (hOutH.symm ▸ hHiLe)) ∧
      TensorNormed { nd.outDims with h := outHi - outLo }
        (sliceTensor nd.outDims outT outLo outHi (hOutH.symm ▸ hHiLe)) ∧
      OutputsPreservedOutside out0 dst { nd.outDims with h := outHi - outLo } st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst { nd.outDims with h := outHi - outLo } liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  cases nd with
  | unary inId outId dims op =>
    dsimp only [validateStripNodeTask] at hBody
    obtain ⟨hOutIv, _, hSpat, hBody⟩ := bind_guard_ok_3_sd hBody
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hOutIv; rcases hOutIv with ⟨hOutLoHi, hOutHiLe⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hSpat
    rcases hSpat with ⟨⟨⟨hDimH, _⟩, hInLoEq⟩, hInHiEq⟩; subst inLo; subst inHi
    rcases hNdV with ⟨hc0, _, hw0, _, _, hOpV⟩
    obtain ⟨srcReg, hResIn, hOpBody⟩ := except_bind_ok_dag hBody
    have hHiDim : outHi ≤ dims.h := hDimH.symm ▸ hOutHiLe
    obtain ⟨t, htLookup, hSrcM⟩ := resolveStripInput_sound hInv hDimH hHiDim hResIn
    let outT : Tensor UInt16 dims := fun ch r col => evalDagUnaryOp op (t ch r col)
    have hEval : evalDagNode vEnv (.unary inId outId dims op) =
        some ((outId, ⟨dims, outT⟩) :: vEnv) := by dsimp only [evalDagNode]; rw [htLookup]; simp only [↓reduceDIte]; rfl
    have hStripPos : 0 < dims.c ∧ 0 < outHi - outLo ∧ 0 < dims.w := ⟨hc0, Nat.sub_pos_of_lt hOutLoHi, hw0⟩
    obtain ⟨st', hStep, hDstV, hOuts', hDstM, hOutPres, hFrame⟩ :
        ∃ st', Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
          RegionValid dst { dims with h := outHi - outLo } ∧ (∃ y', st'.outputs = #[(out0, y')]) ∧
          RegionMatches st' dst { dims with h := outHi - outLo } (sliceTensor dims outT outLo outHi hHiDim) ∧
          OutputsPreservedOutside out0 dst { dims with h := outHi - outLo } st st' ∧
          (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
            regionDisjointFromWrite dst { dims with h := outHi - outLo } liveReg liveD = true →
            (liveReg.target = .l2 → ∀ r ∈ stages,
              r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
            RegionMatches st' liveReg liveD liveT) := by
      cases op with
      | peAbs => exact validateDagPeOpTask_sound (Or.inl ⟨rfl, rfl⟩) hNodupB hStripPos hInv.1 hSrcM hOpBody
      | peSquare => exact validateDagPeOpTask_sound (Or.inr ⟨rfl, rfl⟩) hNodupB hStripPos hInv.1 hSrcM hOpBody
      | peChain _ _ _ => exact validateDagPeChainTask_sound hNodupB hStripPos hInv.1 hSrcM hOpBody
      | neAct _ =>
        exact validateDagNeActTask_sound hNodupB hStripPos hOpV hInv.1 hSrcM
          (fun hCV => by simpa only [hCV, ↓reduceIte] using hOpBody)
          (fun hCV => by simpa only [hCV, Bool.false_eq_true, ↓reduceIte] using hOpBody)
          (fun _ _ _ _ hE hK => by simp only [hE] at hK; exact hK)
          (fun _ _ _ _ _ _ _ hE hK => by simp only [hE] at hK; exact hK)
          (fun _ hK => hK) (fun _ _ hK => hK) ⟨by rintro rfl; rfl, by rintro rfl; rfl⟩
    exact ⟨outT, st', hOutLoHi, hOutHiLe, hDimH, hEval, hStep, hDstV, hOuts', hDstM,
      fun _ _ _ => neNorm_evalDagUnaryOp hOpV _, hOutPres, hFrame⟩
  | binary xId zId outId xDims zDims outDims binOp rev =>
    dsimp only [validateStripNodeTask] at hBody
    obtain ⟨hOutIv, _, hSpat, hBody⟩ := bind_guard_ok_3_sd hBody
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hOutIv; rcases hOutIv with ⟨hOutLoHi, hOutHiLe⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hSpat
    rcases hSpat with ⟨⟨⟨⟨⟨⟨⟨hxH, _⟩, hzH⟩, _⟩, hoH⟩, _⟩, hInLoEq⟩, hInHiEq⟩; subst inLo; subst inHi
    rcases hNdV with ⟨hc0, _, hw0, _, _, _, houtEq, hbx, hbz⟩
    obtain ⟨xReg, zReg, hResX, hResZ, hBinBody⟩ := except_bind_2 hBody
    have hxHi : outHi ≤ xDims.h := hxH.symm ▸ hOutHiLe
    have hzHi : outHi ≤ zDims.h := hzH.symm ▸ hOutHiLe
    have hoHi : outHi ≤ outDims.h := hoH.symm ▸ hOutHiLe
    have hStripHPos : 0 < outHi - outLo := Nat.sub_pos_of_lt hOutLoHi
    obtain ⟨tx, htxLookup, hxM⟩ := resolveStripInput_sound hInv hxH hxHi hResX
    obtain ⟨tz, htzLookup, hzM⟩ := resolveStripInput_sound hInv hzH hzHi hResZ
    let outT : Tensor UInt16 outDims := fun ch r col =>
      let a := tx.bget hbx ch r col; let b := tz.bget hbz ch r col
      if rev then peF16Binary (peBinOpToMachine binOp) b a else peF16Binary (peBinOpToMachine binOp) a b
    have hEval : evalDagNode vEnv (.binary xId zId outId xDims zDims outDims binOp rev) =
        some ((outId, ⟨outDims, outT⟩) :: vEnv) := by
      dsimp only [evalDagNode]; rw [htxLookup, htzLookup]; dsimp only
      rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, rfl, houtEq⟩), dite_eq_left_of_eq_true (eq_true ⟨hbx, hbz⟩)]
    have hbxS := strip_bcastValid hStripHPos hbx; have hbzS := strip_bcastValid hStripHPos hbz
    obtain ⟨st', hStep, hDstV, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagTwoSrcTask_sound (dx := { xDims with h := outHi - outLo })
        (dz := { zDims with h := outHi - outLo }) (dout := { outDims with h := outHi - outLo })
        hNodupB ⟨hc0, hStripHPos, hw0⟩ hbxS hbzS hInv.1 hxM hzM hBinBody
    have hOutTEq :
        (fun ch oy col =>
          let a := (sliceTensor xDims tx outLo outHi hxHi).bget hbxS ch oy col
          let b := (sliceTensor zDims tz outLo outHi hzHi).bget hbzS ch oy col
          if rev then peF16Binary (peBinOpToMachine binOp) b a
          else peF16Binary (peBinOpToMachine binOp) a b) =
        sliceTensor outDims outT outLo outHi hoHi := by
      funext ch oy col; dsimp only [sliceTensor, outT]
      rw [sliceTensor_bget (hoH.symm ▸ hFullGt1) (hxH.trans hoH.symm) hoHi hbx hbxS tx ch oy col,
          sliceTensor_bget (hoH.symm ▸ hFullGt1) (hzH.trans hoH.symm) hoHi hbz hbzS tz ch oy col]
    dsimp only at hDstM; rw [hOutTEq] at hDstM
    exact ⟨outT, st', hOutLoHi, hOutHiLe, hoH, hEval, hStep, hDstV, hOuts', hDstM,
      fun _ _ _ => by dsimp only [sliceTensor, outT]; split <;> exact neNorm_peF16Binary _ _ _,
      hOutPres, hFrame⟩
  | neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad =>
    dsimp only [validateStripNodeTask] at hBody
    obtain ⟨hOutIv, hInIv, hSpat, hBody1⟩ := bind_guard_ok_3_sd hBody
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hOutIv hInIv
    rcases hOutIv with ⟨hOutLoHi, hOutHiLe⟩; rcases hInIv with ⟨_, hInHiLe⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hSpat
    rcases hSpat with ⟨⟨⟨⟨⟨⟨⟨⟨hInH, _⟩, hOutH⟩, _⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    rcases hNdV with ⟨hc0, _, hw0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hDwC, _, _, _, _, hActV, hEffSome⟩
    simp only [Nat.mul_one] at hEffSome
    cases hEff : effectiveConvBias? outDims.c bias? act with
    | none => simp only [hEff] at hEffSome; cases hEffSome
    | some effBias? =>
    obtain ⟨srcReg, hKernel, hHalo, hResIn, hCls, hConv⟩ :=
      unpack_strip_conv_kernel_halo
        (k := fun is3 srcReg => validateDagNeConv hwx info out0 totalTasks taskId task.writes
          { inDims with h := inHi - inLo } { outDims with h := outHi - outLo }
          kh kw 1 1 (if is3 then stripPadTop outLo else 0) pl isDw weights bias? act srcReg) hBody1
    have hInHiDim : inHi ≤ inDims.h := hInH.symm ▸ hInHiLe
    have hOutHiDim : outHi ≤ outDims.h := hOutH.symm ▸ hOutHiLe
    obtain ⟨t, htLookup, hSrcM⟩ := resolveStripInput_sound hInv hInH hInHiDim hResIn
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagNeConv_sound (inDims := { inDims with h := inHi - inLo })
        (outDims := { outDims with h := outHi - outLo }) (hx := 1) (vy := 1) (edgePad := false)
        ⟨hc0, Nat.sub_pos_of_lt hOutLoHi, hw0⟩ (Or.inl rfl) (Or.inl rfl) hDwC hActV
        (by simpa only [Nat.mul_one] using hEff) hInv.1 hSrcM hConv
    let cinW := if isDw then 1 else inDims.c
    let readGlobal (c y x : Nat) : UInt16 :=
      if hc : c < inDims.c ∧ y < inDims.h ∧ x < inDims.w then t ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000
    let weightAt (oc ci tp : Nat) : UInt16 := weights.getD ((oc * cinW + ci) * (kh * kw) + tp) 0x0000
    let biasAt (oc : Nat) : UInt16 := match (generalizing := false) effBias? with | none => 0x0000 | some b => b.getD oc 0x0000
    let outT : Tensor UInt16 outDims := fun ch r col =>
      act.eval (evalNeConvPixel inDims.h inDims.w cinW kh kw 1 1 pt pl isDw readGlobal weightAt biasAt ch.val r.val col.val)
    have hEval : evalDagNode vEnv (.neConv inId outId inDims outDims kh kw 1 1 pt pl isDw weights bias? act 1 1 false) =
        some ((outId, ⟨outDims, outT⟩) :: vEnv) := by
      dsimp only [evalDagNode]; rw [htLookup]; simp only [Nat.mul_one, hEff, ↓reduceDIte, Nat.div_one, Nat.mod_one, Nat.add_zero]; rfl
    rcases hDstM with ⟨dstBuf, hReadDst, hDstElem⟩
    have hDstM' : RegionMatches st' dst { outDims with h := outHi - outLo }
        (sliceTensor outDims outT outLo outHi hOutHiDim) :=
      ⟨dstBuf, hReadDst, fun ch oy col => by
        rw [hDstElem ch oy col]; dsimp only [sliceTensor, outT]
        simp only [Nat.div_one, Nat.mod_one, Nat.mul_one, Nat.add_zero]
        exact congrArg (fun x => some (act.eval x))
          (strip_neConv_eval_eq t hInH ⟨hOutLoHi, hOutHiLe⟩ hInHiDim hKernel hHalo ch.val oy.val col.val oy.isLt)⟩
    refine ⟨outT, st', hOutLoHi, hOutHiLe, hOutH, hEval, ?_, hDstV, hOuts', hDstM',
      fun _ _ _ => neNorm_convActDesc hActV (neNorm_q15ToFp16 _), hOutPres, hFrame⟩
    unfold Machine.stepTask; simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hStep
  | neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act =>
    dsimp only [validateStripNodeTask] at hBody
    obtain ⟨hOutIv, hInIv, hSpat, hBody1⟩ := bind_guard_ok_3_sd hBody
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hOutIv hInIv
    rcases hOutIv with ⟨hOutLoHi, hOutHiLe⟩; rcases hInIv with ⟨_, hInHiLe⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hSpat
    rcases hSpat with ⟨⟨⟨hInH, _⟩, hOutH⟩, _⟩
    rcases hNdV with ⟨hc0, _, hw0, _, _, _, _, _, _, _, _, _, hBiasOk, hActV, _⟩
    obtain ⟨srcReg, hKernel, hHalo, hResIn, hCls, hConv⟩ :=
      unpack_strip_conv_kernel_halo
        (k := fun is3 srcReg => validateDagNeConvQuant hwx info out0 totalTasks taskId task.writes
          { inDims with h := inHi - inLo } { outDims with h := outHi - outLo }
          kh kw (if is3 then stripPadTop outLo else 0) pl qWeights bias? act srcReg) hBody1
    have hInHiDim : inHi ≤ inDims.h := hInH.symm ▸ hInHiLe
    have hOutHiDim : outHi ≤ outDims.h := hOutH.symm ▸ hOutHiLe
    obtain ⟨t, htLookup, hSrcM⟩ := resolveStripInput_sound hInv hInH hInHiDim hResIn
    obtain ⟨outT, hEvalQ⟩ := evalNeConvQuantTensor_isSome (inDims := inDims) (outDims := outDims)
      (kh := kh) (kw := kw) (pt := pt) (pl := pl) (act := act) hBiasOk t
    have hEval : evalDagNode vEnv (.neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act) =
        some ((outId, ⟨outDims, outT⟩) :: vEnv) := by dsimp only [evalDagNode]; rw [htLookup]; simp only [hEvalQ, ↓reduceDIte]
    have hStripEval := evalNeConvQuantTensor_strip_eq hInH ⟨hOutLoHi, hOutHiLe⟩ hInHiDim hOutHiDim hKernel hHalo hEvalQ
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagNeConvQuant_sound (inDims := { inDims with h := inHi - inLo })
        (outDims := { outDims with h := outHi - outLo })
        ⟨hc0, Nat.sub_pos_of_lt hOutLoHi, hw0⟩ hActV hStripEval hInv.1 hSrcM hConv
    refine ⟨outT, st', hOutLoHi, hOutHiLe, hOutH, hEval, ?_, hDstV, hOuts', hDstM,
      neNorm_evalNeConvQuantTensor hActV hStripEval, hOutPres, hFrame⟩
    unfold Machine.stepTask; simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hStep
  | _ =>
    dsimp only [validateStripNodeTask] at hBody
    obtain ⟨_, _, hBody⟩ := bind_guard_ok_2 hBody; cases hBody

private theorem validateStripStep_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {descOutId : ValueId} {fullOutDims : TensorDims} {tOut : Tensor UInt16 fullOutDims}
    {inMap : StripInputMap} {lastUse : ValueId → Nat}
    {hFull wFull y0 y1 totalTasks taskId localIdx outLo outHi inLo inHi : Nat}
    {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {nd : DagAneNode} {task : DecodedTask} {stripLoc stripLoc' : StripLiveLocMap} {st : ProgState}
    (hFullGt1 : 1 < hFull) (hY01 : y0 < y1) (hY1Le : y1 ≤ fullOutDims.h)
    (hNdV : nd.Valid sEnv)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome)
    (hInv : StripLiveStateMatch out0 hFull wFull vEnv inMap stripLoc st)
    (hOutPrev : OutputRowsMatch out0 fullOutDims tOut y0 st)
    (hVal : validateStripStep hwx info out0 descOutId fullOutDims inMap lastUse
      hFull wFull y0 y1 totalTasks taskId localIdx nd task outLo outHi inLo inHi stripLoc = .ok stripLoc') :
    ∃ vEnv' st', evalDagNode vEnv nd = some vEnv' ∧
      Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
      (∀ k, (lookupDagVal vEnv' k).isSome = (lookupShape ((nd.outId, nd.outDims) :: sEnv) k).isSome) ∧
      StripLiveStateMatch out0 hFull wFull vEnv' inMap stripLoc' st' ∧
      OutputRowsMatch out0 fullOutDims tOut y0 st' := by
  unfold validateStripStep at hVal
  obtain ⟨hNodupB, hVal⟩ := bind_guard_ok hVal
  obtain ⟨⟨dst, stages⟩, hBody, hTail⟩ := except_bind_ok_dag hVal; dsimp only at hTail
  have hGate :
      (if nd.outId == descOutId then
        outLo = y0 ∧ outHi = y1 ∧
        { nd.outDims with h := outHi - outLo } = { fullOutDims with h := y1 - y0 } ∧
        dst = outputStripSurfRegion out0 fullOutDims y0
      else ∀ a sp, dst.target ≠ .outputSurf a sp) ∧
      (do
        let liveLoc := stripLocToLiveLoc stripLoc
        checkDisjointAll dst { nd.outDims with h := outHi - outLo } taskId liveLoc
        checkStageDisjointAll stages taskId liveLoc
        pure ((nd.outId, dst, { nd.outDims with h := outHi - outLo }, outLo, outHi) ::
          (stripLoc.filter fun e => lastUse e.1 > localIdx))) = .ok stripLoc' := by
    by_cases hIsOut : (nd.outId == descOutId) = true
    · simp only [hIsOut, ↓reduceIte] at hTail ⊢
      obtain ⟨hBand, hTail⟩ := bind_guard_ok hTail; simp only [Bool.and_eq_true, beq_iff_eq] at hBand
      obtain ⟨hDims, hTail⟩ := bind_guard_decide hTail
      obtain ⟨hReg, hTail⟩ := bind_guard_decide hTail
      exact ⟨⟨hBand.1, hBand.2, hDims, hReg⟩, hTail⟩
    · simp only [hIsOut, Bool.false_eq_true, ↓reduceIte] at hTail ⊢
      obtain ⟨hNotOut, hTail⟩ := bind_guard_ok hTail
      exact ⟨(fun a sp hEq => by rw [hEq] at hNotOut; cases hNotOut), hTail⟩
  rcases hGate with ⟨hOutGate, hTail⟩
  obtain ⟨_, _, hDisjAll, hStageAll, hPure⟩ := except_bind_2 hTail; cases hPure
  have hFreshV := lookupDagVal_none_of_shape_none hDom hNdV.fresh
  obtain ⟨outT, st', hOutLoHi, hOutHiLe, hOutH, hEval, hStep, hDstV, hOuts', hDstM, _, hOutPres, hFrame⟩ :=
    validateStripNodeTask_sound hFullGt1 hNodupB hNdV hInv hBody
  exact ⟨_, st', hEval, hStep, domExt_cons hDom nd.outId nd.outDims outT,
    stripLiveStateMatch_after_step hInv hFreshV hOutH hOutLoHi hOutHiLe hOuts' hOutPres.1
      hDstV hDstM hFrame hDisjAll hStageAll,
    outputRowsMatch_after_step hOutPrev hOuts' hOutPres hY01 hY1Le hOutGate⟩

private theorem validateStripSteps_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {descOutId : ValueId} {fullOutDims : TensorDims} {tOut : Tensor UInt16 fullOutDims}
    {inMap : StripInputMap} {lastUse : ValueId → Nat}
    {hFull wFull y0 y1 totalTasks : Nat}
    (hFullGt1 : 1 < hFull) (hY01 : y0 < y1) (hY1Le : y1 ≤ fullOutDims.h) :
    ∀ {taskId localIdx : Nat} {sEnv sEnvOut : List (ValueId × TensorDims)} {vEnv : DagEnv}
      {nodes : List DagAneNode} {tasks : List DecodedTask}
      {ivs : List ((Nat × Nat) × (Nat × Nat))}
      {stripLoc stripLocFinal : StripLiveLocMap} {st : ProgState},
      DagNodesValid sEnv nodes sEnvOut →
      (∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome) →
      StripLiveStateMatch out0 hFull wFull vEnv inMap stripLoc st →
      OutputRowsMatch out0 fullOutDims tOut y0 st →
      validateStripSteps hwx info out0 descOutId fullOutDims inMap lastUse
        hFull wFull y0 y1 totalTasks taskId localIdx nodes tasks ivs stripLoc = .ok stripLocFinal →
      ∃ vEnvFinal stFinal, evalDagNodes vEnv nodes = some vEnvFinal ∧
        Machine.runTasksFrom hwx info totalTasks taskId tasks st = .ok stFinal ∧
        StripLiveStateMatch out0 hFull wFull vEnvFinal inMap stripLocFinal stFinal ∧
        OutputRowsMatch out0 fullOutDims tOut y0 stFinal
  | _, _, _, _, vEnv, [], [], [], _, _, st, _, _, hInv, hOutPrev, hVal => by
    cases hVal; exact ⟨vEnv, st, rfl, rfl, hInv, hOutPrev⟩
  | taskId, localIdx, _, _, _, nd :: nds, task :: tasks, ((outLo, outHi), (inLo, inHi)) :: ivs,
      _, _, _, ⟨hndV, hrestV⟩, hDom, hInv, hOutPrev, hVal => by
    unfold validateStripSteps at hVal
    obtain ⟨loc', hStepVal, hRestVal⟩ := except_bind_ok_dag hVal
    obtain ⟨vEnv', st', hEv1, hRun1, hDom', hInv', hOutPrev'⟩ :=
      validateStripStep_sound hFullGt1 hY01 hY1Le hndV hDom hInv hOutPrev hStepVal
    obtain ⟨vEnvF, stF, hEvRest, hRunRest, hInvF, hOutPrevF⟩ :=
      validateStripSteps_sound hFullGt1 hY01 hY1Le hrestV hDom' hInv' hOutPrev' hRestVal
    exact ⟨vEnvF, stF, by simp only [evalDagNodes, hEv1, hEvRest],
      by simp only [Machine.runTasksFrom, hRun1, hRunRest, bind, Except.bind], hInvF, hOutPrevF⟩
  | _, _, _, _, _, [], _ :: _, _, _, _, _, _, _, _, _, hVal
  | _, _, _, _, _, [], [], _ :: _, _, _, _, _, _, _, _, hVal
  | _, _, _, _, _, _ :: _, [], _, _, _, _, _, _, _, _, hVal
  | _, _, _, _, _, _ :: _, _ :: _, [], _, _, _, _, _, _, _, hVal => by cases hVal

-- ============================================================================
-- 4. Outer Strip Induction, `validateStripDagHwx_sound`, and `S_c2_strip_dag`
-- ============================================================================

private theorem initStripInputMap_props (hFull wFull : Nat) :
    ∀ {ss : List ValidatedSurface} {inps : List DagAneInput} {inMap : StripInputMap},
      initStripInputMap hFull wFull ss inps = .ok inMap →
      (∀ (s : ValidatedSurface) (inp : DagAneInput), (s, inp) ∈ ss.zip inps → s.span.toNat = surfSpan inp.dims) ∧
      (∀ v s d, (v, s, d) ∈ inMap →
        (s, { id := v, dims := d : DagAneInput }) ∈ ss.zip inps ∧ d.h = hFull ∧ d.w = wFull)
  | [], [], _, h => by cases h; exact ⟨(fun _ _ hm => nomatch hm), fun _ _ _ hm => nomatch hm⟩
  | s :: ss, inp :: inps, _, h => by
    unfold initStripInputMap at h
    obtain ⟨hSpan, h⟩ := bind_guard_beq h
    obtain ⟨hDims, h⟩ := bind_guard_ok h; simp only [Bool.and_eq_true, beq_iff_eq] at hDims
    obtain ⟨rest, hRest, hPure⟩ := except_bind_ok_dag h; cases hPure
    have ⟨hSpRest, hMapRest⟩ := initStripInputMap_props hFull wFull hRest
    refine ⟨fun s' inp' hm => ?_, fun v s' d hm => ?_⟩
    · rcases List.mem_cons.mp hm with heq | hm'
      · cases heq; exact hSpan
      · exact hSpRest s' inp' hm'
    · rcases List.mem_cons.mp hm with heq | hm'
      · cases heq; exact ⟨List.mem_cons_self .., hDims.1, hDims.2⟩
      · obtain ⟨hm', hh', hw'⟩ := hMapRest v s' d hm'
        exact ⟨List.mem_cons_of_mem _ hm', hh', hw'⟩
  | [], _ :: _, _, h | _ :: _, [], _, h => by cases h

private theorem evalDagNodes_preserves_lookup_sd :
    ∀ {sE sEO : List (ValueId × TensorDims)} {vE vEO : DagEnv} {nds : List DagAneNode},
      DagNodesValid sE nds sEO →
      (∀ k, (lookupDagVal vE k).isSome = (lookupShape sE k).isSome) →
      evalDagNodes vE nds = some vEO →
      ∀ k val, lookupDagVal vE k = some val → lookupDagVal vEO k = some val
  | _, _, _, _, [], _, _, hEv, _, _, hl => by cases hEv; exact hl
  | sE, _, vE, _, nd :: rest, ⟨hnd, hrest⟩, hD, hEv, k, val, hl => by
    unfold evalDagNodes at hEv
    cases h1 : evalDagNode vE nd with
    | none => simp only [h1] at hEv; cases hEv
    | some vE' =>
      simp only [h1] at hEv
      have hFreshV := lookupDagVal_none_of_shape_none hD hnd.fresh
      obtain ⟨val', rfl⟩ := evalDagNode_eq_cons h1
      have hD' : ∀ k', (lookupDagVal ((nd.outId, val') :: vE) k').isSome =
          (lookupShape ((nd.outId, nd.outDims) :: sE) k').isSome := fun k' => by
        unfold lookupDagVal lookupShape; by_cases hk : nd.outId == k' <;> simp [hk, hD k']
      have hNe : nd.outId ≠ k := fun hEq => by subst hEq; rw [hFreshV] at hl; cases hl
      exact evalDagNodes_preserves_lookup_sd hrest hD' hEv k val
        (by unfold lookupDagVal; simp [beq_eq_false_iff_ne.mpr hNe, hl])

private theorem strip_init_inputs_match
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
  intro v s d hm
  obtain ⟨hsMem, hdH, hdW⟩ := hInMapMem v s d hm
  obtain ⟨i, hd, hid, hValLu, hReadBuf⟩ := init_inputSurf_lookup (xs := xs) hInSz hInNdList hIdNd hsMem
  have hPosI := hInPos (inputs[i]'i.isLt) (Array.getElem_mem_toList i.isLt)
  rw [← hd, ← hid]
  exact ⟨hPosI.1, hd ▸ hdH, hd ▸ hdW, xs i, hValLu, hReadBuf⟩

private theorem validateStripLoop_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {desc : DagAneDesc} {radii : Array Nat} {inMap : StripInputMap}
    {lastUse : ValueId → Nat} {hFull wFull hOut sCount totalTasks : Nat}
    {xs : desc.Inputs} {envFinal : List (ValueId × TensorDims)} {vEnvOut : DagEnv}
    {tOut : Tensor UInt16 desc.outDims}
    (hOutH : desc.outDims.h = hFull)
    (hFullGt1 : 1 < hFull) (hOutGe1 : 1 ≤ hOut) (hSCountEq : sCount = ceilDiv hFull hOut)
    (hNodesV : DagNodesValid (dagInputShapeEnv desc.inputs.toList) desc.nodes.toList envFinal)
    (hEvOut : evalDagNodes (initDagEnv desc xs) desc.nodes.toList = some vEnvOut)
    (hLookupOut : lookupDagVal vEnvOut desc.outId = some ⟨desc.outDims, tOut⟩) :
    ∀ (rem s : Nat) (tasks : List DecodedTask) (st : ProgState),
      rem = sCount - s →
      StripInputMatch hFull wFull (initDagEnv desc xs) inMap st →
      OutputRowsMatch out0 desc.outDims tOut (min hFull (s * hOut)) st →
      validateStripLoop hwx info out0 desc radii inMap lastUse hFull wFull hOut sCount totalTasks
        s tasks = .ok () →
      ∃ stFinal,
        Machine.runTasksFrom hwx info totalTasks (s * desc.nodes.size) tasks st = .ok stFinal ∧
        OutputRowsMatch out0 desc.outDims tOut (min hFull (sCount * hOut)) stFinal
  | 0, s, tasks, st, hRem, _, hOutM, hLoop => by
    have hsGe : sCount ≤ s := Nat.le_of_sub_eq_zero hRem.symm
    unfold validateStripLoop at hLoop; simp only [hsGe, ↓reduceIte] at hLoop
    have hEmpty := guardOk_ok_dag hLoop
    obtain rfl : tasks = [] := by cases tasks with | nil => rfl | cons _ _ => cases hEmpty
    rw [StripHelpers.min_eq_of_ge_left (hSCountEq ▸ ceilDiv_mul_ge hOutGe1) (Nat.mul_le_mul_right hOut hsGe)] at hOutM
    exact ⟨st, rfl, hOutM⟩
  | rem + 1, s, tasks, st, hRem, hInM, hOutM, hLoop => by
    obtain ⟨hsLt, hRemNext⟩ := StripHelpers.sub_eq_succ_lt hRem
    unfold validateStripLoop at hLoop; simp only [Nat.not_le.mpr hsLt, ↓reduceIte] at hLoop
    obtain ⟨hTakeLenB, hBandOk, hLoop⟩ := bind_guard_ok_2 hLoop
    have hTakeLen := beq_iff_eq.mp hTakeLenB; simp only [Bool.and_eq_true, decide_eq_true_eq] at hBandOk
    obtain ⟨⟨_, _⟩, _, hLoop⟩ := except_bind_ok_dag hLoop; dsimp only at hLoop
    obtain ⟨_, hLoop⟩ := bind_guard_ok hLoop
    obtain ⟨stripLocFinal, hStripSteps, hLoop⟩ := except_bind_ok_dag hLoop
    obtain ⟨⟨outReg, outDims, outLo, outHi⟩, hOutLoc, hLoop⟩ := bind_requireSome_ok hLoop; dsimp only at hLoop
    obtain ⟨hOutBandEq, hOutDimsB, hOutRegB, hRestLoop⟩ := bind_guard_ok_3_sd hLoop
    simp only [Bool.and_eq_true, beq_iff_eq] at hOutBandEq
    have hy0Eq : (stripOutBand hFull hOut s).1 = s * hOut := rfl
    have hy1Eq : (stripOutBand hFull hOut s).2 = min hFull (s * hOut + hOut) := rfl
    rw [Nat.min_eq_right (Nat.le_of_lt (stripOutBand_lt_full hOutGe1 (hSCountEq ▸ hsLt)))] at hOutM
    obtain ⟨vEnvS, stAfter, hEvS, hRunStrip, hInvAfter, hOutAfter⟩ :=
      validateStripSteps_sound hFullGt1 hBandOk.1 (hOutH.symm ▸ hBandOk.2) hNodesV (initDagEnv_dom desc xs)
        (⟨⟨hOutM.choose, hOutM.choose_spec.1⟩, hInM, fun _ _ _ _ _ hm => nomatch hm⟩ :
          StripLiveStateMatch out0 hFull wFull (initDagEnv desc xs) inMap [] st)
        (by simpa only [hy0Eq] using hOutM) hStripSteps
    obtain rfl : vEnvS = vEnvOut := Option.some.inj (hEvS.symm.trans hEvOut)
    rcases hOutBandEq with ⟨rfl, rfl⟩
    obtain rfl := of_decide_eq_true hOutDimsB; obtain rfl := of_decide_eq_true hOutRegB
    have ⟨_, _, _, fullD', _, t', _, _, ht'Lookup, hRegOutM⟩ := hInvAfter.2.2 desc.outId _ _ _ _ (lookupStripLoc_mem hOutLoc)
    have hSigEq : (⟨fullD', t'⟩ : DagVal) = ⟨desc.outDims, tOut⟩ := Option.some.inj (ht'Lookup.symm.trans hLookupOut)
    obtain rfl : fullD' = desc.outDims := congrArg Sigma.fst hSigEq
    have ht'Eq : t' = tOut := eq_of_heq (Sigma.mk.inj hSigEq).2; subst t'
    rcases hOutAfter with ⟨yAfter, hyAfter, hRowsPrev⟩
    rcases hRegOutM with ⟨bufOut, hReadOut, hStripElems⟩
    simp only [outputStripSurfRegion, ProgState.readBuf, hyAfter, beq_self_eq_true, Array.find?_singleton, ↓reduceIte, Except.ok.injEq] at hReadOut
    subst hReadOut
    have hOutNext : OutputRowsMatch out0 desc.outDims tOut (min hFull ((s + 1) * hOut)) stAfter := by
      refine ⟨yAfter, hyAfter, fun ch r col hrLt => ?_⟩
      by_cases hlt0 : r.val < s * hOut
      · exact hRowsPrev ch r col (by simpa only [hy0Eq] using hlt0)
      · have hGe0 : s * hOut ≤ r.val := Nat.le_of_not_lt hlt0
        have hoyLt : r.val - s * hOut < (stripOutBand hFull hOut s).2 - (stripOutBand hFull hOut s).1 := by
          have hNextEq : (s + 1) * hOut = s * hOut + hOut := by rw [Nat.add_mul, Nat.one_mul]
          rw [hy0Eq, hy1Eq]; exact StripHelpers.sub_lt_of_le_of_lt hGe0 (hNextEq ▸ hrLt)
        have hOffEq : (outputStripSurfRegion out0 desc.outDims (stripOutBand hFull hOut s).1).port.offset
            ch.val (r.val - s * hOut) col.val = surfOffset desc.outDims ch.val r.val col.val := by
          simp only [outputStripSurfRegion, MemPort.offset, surfOffset, hy0Eq]
          rw [Nat.add_comm (s * hOut * surfRow desc.outDims), Nat.add_assoc (ch.val * surfPlane desc.outDims), ← Nat.add_mul, Nat.add_sub_of_le hGe0]
        unfold elem; rw [← hOffEq, hStripElems ch ⟨r.val - s * hOut, hoyLt⟩ col]
        exact congrArg (fun y => some (tOut ch y col)) (Fin.ext (Nat.add_sub_of_le hGe0))
    have hInNext : StripInputMatch hFull wFull (initDagEnv desc xs) inMap stAfter := fun v surf inD hm => by
      have ⟨hc, hh, hw, t, htLookup, _⟩ := hInM v surf inD hm
      have ⟨_, _, _, t2, ht2Lookup, hRead2⟩ := hInvAfter.2.1 v surf inD hm
      have htEq : t = t2 := eq_of_heq (Sigma.mk.inj (Option.some.inj
        ((evalDagNodes_preserves_lookup_sd hNodesV (initDagEnv_dom desc xs) hEvOut v ⟨inD, t⟩ htLookup).symm.trans ht2Lookup))).2
      subst htEq; exact ⟨hc, hh, hw, t, htLookup, hRead2⟩
    obtain ⟨stFinal, hRunRest, hOutFinal⟩ :=
      validateStripLoop_sound hOutH hFullGt1 hOutGe1 hSCountEq hNodesV hEvOut hLookupOut
        rem (s + 1) (tasks.drop desc.nodes.size) stAfter hRemNext hInNext hOutNext hRestLoop
    refine ⟨stFinal, ?_, hOutFinal⟩
    rw [← List.take_append_drop desc.nodes.size tasks, runTasksFrom_append_dag, hRunStrip]
    simp only [bind, Except.bind, hTakeLen]
    rw [show s * desc.nodes.size + desc.nodes.size = (s + 1) * desc.nodes.size by rw [Nat.add_mul, Nat.one_mul]]
    exact hRunRest

private theorem validateStripDagHwx_sound_desc
    (aneIn aneOut : AneProgram) (hwx : ByteArray) (info : HwxInfo)
    (desc : DagAneDesc) (hValid : desc.Valid)
    (hDesc : extractDagAne? aneIn = some desc) {strict : Bool}
    (hVal : validateStripDagHwx aneIn aneOut hwx info strict = .ok ()) (xs : desc.Inputs) :
    ∃ y, Machine.runProgram hwx info (desc.inputSurfaces xs) = .ok #[y] ∧
      ∀ (ch : Fin desc.outDims.c) (r : Fin desc.outDims.h) (col : Fin desc.outDims.w),
        elem desc.outDims y ch r col = some (desc.eval hValid xs ch r col) := by
  unfold validateStripDagHwx at hVal; rw [hDesc] at hVal; dsimp only at hVal
  obtain ⟨_, _, hOutGe1B, hFullDimsOk, hVal⟩ := bind_guard_ok_4 hVal
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hFullDimsOk
  obtain ⟨hSCountEq, hVal⟩ := bind_guard_beq hVal
  obtain ⟨text, tasks, hSlice, hDecode, hVal⟩ := except_bind_2 hVal
  obtain ⟨hTGeB, _, hInSzB, hOutSzB, hVal⟩ := bind_guard_ok_4 hVal
  obtain ⟨hInNdB, hOutNdB, hVal⟩ := bind_guard_ok_2 hVal
  obtain ⟨out0, hOut0, hVal⟩ := bind_requireSome_ok hVal
  obtain ⟨_, hVal⟩ := bind_guard_ok hVal
  obtain ⟨inMap, radii, hInMap, _, hLoop⟩ := except_bind_2 hVal
  have hOutGe1 : 1 ≤ aneOut.stripHeight := of_decide_eq_true hOutGe1B
  have hInSz := beq_iff_eq.mp hInSzB
  have ⟨hSpans, hInMapMem⟩ := initStripInputMap_props desc.outDims.h desc.outDims.w hInMap
  let st0 : ProgState := {
    inputs := (info.surfaces.filter (·.direction == .input)).zip (desc.inputSurfaces xs)
    outputs := (info.surfaces.filter (·.direction == .output)).map fun s => (s, Array.replicate (s.span.toNat / 2) none)
    l2 := #[], scratch := #[]
  }
  rcases hValid with ⟨hI1, hI3, hN1, hIdNd, hInPos, envFinal, hNodesV, hOutNone0, hOutShape⟩
  obtain ⟨vEnvOut, hEvOut, hShapesOut⟩ := evalDagNodes_valid (initDagEnv_shapesMatch desc xs) hNodesV
  obtain ⟨tOut, hLookupOut⟩ := hShapesOut desc.outId desc.outDims hOutShape
  have hEvalGet : desc.eval ⟨hI1, hI3, hN1, hIdNd, hInPos, envFinal, hNodesV, hOutNone0, hOutShape⟩ xs = tOut := by
    unfold DagAneDesc.eval DagAneDesc.evalTensor; simp [hEvOut, hLookupOut]
  obtain ⟨stFinal, hRunAll, ⟨y, hyEq, hAllRows⟩⟩ :=
    validateStripLoop_sound rfl hFullDimsOk.1 hOutGe1 hSCountEq hNodesV hEvOut hLookupOut
      aneOut.stripCount 0 tasks.toList st0 (Nat.sub_zero _).symm
      (strip_init_inputs_match hInSz (by simpa only [Array.toList_map] using of_decide_eq_true hInNdB) hIdNd hInPos hInMapMem)
      ⟨Array.replicate (out0.span.toNat / 2) none,
        by simp only [st0, array_eq_singleton_of_size_one (beq_iff_eq.mp hOutSzB) hOut0, Array.map_singleton],
        fun _ _ _ hr => by simp at hr⟩ hLoop
  rw [Nat.min_eq_left (hSCountEq ▸ ceilDiv_mul_ge hOutGe1)] at hAllRows
  exact ⟨y, runProgram_of_tasks hSlice hDecode (of_decide_eq_true hTGeB) hInNdB hOutNdB
    (by simp only [DagAneDesc.inputSurfaces, Array.size_ofFn, hInSz])
    (all_inputSurf_size_eq (xs := xs) hInSz hSpans) (by simpa only [Nat.zero_mul] using hRunAll) hyEq,
    fun ch r col => by rw [hEvalGet]; exact hAllRows ch r col r.isLt⟩

/-- Reusable Translation Validator soundness theorem for spatially H-stripped multi-task DAGs. -/
theorem validateStripDagHwx_sound
    (aneIn aneOut : AneProgram) (hwx : ByteArray) (info : HwxInfo)
    {strict : Bool}
    (hVal : validateStripDagHwx aneIn aneOut hwx info strict = .ok ())
    (h : DagAneProgram aneIn) (xs : DagAneInputs aneIn h) :
    ∃ y, Machine.runProgram hwx info (dagAneInputSurfaces aneIn h xs) = .ok #[y] ∧
      ∀ (ch : Fin (dagAneOutDims aneIn h).c) (r : Fin (dagAneOutDims aneIn h).h)
        (col : Fin (dagAneOutDims aneIn h).w),
        elem (dagAneOutDims aneIn h) y ch r col = some (dagAneSem aneIn h xs ch r col) :=
  validateStripDagHwx_sound_desc aneIn aneOut hwx info (dagAneDesc aneIn h) (dagAneDesc_valid aneIn h)
    (Option.some_get h).symm hVal xs

-- ============================================================================
-- 4B. Multi-Output Packed Spatial H-Strip Soundness (`validateMultiStripDagHwx_sound`)
-- ============================================================================

private theorem checkL2Pairwise_elim_sd {a : L2Access} :
    ∀ {xs : List L2Access},
      checkL2Pairwise a xs = .ok () →
      ∀ b ∈ xs, (a.isWrite = true ∨ b.isWrite = true) → a.range.disjoint b.range = true
  | [], _, _, hm, _ => nomatch hm
  | b :: rest, h, x, hm, hW => by
    unfold checkL2Pairwise at h
    split at h
    · cases h
    · rename_i hNot
      rcases List.mem_cons.mp hm with rfl | hm'
      · have hW' : (a.isWrite || x.isWrite) = true := hW.elim (fun h => by simp [h]) (fun h => by simp [h])
        simp only [hW', Bool.true_and, Bool.not_eq_true'] at hNot
        cases hd : a.range.disjoint x.range with
        | true => rfl
        | false => exact absurd hd hNot
      · exact checkL2Pairwise_elim_sd h x hm' hW

private theorem l2Range_disjoint_symm_sd {r1 r2 : L2Range} (h : r1.disjoint r2 = true) :
    r2.disjoint r1 = true := by
  unfold L2Range.disjoint at h ⊢; simp only [Bool.or_eq_true, decide_eq_true_eq] at h ⊢; exact h.symm

private theorem decodeNeViewSrcPort_l2_props_sd
    {info : HwxInfo} {ws : Array DecodedWrite} {c h w : Nat} {src : NeViewSrcPort}
    (hPos : 0 < c ∧ 0 < h ∧ 0 < w)
    (hOk : Machine.decodeNeViewSrcPort info ws 1 c h w = .ok src) :
    (src.isL2 = false → src.target ≠ .l2) ∧
    (src.isL2 = true →
      src.target = .l2 ∧
      RegionValid (src.toMemRegion3D c h w) ⟨c, h, w⟩ ∧
      (src.toMemRegion3D c h w).target = .l2 ∧
      (src.toMemRegion3D c h w).port.base = src.base ∧
      (src.toMemRegion3D c h w).port.extent c h w = src.extent 1 c h w) := by
  dsimp only [Machine.decodeNeViewSrcPort] at hOk
  obtain ⟨_, mode, _, _, _, _, hOk⟩ := except_bind_3 hOk
  have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
  cases hModeL2 : (mode == portModeL2) with
  | true =>
    rw [hModeL2] at hOk; simp only [↓reduceIte] at hOk
    obtain ⟨_, _, hOk⟩ := except_ite_throw_2 hOk
    obtain ⟨wBase, _, hOk⟩ := except_bind_ok_dag hOk
    have ⟨hBaseMod, hOk⟩ := ex_ite_bind_err_dag hOk
    obtain ⟨wChs, wRow, _, _, hOk⟩ := except_bind_2 hOk
    obtain ⟨hChsEq, hRowEq, hOk⟩ := except_ite_throw_2 hOk
    have ⟨_, hOk⟩ := ex_ite_prop_bind_err_dag hOk; cases hOk
    refine ⟨(fun h => by cases h), fun _ => ?_⟩
    have hBaseMod0 : wBase.toNat % 64 = 0 := bne_eq_false_iff_eq.mp hBaseMod
    have hChs0 : wChs.toNat = 2 * alignUp w 8 := bne_eq_false_iff_eq.mp hChsEq
    have hRow0 : wRow.toNat = c * (2 * alignUp w 8) := bne_eq_false_iff_eq.mp hRowEq
    refine ⟨rfl, ⟨hPos.1, hPos.2.1, hPos.2.2, ?_⟩, rfl, rfl, rfl⟩
    dsimp only [NeViewSrcPort.toMemRegion3D, memPortStridesOk]; simp only [↓reduceIte]; rw [hChs0, hRow0]
    have h16 : (2 * alignUp w 8) % 16 = 0 := mod16_of_two_mul_mod8 (alignUp8_dvd_dag w)
    exact ⟨hBaseMod0, h16, mul_mod_zero_of_right h16, Nat.mul_le_mul_left 2 (alignUp8_ge_dag w), Nat.le_refl _⟩
  | false =>
    rw [hModeL2] at hOk; simp only [Bool.false_eq_true, ↓reduceIte] at hOk
    cases hModeDma : (mode == portModeDma) with
    | false => rw [hModeDma] at hOk; cases hOk
    | true =>
      rw [hModeDma] at hOk; simp only [↓reduceIte] at hOk
      obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
      have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
      cases hLo : ws.find? (·.byteAddr == regSrc1BaseLo) with
      | none => rw [hLo] at hOk; cases hOk
      | some wLo =>
        rw [hLo] at hOk; dsimp only at hOk
        cases hHi : ws.find? (·.byteAddr == regSrc1BaseHi) with
        | none => rw [hHi] at hOk; cases hOk
        | some wHi =>
          rw [hHi] at hOk; dsimp only at hOk
          cases hSl : wLo.barSlot with
          | none => rw [hSl] at hOk; cases hOk
          | some slot =>
            rw [hSl] at hOk; dsimp only at hOk
            obtain ⟨_, _, hOk⟩ := except_ite_throw_2 hOk
            obtain ⟨_, _, _, _, bt, _, _, _, _, _, hOk⟩ := except_bind_5 hOk
            cases bt with
            | surface _ | scratch _ =>
              have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
              have ⟨_, hOk⟩ := ex_ite_prop_bind_err_dag hOk
              cases hOk; exact ⟨(fun _ h => by cases h), fun h => by cases h⟩
            | kernel _ | configZero => cases hOk

private theorem mem_stage_l2Access {srcStage? dstStage? : Option L2Range} {r : L2Range}
    (hrMem : r ∈ srcStage?.toList ++ dstStage?.toList) :
    ({ range := r, isWrite := true : L2Access } ∈
      (srcStage?.map fun x => { range := x, isWrite := true : L2Access }).toList) ∨
    ({ range := r, isWrite := true : L2Access } ∈
      (dstStage?.map fun x => { range := x, isWrite := true : L2Access }).toList) := by
  rcases List.mem_append.mp hrMem with hm | hm
  · left; cases srcStage? with | none => cases hm | some rs => simp at hm; subst hm; simp
  · right; cases dstStage? with | none => cases hm | some rd => simp at hm; subst hm; simp

private theorem validateDagViewCopy_neAct_oneSrc
    {info : HwxInfo} {out0 : ValidatedSurface} {packTask : DecodedTask}
    {dims : TensorDims} {dst packDst : MemRegion} {packStages : List L2Range} {taskId : Nat}
    (hNotView : (classifyTask packTask == .neView) = false)
    (hCopy : validateDagViewCopy info out0 packTask dims dst taskId = .ok (packDst, packStages)) :
    validateDagOneSrc info out0 packTask.writes Machine.neActRegs true dims dst taskId =
      .ok (packDst, packStages) := by
  dsimp only [validateDagViewCopy] at hCopy
  obtain ⟨_, hCopy⟩ := bind_guard_ok hCopy
  rw [hNotView] at hCopy; simp only [Bool.false_eq_true, ↓reduceIte] at hCopy
  obtain ⟨_, hCopy⟩ := bind_guard_ok hCopy
  obtain ⟨_, _, _, _, hCopy⟩ := except_bind_2 hCopy
  obtain ⟨_, hCopy⟩ := bind_guard_ok hCopy
  obtain ⟨_, _, _, _, _, _, hCopy⟩ := except_bind_3 hCopy
  obtain ⟨_, hCopy⟩ := bind_guard_ok hCopy
  obtain ⟨_, _, _, _, hCopy⟩ := except_bind_2 hCopy
  obtain ⟨_, hCopy⟩ := bind_guard_ok hCopy
  obtain ⟨_, _, _, _, _, _, _, _, hCopy⟩ := except_bind_4 hCopy
  obtain ⟨_, hCopy⟩ := bind_guard_ok hCopy
  obtain ⟨_, _, _, _, hCopy⟩ := except_bind_2 hCopy
  exact (bind_guard_ok hCopy).2

/-- For `pack_out` (`validateDagViewCopy info out0 packTask dims dst taskId`), when
    `dst.target ≠ .outputSurf _ _` and `packDst` matches `outputStripSurfRegionAt`,
    there exists a decoded `src` equivalent to `dst` that is preserved by `packTask`
    (so `dst` itself is preserved via `memRegionEquiv_regionMatches`). -/
private theorem validateDagViewCopy_preserves_src
    {info : HwxInfo} {out0 : ValidatedSurface} {packTask : DecodedTask}
    {dims : TensorDims} {dst packDst : MemRegion} {packStages : List L2Range} {taskId : Nat}
    {fullD : TensorDims} {slotOff y0 : Nat}
    (hPos : 0 < dims.c ∧ 0 < dims.h ∧ 0 < dims.w)
    (hDstV : RegionValid dst dims)
    (hCopy : validateDagViewCopy info out0 packTask dims dst taskId = .ok (packDst, packStages))
    (hDstNotOut : ∀ a sp, dst.target ≠ .outputSurf a sp)
    (hPackEquiv : memRegionEquiv dims packDst (outputStripSurfRegionAt out0 fullD slotOff y0) = true) :
    ∃ src : MemRegion,
      RegionValid src dims ∧
      memRegionEquiv dims src dst = true ∧
      regionDisjointFromWrite packDst dims src dims = true ∧
      (src.target = .l2 →
        ∀ r ∈ packStages,
          r.disjoint { lo := src.port.base, hi := src.port.base + src.port.extent dims.c dims.h dims.w } = true) := by
  have hPackTgt : packDst.target = .outputSurf out0.sect.addr out0.span.toNat :=
    (memRegionEquiv_elim hPackEquiv).1
  cases hView : (classifyTask packTask == .neView) with
  | true =>
    dsimp only [validateDagViewCopy] at hCopy
    obtain ⟨_, hCopy⟩ := bind_guard_ok hCopy
    rw [hView] at hCopy; dsimp only [↓reduceIte, validateDagNeViewCopy] at hCopy
    obtain ⟨_, ⟨batchN, c, h, w⟩, _, _, hC2⟩ := except_bind_2 hCopy; dsimp only at hC2
    obtain ⟨hDimEq, hC3⟩ := bind_guard_ok hC2; simp only [Bool.and_eq_true, beq_iff_eq] at hDimEq
    rcases hDimEq with ⟨⟨⟨rfl, hcEq⟩, hhEq⟩, hwEq⟩
    have hDimsMk : dims = ⟨c, h, w⟩ := by cases dims; dsimp only at hcEq hhEq hwEq; simp [hcEq, hhEq, hwEq]
    obtain ⟨_, _, _, _, srcPort, _, _, _, _, hDecSrc, hC8⟩ := except_bind_5 hC3
    obtain ⟨hSrcEq, hC9⟩ := bind_guard_ok hC8
    obtain ⟨dstPort, _, _, _, srcStage?, dstStage?, _, _, _, _, _, _, hC15⟩ := except_bind_6 hC9
    obtain ⟨_, hIntra, hPure⟩ := except_bind_ok_dag hC15; cases hPure
    have ⟨hNotL2Props, hL2Props⟩ := decodeNeViewSrcPort_l2_props_sd (by rw [hDimsMk] at hPos; exact hPos) hDecSrc
    cases hL2 : srcPort.isL2 with
    | false =>
      have hDstNotL2 : dst.target ≠ .l2 := by
        rw [← (memRegionEquiv_elim hSrcEq).1]; unfold NeViewSrcPort.toMemRegion3D
        simp only [hL2]; exact hNotL2Props hL2
      have hDisj : regionDisjointFromWrite (dstPort.toMemRegion3D c h w) dims dst dims = true := by
        unfold regionDisjointFromWrite targetsAlias; rw [hPackTgt]
        cases hdt : dst.target with
        | outputSurf a sp => exact absurd hdt (hDstNotOut a sp)
        | l2 => exact absurd hdt hDstNotL2
        | _ => rfl
      have hDstEquivSelf : memRegionEquiv dims dst dst = true := by
        unfold memRegionEquiv; cases dst.target <;> cases dst.port.layout <;>
          simp [BEq.beq, instBEqMemTarget.beq, instBEqMemLayout.beq]
      exact ⟨dst, hDstV, hDstEquivSelf, hDisj, fun h => absurd h hDstNotL2⟩
    | true =>
      obtain ⟨hSrcPortTgtL2, hSrcV3, hSrcTgtL2, hSrcBaseEq, hSrcExtEq⟩ := hL2Props hL2
      have hDisj : regionDisjointFromWrite (dstPort.toMemRegion3D c h w) dims (srcPort.toMemRegion3D c h w) dims = true := by
        unfold regionDisjointFromWrite targetsAlias; rw [hPackTgt, hSrcTgtL2]; rfl
      refine ⟨srcPort.toMemRegion3D c h w, hDimsMk ▸ hSrcV3, hSrcEq, hDisj, fun _ r hrMem => ?_⟩
      unfold neViewL2Accesses at hIntra; simp only [hSrcPortTgtL2, List.cons_append] at hIntra
      unfold checkIntraTaskL2 at hIntra; obtain ⟨_, hPair, _⟩ := except_bind_ok_dag hIntra
      rw [hDimsMk, hSrcBaseEq, hSrcExtEq]
      exact l2Range_disjoint_symm_sd <|
        checkL2Pairwise_elim_sd hPair { range := r, isWrite := true }
          (by rcases mem_stage_l2Access hrMem with hm | hm <;> simp [hm]) (Or.inr rfl)
  | false =>
    have hOne := validateDagViewCopy_neAct_oneSrc hView hCopy
    dsimp only [validateDagOneSrc] at hOne
    obtain ⟨_, ⟨c, h, w⟩, _, _, hOne⟩ := except_bind_2 hOne; dsimp only at hOne
    obtain ⟨hDimEq, hOne⟩ := bind_guard_ok hOne; simp only [Bool.and_eq_true, beq_iff_eq] at hDimEq
    rcases hDimEq with ⟨⟨hcEq, hhEq⟩, hwEq⟩
    have hDimsMk : dims = ⟨c, h, w⟩ := by cases dims; dsimp only at hcEq hhEq hwEq; simp [hcEq, hhEq, hwEq]
    obtain ⟨_, _, src, _, _, hDecSrc, hOne⟩ := except_bind_3 hOne
    obtain ⟨hSrcEq, hOne⟩ := bind_guard_ok hOne
    obtain ⟨_, _, _, srcStage?, dstStage?, _, _, _, _, _, _, hIntra, hPure⟩ := except_bind_6 hOne; cases hPure
    have hSrcTgt : src.target = dst.target := (memRegionEquiv_elim hSrcEq).1
    have hDisj : regionDisjointFromWrite packDst dims src dims = true := by
      unfold regionDisjointFromWrite targetsAlias; rw [hPackTgt, hSrcTgt]
      cases hdt : dst.target with
      | outputSurf a sp => exact absurd hdt (hDstNotOut a sp)
      | _ => rfl
    have hSrcV : RegionValid src dims := by
      rw [hDimsMk]; have hP := hDimsMk ▸ hPos
      exact ⟨hP.1, hP.2.1, hP.2.2, (decodeSrcMemPort_props hDecSrc).1⟩
    refine ⟨src, hSrcV, hSrcEq, hDisj, fun hSrcL2 r hrMem => ?_⟩
    unfold oneSrcL2Accesses l2AccessOfRegion at hIntra; rw [hSrcL2] at hIntra
    dsimp only [Option.toList, List.cons_append] at hIntra
    unfold checkIntraTaskL2 at hIntra; obtain ⟨_, hPair, _⟩ := except_bind_ok_dag hIntra
    rw [hDimsMk]
    exact l2Range_disjoint_symm_sd <|
      checkL2Pairwise_elim_sd hPair { range := r, isWrite := true }
        (by rcases mem_stage_l2Access hrMem with hm | hm <;> simp [Option.toList] at hm ⊢ <;> simp [hm])
        (Or.inr rfl)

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
  have ⟨_, hLay, hBase, hRow, hChan⟩ := memRegionEquiv_elim hEquiv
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
  have ⟨hBase, _, _, _, _, hHi⟩ := outputStripAt_extent_bound hDstV.1 hy01 hy1 hEquiv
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
  have ⟨hBase, hLay, hRowGt1, hChanGt1, hExtEq, _⟩ := outputStripAt_extent_bound hDstV.1 hy01 hy1 hEquiv
  have hSubPos : 0 < y1 - y0 := Nat.sub_pos_of_lt hy01
  by_cases hltBase : b < dst.port.base
  · exact ⟨by unfold MemPort.coordOf; exact ite_eq_left hltBase, by unfold MemPort.inWrittenRow; rw [hLay]; simp [hltBase]⟩
  · have hgeBase : dst.port.base ≤ b := Nat.le_of_not_lt hltBase
    by_cases hc1 : d.c = 1
    · obtain rfl : ch = 0 := Nat.lt_one_iff.mp (hc1 ▸ hch)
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
        exact surfOffset_sub_mod_ge d hy01 hy1 hr hcol hOther (Nat.le_of_add_le_add_left (hBase ▸ hgeBase))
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
private def MultiOutputBandMatch (out0 : ValidatedSurface) (outputs : Array DagAneOutput)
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
  rcases tensorDims_eq_of_with_h hDimsEq (hOutFullH.trans hSpecH.symm) with rfl
  rcases hPrevM with ⟨y, hy, hCells⟩
  rcases hOutsNext with ⟨y', hy'⟩
  refine ⟨y', hy', fun j tj htjLu ch r col hCond => ?_⟩
  have hEvenB : (packedOutOffset outputs j.val + surfOffset (outputs[j]'j.isLt).dims ch.val r.val col.val) % 2 = 0 :=
    add_mod_zero_of_both (StripHelpers.mod2_of_mod64 (packedOutOffset_dvd_64 outputs j.val))
      (surfOffset_even (outputs[j]'j.isLt).dims ch.val r.val col.val)
  by_cases hjEq : j.val = oi
  · let oiFin : Fin outputs.size := ⟨oi, hOiLt⟩
    obtain rfl : j = oiFin := Fin.ext hjEq
    have hDimEq : (outputs[oiFin]'oiFin.isLt).dims = outSpec.dims := congrArg DagAneOutput.dims hSpecEq
    have hIdJ : (outputs[oiFin]'oiFin.isLt).id = outId := (congrArg DagAneOutput.id hSpecEq).trans hIdEq
    by_cases hrLt0 : r.val < y0
    · have ⟨hCoord, hRow⟩ := outputStripAt_outside_row (out0 := out0) (d := outSpec.dims)
        (ch := ch.val) (r := r.val) (col := col.val) hY01 (hSpecH.symm ▸ hY1Le) hDstV hEquiv
        (hDimEq ▸ ch.isLt) (hDimEq ▸ r.isLt) (hDimEq ▸ col.isLt) (Or.inl hrLt0)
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
    have ⟨hCoord, hRow⟩ := outputStripAt_outside_slot (out0 := out0) (d := outSpec.dims) hY01 (hSpecH.symm ▸ hY1Le) hDstV hEquiv hOutSlot
    unfold elemAt; rw [hOutPres.2.2 y y' hy hy' _ hEvenB hCoord hRow]
    have hIdNe : outId ≠ (outputs[j]'j.isLt).id := fun hEq => hjEq <|
      list_nodup_getElem_inj hOutNd (i := j.val) (j := oi) (by simp) (by simp [hOiLt]) (by simp [hSpecEq, hIdEq, hEq])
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
  unfold validateMultiStripSteps at hVal
  obtain ⟨hNodupB, hVal⟩ := bind_guard_ok hVal
  obtain ⟨⟨dst, stages⟩, _, _, hBody, hDisjAll, hStageAll, hVal⟩ := except_bind_3 hVal
  obtain ⟨outT, st1, hOutLoHi, hOutHiLe, hOutH, hEv1, hStep1, hDstV, hOuts1, hDstM1, hNorm1, hOutPres1, hFrame1⟩ :=
    validateStripNodeTask_sound hFullGt1 hNodupB hNdV hInv hBody
  have hFreshV := lookupDagVal_none_of_shape_none hDom hNdV.fresh
  let vEnv1 : DagEnv := (nd.outId, ⟨nd.outDims, outT⟩) :: vEnv
  have hEvRest : evalDagNodes vEnv1 nds = some vEnvFull := by unfold evalDagNodes at hEvFull; rw [hEv1] at hEvFull; exact hEvFull
  have hDom1 := domExt_cons hDom nd.outId nd.outDims outT
  have hFullLookupNd : lookupDagVal vEnvFull nd.outId = some ⟨nd.outDims, outT⟩ :=
    evalDagNodes_preserves_lookup_sd hRestV hDom1 hEvRest nd.outId ⟨nd.outDims, outT⟩ (by simp [lookupDagVal])
  have hInv1WithNd := stripLiveStateMatch_after_step (lastUse := lastUse) (localIdx := localIdx)
    hInv hFreshV hOutH hOutLoHi hOutHiLe hOuts1 hOutPres1.1 hDstV hDstM1 hFrame1 hDisjAll hStageAll
  cases hFind : outputs.findIdx? (fun o => o.id == nd.outId) with
  | none =>
    simp only [hFind] at hVal
    obtain ⟨hNotOutB, hRestVal⟩ := bind_guard_ok hVal
    have hOutEq1 : st1.outputs = st.outputs := hOutPres1.2.1 fun a sp hEq => by rw [hEq] at hNotOutB; cases hNotOutB
    have hOutM1 : MultiOutputBandMatch out0 outputs vEnvFull vEnv1 y0 y1 st1 := by
      rcases hOutM with ⟨y, hy, hCells⟩
      refine ⟨y, hOutEq1.trans hy, fun j tj htjLu ch r col hCond => ?_⟩
      have hNoId : ((outputs[j]'j.isLt).id == nd.outId) = false := by
        simpa using Array.findIdx?_eq_none_iff.mp hFind (outputs[j]'j.isLt) (Array.getElem_mem j.isLt)
      have hNe : nd.outId ≠ (outputs[j]'j.isLt).id := fun hEq => by simp [hEq] at hNoId
      exact hCells j tj htjLu ch r col <| hCond.imp id fun ⟨hSome, h1⟩ => by
        unfold vEnv1 lookupDagVal at hSome; simp only [beq_eq_false_iff_ne.mpr hNe, Bool.false_eq_true, ↓reduceIte] at hSome
        exact ⟨hSome, h1⟩
    exact ⟨vEnv1, st1, [task], restTasks, _, rfl, hEvRest, hDom1,
      by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind], hOutPres1.1, hInv1WithNd, hOutM1, hRestVal⟩
  | some oi =>
    simp only [hFind] at hVal
    obtain ⟨outSpec, hSpecReq, hVal⟩ := bind_requireSome_ok hVal
    obtain ⟨hBand, hVal⟩ := bind_guard_ok hVal; simp only [Bool.and_eq_true, beq_iff_eq] at hBand
    rcases hBand with ⟨hLoEq, hHiEq⟩; subst outLo; subst outHi
    obtain ⟨hDimsEq, hVal⟩ := bind_guard_decide hVal
    obtain ⟨hOiLt, hOiIdB, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hFind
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
        split
        · exact hInv1WithNd
        · exact ⟨hInv1WithNd.1, hInv1WithNd.2.1, fun v reg d lo hi hm => hInv1WithNd.2.2 v reg d lo hi (List.mem_cons_of_mem _ hm)⟩
      exact ⟨vEnv1, st1, [task], restTasks, _, rfl, hEvRest, hDom1,
        by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind], hOutPres1.1, hNextInv, hOutM1, hVal⟩
    · simp only [hDir, Bool.false_eq_true, ↓reduceIte] at hVal
      obtain ⟨hNotOutB, hVal⟩ := bind_guard_ok hVal
      have hNotOut : ∀ a sp, dst.target ≠ .outputSurf a sp := fun a sp hEq => by rw [hEq] at hNotOutB; cases hNotOutB
      cases restTasks with
      | nil => cases hVal
      | cons packTask restAfterPack =>
        obtain ⟨⟨packDst, packStages⟩, hPackCopy, hVal⟩ := except_bind_ok_dag hVal; dsimp only at hVal
        obtain ⟨hPackEquiv, hVal⟩ := bind_guard_ok hVal
        obtain ⟨_, _, hPackDisj, hPackStage, hRestVal⟩ := except_bind_2 hVal
        have hPosStrip : 0 < ({ nd.outDims with h := y1 - y0 } : TensorDims).c ∧
            0 < ({ nd.outDims with h := y1 - y0 } : TensorDims).h ∧
            0 < ({ nd.outDims with h := y1 - y0 } : TensorDims).w := ⟨hDstV.1, hDstV.2.1, hDstV.2.2.1⟩
        obtain ⟨hPackDstV, st2, hStep2, hOuts2, hPackDstM, hOutPres2, hFrame2⟩ :=
          validateDagViewCopy_sound (hwx := hwx) (totalTasks := totalTasks) hPosStrip hNorm1 hOuts1 hDstM1 hPackCopy
        have hOutM_st1 : MultiOutputBandMatch out0 outputs vEnvFull vEnv y0 y1 st1 :=
          let ⟨y, hy, hCells⟩ := hOutM; ⟨y, (hOutPres1.2.1 hNotOut).trans hy, hCells⟩
        have hOutM2 := multiOutputBandMatch_after_write hOutNd hAllOutsH hY01 hY1Le hOiLt hSpecEq hIdEq
          hDimsEq hOutH hFullLookupNd hOutM_st1 hOuts2 hPackDstV hPackDstM hPackEquiv hOutPres2
        obtain ⟨packSrc, hPackSrcV, hPackSrcEq, hSrcDisj, hSrcStDisj⟩ :=
          validateDagViewCopy_preserves_src hPosStrip hDstV hPackCopy hNotOut hPackEquiv
        have hNextInv : StripLiveStateMatch out0 hFull wFull vEnv1 inMap
            (if lastUse nd.outId > localIdx then
              (nd.outId, dst, { nd.outDims with h := y1 - y0 }, y0, y1) :: (stripLoc.filter fun e => lastUse e.1 > localIdx)
            else stripLoc.filter fun e => lastUse e.1 > localIdx) st2 := by
          refine ⟨hOuts2, fun v surf inD hm => ?_, fun v reg d lo hi hm => ?_⟩
          · have ⟨hc, hh, hw, t, htLu, hRead⟩ := hInv1WithNd.2.1 v surf inD hm
            exact ⟨hc, hh, hw, t, htLu, by simpa only [ProgState.readBuf, hOutPres2.1] using hRead⟩
          · have hCase : (v = nd.outId ∧ reg = dst ∧ d = { nd.outDims with h := y1 - y0 } ∧ lo = y0 ∧ hi = y1) ∨
                (v, reg, d, lo, hi) ∈ stripLoc.filter (fun e => lastUse e.1 > localIdx) := by
              split at hm
              · rcases List.mem_cons.mp hm with hEq | hm'
                · cases hEq; exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩
                · exact Or.inr hm'
              · exact Or.inr hm
            rcases hCase with ⟨hv, hreg, hd, hlo, hhi⟩ | hmPruned
            · subst v; subst reg; subst d; subst lo; subst hi
              have hSrcM2 := hFrame2 packSrc { nd.outDims with h := y1 - y0 }
                (sliceTensor nd.outDims outT y0 y1 (hOutH.symm ▸ hOutHiLe))
                hPackSrcV (memRegionEquiv_regionMatches hPackSrcEq hDstM1) hSrcDisj hSrcStDisj
              exact ⟨hOutLoHi, hOutHiLe, hDstV, nd.outDims, hOutH.symm ▸ hOutHiLe, outT, hOutH, rfl,
                by simp [vEnv1, lookupDagVal], memRegionEquiv_regionMatches (memRegionEquiv_symm hPackSrcEq) hSrcM2⟩
            · have ⟨hlo, hhi, hRegV, fullD', hHi', t', hFull'H, hDEq, htLu, hRegM⟩ :=
                hInv1WithNd.2.2 v reg d lo hi (List.mem_cons_of_mem _ hmPruned)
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
    (hAllOutsH : ∀ j : Fin outputs.size, (outputs[j]'j.isLt).dims.h = hFull) :
    ∀ {taskId localIdx nextTaskId : Nat} {sEnv sEnvOut : List (ValueId × TensorDims)}
      {vEnv : DagEnv} {nodes : List DagAneNode} {tasks remTasks : List DecodedTask}
      {ivs : List ((Nat × Nat) × (Nat × Nat))} {stripLoc : StripLiveLocMap} {st : ProgState},
      DagNodesValid sEnv nodes sEnvOut →
      (∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome) →
      evalDagNodes vEnv nodes = some vEnvFull →
      StripLiveStateMatch out0 hFull wFull vEnv inMap stripLoc st →
      MultiOutputBandMatch out0 outputs vEnvFull vEnv y0 y1 st →
      validateMultiStripSteps hwx info out0 outputs inMap lastUse
        hFull wFull y0 y1 totalTasks taskId localIdx nodes tasks ivs stripLoc =
        .ok (nextTaskId, remTasks) →
      ∃ stFinal tsConsumed,
        tasks = tsConsumed ++ remTasks ∧
        nextTaskId = taskId + tsConsumed.length ∧
        Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
        stFinal.inputs = st.inputs ∧
        MultiOutputBandMatch out0 outputs vEnvFull vEnvFull y0 y1 stFinal
  | _, _, _, _, _, _, [], _, _, [], _, st, _, _, hEvFull, _, hOutM, hVal => by
    cases hVal; cases hEvFull; exact ⟨st, [], rfl, rfl, rfl, rfl, hOutM⟩
  | taskId, localIdx, nextTaskId, sEnv, sEnvOut, vEnv, nd :: nds, task :: restTasks, remTasks,
      ((outLo, outHi), (inLo, inHi)) :: ivs, stripLoc, st,
      ⟨hNdV, hRestV⟩, hDom, hEvFull, hInv, hOutM, hVal => by
    obtain ⟨vEnv1, stMid, tsStep, restAfter, stripLocNext, hSplit1, hEvRest, hDom1, hRun1, hIn1, hInv1, hOutM1, hRestVal⟩ :=
      validateMultiStripStep_sound hFullGt1 hY01 hY1Le hOutNd hAllOutsH hNdV hRestV hDom hEvFull hInv hOutM hVal
    obtain ⟨stFinal, tsRest, hSplitRest, hNextId, hRunRest, hInRest, hOutF⟩ :=
      validateMultiStripSteps_sound hFullGt1 hY01 hY1Le hOutNd hAllOutsH
        hRestV hDom1 hEvRest hInv1 hOutM1 hRestVal
    refine ⟨stFinal, tsStep ++ tsRest, by rw [hSplit1, hSplitRest, List.append_assoc],
      by rw [hNextId, List.length_append, Nat.add_assoc], ?_, hInRest.trans hIn1, hOutF⟩
    rw [runTasksFrom_append_dag, hRun1]; simp only [bind, Except.bind]; exact hRunRest
  | _, _, _, _, _, _, [], _, _, _ :: _, _, _, _, _, _, _, _, hVal
  | _, _, _, _, _, _, _ :: _, [], _, _, _, _, _, _, _, _, _, hVal
  | _, _, _, _, _, _, _ :: _, _ :: _, _, [], _, _, _, _, _, _, _, hVal => by cases hVal

private theorem validateMultiStripLoop_sound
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
      rem = sCount - s →
      StripInputMatch hFull wFull (initMultiDagEnv desc xs) inMap st →
      MultiOutputBandMatch out0 desc.outputs vEnvOut (initMultiDagEnv desc xs)
        (min hFull (s * hOut)) (min hFull (s * hOut)) st →
      validateMultiStripLoop hwx info out0 desc radii inMap lastUse hFull wFull hOut sCount totalTasks
        s taskId tasks = .ok () →
      ∃ stFinal,
        Machine.runTasksFrom hwx info totalTasks taskId tasks st = .ok stFinal ∧
        MultiOutputBandMatch out0 desc.outputs vEnvOut vEnvOut
          (min hFull (sCount * hOut)) (min hFull (sCount * hOut)) stFinal
  | 0, s, _, tasks, st, hRem, _, hOutM, hLoop => by
    have hsGe : sCount ≤ s := Nat.le_of_sub_eq_zero hRem.symm
    unfold validateMultiStripLoop at hLoop; simp only [hsGe, ↓reduceIte] at hLoop
    have hEmpty := guardOk_ok_dag hLoop
    obtain rfl : tasks = [] := by cases tasks with | nil => rfl | cons _ _ => cases hEmpty
    have hMinEq := StripHelpers.min_eq_of_ge_left (hSCountEq ▸ ceilDiv_mul_ge hOutGe1) (Nat.mul_le_mul_right hOut hsGe)
    rcases hOutM with ⟨y, hy, hCells⟩
    exact ⟨st, rfl, y, hy, fun oi t htLu ch r col hCond =>
      hCells oi t htLu ch r col (Or.inl (hMinEq.symm ▸ hCond.elim id And.right))⟩
  | rem + 1, s, taskId, tasks, st, hRem, hInM, hOutM, hLoop => by
    obtain ⟨hsLt, hRemNext⟩ := StripHelpers.sub_eq_succ_lt hRem
    unfold validateMultiStripLoop at hLoop; simp only [Nat.not_le.mpr hsLt, ↓reduceIte] at hLoop
    obtain ⟨hBandOk, hLoop⟩ := bind_guard_ok hLoop; simp only [Bool.and_eq_true, decide_eq_true_eq] at hBandOk
    obtain ⟨⟨_, _⟩, _, hLoop⟩ := except_bind_ok_dag hLoop; dsimp only at hLoop
    obtain ⟨_, hLoop⟩ := bind_guard_ok hLoop
    obtain ⟨⟨nextTaskId, remTasks⟩, hStripSteps, hRestLoop⟩ := except_bind_ok_dag hLoop; dsimp only at hRestLoop
    let y0 := (stripOutBand hFull hOut s).1; let y1 := (stripOutBand hFull hOut s).2
    have hMinPrev : min hFull (s * hOut) = y0 := Nat.min_eq_right (Nat.le_of_lt (stripOutBand_lt_full hOutGe1 (hSCountEq ▸ hsLt)))
    have hOutM0 : MultiOutputBandMatch out0 desc.outputs vEnvOut (initMultiDagEnv desc xs) y0 y1 st := by
      rcases hOutM with ⟨y, hy, hCells⟩
      refine ⟨y, hy, fun oi t htLu ch r col hCond => hCond.elim (fun hLt0 => hCells oi t htLu ch r col (Or.inl (hMinPrev.symm ▸ hLt0))) fun ⟨hSome0, _⟩ => ?_⟩
      have hDom0 := initMultiDagEnv_dom desc xs (desc.outputs[oi]'oi.isLt).id; rw [hOutsNone0 oi, hSome0] at hDom0; cases hDom0
    obtain ⟨stAfter, tsConsumed, hSplit, hNextEq, hRunStrip, hInAfter, hOutAfter⟩ :=
      validateMultiStripSteps_sound hFullGt1 hBandOk.1 hBandOk.2 hOutNd hAllOutsH hNodesV (initMultiDagEnv_dom desc xs) hEvOut
        (⟨⟨hOutM.choose, hOutM.choose_spec.1⟩, hInM, fun _ _ _ _ _ hm => nomatch hm⟩ :
          StripLiveStateMatch out0 hFull wFull (initMultiDagEnv desc xs) inMap [] st) hOutM0 hStripSteps
    have hInNext : StripInputMatch hFull wFull (initMultiDagEnv desc xs) inMap stAfter := fun v surf inD hm =>
      let ⟨hc, hh, hw, t, htLu, hRead⟩ := hInM v surf inD hm
      ⟨hc, hh, hw, t, htLu, by simpa only [ProgState.readBuf, hInAfter] using hRead⟩
    have hMinNext : min hFull ((s + 1) * hOut) = y1 := by rw [Nat.add_mul, Nat.one_mul]; rfl
    have hOutNext : MultiOutputBandMatch out0 desc.outputs vEnvOut (initMultiDagEnv desc xs)
        (min hFull ((s + 1) * hOut)) (min hFull ((s + 1) * hOut)) stAfter := by
      rcases hOutAfter with ⟨y', hy', hCells'⟩
      exact ⟨y', hy', fun oi t htLu ch r col hCond =>
        hCells' oi t htLu ch r col (Or.inr ⟨by rw [htLu]; rfl, by rw [hMinNext] at hCond; exact hCond.elim id And.right⟩)⟩
    obtain ⟨stFinal, hRunRest, hOutFinal⟩ :=
      validateMultiStripLoop_sound hFullGt1 hOutGe1 hSCountEq hOutNd hAllOutsH hOutsNone0
        hNodesV hEvOut rem (s + 1) nextTaskId remTasks stAfter hRemNext hInNext hOutNext hRestLoop
    refine ⟨stFinal, ?_, hOutFinal⟩
    rw [hSplit, runTasksFrom_append_dag, hRunStrip]; simp only [bind, Except.bind, ← hNextEq]; exact hRunRest

private theorem multiStrip_unpack_header
    {aneIn aneOut : AneProgram} {hwx : ByteArray} {info : HwxInfo} {strict : Bool}
    {desc : MultiDagAneDesc}
    (hDesc : extractMultiDagAne? aneIn = some desc)
    (hVal : validateMultiStripDagHwx aneIn aneOut hwx info strict = .ok ()) :
    ∃ (out0Spec : DagAneOutput) (text : ByteArray) (tasks : Array DecodedTask) (out0 : ValidatedSurface)
      (inMap : StripInputMap) (radii : Array Nat),
      1 ≤ aneOut.stripHeight ∧
      1 < out0Spec.dims.h ∧
      aneOut.stripCount = ceilDiv out0Spec.dims.h aneOut.stripHeight ∧
      (desc.outputs.toList.map (·.id)).Nodup ∧
      (∀ oi : Fin desc.outputs.size, (desc.outputs[oi]'oi.isLt).dims.h = out0Spec.dims.h ∧ (desc.outputs[oi]'oi.isLt).dims.w = out0Spec.dims.w) ∧
      readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat = .ok text ∧
      decodeTaskStream info.target text = .ok tasks ∧
      1 ≤ tasks.size ∧
      (info.surfaces.filter (·.direction == .input)).size = desc.inputs.size ∧
      info.surfaces.filter (·.direction == .output) = #[out0] ∧
      decide ((info.surfaces.filter (·.direction == .input)).map (·.sect.addr)).toList.Nodup = true ∧
      decide ((info.surfaces.filter (·.direction == .output)).map (·.sect.addr)).toList.Nodup = true ∧
      initStripInputMap out0Spec.dims.h out0Spec.dims.w
        (info.surfaces.filter (·.direction == .input)).toList desc.inputs.toList = .ok inMap ∧
      validateMultiStripLoop hwx info out0 desc radii inMap (lastInStripUseOf desc.nodes.toList)
        out0Spec.dims.h out0Spec.dims.w aneOut.stripHeight aneOut.stripCount tasks.size 0 0 tasks.toList = .ok () := by
  unfold validateMultiStripDagHwx at hVal; rw [hDesc] at hVal
  obtain ⟨_, _, hOutGe1B, hOutNdB, hVal⟩ := bind_guard_ok_4 hVal
  obtain ⟨out0Spec, _, hVal⟩ := bind_requireSome_ok hVal
  obtain ⟨hFullOk, hVal⟩ := bind_guard_ok hVal; simp only [Bool.and_eq_true, decide_eq_true_eq] at hFullOk
  obtain ⟨_, hOutsLoop, hVal⟩ := except_bind_ok_dag hVal
  rw [← Array.forIn_toList] at hOutsLoop
  have hAllOutsHW : ∀ oi : Fin desc.outputs.size,
      (desc.outputs[oi]'oi.isLt).dims.h = out0Spec.dims.h ∧ (desc.outputs[oi]'oi.isLt).dims.w = out0Spec.dims.w := fun oi => by
    have := guardOk_ok_dag (forIn_list_except_unit hOutsLoop (desc.outputs[oi]'oi.isLt) (Array.getElem_mem_toList oi.isLt))
    simpa only [Bool.and_eq_true, beq_iff_eq] using this
  obtain ⟨hSCountEq, hVal⟩ := bind_guard_beq hVal
  obtain ⟨text, tasks, hSlice, hDecode, hVal⟩ := except_bind_2 hVal
  obtain ⟨hTGeB, hInSzB, hOutSzB, hInNdB, hVal⟩ := bind_guard_ok_4 hVal
  obtain ⟨hOutNdSB, hVal⟩ := bind_guard_ok hVal
  obtain ⟨out0, hOut0, hVal⟩ := bind_requireSome_ok hVal
  have hAfterSpan :
      (do
        let inMap ← initStripInputMap out0Spec.dims.h out0Spec.dims.w
          (info.surfaces.filter (fun s : ValidatedSurface => s.direction == SurfaceDirection.input)).toList desc.inputs.toList
        let radii ← collectStripRadii out0Spec.dims.h out0Spec.dims.w desc.nodes
        let lastUse := lastInStripUseOf desc.nodes.toList
        validateMultiStripLoop hwx info out0 desc radii inMap lastUse
          out0Spec.dims.h out0Spec.dims.w aneOut.stripHeight aneOut.stripCount tasks.size 0 0 tasks.toList) = .ok () := by
    dsimp only at hVal; split at hVal <;> exact (bind_guard_ok hVal).2
  obtain ⟨inMap, radii, hInMap, _, hLoop⟩ := except_bind_2 hAfterSpan
  exact ⟨out0Spec, text, tasks, out0, inMap, radii, of_decide_eq_true hOutGe1B, hFullOk.1, hSCountEq,
    of_decide_eq_true hOutNdB, hAllOutsHW, hSlice, hDecode, of_decide_eq_true hTGeB, beq_iff_eq.mp hInSzB,
    array_eq_singleton_of_size_one (beq_iff_eq.mp hOutSzB) hOut0, hInNdB, hOutNdSB, hInMap, hLoop⟩

/-- Reusable Translation Validator soundness theorem for multi-output packed spatially H-stripped
    (`stripAxis = 2`, `stripCount > 1`, `outputs.size ≥ 1`) DAGs (`validateMultiStripDagHwx`). -/
theorem validateMultiStripDagHwx_sound
    (aneIn aneOut : AneProgram) (hwx : ByteArray) (info : HwxInfo)
    (strict : Bool := false)
    (desc : MultiDagAneDesc)
    (hDesc : extractMultiDagAne? aneIn = some desc)
    (hVal : validateMultiStripDagHwx aneIn aneOut hwx info strict = .ok ())
    (xs : desc.Inputs) :
    ∃ y, Machine.runProgram hwx info (desc.inputSurfaces xs) = .ok #[y] ∧
      ∀ (oi : Fin desc.outputs.size)
        (ch : Fin desc.outputs[oi].dims.c) (r : Fin desc.outputs[oi].dims.h)
        (col : Fin desc.outputs[oi].dims.w),
        elemAt desc.outputs[oi].dims (packedOutOffset desc.outputs oi.val) y ch r col =
          some (desc.eval (extractMultiDagAne_valid hDesc) xs oi ch r col) := by
  obtain ⟨out0Spec, text, tasks, out0, inMap, radii, hOutGe1, hFullGt1, hSCountEq, hOutNd,
    hAllOutsHW, hSlice, hDecode, hTGe, hInSz, hOutsEq, hInNdB, hOutNdSB, hInMap, hLoop⟩ :=
    multiStrip_unpack_header hDesc hVal
  have ⟨hSpans, hInMapMem⟩ := initStripInputMap_props out0Spec.dims.h out0Spec.dims.w hInMap
  let st0 : ProgState := {
    inputs := (info.surfaces.filter (·.direction == .input)).zip (desc.inputSurfaces xs)
    outputs := (info.surfaces.filter (·.direction == .output)).map fun s => (s, Array.replicate (s.span.toNat / 2) none)
    l2 := #[], scratch := #[]
  }
  rcases extractMultiDagAne_valid hDesc with ⟨_, _, _, _, hIdNd, hInPos, envFinal, hNodesV, hOutsSpec⟩
  obtain ⟨vEnvOut, hEvOut, hShapesOut⟩ := evalDagNodes_valid (initMultiDagEnv_shapesMatch desc xs) hNodesV
  obtain ⟨stFinal, hRunAll, ⟨y, hyEq, hAllRows⟩⟩ :=
    validateMultiStripLoop_sound hFullGt1 hOutGe1 hSCountEq hOutNd
      (fun j => (hAllOutsHW j).1) (fun j => (hOutsSpec (desc.outputs[j]'j.isLt) (Array.getElem_mem_toList j.isLt)).1)
      hNodesV hEvOut aneOut.stripCount 0 0 tasks.toList st0 (Nat.sub_zero _).symm
      (strip_init_inputs_match hInSz (by simpa only [Array.toList_map] using of_decide_eq_true hInNdB) hIdNd hInPos hInMapMem)
      ⟨Array.replicate (out0.span.toNat / 2) none, by simp only [st0, hOutsEq, Array.map_singleton],
        fun _ _ _ _ _ _ hCond => by rcases hCond with h | ⟨_, h⟩ <;> simp at h⟩ hLoop
  rw [Nat.min_eq_left (hSCountEq ▸ ceilDiv_mul_ge hOutGe1)] at hAllRows
  refine ⟨y, runProgram_of_tasks hSlice hDecode hTGe hInNdB hOutNdSB
      (by simp only [MultiDagAneDesc.inputSurfaces, Array.size_ofFn, hInSz])
      (all_inputSurf_size_eq (xs := xs) hInSz hSpans) hRunAll hyEq, fun oi ch r col => ?_⟩
  obtain ⟨tOut, htOutLu⟩ := hShapesOut (desc.outputs[oi]'oi.isLt).id (desc.outputs[oi]'oi.isLt).dims
    (hOutsSpec (desc.outputs[oi]'oi.isLt) (Array.getElem_mem_toList oi.isLt)).2
  have hEvalEq : desc.evalTensor xs oi = some tOut := by
    unfold MultiDagAneDesc.evalTensor; rw [hEvOut]; dsimp only; rw [htOutLu]; simp only [↓reduceDIte]
  rw [show desc.eval (extractMultiDagAne_valid hDesc) xs oi = tOut by unfold MultiDagAneDesc.eval; simp only [hEvalEq, Option.get_some]]
  exact hAllRows oi tOut htOutLu ch r col (Or.inl ((hAllOutsHW oi).1 ▸ r.isLt))

/-- When `validateMultiStripDagHwx` succeeds with `strict = true`, `aneIn` is guaranteed to be a
    `MultiDagAneProgram`. -/
theorem validateMultiStripDagHwx_strict_extract
    {aneIn aneOut : AneProgram} {hwx : ByteArray} {info : HwxInfo}
    (hVal : validateMultiStripDagHwx aneIn aneOut hwx info true = .ok ()) :
    MultiDagAneProgram aneIn := by
  unfold validateMultiStripDagHwx at hVal
  cases hExt : extractMultiDagAne? aneIn with
  | none => rw [hExt] at hVal; cases hVal
  | some _ => simp only [MultiDagAneProgram, hExt, Option.isSome_some]

-- ============================================================================
-- 5. `compileAneProgram` Strip Gate & End-to-End Theorems
-- ============================================================================

/-- Soundness of `validateScratchDepDistFresh`: whenever `validateScratchDepDistFresh hwx info`
    succeeds and `verifyHwxTasksWithFootprints hwx info true = .ok (summary, fps)`,
    `ScratchDepDistFresh fps` holds. -/
theorem validateScratchDepDistFresh_sound
    {hwx : ByteArray} {info : HwxInfo}
    {summary : TaskVerifySummary} {fps : Array VerifiedTaskFootprint}
    (hVal : validateScratchDepDistFresh hwx info = .ok ())
    (hFp : verifyHwxTasksWithFootprints hwx info true = .ok (summary, fps)) :
    ScratchDepDistFresh fps := by
  unfold validateScratchDepDistFresh at hVal; rw [hFp] at hVal; simp only [bind, Except.bind] at hVal
  have hCheck : checkAllScratchDepDistFresh fps = true := by split at hVal <;> first | assumption | cases hVal
  intro i hi b hb hbRes hbWr p hp a ha haRes haPort haWr hOv
  have hbAll := List.all_eq_true.mp (List.all_eq_true.mp hCheck i (List.mem_range.mpr hi)) b hb
  unfold checkScratchReadDepDistFresh at hbAll
  simp only [show (b.resource != .scratch || b.isWrite) = false by rw [hbRes, hbWr]; rfl,
    Bool.false_eq_true, ↓reduceIte] at hbAll
  have haAll := List.all_eq_true.mp (List.all_eq_true.mp hbAll p (List.mem_range.mpr hp)) a ha
  simp only [show (a.resource == .scratch && a.port == .resDma && a.isWrite &&
      vIntervalsOverlap a.lo a.hi b.lo b.hi) = true by rw [haRes, haPort, haWr, hOv]; rfl,
    ↓reduceIte, Bool.and_eq_true] at haAll
  exact ⟨fun hbPort => by
           have h1 := haAll.1; rw [hbPort] at h1
           simp only [show (DramAccessPort.src1Dma == DramAccessPort.src1Dma) = true from rfl,
             ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1.2,
         fun hbPort => by
           have h2 := haAll.2; rw [hbPort] at h2
           simp only [show (DramAccessPort.src2Dma == DramAccessPort.src2Dma) = true from rfl,
             ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h2; exact h2.2⟩

private theorem finalizeAneCompile_strict_sound
    {aneIn a aneOut : AneProgram} {c cm : CompiledMachineProgram}
    (h : finalizeAneCompile aneIn a c = .ok (aneOut, cm)) :
    validateDonationsHwx aneIn cm = .ok () ∧
    validateScratchDepDistFresh cm.hwx cm.info = .ok () ∧
    validateNeMatmulKeepLive cm.hwx cm.info = .ok () ∧
    ((aneOut.stripCount = 1 ∧ validateMultiDagHwx aneIn cm.hwx cm.info true = .ok ()) ∨
     (aneOut.stripAxis = 2 ∧ aneOut.stripCount > 1 ∧
        validateMultiStripDagHwx aneIn aneOut cm.hwx cm.info true = .ok ()) ∨
     (aneOut.stripAxis = 3 ∧ aneOut.stripCount > 1 ∧
        validateWStripDagHwx aneIn aneOut cm.hwx cm.info true = .ok ())) := by
  unfold finalizeAneCompile at h
  obtain ⟨_, _, _, hDon, hDepFresh, hKeepLive, h⟩ := except_bind_3 (except_ite_bind2_ok h)
  split at h
  · rename_i h1; obtain ⟨_, hVal, hPure⟩ := except_bind_ok_dag h; cases hPure
    exact ⟨hDon, hDepFresh, hKeepLive, Or.inl ⟨beq_iff_eq.mp h1, hVal⟩⟩
  · split at h
    · rename_i h2; obtain ⟨_, hVal, hPure⟩ := except_bind_ok_dag h; cases hPure
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
      exact ⟨hDon, hDepFresh, hKeepLive, Or.inr (Or.inl ⟨h2.1.1, h2.1.2, hVal⟩)⟩
    · split at h
      · rename_i h3; obtain ⟨_, hVal, hPure⟩ := except_bind_ok_dag h; cases hPure
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h3
        exact ⟨hDon, hDepFresh, hKeepLive, Or.inr (Or.inr ⟨h3.1.1, h3.1.2, hVal⟩)⟩
      · obtain ⟨_, hE, _⟩ := except_bind_ok_dag h; cases hE

/-- Fail-closed gate: every `.ok (aneOut, cm)` returned by `compileAneProgram aneIn`
    has passed `validateDonationsHwx`, `validateScratchDepDistFresh`, `validateNeMatmulKeepLive`,
    AND one of the three strict multi-output validators (`validateMultiDagHwx`,
    `validateMultiStripDagHwx`, or `validateWStripDagHwx`). -/
theorem compileAneProgram_strict_validated
    (aneIn : AneProgram) (stripMode : StripMode) (allowW : Bool)
    (aneOut : AneProgram) (cm : CompiledMachineProgram)
    (h : compileAneProgram aneIn stripMode allowW = .ok (aneOut, cm)) :
    validateDonationsHwx aneIn cm = .ok () ∧
    validateScratchDepDistFresh cm.hwx cm.info = .ok () ∧
    validateNeMatmulKeepLive cm.hwx cm.info = .ok () ∧
    ((aneOut.stripCount = 1 ∧ validateMultiDagHwx aneIn cm.hwx cm.info true = .ok ()) ∨
     (aneOut.stripAxis = 2 ∧ aneOut.stripCount > 1 ∧
        validateMultiStripDagHwx aneIn aneOut cm.hwx cm.info true = .ok ()) ∨
     (aneOut.stripAxis = 3 ∧ aneOut.stripCount > 1 ∧
        validateWStripDagHwx aneIn aneOut cm.hwx cm.info true = .ok ())) :=
  let ⟨_, _, hFin⟩ := compileAneProgram_finalize_elim h
  finalizeAneCompile_strict_sound hFin

/-- End-to-end soundness of C2's `compileAneProgram` with Spatial H-Strip Splitting
    (`StripMode.off`, `StripMode.fixed`, `StripMode.auto`, `stripAxis = 2`, `stripCount ≥ 1`). -/
theorem backend_strip_dag_sound : Vane.Spec.S_c2_strip_dag := by
  intro aneIn stripMode allowW aneOut cm hComp hAxis hGe1 htot hDag xs
  by_cases h1 : aneOut.stripCount = 1
  · exact backend_dag_sound aneIn stripMode allowW aneOut cm hComp
      (by rw [h1, Nat.one_mul] at htot; exact htot) hDag xs
  · obtain ⟨_, _, _, hBranch⟩ := compileAneProgram_strict_validated aneIn stripMode allowW aneOut cm hComp
    have hStripVal : validateMultiStripDagHwx aneIn aneOut cm.hwx cm.info true = .ok () := by
      rcases hBranch with ⟨hC1, _⟩ | ⟨_, _, hVal⟩ | ⟨hA3, _, _⟩
      · exact absurd hC1 h1
      · exact hVal
      · exact nomatch (hAxis.symm.trans hA3)
    exact multiDag_sound_to_single hDag xs fun hExtM _ =>
      validateMultiStripDagHwx_sound aneIn aneOut cm.hwx cm.info true _ hExtM hStripVal xs

/-- Unfolded monomorphic form of `backend_strip_dag_sound` (registered in `Test/Audit.lean`). -/
theorem s_c2_strip_dag_unfolded :
    ∀ (aneIn : AneProgram) (stripMode : StripMode) (allowW : Bool)
      (aneOut : AneProgram) (cm : CompiledMachineProgram),
      compileAneProgram aneIn stripMode allowW = .ok (aneOut, cm) →
      aneOut.stripAxis = 2 →
      aneOut.stripCount ≥ 1 →
      cm.verifySummary.total = aneOut.stripCount * aneIn.graph.nodes.size →
      (h : DagAneProgram aneIn) →
      ∀ (xs : DagAneInputs aneIn h),
        ∃ y, Machine.runProgram cm.hwx cm.info (dagAneInputSurfaces aneIn h xs) = .ok #[y] ∧
          ∀ (ch : Fin (dagAneOutDims aneIn h).c) (r : Fin (dagAneOutDims aneIn h).h)
            (col : Fin (dagAneOutDims aneIn h).w),
            elem (dagAneOutDims aneIn h) y ch r col = some (dagAneSem aneIn h xs ch r col) :=
  backend_strip_dag_sound

private theorem e2e_strict_core_pipeline
    {g0 : SSAGraph CoreOp} {fuel : Nat} {env : Env UInt16} {ysCore : List (TensorVal UInt16)}
    (hwf0 : WellFormed g0)
    (hEval0 : evalCoreFp16Outputs g0 env = some ysCore) :
    evalCoreFp16Outputs (viewSimplify (dce g0) fuel) env = some ysCore :=
  evalCoreFp16Outputs_viewSimplify (dce g0) (wellFormed_dce g0 hwf0) fuel env ysCore
    (evalCoreFp16Outputs_dce g0 hwf0 env ysCore hEval0)

private theorem e2e_strict_run_dispatch
    {aneProg aneOut : AneProgram} {cm : CompiledMachineProgram}
    {desc : MultiDagAneDesc} {xs : desc.Inputs}
    (hExt : extractMultiDagAne? aneProg = some desc)
    (hBranch :
      (aneOut.stripCount = 1 ∧ validateMultiDagHwx aneProg cm.hwx cm.info true = .ok ()) ∨
      (aneOut.stripAxis = 2 ∧ aneOut.stripCount > 1 ∧
        validateMultiStripDagHwx aneProg aneOut cm.hwx cm.info true = .ok ()) ∨
      (aneOut.stripAxis = 3 ∧ aneOut.stripCount > 1 ∧
        validateWStripDagHwx aneProg aneOut cm.hwx cm.info true = .ok ()))
    (hNonNaN : aneOut.stripAxis = 3 →
      ∀ (ii : Fin desc.inputs.size) (ch : Fin (desc.inputs[ii]'ii.isLt).dims.c)
        (r : Fin (desc.inputs[ii]'ii.isLt).dims.h) (col : Fin (desc.inputs[ii]'ii.isLt).dims.w),
        isF16NaN (xs ii ch r col) = false)
    (hInputsNorm : desc.needsInputNeNorm = true →
      ∀ (ii : Fin desc.inputs.size) (ch : Fin (desc.inputs[ii]'ii.isLt).dims.c)
        (r : Fin (desc.inputs[ii]'ii.isLt).dims.h) (col : Fin (desc.inputs[ii]'ii.isLt).dims.w),
        neNorm (xs ii ch r col) = xs ii ch r col) :
    ∃ yHwx,
      Machine.runProgram cm.hwx cm.info (desc.inputSurfaces xs) = .ok #[yHwx] ∧
      ∀ (oi : Fin desc.outputs.size) (ch : Fin (desc.outputs[oi]'oi.isLt).dims.c)
        (r : Fin (desc.outputs[oi]'oi.isLt).dims.h) (col : Fin (desc.outputs[oi]'oi.isLt).dims.w),
        elemAt (desc.outputs[oi]'oi.isLt).dims (packedOutOffset desc.outputs oi.val) yHwx ch r col =
          some (desc.eval (extractMultiDagAne_valid hExt) xs oi ch r col) := by
  rcases hBranch with ⟨_, hMultiVal⟩ | ⟨_, _, hStripVal⟩ | ⟨hAxis3, _, hWStripVal⟩
  · exact validateMultiDagHwx_sound aneProg cm.hwx cm.info true desc hExt hMultiVal xs hInputsNorm
  · exact validateMultiStripDagHwx_sound aneProg aneOut cm.hwx cm.info true desc hExt hStripVal xs
  · exact validateWStripDagHwx_sound aneProg aneOut cm.hwx cm.info true desc hExt hWStripVal xs (hNonNaN hAxis3)

private theorem packedOutOffset_congr_dims
    {outs1 outs2 : Array DagAneOutput}
    (hSz : outs1.size = outs2.size)
    (hDims : ∀ i : Fin outs2.size, (outs1[i.val]'(hSz.symm ▸ i.isLt)).dims = (outs2[i]'i.isLt).dims) :
    ∀ k, k ≤ outs2.size → packedOutOffset outs1 k = packedOutOffset outs2 k := by
  intro k hk
  induction k with
  | zero => rw [packedOutOffset_zero, packedOutOffset_zero]
  | succ m ih =>
    have hm : m < outs2.size := hk
    rw [packedOutOffset_succ (hSz.symm ▸ hm), packedOutOffset_succ hm, ih (Nat.le_of_lt hm), hDims ⟨m, hm⟩]
    simp only [Fin.getElem_fin]

private theorem strict_donated_cellNone
    {aneProg : AneProgram} {desc : MultiDagAneDesc}
    {hwx : ByteArray} {info : HwxInfo} {machineDonations : Array (Nat × Nat)}
    {summary : TaskVerifySummary} {fps : Array VerifiedTaskFootprint}
    {xs : desc.Inputs} {yHwx : Machine.Surface UInt16}
    (hDesc : extractMultiDagAne? aneProg = some desc)
    (hDon : validateDonationsHwxRaw aneProg hwx info machineDonations = .ok ())
    (hFp : verifyHwxTasksWithFootprints hwx info true = .ok (summary, fps))
    (hElems : ∀ (oi : Fin desc.outputs.size)
      (ch : Fin (desc.outputs[oi]'oi.isLt).dims.c) (r : Fin (desc.outputs[oi]'oi.isLt).dims.h) (col : Fin (desc.outputs[oi]'oi.isLt).dims.w),
      elemAt (desc.outputs[oi]'oi.isLt).dims (packedOutOffset desc.outputs oi.val) yHwx ch r col =
        some (desc.eval (extractMultiDagAne_valid hDesc) xs oi ch r col)) :
    ∀ inIdx outIdx, (inIdx, outIdx) ∈ aneProg.donations.toList →
      ∀ idx, yHwx.getD idx none = none →
        (desc.inputSurfaces xs)[inIdx]!.getD idx none = none := by
  intro inIdx outIdx hMem idx hNone
  rcases validateDonationsHwxRaw_elim hDon hFp with ⟨hEmpty, _⟩ | hSingle
  · simp [hEmpty] at hMem
  · rcases hSingle with ⟨_, _, hDesc', _, hDonList, _, _, _, _, hinD', _, houtD', _, hDimsEq, _⟩
    rw [hDesc] at hDesc'; cases hDesc'
    rw [hDonList, List.mem_singleton, Prod.mk.injEq] at hMem; rcases hMem with ⟨rfl, rfl⟩
    rw [show (desc.inputSurfaces xs)[inIdx]! = surfaceOf (desc.inputs[inIdx]'hinD').dims (xs ⟨inIdx, hinD'⟩) by
      simp [MultiDagAneDesc.inputSurfaces, getElem!_pos, hinD']]
    have hDefIn : ∀ (ch : Fin (desc.inputs[inIdx]'hinD').dims.c) (r : Fin (desc.inputs[inIdx]'hinD').dims.h)
        (col : Fin (desc.inputs[inIdx]'hinD').dims.w), (elem (desc.inputs[inIdx]'hinD').dims yHwx ch r col).isSome = true := by
      rw [hDimsEq]; intro ch r col
      have hE := hElems ⟨0, houtD'⟩ ch r col; rw [packedOutOffset_zero, elemAt_zero_eq_elem] at hE
      exact Option.isSome_iff_exists.mpr ⟨_, hE⟩
    exact surfaceOf_none_outside_defined (xs ⟨inIdx, hinD'⟩) hDefIn idx hNone

private theorem e2e_strict_map_outputs
    {g2 : SSAGraph CoreOp} {aneProg : AneProgram} {hCore : MultiCoreDagGraph g2} {hDag : MultiDagAneProgram aneProg}
    {ysCore : List (TensorVal UInt16)} {xs : (multiDagAneDesc aneProg hDag).Inputs} {yHwx : Machine.Surface UInt16}
    (hExtA : extractMultiDagAne? aneProg = some (multiDagAneDesc aneProg hDag))
    (hOutSz : (multiDagAneDesc aneProg hDag).outputs.size = (multiCoreDagOuts g2 hCore).size)
    (hDims : ∀ oi : Fin (multiCoreDagOuts g2 hCore).size,
      ((multiDagAneDesc aneProg hDag).outputs[oi.val]'(hOutSz.symm ▸ oi.isLt)).dims = ((multiCoreDagOuts g2 hCore)[oi]'oi.isLt).dims)
    (hLen : ysCore.length = (multiCoreDagOuts g2 hCore).size)
    (hHwxEq : ∀ (oi : Fin (multiDagAneDesc aneProg hDag).outputs.size)
      (ch : Fin ((multiDagAneDesc aneProg hDag).outputs[oi]'oi.isLt).dims.c) (r : Fin ((multiDagAneDesc aneProg hDag).outputs[oi]'oi.isLt).dims.h)
      (col : Fin ((multiDagAneDesc aneProg hDag).outputs[oi]'oi.isLt).dims.w),
      elemAt ((multiDagAneDesc aneProg hDag).outputs[oi]'oi.isLt).dims (packedOutOffset (multiDagAneDesc aneProg hDag).outputs oi.val) yHwx ch r col =
        some ((multiDagAneDesc aneProg hDag).eval (extractMultiDagAne_valid hExtA) xs oi ch r col))
    (hOutAll : ∀ oi : Fin (multiCoreDagOuts g2 hCore).size,
      let outSpec := (multiCoreDagOuts g2 hCore)[oi]'oi.isLt; let yCore := ysCore[oi.val]'(hLen.symm ▸ oi.isLt)
      ∃ (hsh : logicalToDims? yCore.shape = some outSpec.dims),
        ∀ (ch : Fin outSpec.dims.c) (r : Fin outSpec.dims.h) (col : Fin outSpec.dims.w),
          (multiDagAneDesc aneProg hDag).eval (multiDagAneDesc_valid aneProg hDag) xs
            ⟨oi.val, hOutSz.symm ▸ oi.isLt⟩ ⟨ch.val, (hDims oi).symm ▸ ch.isLt⟩ ⟨r.val, (hDims oi).symm ▸ r.isLt⟩ ⟨col.val, (hDims oi).symm ▸ col.isLt⟩ =
          yCore.data ⟨flatIdx4D outSpec.dims ch.val r.val col.val, flatIdx4D_lt_of_logicalToDims hsh ch r col⟩) :
    ∀ (oi : Fin (multiCoreDagOuts g2 hCore).size),
      let outSpec := (multiCoreDagOuts g2 hCore)[oi]'oi.isLt; let yCore := ysCore[oi.val]'(hLen.symm ▸ oi.isLt)
      let byteOff := packedOutOffset (multiCoreDagOuts g2 hCore) oi.val
      ∃ (hsh : logicalToDims? yCore.shape = some outSpec.dims),
        ∀ (ch : Fin outSpec.dims.c) (r : Fin outSpec.dims.h) (col : Fin outSpec.dims.w),
          elemAt outSpec.dims byteOff yHwx ch r col =
            some (yCore.data ⟨flatIdx4D outSpec.dims ch.val r.val col.val, flatIdx4D_lt_of_logicalToDims hsh ch r col⟩) := by
  intro oi; obtain ⟨hsh, hCoreElem⟩ := hOutAll oi; refine ⟨hsh, fun ch r col => ?_⟩
  let aDesc := multiDagAneDesc aneProg hDag
  let oiA : Fin aDesc.outputs.size := ⟨oi.val, hOutSz.symm ▸ oi.isLt⟩
  have hDimOi : (aDesc.outputs[oiA]'oiA.isLt).dims = ((multiCoreDagOuts g2 hCore)[oi]'oi.isLt).dims := hDims oi
  have h1 := hHwxEq oiA ⟨ch.val, by rw [hDimOi]; exact ch.isLt⟩ ⟨r.val, by rw [hDimOi]; exact r.isLt⟩ ⟨col.val, by rw [hDimOi]; exact col.isLt⟩
  rw [hCoreElem ch r col] at h1
  have hElemEq : elemAt ((multiCoreDagOuts g2 hCore)[oi]'oi.isLt).dims (packedOutOffset (multiCoreDagOuts g2 hCore) oi.val) yHwx ch r col =
      elemAt (aDesc.outputs[oiA]'oiA.isLt).dims (packedOutOffset aDesc.outputs oiA.val) yHwx
        ⟨ch.val, by rw [hDimOi]; exact ch.isLt⟩ ⟨r.val, by rw [hDimOi]; exact r.isLt⟩ ⟨col.val, by rw [hDimOi]; exact col.isLt⟩ := by
    unfold elemAt; dsimp only [oiA]
    change yHwx.getD ((packedOutOffset (multiCoreDagOuts g2 hCore) oi.val + surfOffset ((multiCoreDagOuts g2 hCore)[oi]'oi.isLt).dims ch.val r.val col.val) / 2) none =
      yHwx.getD ((packedOutOffset aDesc.outputs oi.val + surfOffset (aDesc.outputs[oiA]'oiA.isLt).dims ch.val r.val col.val) / 2) none
    rw [hDimOi, packedOutOffset_congr_dims hOutSz hDims oi.val (Nat.le_of_lt oi.isLt)]
  rw [hElemEq, h1]

private theorem compileAneProgram_strict_bundle
    {aneIn aneOut : AneProgram} {stripMode : StripMode} {allowW : Bool} {cm : CompiledMachineProgram}
    (hComp : compileAneProgram aneIn stripMode allowW = .ok (aneOut, cm)) :
    ∃ summary fps,
      verifyHwxTasksWithFootprints cm.hwx cm.info true = .ok (summary, fps) ∧
      fps.size = cm.verifySummary.total ∧
      validateDonationsHwxRaw aneIn cm.hwx cm.info
        (cm.machine.donations.map fun d => (d.inputSurfIdx, d.outputSurfIdx)) = .ok () ∧
      ScratchDepDistFresh fps ∧
      cm.machine.donations.map (fun d => (d.inputSurfIdx, d.outputSurfIdx)) = aneIn.donations ∧
      ((aneOut.stripCount = 1 ∧ validateMultiDagHwx aneIn cm.hwx cm.info true = .ok ()) ∨
       (aneOut.stripAxis = 2 ∧ aneOut.stripCount > 1 ∧
          validateMultiStripDagHwx aneIn aneOut cm.hwx cm.info true = .ok ()) ∨
       (aneOut.stripAxis = 3 ∧ aneOut.stripCount > 1 ∧
          validateWStripDagHwx aneIn aneOut cm.hwx cm.info true = .ok ())) := by
  obtain ⟨summary, fps, hFp, hSz, _, _, _⟩ := compileAneProgram_verifyFootprints aneIn stripMode allowW aneOut cm hComp
  obtain ⟨hDon, hDepFresh, _, hBranch⟩ := compileAneProgram_strict_validated aneIn stripMode allowW aneOut cm hComp
  unfold validateDonationsHwx at hDon
  have hDonEq : cm.machine.donations.map (fun d => (d.inputSurfIdx, d.outputSurfIdx)) = aneIn.donations := by
    rcases validateDonationsHwxRaw_elim hDon hFp with ⟨hE1, hE2⟩ | ⟨_, _, _, hEq, _⟩
    · rw [hE1, hE2]
    · exact hEq
  exact ⟨summary, fps, hFp, hSz, hDon, validateScratchDepDistFresh_sound hDepFresh hFp, hDonEq, hBranch⟩

private theorem e2e_strict_core_direct_aux
    (g : SSAGraph CoreOp) (opts : LayoutSelectOptions)
    (stripMode : StripMode) (allowW : Bool)
    (aneProg aneOut : AneProgram) (cm : CompiledMachineProgram)
    (hLower : lowerCoreToAne g opts = .ok aneProg)
    (hComp : compileAneProgram aneProg stripMode allowW = .ok (aneOut, cm)) :
    ∃ (hCore : MultiCoreDagGraph g) (summary : TaskVerifySummary)
      (fps : Array VerifiedTaskFootprint),
      verifyHwxTasksWithFootprints cm.hwx cm.info true = .ok (summary, fps) ∧
      fps.size = cm.verifySummary.total ∧
      ScratchDepDistFresh fps ∧
      cm.machine.donations.map (fun d => (d.inputSurfIdx, d.outputSurfIdx)) = aneProg.donations ∧
      ∀ (env : Env UInt16) (ysCore : List (TensorVal UInt16)),
        (aneOut.stripAxis = 3 → EnvNonNaN env) →
        ((multiCoreDagDesc g hCore).needsInputNeNorm = true → EnvNeNorm env) →
        evalCoreFp16Outputs g env = some ysCore →
        ∃ (inSurfs : Array (Machine.Surface UInt16)) (yHwx : Machine.Surface UInt16),
          multiCoreInputSurfaces g hCore env = some inSurfs ∧
          (∀ (tr : List MicroOp) (stEnd : ConcState),
            ConcTrace fps initConcState tr stEnd →
            allDone fps.size stEnd →
            runProgramConcurrent cm.hwx cm.info inSurfs tr = .ok #[yHwx] ∧
            runProgramConcurrentDonated cm.hwx cm.info aneProg.donations.toList inSurfs tr = .ok #[yHwx]) ∧
          ∃ (hLen : ysCore.length = (multiCoreDagOuts g hCore).size),
            ∀ (oi : Fin (multiCoreDagOuts g hCore).size),
              let outSpec := (multiCoreDagOuts g hCore)[oi]
              let yCore := ysCore[oi.val]'(hLen.symm ▸ oi.isLt)
              let byteOff := packedOutOffset (multiCoreDagOuts g hCore) oi.val
              ∃ (hsh : logicalToDims? yCore.shape = some outSpec.dims),
                ∀ (ch : Fin outSpec.dims.c) (r : Fin outSpec.dims.h) (col : Fin outSpec.dims.w),
                  elemAt outSpec.dims byteOff yHwx ch r col =
                    some (yCore.data ⟨flatIdx4D outSpec.dims ch.val r.val col.val,
                      flatIdx4D_lt_of_logicalToDims hsh ch r col⟩) := by
  have hCore := lowerCoreToAne_strict_multiCoreDag g opts aneProg hLower
  obtain ⟨summary, fps, hFp, hSz, hDon, hScratchFresh, hDonEq, hBranch⟩ := compileAneProgram_strict_bundle hComp
  refine ⟨hCore, summary, fps, hFp, hSz, hScratchFresh, hDonEq, fun env ysCore hNonNaN hNeNorm hEval => ?_⟩
  obtain ⟨hDag, hOutSz, hDims, hNormImpl, hLow⟩ := lowerCoreToAne_multi_sound g opts aneProg hCore hLower
  obtain ⟨xs, hLen, hSurfs, hNonNaNxs, hNeNormXs, hOutAll⟩ := hLow env ysCore hNeNorm hEval
  have hExtA : extractMultiDagAne? aneProg = some (multiDagAneDesc aneProg hDag) := (Option.some_get hDag).symm
  obtain ⟨yHwx, hRun, hHwxEq⟩ :=
    e2e_strict_run_dispatch hExtA hBranch (fun h3 => hNonNaNxs (hNonNaN h3))
      (fun hA => hNeNormXs (hNeNorm (hNormImpl hA)))
  exact ⟨(multiDagAneDesc aneProg hDag).inputSurfaces xs, yHwx, hSurfs,
    fun _ _ hTr hDone => runProgramConcurrentDonated_eq_runProgram hDon hFp hRun
      (strict_donated_cellNone hExtA hDon hFp hHwxEq) hTr hDone,
    hLen, e2e_strict_map_outputs hExtA hOutSz hDims hLen hHwxEq hOutAll⟩

private theorem e2e_core_to_hwx_strip_donated_aux
    (g2 : SSAGraph CoreOp) (opts : LayoutSelectOptions) (stripMode : StripMode) (allowW : Bool)
    (aneProg aneOut : AneProgram) (cm : CompiledMachineProgram)
    (summary : TaskVerifySummary) (fps : Array VerifiedTaskFootprint) (hCore : CoreDagGraph g2)
    (hLower : lowerCoreToAne g2 opts = .ok aneProg) (hComp : compileAneProgram aneProg stripMode allowW = .ok (aneOut, cm))
    (hAxis : aneOut.stripAxis = 2) (hFp : verifyHwxTasksWithFootprints cm.hwx cm.info true = .ok (summary, fps))
    (env : Env UInt16) (yCore : TensorVal UInt16) (hev2 : evalCoreFp16Outputs g2 env = some [yCore]) :
    ∃ (inSurfs : Array (Machine.Surface UInt16)) (yHwx : Machine.Surface UInt16),
      coreInputSurfaces g2 hCore env = some inSurfs ∧
      (∀ (tr : List MicroOp) (stEnd : ConcState), ConcTrace fps initConcState tr stEnd → allDone fps.size stEnd →
        runProgramConcurrent cm.hwx cm.info inSurfs tr = .ok #[yHwx]) ∧
      ∃ (hsh : yCore.shape = [1, (coreDagOutDims g2 hCore).c, (coreDagOutDims g2 hCore).h, (coreDagOutDims g2 hCore).w]),
        ∀ (ch : Fin (coreDagOutDims g2 hCore).c) (r : Fin (coreDagOutDims g2 hCore).h) (col : Fin (coreDagOutDims g2 hCore).w),
          elem (coreDagOutDims g2 hCore) yHwx ch r col =
            some (yCore.data ⟨flatIdx4D (coreDagOutDims g2 hCore) ch.val r.val col.val,
              hsh ▸ flatIdx4D_lt (coreDagOutDims g2 hCore) ch r col⟩) := by
  have hExtCore : extractCoreDag? g2 = some (coreDagDesc g2 hCore) := (Option.some_get hCore).symm
  obtain ⟨hExtMultiCore, hNoNormCore⟩ := extractCoreDag_to_multi hExtCore
  obtain ⟨hMultiCore, _, fps', hFp', _, _, _, hRun⟩ := e2e_strict_core_direct_aux g2 opts stripMode allowW aneProg aneOut cm hLower hComp
  obtain rfl : fps' = fps := congrArg Prod.snd (Except.ok.inj (hFp'.symm.trans hFp))
  have hMultiCoreDesc : multiCoreDagDesc g2 hMultiCore = {
      inputs := (coreDagDesc g2 hCore).inputs
      inputShapes := (coreDagDesc g2 hCore).inputs.map fun i => [1, i.dims.c, i.dims.h, i.dims.w]
      nodes := (coreDagDesc g2 hCore).nodes
      outputs := #[{ id := (coreDagDesc g2 hCore).outId, dims := (coreDagDesc g2 hCore).outDims }]
    } := by unfold multiCoreDagDesc; simp [hExtMultiCore]
  obtain ⟨inSurfs, yHwx, hSurfs, hConc, _, hAll⟩ :=
    hRun env [yCore] (fun h3 => nomatch (hAxis.symm.trans h3))
      (fun hT => absurd ((hMultiCoreDesc ▸ hNoNormCore).symm.trans hT) Bool.false_ne_true) hev2
  have hMC : multiCoreInputSurfaces g2 hMultiCore env = coreInputSurfaces g2 hCore env := by
    unfold multiCoreInputSurfaces coreInputSurfaces; rw [hMultiCoreDesc]; dsimp only
    rw [Array.toList_map, coreInputSurfacesLogicalList_4d _ env (extractCoreDag_inputs_pos hExtCore)]
  have h0Lt : 0 < (multiCoreDagOuts g2 hMultiCore).size := by simp [multiCoreDagOuts, hMultiCoreDesc]
  have hOutSpec0 : (multiCoreDagOuts g2 hMultiCore)[0]'h0Lt =
      { id := (coreDagDesc g2 hCore).outId, dims := (coreDagDesc g2 hCore).outDims } := by simp [multiCoreDagOuts, hMultiCoreDesc]
  obtain ⟨_, hElem0⟩ := hAll ⟨0, h0Lt⟩
  refine ⟨inSurfs, yHwx, hMC ▸ hSurfs, fun tr stEnd hTr hDone => (hConc tr stEnd hTr hDone).1,
    extractCoreDag_out_shape_4d hExtCore hev2, fun ch r col => ?_⟩
  have hE := hElem0 ⟨ch.val, by simpa [hOutSpec0, coreDagOutDims] using ch.isLt⟩
    ⟨r.val, by simpa [hOutSpec0, coreDagOutDims] using r.isLt⟩ ⟨col.val, by simpa [hOutSpec0, coreDagOutDims] using col.isLt⟩
  rw [packedOutOffset_zero, elemAt_zero_eq_elem] at hE; unfold elem at hE ⊢; simpa [hOutSpec0, coreDagOutDims] using hE

/-- Unbroken end-to-end CoreIR → CoreFuse → LayoutSelect → compileAneProgram (with Spatial H-Strip
    Splitting) → concrete 4-micro-op concurrent HWX execution soundness. -/
theorem e2e_core_to_hwx_strip_concurrent_sound : Vane.Spec.S_e2e_core_to_hwx_strip_concurrent := by
  intro g0 fuel opts stripMode allowW aneProg aneOut cm hwf0 g2 hCore hLower hComp hAxis hGe1 hTot
  obtain ⟨summary, fps, hFp, hSz, _, _, _⟩ :=
    compileAneProgram_verifyFootprints aneProg stripMode allowW aneOut cm hComp
  refine ⟨summary, fps, hFp, hSz, fun env yCore hEval0 => ?_⟩
  have hev2 : evalCoreFp16Outputs g2 env = some [yCore] := e2e_strict_core_pipeline hwf0 hEval0
  cases hDon : aneProg.donations.isEmpty with
  | true =>
    obtain ⟨hDag, hDim, hLow⟩ := lowerCoreToAne_sound g2 opts aneProg hCore hLower hDon
    obtain ⟨xs, hsh, hSurfs, hDagEq⟩ := hLow env yCore hev2
    obtain ⟨yHwx, hRun, hHwxEq⟩ :=
      backend_strip_dag_sound aneProg stripMode allowW aneOut cm hComp hAxis hGe1 hTot hDag xs
    refine ⟨dagAneInputSurfaces aneProg hDag xs, yHwx, hSurfs,
      fun tr stEnd hTr hDone => runProgramConcurrent_eq_runProgram cm.hwx cm.info summary fps _ #[yHwx] hFp hRun tr stEnd hTr hDone,
      hsh, fun ch r col => ?_⟩
    have h1 := hHwxEq ⟨ch.val, hDim.symm ▸ ch.isLt⟩ ⟨r.val, hDim.symm ▸ r.isLt⟩ ⟨col.val, hDim.symm ▸ col.isLt⟩
    rw [hDagEq ⟨ch.val, hDim.symm ▸ ch.isLt⟩ ⟨r.val, hDim.symm ▸ r.isLt⟩ ⟨col.val, hDim.symm ▸ col.isLt⟩] at h1
    have hElemEq : elem (coreDagOutDims g2 hCore) yHwx ch r col =
        elem (dagAneOutDims aneProg hDag) yHwx ⟨ch.val, hDim.symm ▸ ch.isLt⟩
          ⟨r.val, hDim.symm ▸ r.isLt⟩ ⟨col.val, hDim.symm ▸ col.isLt⟩ := by
      unfold elem; dsimp only; rw [hDim]
    rw [hElemEq, h1]
  | false =>
    exact e2e_core_to_hwx_strip_donated_aux g2 opts stripMode allowW aneProg aneOut cm
      summary fps hCore hLower hComp hAxis hFp env yCore hev2

/-- Unfolded monomorphic form of `e2e_core_to_hwx_strip_concurrent_sound`
    (registered in `Test/Audit.lean`). -/
theorem s_e2e_core_to_hwx_strip_concurrent_unfolded :
    ∀ (g0 : SSAGraph CoreOp) (fuel : Nat) (opts : LayoutSelectOptions)
      (stripMode : StripMode) (allowW : Bool)
      (aneProg aneOut : AneProgram) (cm : CompiledMachineProgram),
      WellFormed g0 →
      let g2 := viewSimplify (dce g0) fuel
      (hCore : CoreDagGraph g2) →
      lowerCoreToAne g2 opts = .ok aneProg →
      compileAneProgram aneProg stripMode allowW = .ok (aneOut, cm) →
      aneOut.stripAxis = 2 →
      aneOut.stripCount ≥ 1 →
      cm.verifySummary.total = aneOut.stripCount * aneProg.graph.nodes.size →
      ∃ (summary : TaskVerifySummary) (fps : Array VerifiedTaskFootprint),
        verifyHwxTasksWithFootprints cm.hwx cm.info true = .ok (summary, fps) ∧
        fps.size = cm.verifySummary.total ∧
        ∀ (env : Env UInt16) (yCore : TensorVal UInt16),
          evalCoreFp16Outputs g0 env = some [yCore] →
          ∃ (inSurfs : Array (Machine.Surface UInt16)) (yHwx : Machine.Surface UInt16),
            coreInputSurfaces g2 hCore env = some inSurfs ∧
            (∀ (tr : List MicroOp) (stEnd : ConcState),
              ConcTrace fps initConcState tr stEnd →
              allDone fps.size stEnd →
              runProgramConcurrent cm.hwx cm.info inSurfs tr = .ok #[yHwx]) ∧
            ∃ (hsh : yCore.shape = [1, (coreDagOutDims g2 hCore).c, (coreDagOutDims g2 hCore).h, (coreDagOutDims g2 hCore).w]),
              ∀ (ch : Fin (coreDagOutDims g2 hCore).c)
                (r : Fin (coreDagOutDims g2 hCore).h)
                (col : Fin (coreDagOutDims g2 hCore).w),
                elem (coreDagOutDims g2 hCore) yHwx ch r col =
                  some (yCore.data ⟨flatIdx4D (coreDagOutDims g2 hCore) ch.val r.val col.val,
                    hsh ▸ flatIdx4D_lt (coreDagOutDims g2 hCore) ch r col⟩) :=
  e2e_core_to_hwx_strip_concurrent_sound

/-- Fail-closed end-to-end soundness:
    covers multi-output packed surfaces (`outputs.size ≥ 1`), native 2D `[1, C]`, 3D `[H, M, K]`,
    and 4D `[1, C, H, W]` logical shapes, SOK channel-split (`Cout > 512`),
    unstripped (`stripCount = 1`), spatial H-strips (`stripAxis = 2`), sequence W-strips
    (`stripAxis = 3` under `EnvNonNaN`), raw-input views/slices/concats (under `EnvNeNorm`),
    and aliased-BO buffer donations (`runProgramConcurrentDonated`), requiring NO `MultiCoreDagGraph`,
    NO `MultiDagAneProgram`, NO `stripAxis` hypothesis, and NO task-count hypothesis. -/
theorem e2e_strict_verified_concurrent_sound : Vane.Spec.S_e2e_strict_verified_concurrent := by
  intro g0 fuel opts stripMode allowW aneProg aneOut cm hwf0 g2 hLower hComp
  obtain ⟨hCore, summary, fps, hFp, hSz, hScratchFresh, hDonEq, hRun⟩ :=
    e2e_strict_core_direct_aux g2 opts stripMode allowW aneProg aneOut cm hLower hComp
  exact ⟨hCore, summary, fps, hFp, hSz, hScratchFresh, hDonEq, fun env ysCore hN hE hEv0 =>
    hRun env ysCore hN hE (e2e_strict_core_pipeline hwf0 hEv0)⟩

/-- Unfolded monomorphic form of `e2e_strict_verified_concurrent_sound`
    (registered in `Test/Audit.lean`). -/
theorem s_e2e_strict_verified_concurrent_unfolded :
    ∀ (g0 : SSAGraph CoreOp) (fuel : Nat) (opts : LayoutSelectOptions)
      (stripMode : StripMode) (allowW : Bool)
      (aneProg aneOut : AneProgram) (cm : CompiledMachineProgram),
      WellFormed g0 →
      let g2 := viewSimplify (dce g0) fuel
      lowerCoreToAne g2 opts = .ok aneProg →
      compileAneProgram aneProg stripMode allowW = .ok (aneOut, cm) →
      ∃ (hCore : MultiCoreDagGraph g2) (summary : TaskVerifySummary)
        (fps : Array VerifiedTaskFootprint),
        verifyHwxTasksWithFootprints cm.hwx cm.info true = .ok (summary, fps) ∧
        fps.size = cm.verifySummary.total ∧
        ScratchDepDistFresh fps ∧
        cm.machine.donations.map (fun d => (d.inputSurfIdx, d.outputSurfIdx)) = aneProg.donations ∧
        ∀ (env : Env UInt16) (ysCore : List (TensorVal UInt16)),
          (aneOut.stripAxis = 3 → EnvNonNaN env) →
          ((multiCoreDagDesc g2 hCore).needsInputNeNorm = true → EnvNeNorm env) →
          evalCoreFp16Outputs g0 env = some ysCore →
          ∃ (inSurfs : Array (Machine.Surface UInt16)) (yHwx : Machine.Surface UInt16),
            multiCoreInputSurfaces g2 hCore env = some inSurfs ∧
            (∀ (tr : List MicroOp) (stEnd : ConcState),
              ConcTrace fps initConcState tr stEnd →
              allDone fps.size stEnd →
              runProgramConcurrent cm.hwx cm.info inSurfs tr = .ok #[yHwx] ∧
              runProgramConcurrentDonated cm.hwx cm.info aneProg.donations.toList inSurfs tr = .ok #[yHwx]) ∧
            ∃ (hLen : ysCore.length = (multiCoreDagOuts g2 hCore).size),
              ∀ (oi : Fin (multiCoreDagOuts g2 hCore).size),
                let outSpec := (multiCoreDagOuts g2 hCore)[oi]
                let yCore := ysCore[oi.val]'(hLen.symm ▸ oi.isLt)
                let byteOff := packedOutOffset (multiCoreDagOuts g2 hCore) oi.val
                ∃ (hsh : logicalToDims? yCore.shape = some outSpec.dims),
                  ∀ (ch : Fin outSpec.dims.c) (r : Fin outSpec.dims.h) (col : Fin outSpec.dims.w),
                    elemAt outSpec.dims byteOff yHwx ch r col =
                      some (yCore.data ⟨flatIdx4D outSpec.dims ch.val r.val col.val,
                        flatIdx4D_lt_of_logicalToDims hsh ch r col⟩) :=
  e2e_strict_verified_concurrent_sound

/-- Fail-closed end-to-end AneIR → `compileAneProgram` → concrete 4-micro-op concurrent HWX
    execution soundness, covering `compile-graph` and all single-op CLI commands directly from
    `AneProgram`. -/
theorem e2e_strict_verified_ane_concurrent_sound : Vane.Spec.S_e2e_strict_verified_ane_concurrent := by
  intro aneIn stripMode allowW aneOut cm hComp
  obtain ⟨summary, fps, hFp, hSz, hDon, hScratchFresh, hDonEq, hBranch⟩ := compileAneProgram_strict_bundle hComp
  have hAne : MultiDagAneProgram aneIn := by
    rcases hBranch with ⟨_, hV⟩ | ⟨_, _, hV⟩ | ⟨_, _, hV⟩
    · exact validateMultiDagHwx_strict_extract hV
    · exact validateMultiStripDagHwx_strict_extract hV
    · exact validateWStripDagHwx_strict_extract hV
  have hExtA : extractMultiDagAne? aneIn = some (multiDagAneDesc aneIn hAne) := (Option.some_get hAne).symm
  refine ⟨hAne, summary, fps, hFp, hSz, hScratchFresh, hDonEq, fun xs hNonNaN hInputsNorm => ?_⟩
  obtain ⟨yHwx, hRun, hHwxEq⟩ := e2e_strict_run_dispatch hExtA hBranch hNonNaN hInputsNorm
  exact ⟨yHwx, fun _ _ hTr hDone => runProgramConcurrentDonated_eq_runProgram hDon hFp hRun
    (strict_donated_cellNone hExtA hDon hFp hHwxEq) hTr hDone, hHwxEq⟩

/-- Unfolded monomorphic form of `e2e_strict_verified_ane_concurrent_sound`
    (registered in `Test/Audit.lean`). -/
theorem s_e2e_strict_verified_ane_concurrent_unfolded :
    ∀ (aneIn : AneProgram) (stripMode : StripMode) (allowW : Bool)
      (aneOut : AneProgram) (cm : CompiledMachineProgram),
      compileAneProgram aneIn stripMode allowW = .ok (aneOut, cm) →
      ∃ (hAne : MultiDagAneProgram aneIn) (summary : TaskVerifySummary)
        (fps : Array VerifiedTaskFootprint),
        verifyHwxTasksWithFootprints cm.hwx cm.info true = .ok (summary, fps) ∧
        fps.size = cm.verifySummary.total ∧
        ScratchDepDistFresh fps ∧
        cm.machine.donations.map (fun d => (d.inputSurfIdx, d.outputSurfIdx)) = aneIn.donations ∧
        ∀ (xs : MultiDagAneInputs aneIn hAne),
          (aneOut.stripAxis = 3 → MultiDagInputsNonNaN aneIn hAne xs) →
          ((multiDagAneDesc aneIn hAne).needsInputNeNorm = true → MultiDagInputsNeNorm aneIn hAne xs) →
          ∃ (yHwx : Machine.Surface UInt16),
            (∀ (tr : List MicroOp) (stEnd : ConcState),
              ConcTrace fps initConcState tr stEnd →
              allDone fps.size stEnd →
              runProgramConcurrent cm.hwx cm.info (multiDagAneInputSurfaces aneIn hAne xs) tr = .ok #[yHwx] ∧
              runProgramConcurrentDonated cm.hwx cm.info aneIn.donations.toList
                (multiDagAneInputSurfaces aneIn hAne xs) tr = .ok #[yHwx]) ∧
            ∀ (oi : Fin (multiDagAneOuts aneIn hAne).size)
              (ch : Fin (multiDagAneOuts aneIn hAne)[oi].dims.c)
              (r : Fin (multiDagAneOuts aneIn hAne)[oi].dims.h)
              (col : Fin (multiDagAneOuts aneIn hAne)[oi].dims.w),
              elemAt (multiDagAneOuts aneIn hAne)[oi].dims
                (packedOutOffset (multiDagAneOuts aneIn hAne) oi.val) yHwx ch r col =
                some (multiDagAneSem aneIn hAne xs oi ch r col) :=
  e2e_strict_verified_ane_concurrent_sound

/-- Fail-closed end-to-end CoreIR → LayoutSelect → `compileAneProgram` → concrete 4-micro-op
    concurrent HWX execution soundness for ANY `WellFormed g` passed directly to
    `lowerCoreToAne g opts` (covering `coreGraph` from `runStandardPipeline` in `compile-onnx`). -/
theorem e2e_strict_verified_core_direct_concurrent_sound :
    Vane.Spec.S_e2e_strict_verified_core_direct_concurrent :=
  fun g opts stripMode allowW aneProg aneOut cm _ hLower hComp =>
    e2e_strict_core_direct_aux g opts stripMode allowW aneProg aneOut cm hLower hComp

/-- Unfolded monomorphic form of `e2e_strict_verified_core_direct_concurrent_sound`
    (registered in `Test/Audit.lean`). -/
theorem s_e2e_strict_verified_core_direct_concurrent_unfolded :
    ∀ (g : SSAGraph CoreOp) (opts : LayoutSelectOptions)
      (stripMode : StripMode) (allowW : Bool)
      (aneProg aneOut : AneProgram) (cm : CompiledMachineProgram),
      WellFormed g →
      lowerCoreToAne g opts = .ok aneProg →
      compileAneProgram aneProg stripMode allowW = .ok (aneOut, cm) →
      ∃ (hCore : MultiCoreDagGraph g) (summary : TaskVerifySummary)
        (fps : Array VerifiedTaskFootprint),
        verifyHwxTasksWithFootprints cm.hwx cm.info true = .ok (summary, fps) ∧
        fps.size = cm.verifySummary.total ∧
        ScratchDepDistFresh fps ∧
        cm.machine.donations.map (fun d => (d.inputSurfIdx, d.outputSurfIdx)) = aneProg.donations ∧
        ∀ (env : Env UInt16) (ysCore : List (TensorVal UInt16)),
          (aneOut.stripAxis = 3 → EnvNonNaN env) →
          ((multiCoreDagDesc g hCore).needsInputNeNorm = true → EnvNeNorm env) →
          evalCoreFp16Outputs g env = some ysCore →
          ∃ (inSurfs : Array (Machine.Surface UInt16)) (yHwx : Machine.Surface UInt16),
            multiCoreInputSurfaces g hCore env = some inSurfs ∧
            (∀ (tr : List MicroOp) (stEnd : ConcState),
              ConcTrace fps initConcState tr stEnd →
              allDone fps.size stEnd →
              runProgramConcurrent cm.hwx cm.info inSurfs tr = .ok #[yHwx] ∧
              runProgramConcurrentDonated cm.hwx cm.info aneProg.donations.toList inSurfs tr = .ok #[yHwx]) ∧
            ∃ (hLen : ysCore.length = (multiCoreDagOuts g hCore).size),
              ∀ (oi : Fin (multiCoreDagOuts g hCore).size),
                let outSpec := (multiCoreDagOuts g hCore)[oi]
                let yCore := ysCore[oi.val]'(hLen.symm ▸ oi.isLt)
                let byteOff := packedOutOffset (multiCoreDagOuts g hCore) oi.val
                ∃ (hsh : logicalToDims? yCore.shape = some outSpec.dims),
                  ∀ (ch : Fin outSpec.dims.c) (r : Fin outSpec.dims.h) (col : Fin outSpec.dims.w),
                    elemAt outSpec.dims byteOff yHwx ch r col =
                      some (yCore.data ⟨flatIdx4D outSpec.dims ch.val r.val col.val,
                        flatIdx4D_lt_of_logicalToDims hsh ch r col⟩) :=
  e2e_strict_verified_core_direct_concurrent_sound

end Vane.Proofs
