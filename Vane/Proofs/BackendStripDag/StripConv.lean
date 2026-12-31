module

import Vane.Proofs.ProofHelpers
public import Vane.Backend.ValidateStripDag
public import Vane.Proofs.BackendStripDag.Common
import Vane.Proofs.BackendWStripDag.NeNorm
import Vane.Proofs.BackendDag.Conv
import Vane.Proofs.BackendDag.PackedInput
import Vane.Proofs.BackendDag.SingleOp
import Vane.Proofs.StripHelpers
public import Vane.Proofs.BackendDag.Core.NeNorm

public section

/-!
# BackendStripDag `StripConv`

H-strip convolution equivalence and single-strip task soundness.
-/

namespace Vane.Proofs

open Vane.Binary Vane.Float16 Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify
open Vane.Lut Vane.Pe Vane.Tiling Vane.IR Vane.Ane
open Vane.Backend.Cascade Vane.Backend.ValidatePe
open Vane.Backend.ValidateNeAct Vane.Backend.ValidateDag Vane.Backend.ValidateStripDag
open Vane.Spec Vane.Spec.Machine
open Vane.Proofs Vane.Proofs.ProofHelpers

theorem stripDag_mod16_of_two_mul_mod8 {x : Nat} (h : x % 8 = 0) : (2 * x) % 16 = 0 := by
  have hdm := Nat.div_add_mod x 8; rw [h, Nat.add_zero] at hdm; rw [← hdm, ← Nat.mul_assoc, Nat.mul_comm 16]; exact Nat.mul_mod_left _ 16

-- ============================================================================
-- 1. Row-Band Geometry, Strip Coverage & Multi-Channel Frame Preservation
-- ============================================================================

theorem stripDag_tensorDims_eq_of_with_h {d1 d2 : TensorDims} {h' : Nat}
    (h1 : { d1 with h := h' } = { d2 with h := h' }) (hh : d1.h = d2.h) : d1 = d2 := by
  cases d1; cases d2; simp only [TensorDims.mk.injEq] at h1 ⊢; exact ⟨h1.1, hh, h1.2.2⟩

theorem ceilDiv_mul_ge {a b : Nat} (hb : 0 < b) : a ≤ ceilDiv a b * b :=
  StripHelpers.ceilDiv_mul_ge hb

theorem stripOutBand_lt_full {hFull hOut s : Nat} (hb : 0 < hOut)
    (hs : s < ceilDiv hFull hOut) : s * hOut < hFull :=
  StripHelpers.stripOutBand_lt_full hb hs

theorem stripDag_surfOffset_sub_mod_ge (d : TensorDims) {y0 y1 ch r col : Nat}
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

/-- Slice rows `[lo, hi)` out of a global fp16 tensor `t : Tensor UInt16 fullD`. -/
@[expose] def sliceTensor (fullD : TensorDims) (t : Tensor UInt16 fullD) (lo hi : Nat)
    (hHi : hi ≤ fullD.h) : Tensor UInt16 { fullD with h := hi - lo } :=
  fun ch oy col => t ch ⟨lo + oy.val, Nat.lt_of_lt_of_le (Nat.add_lt_of_lt_sub' oy.isLt) hHi⟩ col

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
    rcases convPhaseTapSlots_mem_lt htpMem with ⟨hky, _, _⟩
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

/-- Exact fp16 MAC equivalence for stride-2 `2x2` valid H-strip convolution
    (`inLo = 2 * outLo`, `inHi = 2 * outHi`). -/
theorem strip_neConv_conv2x2_eval_eq
    {inDims : TensorDims} {outLo outHi inLo inHi cinW : Nat}
    (t : Tensor UInt16 inDims)
    {weightAt : Nat → Nat → Nat → UInt16} {biasAt : Nat → UInt16}
    (hInHiLe : inHi ≤ inDims.h)
    (hInLo : inLo = 2 * outLo) (hInHi : inHi = 2 * outHi)
    (oc oy ox : Nat) (hoy : oy < outHi - outLo) :
    let tSlice := sliceTensor inDims t inLo inHi hInHiLe
    let readLocal (ch y x : Nat) : UInt16 :=
      if hc : ch < inDims.c ∧ y < inHi - inLo ∧ x < inDims.w then
        tSlice ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
      else 0x0000
    let readGlobal (ch y x : Nat) : UInt16 :=
      if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
        t ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
      else 0x0000
    evalNeConvPixel (inHi - inLo) inDims.w cinW 2 2 2 2 0 0 false
      readLocal weightAt biasAt oc oy ox =
    evalNeConvPixel inDims.h inDims.w cinW 2 2 2 2 0 0 false
      readGlobal weightAt biasAt oc (outLo + oy) ox := by
  intro tSlice readLocal readGlobal
  unfold evalNeConvPixel; dsimp only; apply congrArg q15ToFp16
  apply list_foldl_congr; intro _ ci _
  apply array_foldl_congr; intro _ tpOpt htpMem
  cases tpOpt with
  | none => rfl
  | some tp =>
    rcases convPhaseTapSlots_mem_lt htpMem with ⟨hky, _, _⟩
    dsimp only; simp only [Bool.false_eq_true, ↓reduceIte, Int.ofNat_zero, Int.sub_zero,
      Int.natCast_nonneg, true_and, Int.ofNat_lt, Int.toNat_natCast]
    have hyL : oy * 2 + tp / 2 < inHi - inLo := by omega
    have hyG : (outLo + oy) * 2 + tp / 2 < inDims.h := by omega
    simp only [hyL, hyG, true_and]
    apply congrArg (macAdd _)
    by_cases hx : ox * 2 + tp % 2 < inDims.w
    · simp only [hx, ↓reduceIte]
      exact congrArg (macProd · _) (sliceTensor_read_eq t hInHiLe hyL hyG hx (by omega))
    · simp only [hx, ↓reduceIte]

/-- Exact fp16 MAC equivalence for `1x1` (including phase-upsampling `hx, vy ∈ {1, 2}`) H-strip
    convolution at aligned input row `qyG = inLo + qyL`. -/
theorem strip_neConv_phase1x1_eval_eq
    {inDims : TensorDims} {inLo inHi qyL qyG cinW : Nat} {isDw : Bool}
    (t : Tensor UInt16 inDims)
    {weightAt : Nat → Nat → Nat → UInt16} {biasAt : Nat → UInt16}
    (hInHiLe : inHi ≤ inDims.h)
    (hqyL : qyL < inHi - inLo) (hqyG : qyG < inDims.h) (hIdx : inLo + qyL = qyG)
    (oc ox : Nat) :
    let tSlice := sliceTensor inDims t inLo inHi hInHiLe
    let readLocal (ch y x : Nat) : UInt16 :=
      if hc : ch < inDims.c ∧ y < inHi - inLo ∧ x < inDims.w then
        tSlice ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
      else 0x0000
    let readGlobal (ch y x : Nat) : UInt16 :=
      if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
        t ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
      else 0x0000
    evalNeConvPixel (inHi - inLo) inDims.w cinW 1 1 1 1 0 0 isDw
      readLocal weightAt biasAt oc qyL ox =
    evalNeConvPixel inDims.h inDims.w cinW 1 1 1 1 0 0 isDw
      readGlobal weightAt biasAt oc qyG ox := by
  intro tSlice readLocal readGlobal
  unfold evalNeConvPixel; dsimp only; apply congrArg q15ToFp16
  apply list_foldl_congr; intro _ ci _
  apply array_foldl_congr; intro _ tpOpt htpMem
  cases tpOpt with
  | none => rfl
  | some tp =>
    rcases convPhaseTapSlots_mem_lt htpMem with ⟨hky, _, _⟩
    have htp0 : tp = 0 := Nat.lt_one_iff.mp (Nat.div_one tp ▸ hky)
    subst htp0; dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_one, Nat.zero_div, Nat.zero_mod,
      Nat.add_zero, Int.ofNat_zero, Int.sub_zero, Int.toNat_natCast, Int.natCast_nonneg,
      true_and, Int.ofNat_lt, hqyL, hqyG]
    apply congrArg (macAdd _)
    by_cases hx : ox < inDims.w
    · simp only [hx, ↓reduceIte]
      exact congrArg (macProd · _) (sliceTensor_read_eq t hInHiLe hqyL hqyG hx hIdx)
    · simp only [hx, ↓reduceIte]

-- ============================================================================
-- 3. Single-Strip Invariant & Step Soundness
-- ============================================================================

/-- Multi-scale graph input invariant: each input in `inMap` holds its own full-frame `surfaceOf`
    tensor matching `vEnv` (without requiring all inputs to share a single `(hFull, wFull)`). -/
@[expose] def MultiScaleStripInputMatch (vEnv : DagEnv)
    (inMap : StripInputMap) (st : ProgState) : Prop :=
  ∀ v surf fullD, (v, surf, fullD) ∈ inMap →
    0 < fullD.c ∧ 0 < fullD.h ∧ 0 < fullD.w ∧
    ∃ t : Tensor UInt16 fullD, lookupDagVal vEnv v = some ⟨fullD, t⟩ ∧
      st.readBuf (.inputSurf surf.sect.addr surf.span.toNat) = .ok (surfaceOf fullD t)

theorem strip_init_inputs_match_multiscale
    {info : HwxInfo} {inputs : Array DagAneInput}
    {xs : (i : Fin inputs.size) → Tensor UInt16 (inputs[i]'i.isLt).dims}
    {inMap : StripInputMap}
    {outs0 : Array (ValidatedSurface × Machine.Surface UInt16)}
    (hInSz : (info.surfaces.filter (·.direction == .input)).size = inputs.size)
    (hInNdList : ((info.surfaces.filter (·.direction == .input)).toList.map (·.sect.addr)).Nodup)
    (hIdNd : (inputs.toList.map (·.id)).Nodup)
    (hInPos : ∀ inp ∈ inputs.toList, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w)
    (hInMapMem : ∀ v s d, (v, s, d) ∈ inMap →
      (s, { id := v, dims := d : DagAneInput }) ∈
        (info.surfaces.filter (·.direction == .input)).toList.zip inputs.toList) :
    MultiScaleStripInputMatch
      (List.ofFn fun i : Fin inputs.size => ((inputs[i]'i.isLt).id, (⟨(inputs[i]'i.isLt).dims, xs i⟩ : DagVal))) inMap
      { inputs := (info.surfaces.filter (·.direction == .input)).zip
          (Array.ofFn fun i : Fin inputs.size => surfaceOf (inputs[i]'i.isLt).dims (xs i))
        outputs := outs0, l2 := #[], scratch := #[] } := by
  intro v s d hm
  rcases init_inputSurf_lookup (xs := xs) hInSz hInNdList hIdNd (hInMapMem v s d hm) with ⟨i, hd, hid, hValLu, hReadBuf⟩
  have hPosI := hInPos (inputs[i]'i.isLt) (Array.getElem_mem_toList i.isLt)
  rw [← hd, ← hid]; exact ⟨hPosI.1, hPosI.2.1, hPosI.2.2, xs i, hValLu, hReadBuf⟩

/-- Core single-strip translation-validation invariant over `stripLoc` (multi-scale). -/
@[expose] def StripLiveStateMatch (out0 : ValidatedSurface) (_hFull _wFull : Nat)
    (vEnv : DagEnv) (inMap : StripInputMap) (stripLoc : StripLiveLocMap)
    (st : ProgState) : Prop :=
  (∃ y, st.outputs = #[(out0, y)]) ∧
  MultiScaleStripInputMatch vEnv inMap st ∧
  ∀ v reg d fullH lo hi, (v, reg, d, fullH, lo, hi) ∈ stripLoc →
    lo < hi ∧ hi ≤ fullH ∧
    RegionValid reg d ∧
    ∃ (fullD : TensorDims) (hHi : hi ≤ fullD.h) (t : Tensor UInt16 fullD),
      fullD.h = fullH ∧
      d = { fullD with h := hi - lo } ∧
      lookupDagVal vEnv v = some ⟨fullD, t⟩ ∧
      RegionMatches st reg { fullD with h := hi - lo } (sliceTensor fullD t lo hi hHi)

private theorem lookupStripInput_mem {inMap : StripInputMap} {v : ValueId} {s : ValidatedSurface} {d : TensorDims}
    (h : lookupStripInput inMap v = some (s, d)) : (v, s, d) ∈ inMap := by
  induction inMap with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨v', s', d'⟩
    change (if (v' == v) = true then some (s', d') else lookupStripInput tl v) = some (s, d) at h
    cases hEq : (v' == v) with
    | true => rw [hEq] at h; cases h; rw [beq_iff_eq.mp hEq]; exact List.mem_cons_self ..
    | false => rw [hEq] at h; exact List.mem_cons_of_mem _ (ih h)

private theorem lookupStripLoc_mem {loc : StripLiveLocMap} {v : ValueId} {reg : MemRegion}
    {d : TensorDims} {fullH lo hi : Nat}
    (h : lookupStripLoc loc v = some (reg, d, fullH, lo, hi)) : (v, reg, d, fullH, lo, hi) ∈ loc := by
  induction loc with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨v', r', d', fh', lo', hi'⟩
    change (if (v' == v) = true then some (r', d', fh', lo', hi') else lookupStripLoc tl v) = some (reg, d, fullH, lo, hi) at h
    cases hEq : (v' == v) with
    | true => rw [hEq] at h; cases h; rw [beq_iff_eq.mp hEq]; exact List.mem_cons_self ..
    | false => rw [hEq] at h; exact List.mem_cons_of_mem _ (ih h)

private theorem shiftRegionRows_regionMatches
    {st : ProgState} {reg : MemRegion} {fullD : TensorDims} {t : Tensor UInt16 fullD}
    {vLo vHi inLo inHi : Nat} (hVHi : vHi ≤ fullD.h) (hLoLe : vLo ≤ inLo)
    (hInHiLeV : inHi ≤ vHi)
    (hM : RegionMatches st reg { fullD with h := vHi - vLo } (sliceTensor fullD t vLo vHi hVHi)) :
    RegionMatches st (shiftRegionRows reg (inLo - vLo)) { fullD with h := inHi - inLo }
      (sliceTensor fullD t inLo inHi (Nat.le_trans hInHiLeV hVHi)) := by
  rcases hM with ⟨buf, hRead, hElem⟩
  refine ⟨buf, hRead, fun ch oy col => ?_⟩
  have hOff : (shiftRegionRows reg (inLo - vLo)).port.offset ch.val oy.val col.val =
      reg.port.offset ch.val (inLo - vLo + oy.val) col.val := by
    simp only [shiftRegionRows, MemPort.offset, Nat.add_mul]; ac_rfl
  have hOy : oy.val < inHi - inLo := oy.isLt
  have hRowLt : inLo - vLo + oy.val < vHi - vLo := by omega
  rw [hOff, hElem ch ⟨inLo - vLo + oy.val, hRowLt⟩ col]
  dsimp only [sliceTensor]
  exact congrArg (fun r => some (t ch r col)) (Fin.ext (by dsimp only; omega))

private theorem resolveStripInput_sound
    {out0 : ValidatedSurface} {hFull wFull inLo inHi taskId : Nat}
    {vEnv : DagEnv} {inMap : StripInputMap} {stripLoc : StripLiveLocMap} {st : ProgState}
    {v : ValueId} {fullD : TensorDims} {srcReg : MemRegion}
    (hInv : StripLiveStateMatch out0 hFull wFull vEnv inMap stripLoc st)
    (hHi : inHi ≤ fullD.h)
    (hRes : resolveStripInput inMap stripLoc v fullD { fullD with h := inHi - inLo } inLo inHi taskId = .ok srcReg) :
    ∃ t : Tensor UInt16 fullD,
      lookupDagVal vEnv v = some ⟨fullD, t⟩ ∧
      RegionMatches st srcReg { fullD with h := inHi - inLo } (sliceTensor fullD t inLo inHi hHi) := by
  unfold resolveStripInput at hRes
  cases hIn : lookupStripInput inMap v with
  | some pair =>
    rcases pair with ⟨surf, inFullD⟩; rw [hIn] at hRes; dsimp only at hRes
    apply strip_ebind_guard hRes; clear hRes; intro hCond hPure; cases hPure
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
    rcases hCond with ⟨⟨⟨_, _⟩, hFullEq⟩, _⟩
    subst inFullD
    rcases hInv.2.1 v surf fullD (lookupStripInput_mem hIn) with ⟨_, _, _, t, htLookup, hRead⟩
    exact ⟨t, htLookup, surfaceOf fullD t, hRead, fun ch oy col =>
      surfaceOf_getD_stripInputPort surf fullD t hHi ch oy col⟩
  | none =>
    rw [hIn] at hRes; dsimp only at hRes
    apply strip_ebind_some hRes; clear hRes; intro locEntry hLoc hRest
    rcases locEntry with ⟨locReg, d, vFullH, vLo, vHi⟩; dsimp only at hRest
    apply strip_ebind_guard hRest; clear hRest; intro hCond hPure; cases hPure
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
    rcases hCond with ⟨⟨⟨⟨⟨⟨hLoLe, _⟩, hInHiLeV⟩, hFullHEq⟩, hCEq⟩, hWEq⟩, _⟩
    rcases hInv.2.2 v locReg d vFullH vLo vHi (lookupStripLoc_mem hLoc) with
      ⟨_, _, _, fullD', hVHi, t, hFull'H, hDEq2, htLookup, hRegM⟩
    have hFD : fullD' = fullD := by
      subst hDEq2; cases fullD'; cases fullD
      simp only [TensorDims.mk.injEq]
      exact ⟨hCEq, hFull'H.trans hFullHEq, hWEq⟩
    subst hFD
    exact ⟨t, htLookup, shiftRegionRows_regionMatches hVHi hLoLe hInHiLeV hRegM⟩

private theorem strip_bcastValid {d outD : TensorDims} {stripH : Nat}
    (hPos : 0 < stripH) (hb : BcastValid d outD) :
    BcastValid { d with h := stripH } { outD with h := stripH } :=
  ⟨hb.1, hPos, hb.2.2.1, hb.2.2.2.1, Or.inr rfl, hb.2.2.2.2.2⟩

private theorem sliceTensor_bget {d outD : TensorDims} {lo hi : Nat}
    (hdH : d.h = outD.h) (hHi : hi ≤ outD.h)
    (hbFull : BcastValid d outD)
    (hbStrip : BcastValid { d with h := hi - lo } { outD with h := hi - lo })
    (t : Tensor UInt16 d)
    (ch : Fin outD.c) (oy : Fin (hi - lo)) (col : Fin outD.w) :
    (sliceTensor d t lo hi (hdH.symm ▸ hHi)).bget hbStrip ch oy col =
      t.bget hbFull ch ⟨lo + oy.val, StripHelpers.add_lt_of_sub_lt oy.isLt hHi⟩ col := by
  unfold Tensor.bget sliceTensor; apply congrArg (fun y => t _ y _); apply Fin.ext; dsimp only
  unfold Machine.bcastIdx
  cases hFull1 : (d.h == 1) with
  | true =>
    have hd1 : d.h = 1 := beq_iff_eq.mp hFull1
    have hOut1 : outD.h = 1 := hdH.symm.trans hd1
    have hLo0 : lo = 0 := by have := oy.isLt; omega
    have hSub1 : (hi - lo == 1) = true := beq_iff_eq.mpr (by have := oy.isLt; omega)
    rw [hSub1, if_pos (rfl : true = true), if_pos (rfl : true = true)]
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases h1 : (hi - lo == 1) with
    | true => simp only [↓reduceIte]; exact congrArg (lo + ·) (Nat.lt_one_iff.mp (beq_iff_eq.mp h1 ▸ oy.isLt)).symm
    | false => rfl

theorem stripDag_stripLiveStateMatch_after_step
    {out0 : ValidatedSurface} {hFull wFull : Nat}
    {vEnv : DagEnv} {inMap : StripInputMap} {stripLoc : StripLiveLocMap} {st st' : ProgState}
    {lastUse : ValueId → Nat} {taskId localIdx outLo outHi : Nat}
    {outId : ValueId} {fullOutD : TensorDims} {dst : MemRegion} {stages : List L2Range}
    {outT : Tensor UInt16 fullOutD}
    (hInv : StripLiveStateMatch out0 hFull wFull vEnv inMap stripLoc st)
    (hFresh : lookupDagVal vEnv outId = none)
    (hLoHi : outLo < outHi) (hHiLe : outHi ≤ fullOutD.h)
    (hOuts' : ∃ y', st'.outputs = #[(out0, y')]) (hInEq : st'.inputs = st.inputs)
    (hDstV : RegionValid dst { fullOutD with h := outHi - outLo })
    (hDstM : RegionMatches st' dst { fullOutD with h := outHi - outLo }
      (sliceTensor fullOutD outT outLo outHi hHiLe))
    (hFrame : ∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
      regionDisjointFromWrite dst { fullOutD with h := outHi - outLo } liveReg liveD = true →
      (liveReg.target = .l2 →
        ∀ r ∈ stages,
          r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
      RegionMatches st' liveReg liveD liveT)
    (hDisjAll : checkDisjointAll dst { fullOutD with h := outHi - outLo } taskId (stripLocToLiveLoc stripLoc) = .ok ())
    (hStageAll : checkStageDisjointAll stages taskId (stripLocToLiveLoc stripLoc) = .ok ()) :
    StripLiveStateMatch out0 hFull wFull ((outId, ⟨fullOutD, outT⟩) :: vEnv) inMap
      ((outId, dst, { fullOutD with h := outHi - outLo }, fullOutD.h, outLo, outHi) ::
        (stripLoc.filter fun e => lastUse e.1 > localIdx)) st' := by
  refine ⟨hOuts', ?_, ?_⟩
  · intro v surf inD hm
    rcases hInv.2.1 v surf inD hm with ⟨hc, hh, hw, t, htLookup, hRead⟩
    have hNe : outId ≠ v := fun hEq => by subst hEq; rw [hFresh] at htLookup; cases htLookup
    exact ⟨hc, hh, hw, t,
      by unfold lookupDagVal; simp only [beq_eq_false_iff_ne.mpr hNe, Bool.false_eq_true, ↓reduceIte, htLookup],
      by simpa only [ProgState.readBuf, hInEq] using hRead⟩
  · intro v reg d fullH lo hi hm
    rcases List.mem_cons.mp hm with heq | hm'
    · cases heq
      exact ⟨hLoHi, hHiLe, hDstV, fullOutD, hHiLe, outT, rfl, rfl,
        by simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte], hDstM⟩
    · have hmLoc := (List.mem_filter.mp hm').1
      rcases hInv.2.2 v reg d fullH lo hi hmLoc with ⟨hlo, hhi, hRegV, fullD', hHi', t', hFull'H, hDEq, htLookup, hRegM⟩
      have hMemLive : (v, reg, d, false) ∈ stripLocToLiveLoc stripLoc :=
        List.mem_map.mpr ⟨(v, reg, d, fullH, lo, hi), hmLoc, rfl⟩
      have hNe : outId ≠ v := fun hEq => by subst hEq; rw [hFresh] at htLookup; cases htLookup
      refine ⟨hlo, hhi, hRegV, fullD', hHi', t', hFull'H, hDEq,
        by unfold lookupDagVal; simp only [beq_eq_false_iff_ne.mpr hNe, Bool.false_eq_true, ↓reduceIte, htLookup], ?_⟩
      subst hDEq
      exact hFrame reg { fullD' with h := hi - lo } (sliceTensor fullD' t' lo hi hHi') hRegV hRegM
        (checkDisjointAll_elim hDisjAll v reg _ false hMemLive)
        (checkStageDisjointAll_elim hStageAll v reg _ false hMemLive)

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
        let srcReg ← resolveStripInput inMap stripLoc inId inDims { inDims with h := inHi - inLo } inLo inHi taskId
        guardOk (classifyTask task == TaskKind.neConv) m3
        k (kh == 3 && kw == 3 && pt == 1 && pl == 1) srcReg) = .ok res) :
    ∃ srcReg : MemRegion,
      ((kh = 1 ∧ kw = 1 ∧ pt = 0 ∧ pl = 0) ∨ (kh = 3 ∧ kw = 3 ∧ pt = 1 ∧ pl = 1)) ∧
      (inLo, inHi) = haloInBand hFull (if kh == 3 then 1 else 0) outLo outHi ∧
      resolveStripInput inMap stripLoc inId inDims { inDims with h := inHi - inLo } inLo inHi taskId = .ok srcReg ∧
      classifyTask task = .neConv ∧
      k (kh == 3) srcReg = .ok res := by
  apply strip_ebind_guard hBody; clear hBody; intro hKOk hBody
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hKOk
  have hKernel : (kh = 1 ∧ kw = 1 ∧ pt = 0 ∧ pl = 0) ∨ (kh = 3 ∧ kw = 3 ∧ pt = 1 ∧ pl = 1) :=
    hKOk.imp (fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩) (fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩)
  have hIs3x3 : (kh == 3 && kw == 3 && pt == 1 && pl == 1) = (kh == 3) := by
    rcases hKernel with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> rfl
  apply strip_ebind_guard hBody; clear hBody; intro hHalo0B hBody; have hHalo0 := of_decide_eq_true hHalo0B
  apply strip_ebind hBody; clear hBody; intro srcReg hResIn hBody
  apply strip_ebind_guard hBody; clear hBody; intro hClsB hk
  have hCls : classifyTask task = .neConv := by cases hC : classifyTask task <;> rw [hC] at hClsB <;> first | rfl | cases hClsB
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

theorem stripDag_validateStripNodeTask_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {inMap : StripInputMap}
    {hFull wFull totalTasks taskId outLo outHi inLo inHi : Nat}
    {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {nd : DagAneNode} {task : DecodedTask} {stripLoc : StripLiveLocMap} {st : ProgState}
    {dst : MemRegion} {stages : List L2Range}
    (hNodupB : decide (task.writes.map (·.byteAddr)).toList.Nodup = true)
    (hNdV : nd.Valid sEnv)
    (hInv : StripLiveStateMatch out0 hFull wFull vEnv inMap stripLoc st)
    (hBody : validateStripNodeTask hwx info out0 inMap hFull wFull totalTasks taskId
      nd task outLo outHi inLo inHi stripLoc = .ok (dst, stages)) :
    ∃ (outT : Tensor UInt16 nd.outDims) (st' : ProgState)
      (_ : outLo < outHi) (hHiLe : outHi ≤ nd.outDims.h),
      evalDagNode vEnv nd = some ((nd.outId, ⟨nd.outDims, outT⟩) :: vEnv) ∧
      Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
      RegionValid dst { nd.outDims with h := outHi - outLo } ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst { nd.outDims with h := outHi - outLo }
        (sliceTensor nd.outDims outT outLo outHi hHiLe) ∧
      TensorNormed { nd.outDims with h := outHi - outLo }
        (sliceTensor nd.outDims outT outLo outHi hHiLe) ∧
      OutputsPreservedOutside out0 dst { nd.outDims with h := outHi - outLo } st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst { nd.outDims with h := outHi - outLo } liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  cases nd with
  | unary inId outId dims op =>
    dsimp only [validateStripNodeTask, DagAneNode.outDims] at hBody
    rcases strip_guard3_ok hBody with ⟨hOutIv, _, hSpat, hBody⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hOutIv; rcases hOutIv with ⟨hOutLoHi, hOutHiLeB⟩
    have hOutHiLe : outHi ≤ dims.h := of_decide_eq_true hOutHiLeB
    simp only [Bool.and_eq_true, beq_iff_eq] at hSpat
    rcases hSpat with ⟨hInLoEq, hInHiEq⟩; subst inLo; subst inHi
    rcases hNdV with ⟨hc0, _, hw0, _, _, hOpV⟩
    rcases except_bind_ok_dag hBody with ⟨srcReg, hResIn, hOpBody⟩
    rcases resolveStripInput_sound hInv hOutHiLe hResIn with ⟨t, htLookup, hSrcM⟩
    let outT : Tensor UInt16 dims := fun ch r col => evalDagUnaryOp op (t ch r col)
    have hEval : evalDagNode vEnv (.unary inId outId dims op) =
        some ((outId, ⟨dims, outT⟩) :: vEnv) := by dsimp only [evalDagNode]; rw [htLookup]; simp only [↓reduceDIte]; rfl
    have hStripPos : 0 < dims.c ∧ 0 < outHi - outLo ∧ 0 < dims.w := ⟨hc0, Nat.sub_pos_of_lt hOutLoHi, hw0⟩
    have hRun : ∃ st', Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
        RegionValid dst { dims with h := outHi - outLo } ∧ (∃ y', st'.outputs = #[(out0, y')]) ∧
        RegionMatches st' dst { dims with h := outHi - outLo } (sliceTensor dims outT outLo outHi hOutHiLe) ∧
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
    rcases hRun with ⟨st', hStep, hDstV, hOuts', hDstM, hOutPres, hFrame⟩
    exact ⟨outT, st', hOutLoHi, hOutHiLe, hEval, hStep, hDstV, hOuts', hDstM,
      fun _ _ _ => neNorm_evalDagUnaryOp hOpV _, hOutPres, hFrame⟩
  | binary xId zId outId xDims zDims outDims binOp rev =>
    dsimp only [validateStripNodeTask, DagAneNode.outDims] at hBody
    rcases strip_guard3_ok hBody with ⟨hOutIv, _, hSpat, hBody⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hOutIv; rcases hOutIv with ⟨hOutLoHi, hOutHiLeB⟩
    have hOutHiLe : outHi ≤ outDims.h := of_decide_eq_true hOutHiLeB
    simp only [Bool.and_eq_true, beq_iff_eq] at hSpat
    rcases hSpat with ⟨⟨⟨⟨⟨hxH, _⟩, hzH⟩, _⟩, hInLoEq⟩, hInHiEq⟩; subst inLo; subst inHi
    rcases hNdV with ⟨hc0, _, hw0, _, _, _, houtEq, hbx, hbz⟩
    rcases except_bind_2 hBody with ⟨xReg, zReg, hResX, hResZ, hBinBody⟩
    have hxHi : outHi ≤ xDims.h := hxH.symm ▸ hOutHiLe
    have hzHi : outHi ≤ zDims.h := hzH.symm ▸ hOutHiLe
    have hStripHPos : 0 < outHi - outLo := Nat.sub_pos_of_lt hOutLoHi
    rcases resolveStripInput_sound hInv hxHi hResX with ⟨tx, htxLookup, hxM⟩
    rcases resolveStripInput_sound hInv hzHi hResZ with ⟨tz, htzLookup, hzM⟩
    let outT : Tensor UInt16 outDims := fun ch r col =>
      let a := tx.bget hbx ch r col; let b := tz.bget hbz ch r col
      if rev then peF16Binary (peBinOpToMachine binOp) b a else peF16Binary (peBinOpToMachine binOp) a b
    have hEval : evalDagNode vEnv (.binary xId zId outId xDims zDims outDims binOp rev) =
        some ((outId, ⟨outDims, outT⟩) :: vEnv) := by
      dsimp only [evalDagNode]; rw [htxLookup, htzLookup]; dsimp only
      rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, rfl, houtEq⟩), dite_eq_left_of_eq_true (eq_true ⟨hbx, hbz⟩)]
    have hbxS := strip_bcastValid hStripHPos hbx; have hbzS := strip_bcastValid hStripHPos hbz
    rcases validateDagTwoSrcTask_sound (dx := { xDims with h := outHi - outLo })
        (dz := { zDims with h := outHi - outLo }) (dout := { outDims with h := outHi - outLo })
        hNodupB ⟨hc0, hStripHPos, hw0⟩ hbxS hbzS hInv.1 hxM hzM hBinBody with
      ⟨st', hStep, hDstV, hOuts', hDstM, hOutPres, hFrame⟩
    have hOutTEq :
        (fun ch oy col =>
          let a := (sliceTensor xDims tx outLo outHi hxHi).bget hbxS ch oy col
          let b := (sliceTensor zDims tz outLo outHi hzHi).bget hbzS ch oy col
          if rev then peF16Binary (peBinOpToMachine binOp) b a
          else peF16Binary (peBinOpToMachine binOp) a b) =
        sliceTensor outDims outT outLo outHi hOutHiLe := by
      funext ch oy col; dsimp only [sliceTensor, outT]
      rw [sliceTensor_bget hxH hOutHiLe hbx hbxS tx ch oy col,
          sliceTensor_bget hzH hOutHiLe hbz hbzS tz ch oy col]
    dsimp only at hDstM; rw [hOutTEq] at hDstM
    exact ⟨outT, st', hOutLoHi, hOutHiLe, hEval, hStep, hDstV, hOuts', hDstM,
      fun _ _ _ => by dsimp only [sliceTensor, outT]; cases rev <;> exact neNorm_peF16Binary _ _ _,
      hOutPres, hFrame⟩
  | neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad =>
    dsimp only [validateStripNodeTask, DagAneNode.outDims] at hBody
    rcases strip_guard3_ok hBody with ⟨hOutIv, _, hNoEdge, hBody1⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hOutIv
    rcases hOutIv with ⟨hOutLoHi, hOutHiLeB⟩
    have hOutHiLe : outHi ≤ outDims.h := of_decide_eq_true hOutHiLeB
    have hEdgeF : edgePad = false := by cases edgePad with | false => rfl | true => cases hNoEdge
    subst hEdgeF
    rcases hNdV with ⟨hc0, _, hw0, _, _, _, _, _, _, _, _, _, hSy, hSx, _, _, _, _, _, _, hDwC, _, _, _, _, hActV, hEffSome⟩
    cases hEff : effectiveConvBias? (outDims.c * (hx * vy)) bias? act with
    | none => rw [hEff] at hEffSome; cases hEffSome
    | some effBias? =>
    apply strip_ebind_guard hBody1; clear hBody1; intro hKindOk hBody2
    apply strip_ebind_guard hBody2; clear hBody2; intro hIvOk hBody3
    apply strip_ebind hBody3; clear hBody3; intro srcReg hResIn hBody4
    apply strip_ebind_guard hBody4; clear hBody4; intro hClsB hConv
    have hCls : classifyTask task = .neConv := by
      cases hC : classifyTask task <;> rw [hC] at hClsB <;> first | rfl | cases hClsB
    have hInHiDim : inHi ≤ inDims.h := by
      cases h3 : (kh == 3 && kw == 3 && sy == 1 && sx == 1 && pt == 1 && pl == 1 &&
          hx == 1 && vy == 1 && outDims.h == inDims.h && outDims.w == inDims.w) with
      | true =>
        simp only [h3, ↓reduceIte, decide_eq_true_eq] at hIvOk
        have hHiEq := congrArg Prod.snd hIvOk
        simp only [haloInBand] at hHiEq
        rw [hHiEq]; exact Nat.min_le_left _ _
      | false =>
        cases h2 : (kh == 2 && kw == 2 && sy == 2 && sx == 2 && pt == 0 && pl == 0 &&
            hx == 1 && vy == 1 && !isDw &&
            inDims.h == 2 * outDims.h && inDims.w == 2 * outDims.w) with
        | true =>
          simp only [h3, h2, Bool.false_eq_true, ↓reduceIte,
            Bool.and_eq_true, beq_iff_eq] at hIvOk
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h2
          rcases hIvOk with ⟨_, hInHiEq⟩
          rcases h2 with ⟨⟨_, hIn2Out⟩, _⟩
          omega
        | false =>
          simp only [h3, h2, Bool.or_false] at hKindOk
          simp only [h3, h2, Bool.false_eq_true, ↓reduceIte,
            Bool.and_eq_true, beq_iff_eq] at hIvOk
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hKindOk
          rcases hIvOk with ⟨⟨⟨_, _⟩, _⟩, hInHiEq⟩
          rcases hKindOk with ⟨⟨⟨_, hVy⟩, hOutHVy⟩, _⟩
          rcases hVy with rfl | rfl <;> omega
    rcases resolveStripInput_sound hInv hInHiDim hResIn with ⟨t, htLookup, hSrcM⟩
    rcases validateDagNeConv_sound (inDims := { inDims with h := inHi - inLo })
        (outDims := { outDims with h := outHi - outLo }) (hx := hx) (vy := vy) (edgePad := false)
        ⟨hc0, Nat.sub_pos_of_lt hOutLoHi, hw0⟩ hSy hSx hDwC hActV hEff hInv.1 hSrcM hConv with
      ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩
    let cinW := if isDw then 1 else inDims.c
    let taps := kh * kw
    let readGlobal (c y x : Nat) : UInt16 :=
      if hc : c < inDims.c ∧ y < inDims.h ∧ x < inDims.w then t ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000
    let weightAt (lane ci tp : Nat) : UInt16 := weights.getD ((lane * cinW + ci) * taps + tp) 0x0000
    let biasAt (lane : Nat) : UInt16 := match (generalizing := false) effBias? with | none => 0x0000 | some b => b.getD lane 0x0000
    let outT : Tensor UInt16 outDims := fun ch r col =>
      let qy := r.val / vy
      let py := r.val % vy
      let qx := col.val / hx
      let px := col.val % hx
      let lane := (ch.val * vy + py) * hx + px
      act.eval (evalNeConvPixel inDims.h inDims.w cinW kh kw sy sx pt pl isDw
        readGlobal (fun _ ci tp => weightAt lane ci tp) (fun _ => biasAt lane) ch.val qy qx false)
    have hEval : evalDagNode vEnv (.neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy false) =
        some ((outId, ⟨outDims, outT⟩) :: vEnv) := by
      dsimp only [evalDagNode]; rw [htLookup, hEff]; simp only [↓reduceDIte]; rfl
    rcases hDstM with ⟨dstBuf, hReadDst, hDstElem⟩
    have hDstM' : RegionMatches st' dst { outDims with h := outHi - outLo }
        (sliceTensor outDims outT outLo outHi hOutHiLe) := by
      refine ⟨dstBuf, hReadDst, fun ch oy col => ?_⟩
      cases h3 : (kh == 3 && kw == 3 && sy == 1 && sx == 1 && pt == 1 && pl == 1 &&
          hx == 1 && vy == 1 && outDims.h == inDims.h && outDims.w == inDims.w) with
      | true =>
        rw [hDstElem ch oy col]; dsimp only [sliceTensor, outT]
        simp only [h3, ↓reduceIte, decide_eq_true_eq] at hIvOk ⊢
        simp only [Bool.and_eq_true, beq_iff_eq] at h3
        rcases h3 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hOutInH⟩, _⟩
        simp only [Nat.div_one, Nat.mod_one, Nat.mul_one, Nat.add_zero]
        exact congrArg (fun x => some (act.eval x))
          (strip_neConv_eval_eq (hFull := inDims.h) t rfl ⟨hOutLoHi, hOutInH ▸ hOutHiLe⟩ hInHiDim
            (Or.inr ⟨rfl, rfl, rfl, rfl⟩) hIvOk ch.val oy.val col.val oy.isLt)
      | false =>
        cases h2 : (kh == 2 && kw == 2 && sy == 2 && sx == 2 && pt == 0 && pl == 0 &&
            hx == 1 && vy == 1 && !isDw &&
            inDims.h == 2 * outDims.h && inDims.w == 2 * outDims.w) with
        | true =>
          rw [hDstElem ch oy col]; dsimp only [sliceTensor, outT]
          simp only [h3, h2, Bool.false_eq_true, ↓reduceIte,
            Bool.and_eq_true, beq_iff_eq] at hIvOk ⊢
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h2
          rcases h2 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, _⟩, _⟩
          simp only [Nat.div_one, Nat.mod_one, Nat.mul_one, Nat.add_zero]
          exact congrArg (fun x => some (act.eval x))
            (strip_neConv_conv2x2_eval_eq t hInHiDim hIvOk.1 hIvOk.2 ch.val oy.val col.val oy.isLt)
        | false =>
          rw [hDstElem ch oy col]; dsimp only [sliceTensor, outT]
          simp only [h3, h2, Bool.or_false] at hKindOk
          simp only [h3, h2, Bool.false_eq_true, ↓reduceIte,
            Bool.and_eq_true, beq_iff_eq] at hIvOk ⊢
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hKindOk
          rcases hKindOk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, _⟩, hVy⟩, hOutHVy⟩, _⟩
          rcases hIvOk with ⟨⟨⟨hLoMod, hHiMod⟩, hInLoEq⟩, hInHiEq⟩
          have hPy : (outLo + oy.val) % vy = oy.val % vy := by rcases hVy with rfl | rfl <;> omega
          have hQyIdx : inLo + oy.val / vy = (outLo + oy.val) / vy := by rcases hVy with rfl | rfl <;> omega
          have hOy : oy.val < outHi - outLo := oy.isLt
          have hQyL : oy.val / vy < inHi - inLo := by rcases hVy with rfl | rfl <;> omega
          have hQyG : (outLo + oy.val) / vy < inDims.h := by rcases hVy with rfl | rfl <;> omega
          rw [hPy]
          exact congrArg (fun x => some (act.eval x))
            (strip_neConv_phase1x1_eval_eq t hInHiDim hQyL hQyG hQyIdx ch.val (col.val / hx))
    refine ⟨outT, st', hOutLoHi, hOutHiLe, hEval, ?_, hDstV, hOuts', hDstM',
      fun _ _ _ => neNorm_convActDesc hActV (neNorm_q15ToFp16 _), hOutPres, hFrame⟩
    unfold Machine.stepTask; simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hStep
  | neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act =>
    dsimp only [validateStripNodeTask, DagAneNode.outDims] at hBody
    rcases strip_guard3_ok hBody with ⟨hOutIv, _, hSpat, hBody1⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hOutIv
    rcases hOutIv with ⟨hOutLoHi, hOutHiLeB⟩
    have hOutHiLe : outHi ≤ outDims.h := of_decide_eq_true hOutHiLeB
    simp only [Bool.and_eq_true, beq_iff_eq] at hSpat
    rcases hSpat with ⟨hInOutH, _⟩
    rcases hNdV with ⟨hc0, _, hw0, _, _, _, _, _, _, _, _, _, hBiasOk, hActV, _⟩
    rcases unpack_strip_conv_kernel_halo
        (k := fun is3 srcReg => validateDagNeConvQuant hwx info out0 totalTasks taskId task.writes
          { inDims with h := inHi - inLo } { outDims with h := outHi - outLo }
          kh kw (if is3 then stripPadTop outLo else 0) pl qWeights bias? act srcReg) hBody1 with
      ⟨srcReg, hKernel, hHalo, hResIn, hCls, hConv⟩
    have hInHiDim : inHi ≤ inDims.h := by
      have hHiEq := congrArg Prod.snd hHalo
      simp only [haloInBand] at hHiEq
      rw [hHiEq]; exact Nat.min_le_left _ _
    rcases resolveStripInput_sound hInv hInHiDim hResIn with ⟨t, htLookup, hSrcM⟩
    rcases evalNeConvQuantTensor_isSome (inDims := inDims) (outDims := outDims)
      (kh := kh) (kw := kw) (pt := pt) (pl := pl) (act := act) hBiasOk t with ⟨outT, hEvalQ⟩
    have hEval : evalDagNode vEnv (.neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act) =
        some ((outId, ⟨outDims, outT⟩) :: vEnv) := by dsimp only [evalDagNode]; rw [htLookup]; simp only [hEvalQ, ↓reduceDIte]
    have hStripEval := evalNeConvQuantTensor_strip_eq (hFull := inDims.h) rfl ⟨hOutLoHi, hInOutH.symm ▸ hOutHiLe⟩ hInHiDim hOutHiLe hKernel hHalo hEvalQ
    rcases validateDagNeConvQuant_sound (inDims := { inDims with h := inHi - inLo })
        (outDims := { outDims with h := outHi - outLo })
        ⟨hc0, Nat.sub_pos_of_lt hOutLoHi, hw0⟩ hActV hStripEval hInv.1 hSrcM hConv with
      ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩
    refine ⟨outT, st', hOutLoHi, hOutHiLe, hEval, ?_, hDstV, hOuts', hDstM,
      neNorm_evalNeConvQuantTensor hActV hStripEval, hOutPres, hFrame⟩
    unfold Machine.stepTask; simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hStep
  | _ => dsimp only [validateStripNodeTask] at hBody; exact False.elim (strip_ebind_guard2 hBody fun _ _ h => by cases h)

-- ============================================================================
-- 4. Strip Input & Environment Helpers
-- ============================================================================

end Vane.Proofs
