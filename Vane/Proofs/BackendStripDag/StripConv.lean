module

import Vane.Proofs.ProofHelpers
import Vane.Proofs.BackendWStripDag
public import Vane.Backend.ValidateStripDag
import Vane.Proofs.BackendDag.Conv
import Vane.Proofs.BackendDag.SingleOp
import Vane.Proofs.StripHelpers
public import Vane.Proofs.BackendDag.Core.NeNorm

public section

/-!
# BackendStripDag `StripConv`

Monadic helpers, H-strip convolution equivalence, and single-strip task soundness.
-/

namespace Vane.Proofs

open Vane.Binary Vane.Float16 Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify
open Vane.Lut Vane.Pe Vane.Tiling Vane.IR Vane.Ane
open Vane.Backend.Cascade Vane.Backend.ValidatePe
open Vane.Backend.ValidateNeAct Vane.Backend.ValidateDag Vane.Backend.ValidateStripDag
open Vane.Backend.ValidateWStripDag 
open Vane.Spec Vane.Spec.Machine 
open Vane.Proofs Vane.Proofs.ProofHelpers

theorem stripDag_ebind {α β : Type} {P : Prop} {m : Except String α} {f : α → Except String β} {r : β}
    (h : (m >>= f) = .ok r) (k : ∀ a, m = .ok a → f a = .ok r → P) : P := by
  cases hm : m with | error _ => rw [hm] at h; cases h | ok a => rw [hm] at h; exact k a hm h
theorem stripDag_ebind2 {α β γ : Type} {P : Prop} {m1 : Except String α} {m2 : α → Except String β}
    {f : α → β → Except String γ} {r : γ} (h : (m1 >>= fun a => m2 a >>= fun b => f a b) = .ok r)
    (k : ∀ a b, m1 = .ok a → m2 a = .ok b → f a b = .ok r → P) : P := stripDag_ebind h fun a ha h => stripDag_ebind h fun b hb h => k a b ha hb h
theorem stripDag_ebind_d {α β : Type} {P : Prop} {m : Except String α} {f : α → Except String β} {r : β}
    (h : (m >>= f) = .ok r) (k : ∀ a, f a = .ok r → P) : P := stripDag_ebind h fun a _ hf => k a hf
theorem stripDag_ebind_d2 {α β γ : Type} {P : Prop} {m1 : Except String α} {m2 : α → Except String β}
    {f : α → β → Except String γ} {r : γ} (h : (m1 >>= fun a => m2 a >>= fun b => f a b) = .ok r)
    (k : ∀ a b, f a b = .ok r → P) : P := stripDag_ebind_d h fun a h => stripDag_ebind_d h fun b h => k a b h
theorem stripDag_ebind_d3 {α β γ δ : Type} {P : Prop} {m1 : Except String α} {m2 : α → Except String β}
    {m3 : α → β → Except String γ} {f : α → β → γ → Except String δ} {r : δ}
    (h : (m1 >>= fun a => m2 a >>= fun b => m3 a b >>= fun c => f a b c) = .ok r)
    (k : ∀ a b c, f a b c = .ok r → P) : P := stripDag_ebind_d2 h fun a b h => stripDag_ebind_d h fun c h => k a b c h
theorem stripDag_ebind_d4 {α β γ δ ε : Type} {P : Prop} {m1 : Except String α} {m2 : α → Except String β}
    {m3 : α → β → Except String γ} {m4 : α → β → γ → Except String δ} {f : α → β → γ → δ → Except String ε} {r : ε}
    (h : (m1 >>= fun a => m2 a >>= fun b => m3 a b >>= fun c => m4 a b c >>= fun d => f a b c d) = .ok r)
    (k : ∀ a b c d, f a b c d = .ok r → P) : P := stripDag_ebind_d2 h fun a b h => stripDag_ebind_d2 h fun c d h => k a b c d h
theorem stripDag_ebind_g {β : Type} {P : Prop} {c : Bool} {msg : String} {f : Unit → Except String β} {r : β}
    (h : (guardOk c msg >>= f) = .ok r) (k : c = true → f () = .ok r → P) : P := by cases c with | true => exact k rfl h | false => cases h
theorem stripDag_ebind_g2 {β : Type} {P : Prop} {c1 c2 : Bool} {m1 m2 : String} {f : Except String β} {r : β}
    (h : (guardOk c1 m1 >>= fun _ => guardOk c2 m2 >>= fun _ => f) = .ok r)
    (k : c1 = true → c2 = true → f = .ok r → P) : P := stripDag_ebind_g h fun h1 h => stripDag_ebind_g h fun h2 h => k h1 h2 h
theorem stripDag_ebind_g3 {β : Type} {P : Prop} {c1 c2 c3 : Bool} {m1 m2 m3 : String} {f : Except String β} {r : β}
    (h : (guardOk c1 m1 >>= fun _ => guardOk c2 m2 >>= fun _ => guardOk c3 m3 >>= fun _ => f) = .ok r)
    (k : c1 = true → c2 = true → c3 = true → f = .ok r → P) : P := stripDag_ebind_g2 h fun h1 h2 h => stripDag_ebind_g h fun h3 h => k h1 h2 h3 h
private theorem guard3_ok {β : Type} {c1 c2 c3 : Bool} {m1 m2 m3 : String} {f : Except String β} {r : β}
    (h : (guardOk c1 m1 >>= fun _ => guardOk c2 m2 >>= fun _ => guardOk c3 m3 >>= fun _ => f) = .ok r) :
    c1 = true ∧ c2 = true ∧ c3 = true ∧ f = .ok r := stripDag_ebind_g3 h fun h1 h2 h3 hf => ⟨h1, h2, h3, hf⟩
theorem stripDag_ebind_eq {α β : Type} [BEq α] [LawfulBEq α] {P : Prop} {a b : α} {msg : String}
    {f : Unit → Except String β} {r : β} (h : (guardOk (a == b) msg >>= f) = .ok r)
    (k : a = b → f () = .ok r → P) : P := stripDag_ebind_g h fun hc hf => k (beq_iff_eq.mp hc) hf
theorem stripDag_ebind_some {α β : Type} {P : Prop} {o : Option α} {msg : String} {f : α → Except String β} {r : β}
    (h : (requireSome o msg >>= f) = .ok r) (k : ∀ a, o = some a → f a = .ok r → P) : P := by cases o with | none => cases h | some a => exact k a rfl h
theorem stripDag_ebind_ite_err {β : Type} {P : Prop} {c : Bool} {e : String} {k : Except String β} {r : β}
    (h : (if c = true then (Except.error e : Except String Unit) >>= fun _ => k else k) = .ok r)
    (cont : c = false → k = .ok r → P) : P := by cases c with | true => cases h | false => exact cont rfl h
theorem stripDag_ebind_ite_err2 {β : Type} {P : Prop} {c1 c2 : Bool} {e1 e2 : String} {k : Except String β} {r : β}
    (h : (if c1 = true then (Except.error e1 : Except String Unit) >>= fun _ =>
            (if c2 = true then (Except.error e2 : Except String Unit) >>= fun _ => k else k)
          else if c2 = true then (Except.error e2 : Except String Unit) >>= fun _ => k else k) = .ok r)
    (cont : c1 = false → c2 = false → k = .ok r → P) : P := stripDag_ebind_ite_err h fun h1 h => stripDag_ebind_ite_err h fun h2 h => cont h1 h2 h
theorem stripDag_ebind_ite_prop_err {β : Type} {P Q : Prop} [Decidable Q] {e : String} {k : Except String β} {r : β}
    (h : (if Q then (Except.error e : Except String Unit) >>= fun _ => k else k) = .ok r)
    (cont : ¬Q → k = .ok r → P) : P := by
  by_cases hq : Q
  · rw [ite_eq_left hq] at h; cases h
  · rw [ite_eq_right hq] at h; exact cont hq h
theorem stripDag_mod16_of_two_mul_mod8 {x : Nat} (h : x % 8 = 0) : (2 * x) % 16 = 0 := by
  have hdm := Nat.div_add_mod x 8; rw [h, Nat.add_zero] at hdm; rw [← hdm, ← Nat.mul_assoc, Nat.mul_comm 16]; exact Nat.mul_mod_left _ 16
private theorem int_sub_toNat_lt {a b n : Nat} (h0 : 0 ≤ (a : Int) - (b : Int)) (hLt : (a : Int) - (b : Int) < (n : Int)) :
    ((a : Int) - (b : Int)).toNat < n := Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg h0]; exact hLt)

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

-- ============================================================================
-- 3. Single-Strip Invariant & Step Soundness
-- ============================================================================

/-- Graph inputs in `inMap` hold full-frame `surfaceOf` tensors matching `vEnv`. -/
@[expose] def StripInputMatch (hFull wFull : Nat) (vEnv : DagEnv) (inMap : StripInputMap)
    (st : ProgState) : Prop :=
  ∀ v surf fullD, (v, surf, fullD) ∈ inMap →
    0 < fullD.c ∧ fullD.h = hFull ∧ fullD.w = wFull ∧
    ∃ t : Tensor UInt16 fullD, lookupDagVal vEnv v = some ⟨fullD, t⟩ ∧
      st.readBuf (.inputSurf surf.sect.addr surf.span.toNat) = .ok (surfaceOf fullD t)

/-- Core single-strip translation-validation invariant over `stripLoc`. -/
@[expose] def StripLiveStateMatch (out0 : ValidatedSurface) (hFull wFull : Nat)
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

private theorem lookupStripLoc_mem {loc : StripLiveLocMap} {v : ValueId} {reg : MemRegion} {d : TensorDims} {lo hi : Nat}
    (h : lookupStripLoc loc v = some (reg, d, lo, hi)) : (v, reg, d, lo, hi) ∈ loc := by
  induction loc with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨v', r', d', lo', hi'⟩
    change (if (v' == v) = true then some (r', d', lo', hi') else lookupStripLoc tl v) = some (reg, d, lo, hi) at h
    cases hEq : (v' == v) with
    | true => rw [hEq] at h; cases h; rw [beq_iff_eq.mp hEq]; exact List.mem_cons_self ..
    | false => rw [hEq] at h; exact List.mem_cons_of_mem _ (ih h)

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
    rcases pair with ⟨surf, inFullD⟩; rw [hIn] at hRes; dsimp only at hRes
    apply stripDag_ebind_g hRes; clear hRes; intro hDimsB hPure; cases hPure; have hDims := of_decide_eq_true hDimsB
    rcases hInv.2.1 v surf inFullD (lookupStripInput_mem hIn) with ⟨_, hInFullH, _, t, htLookup, hRead⟩
    rcases stripDag_tensorDims_eq_of_with_h hDims (hInFullH.trans hInH.symm) with rfl
    exact ⟨t, htLookup, surfaceOf inFullD t, hRead, fun ch oy col =>
      surfaceOf_getD_stripInputPort surf inFullD t hHi ch oy col⟩
  | none =>
    rw [hIn] at hRes; dsimp only at hRes
    apply stripDag_ebind_some hRes; clear hRes; intro locEntry hLoc hRest
    rcases locEntry with ⟨locReg, d, vLo, vHi⟩; dsimp only at hRest
    apply stripDag_ebind_g hRest; clear hRest; intro hCond hPure; cases hPure
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
    rcases hCond with ⟨⟨rfl, rfl⟩, rfl⟩
    rcases hInv.2.2 v srcReg { fullD with h := vHi - vLo } vLo vHi (lookupStripLoc_mem hLoc) with
      ⟨_, _, _, fullD', _, t, hFull'H, hDEq2, htLookup, hRegM⟩
    rcases stripDag_tensorDims_eq_of_with_h hDEq2.symm (hFull'H.trans hInH.symm) with rfl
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
    rcases hInv.2.1 v surf inD hm with ⟨hc, hh, hw, t, htLookup, hRead⟩
    have hNe : outId ≠ v := fun hEq => by subst hEq; rw [hFresh] at htLookup; cases htLookup
    exact ⟨hc, hh, hw, t,
      by unfold lookupDagVal; simp only [beq_eq_false_iff_ne.mpr hNe, Bool.false_eq_true, ↓reduceIte, htLookup],
      by simpa only [ProgState.readBuf, hInEq] using hRead⟩
  · intro v reg d lo hi hm
    rcases List.mem_cons.mp hm with heq | hm'
    · cases heq
      exact ⟨hLoHi, hHiLe, hDstV, fullOutD, hFullH.symm ▸ hHiLe, outT, hFullH, rfl,
        by simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte], hDstM⟩
    · have hmLoc := (List.mem_filter.mp hm').1
      rcases hInv.2.2 v reg d lo hi hmLoc with ⟨hlo, hhi, hRegV, fullD', hHi', t', hFull'H, hDEq, htLookup, hRegM⟩
      have hMemLive : (v, reg, d, false) ∈ stripLocToLiveLoc stripLoc :=
        List.mem_map.mpr ⟨(v, reg, d, lo, hi), hmLoc, rfl⟩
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
        let srcReg ← resolveStripInput inMap stripLoc inId { inDims with h := inHi - inLo } inLo inHi taskId
        guardOk (classifyTask task == TaskKind.neConv) m3
        k (kh == 3 && kw == 3 && pt == 1 && pl == 1) srcReg) = .ok res) :
    ∃ srcReg : MemRegion,
      ((kh = 1 ∧ kw = 1 ∧ pt = 0 ∧ pl = 0) ∨ (kh = 3 ∧ kw = 3 ∧ pt = 1 ∧ pl = 1)) ∧
      (inLo, inHi) = haloInBand hFull (if kh == 3 then 1 else 0) outLo outHi ∧
      resolveStripInput inMap stripLoc inId { inDims with h := inHi - inLo } inLo inHi taskId = .ok srcReg ∧
      classifyTask task = .neConv ∧
      k (kh == 3) srcReg = .ok res := by
  apply stripDag_ebind_g hBody; clear hBody; intro hKOk hBody
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hKOk
  have hKernel : (kh = 1 ∧ kw = 1 ∧ pt = 0 ∧ pl = 0) ∨ (kh = 3 ∧ kw = 3 ∧ pt = 1 ∧ pl = 1) :=
    hKOk.imp (fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩) (fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩)
  have hIs3x3 : (kh == 3 && kw == 3 && pt == 1 && pl == 1) = (kh == 3) := by
    rcases hKernel with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> rfl
  apply stripDag_ebind_g hBody; clear hBody; intro hHalo0B hBody; have hHalo0 := of_decide_eq_true hHalo0B
  apply stripDag_ebind hBody; clear hBody; intro srcReg hResIn hBody
  apply stripDag_ebind_g hBody; clear hBody; intro hClsB hk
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
    rcases guard3_ok hBody with ⟨hOutIv, _, hSpat, hBody⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hOutIv; rcases hOutIv with ⟨hOutLoHi, hOutHiLe⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hSpat
    rcases hSpat with ⟨⟨⟨hDimH, _⟩, hInLoEq⟩, hInHiEq⟩; subst inLo; subst inHi
    rcases hNdV with ⟨hc0, _, hw0, _, _, hOpV⟩
    rcases except_bind_ok_dag hBody with ⟨srcReg, hResIn, hOpBody⟩
    have hHiDim : outHi ≤ dims.h := hDimH.symm ▸ hOutHiLe
    rcases resolveStripInput_sound hInv hDimH hHiDim hResIn with ⟨t, htLookup, hSrcM⟩
    let outT : Tensor UInt16 dims := fun ch r col => evalDagUnaryOp op (t ch r col)
    have hEval : evalDagNode vEnv (.unary inId outId dims op) =
        some ((outId, ⟨dims, outT⟩) :: vEnv) := by dsimp only [evalDagNode]; rw [htLookup]; simp only [↓reduceDIte]; rfl
    have hStripPos : 0 < dims.c ∧ 0 < outHi - outLo ∧ 0 < dims.w := ⟨hc0, Nat.sub_pos_of_lt hOutLoHi, hw0⟩
    have hRun : ∃ st', Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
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
    rcases hRun with ⟨st', hStep, hDstV, hOuts', hDstM, hOutPres, hFrame⟩
    exact ⟨outT, st', hOutLoHi, hOutHiLe, hDimH, hEval, hStep, hDstV, hOuts', hDstM,
      fun _ _ _ => neNorm_evalDagUnaryOp hOpV _, hOutPres, hFrame⟩
  | binary xId zId outId xDims zDims outDims binOp rev =>
    dsimp only [validateStripNodeTask] at hBody
    rcases guard3_ok hBody with ⟨hOutIv, _, hSpat, hBody⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hOutIv; rcases hOutIv with ⟨hOutLoHi, hOutHiLe⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hSpat
    rcases hSpat with ⟨⟨⟨⟨⟨⟨⟨hxH, _⟩, hzH⟩, _⟩, hoH⟩, _⟩, hInLoEq⟩, hInHiEq⟩; subst inLo; subst inHi
    rcases hNdV with ⟨hc0, _, hw0, _, _, _, houtEq, hbx, hbz⟩
    rcases except_bind_2 hBody with ⟨xReg, zReg, hResX, hResZ, hBinBody⟩
    have hxHi : outHi ≤ xDims.h := hxH.symm ▸ hOutHiLe
    have hzHi : outHi ≤ zDims.h := hzH.symm ▸ hOutHiLe
    have hoHi : outHi ≤ outDims.h := hoH.symm ▸ hOutHiLe
    have hStripHPos : 0 < outHi - outLo := Nat.sub_pos_of_lt hOutLoHi
    rcases resolveStripInput_sound hInv hxH hxHi hResX with ⟨tx, htxLookup, hxM⟩
    rcases resolveStripInput_sound hInv hzH hzHi hResZ with ⟨tz, htzLookup, hzM⟩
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
        sliceTensor outDims outT outLo outHi hoHi := by
      funext ch oy col; dsimp only [sliceTensor, outT]
      rw [sliceTensor_bget (hoH.symm ▸ hFullGt1) (hxH.trans hoH.symm) hoHi hbx hbxS tx ch oy col,
          sliceTensor_bget (hoH.symm ▸ hFullGt1) (hzH.trans hoH.symm) hoHi hbz hbzS tz ch oy col]
    dsimp only at hDstM; rw [hOutTEq] at hDstM
    exact ⟨outT, st', hOutLoHi, hOutHiLe, hoH, hEval, hStep, hDstV, hOuts', hDstM,
      fun _ _ _ => by dsimp only [sliceTensor, outT]; cases rev <;> exact neNorm_peF16Binary _ _ _,
      hOutPres, hFrame⟩
  | neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad =>
    dsimp only [validateStripNodeTask] at hBody
    rcases guard3_ok hBody with ⟨hOutIv, hInIv, hSpat, hBody1⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hOutIv hInIv
    rcases hOutIv with ⟨hOutLoHi, hOutHiLe⟩; rcases hInIv with ⟨_, hInHiLe⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hSpat
    rcases hSpat with ⟨⟨⟨⟨⟨⟨⟨⟨hInH, _⟩, hOutH⟩, _⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    rcases hNdV with ⟨hc0, _, hw0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hDwC, _, _, _, _, hActV, hEffSome⟩
    simp only [Nat.mul_one] at hEffSome
    cases hEff : effectiveConvBias? outDims.c bias? act with
    | none => rw [hEff] at hEffSome; cases hEffSome
    | some effBias? =>
    rcases unpack_strip_conv_kernel_halo
        (k := fun is3 srcReg => validateDagNeConv hwx info out0 totalTasks taskId task.writes
          { inDims with h := inHi - inLo } { outDims with h := outHi - outLo }
          kh kw 1 1 (if is3 then stripPadTop outLo else 0) pl isDw weights bias? act srcReg) hBody1 with
      ⟨srcReg, hKernel, hHalo, hResIn, hCls, hConv⟩
    have hInHiDim : inHi ≤ inDims.h := hInH.symm ▸ hInHiLe
    have hOutHiDim : outHi ≤ outDims.h := hOutH.symm ▸ hOutHiLe
    rcases resolveStripInput_sound hInv hInH hInHiDim hResIn with ⟨t, htLookup, hSrcM⟩
    rcases validateDagNeConv_sound (inDims := { inDims with h := inHi - inLo })
        (outDims := { outDims with h := outHi - outLo }) (hx := 1) (vy := 1) (edgePad := false)
        ⟨hc0, Nat.sub_pos_of_lt hOutLoHi, hw0⟩ (Or.inl rfl) (Or.inl rfl) hDwC hActV
        (by simpa only [Nat.mul_one] using hEff) hInv.1 hSrcM hConv with
      ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩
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
    rcases guard3_ok hBody with ⟨hOutIv, hInIv, hSpat, hBody1⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hOutIv hInIv
    rcases hOutIv with ⟨hOutLoHi, hOutHiLe⟩; rcases hInIv with ⟨_, hInHiLe⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hSpat
    rcases hSpat with ⟨⟨⟨hInH, _⟩, hOutH⟩, _⟩
    rcases hNdV with ⟨hc0, _, hw0, _, _, _, _, _, _, _, _, _, hBiasOk, hActV, _⟩
    rcases unpack_strip_conv_kernel_halo
        (k := fun is3 srcReg => validateDagNeConvQuant hwx info out0 totalTasks taskId task.writes
          { inDims with h := inHi - inLo } { outDims with h := outHi - outLo }
          kh kw (if is3 then stripPadTop outLo else 0) pl qWeights bias? act srcReg) hBody1 with
      ⟨srcReg, hKernel, hHalo, hResIn, hCls, hConv⟩
    have hInHiDim : inHi ≤ inDims.h := hInH.symm ▸ hInHiLe
    have hOutHiDim : outHi ≤ outDims.h := hOutH.symm ▸ hOutHiLe
    rcases resolveStripInput_sound hInv hInH hInHiDim hResIn with ⟨t, htLookup, hSrcM⟩
    rcases evalNeConvQuantTensor_isSome (inDims := inDims) (outDims := outDims)
      (kh := kh) (kw := kw) (pt := pt) (pl := pl) (act := act) hBiasOk t with ⟨outT, hEvalQ⟩
    have hEval : evalDagNode vEnv (.neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act) =
        some ((outId, ⟨outDims, outT⟩) :: vEnv) := by dsimp only [evalDagNode]; rw [htLookup]; simp only [hEvalQ, ↓reduceDIte]
    have hStripEval := evalNeConvQuantTensor_strip_eq hInH ⟨hOutLoHi, hOutHiLe⟩ hInHiDim hOutHiDim hKernel hHalo hEvalQ
    rcases validateDagNeConvQuant_sound (inDims := { inDims with h := inHi - inLo })
        (outDims := { outDims with h := outHi - outLo })
        ⟨hc0, Nat.sub_pos_of_lt hOutLoHi, hw0⟩ hActV hStripEval hInv.1 hSrcM hConv with
      ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩
    refine ⟨outT, st', hOutLoHi, hOutHiLe, hOutH, hEval, ?_, hDstV, hOuts', hDstM,
      neNorm_evalNeConvQuantTensor hActV hStripEval, hOutPres, hFrame⟩
    unfold Machine.stepTask; simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hStep
  | _ => dsimp only [validateStripNodeTask] at hBody; exact False.elim (stripDag_ebind_g2 hBody fun _ _ h => by cases h)

-- ============================================================================
-- 4. Strip Input & Environment Helpers
-- ============================================================================

end Vane.Proofs
