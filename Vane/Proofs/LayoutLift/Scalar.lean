module

import Vane.Proofs.Fp16Helpers
import Vane.Proofs.ProofHelpers
public import Vane.Spec.Machine

public section

/-!
# Exact Scalar Identity (`Vane.Proofs.LayoutLift.Scalar`)

FP16 rounding / `neNorm` helpers and the unconditional scalar identity
`nePoolScaleMul (q15ToFp16 acc) 0x3c00 = q15ToFp16 acc`, plus the exact
`1×1` Conv ↔ `MatMul` cell equality. Split from `Vane.Proofs.LayoutLift`.
-/

namespace Vane.Proofs

open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs.Fp16Helpers
open Vane.Proofs.ProofHelpers

theorem log2_mul_1024 {f : Nat} (hf : 0 < f) :
    Nat.log2 (f * 1024) = Nat.log2 f + 10 := by
  have hne : f * 1024 ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hf (by decide))
  have hlo : 2 ^ (Nat.log2 f + 10) ≤ f * 1024 := by
    rw [Nat.pow_add, show (2 ^ 10 : Nat) = 1024 from rfl]
    exact Nat.mul_le_mul_right 1024 (Nat.log2_self_le (Nat.ne_of_gt hf))
  have hhi : f * 1024 < 2 ^ (Nat.log2 f + 10 + 1) := by
    rw [show Nat.log2 f + 10 + 1 = (Nat.log2 f + 1) + 10 by omega,
        Nat.pow_add, show (2 ^ 10 : Nat) = 1024 from rfl]
    exact Nat.mul_lt_mul_of_pos_right ((Nat.log2_lt (Nat.ne_of_gt hf)).mp (Nat.lt_succ_self _)) (by decide)
  have hge : Nat.log2 f + 10 ≤ Nat.log2 (f * 1024) := (Nat.le_log2 hne).mpr hlo
  have hlt : Nat.log2 (f * 1024) < Nat.log2 f + 10 + 1 := (Nat.log2_lt hne).mpr hhi
  omega

theorem log2_lt_10_of_lt_1024 {f : Nat} (hf : f < 1024) : Nat.log2 f < 10 := by
  by_cases h0 : f = 0
  · subst h0; decide
  · exact (Nat.log2_lt h0).mpr (by simpa using hf)

theorem scaleRna_mul_pow2_div (a k : Nat) :
    (a * 2 ^ k + 2 ^ k / 2) / 2 ^ k = a := by
  have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hhalf : 2 ^ k / 2 < 2 ^ k := Nat.div_lt_self hp (by decide)
  exact mul_add_div hhalf

theorem f16Exact_ofBits_one : F16Exact.ofBits 0x3c00 = ⟨false, 1024, -10⟩ := rfl

theorem u16_shr15_eq_one_iff (u : UInt16) :
    (u >>> 15 == 1) = decide (32768 ≤ u.toNat) := by
  have hnat : (u >>> 15).toNat = u.toNat / 32768 := by
    rw [UInt16.toNat_shiftRight, show (15 : UInt16).toNat % 16 = 15 from rfl,
        Nat.shiftRight_eq_div_pow]
  have hlt : u.toNat < 65536 := u.toBitVec.isLt
  by_cases h : 32768 ≤ u.toNat
  · have hq : u.toNat / 32768 = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have h1 : (u >>> 15) = 1 := u16_eq_of_toNat (hnat.trans hq)
    simp [h1, h]
  · have hq : u.toNat / 32768 = 0 := Nat.div_eq_of_lt (by omega)
    have h0 : (u >>> 15) = 0 := u16_eq_of_toNat (hnat.trans hq)
    simp [h0, h]

theorem u16_reconstruct (u : UInt16) :
    let sign : Nat := if u >>> 15 == 1 then 0x8000 else 0
    let e := ((u >>> 10) &&& 0x1f).toNat
    let f := (u &&& 0x3ff).toNat
    (sign + e * 1024 + f).toUInt16 = u := by
  dsimp only
  apply u16_eq_of_toNat
  rw [u16_shr15_eq_one_iff, u16_expRaw_toNat, u16_and_3ff_toNat, nat_toUInt16_toNat]
  have hlt : u.toNat < 65536 := u.toBitVec.isLt
  have h1 : (u.toNat % 32768) / 1024 * 1024 + (u.toNat % 32768) % 1024 = u.toNat % 32768 := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod (u.toNat % 32768) 1024
  have hmod : (u.toNat % 32768) % 1024 = u.toNat % 1024 := by
    have : 1024 ∣ 32768 := ⟨32, rfl⟩
    exact Nat.mod_mod_of_dvd u.toNat this
  rw [hmod] at h1
  by_cases hs : 32768 ≤ u.toNat
  · simp only [decide_eq_true hs, ↓reduceIte]
    have hdecomp : u.toNat = 32768 + u.toNat % 32768 := by omega
    rw [Nat.add_assoc, h1, ← hdecomp, Nat.mod_eq_of_lt hlt]
  · simp only [decide_eq_false hs, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    rw [h1, Nat.mod_eq_of_lt (by omega : u.toNat < 32768), Nat.mod_eq_of_lt hlt]

theorem neNorm_eq_self_exp31 {u : UInt16} (h : neNorm u = u)
    (h31 : (u &&& 0x7c00) = 0x7c00) : u = 0x7c00 ∨ u = 0xfc00 := by
  unfold neNorm at h
  have hne : u ≠ 0x8000 := by
    intro heq; subst heq; cases h31
  rw [beq_false_of_ne hne, h31] at h
  simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at h
  have hge31 : 31744 ≤ u.toNat % 32768 := by
    have h7 := u16_and_7c00_eq_iff u
    rw [beq_iff_eq.mpr h31] at h7
    exact of_decide_eq_true h7.symm
  have hlt : u.toNat < 65536 := u.toBitVec.isLt
  have hfcNat : (u &&& 0xfc00).toNat = (u.toNat / 1024) * 1024 := by
    rw [UInt16.toNat_and, show (0xfc00 : UInt16).toNat = 63 * 1024 from rfl]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and]
    have hq : u.toNat / 1024 < 64 := by omega
    have h1024 : 1024 = 2 ^ 10 := rfl
    have h63 : 63 = 2 ^ 6 - 1 := rfl
    rw [h1024, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
    by_cases hi : 10 ≤ i
    · simp only [ge_iff_le, hi, decide_true, Bool.true_and]
      rw [h63, Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
      by_cases hi16 : i - 10 < 6
      · simp only [hi16, decide_true, Bool.and_true]
        congr 1; omega
      · simp only [hi16, decide_false, Bool.and_false]
        have hlt1 : u.toNat < 2 ^ i := Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 16 ≤ i))
        rw [show i - 10 + 10 = i by omega]
        exact (Nat.testBit_lt_two_pow hlt1).symm
    · simp [hi]
  by_cases hs : u.toNat < 32768
  · left
    apply u16_eq_of_toNat
    rw [← h, hfcNat]
    have hmod : u.toNat % 32768 = u.toNat := Nat.mod_eq_of_lt hs
    have hd : u.toNat / 1024 = 31 := by omega
    rw [hd]; rfl
  · right
    apply u16_eq_of_toNat
    rw [← h, hfcNat]
    have hd : u.toNat / 1024 = 63 := by omega
    rw [hd]; rfl

theorem neNorm_eq_self_ne_negZero {u : UInt16} (h : neNorm u = u) : u ≠ 0x8000 := by
  intro heq; subst heq; cases h

theorem round16_subnormal_mul1024 (neg : Bool) (f : Nat) (hf0 : f ≠ 0) (hfLt : f < 1024) :
    F16Exact.round16 ⟨neg, f * 1024, -34⟩ = ((if neg then 0x8000 else 0) + f).toUInt16 := by
  have hfPos : 0 < f := Nat.pos_of_ne_zero hf0
  have hmNe : f * 1024 ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hfPos (by decide))
  have hLog : Nat.log2 (f * 1024) = Nat.log2 f + 10 := log2_mul_1024 hfPos
  have hLogLt : Nat.log2 f < 10 := log2_lt_10_of_lt_1024 hfLt
  have hfBound : f < 2 ^ (Nat.log2 f + 1) := (Nat.log2_lt hf0).mp (Nat.lt_succ_self _)
  generalize Nat.log2 f = lf at hLog hLogLt hfBound
  have hSub1 : (10 : Int) - ((lf + 10 : Nat) : Int) = -(lf : Int) := by omega
  have hn1 : scaleRna (f * 1024) (10 - ((lf + 10 : Nat) : Int)) = f * 2 ^ (10 - lf) := by
    rw [hSub1]
    unfold scaleRna
    by_cases hlf0 : lf = 0
    · simp [hlf0]
    · have hng : ¬ (-(lf : Int) ≥ 0) := by omega
      simp only [hng, ↓reduceIte, Int.neg_neg, Int.toNat_natCast]
      have hfac : f * 1024 = (f * 2 ^ (10 - lf)) * 2 ^ lf := by
        rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hLogLt)]
      rw [hfac]
      exact scaleRna_mul_pow2_div _ _
  have hn1Lt : f * 2 ^ (10 - lf) < 2048 := by
    have hmul := Nat.mul_lt_mul_of_pos_right hfBound (Nat.pow_pos (a := 2) (n := 10 - lf) (by decide))
    rw [← Nat.pow_add, show lf + 1 + (10 - lf) = 11 by omega] at hmul
    exact hmul
  have hn1Ne : (f * 2 ^ (10 - lf) == 2048) = false := beq_false_of_ne (Nat.ne_of_lt hn1Lt)
  have heVal : ((lf + 10 : Nat) : Int) + (-34 : Int) = (lf : Int) - 24 := by omega
  have hNot16 : ¬ ((lf : Int) - 24 ≥ 16) := by omega
  have hNotM14 : ¬ ((lf : Int) - 24 ≥ -14) := by omega
  have hn2 : scaleRna (f * 2 ^ (10 - lf)) ((lf : Int) - 24 + 14) = f := by
    unfold scaleRna
    have hNeg : ¬ ((lf : Int) - 24 + 14 ≥ 0) := by omega
    have hToNat : (-((lf : Int) - 24 + 14)).toNat = 10 - lf := by omega
    simp only [hNeg, ↓reduceIte, hToNat]
    exact scaleRna_mul_pow2_div f (10 - lf)
  unfold F16Exact.round16
  dsimp only
  rw [beq_false_of_ne hmNe, hLog]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hn1, hn1Ne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [heVal]
  simp only [hNot16, hNotM14, ↓reduceIte]
  rw [hn2, beq_false_of_ne hf0]
  simp only [Bool.false_eq_true, ↓reduceIte]

theorem round16_normal_mul1024 (neg : Bool) (e f : Nat) (hePos : 0 < e) (heLt : e < 31) (hfLt : f < 1024) :
    F16Exact.round16 ⟨neg, (1024 + f) * 1024, (e : Int) - 25 + -10⟩ =
    ((if neg then 0x8000 else 0) + e * 1024 + f).toUInt16 := by
  have hmNe : (1024 + f) * 1024 ≠ 0 := by omega
  have hLog : Nat.log2 ((1024 + f) * 1024) = 20 := by
    have hlo : 2 ^ 20 ≤ (1024 + f) * 1024 := by omega
    have hhi : (1024 + f) * 1024 < 2 ^ 21 := by omega
    have h1 : 20 ≤ Nat.log2 ((1024 + f) * 1024) := (Nat.le_log2 hmNe).mpr hlo
    have h2 : Nat.log2 ((1024 + f) * 1024) < 21 := (Nat.log2_lt hmNe).mpr hhi
    omega
  have hn1 : scaleRna ((1024 + f) * 1024) (10 - ((20 : Nat) : Int)) = 1024 + f := by
    unfold scaleRna
    have hng : ¬ ((10 : Int) - ((20 : Nat) : Int) ≥ 0) := by omega
    simp only [hng, ↓reduceIte]
    exact scaleRna_mul_pow2_div (1024 + f) 10
  have hn1Ne : (1024 + f == 2048) = false := beq_false_of_ne (by omega)
  have heVal : ((20 : Nat) : Int) + ((e : Int) - 25 + -10) = (e : Int) - 15 := by omega
  have hNot16 : ¬ ((e : Int) - 15 ≥ 16) := by omega
  have hGeM14 : (e : Int) - 15 ≥ -14 := by omega
  have hToNat : ((e : Int) - 15 + 15).toNat = e := by omega
  have hSubF : 1024 + f - 1024 = f := by omega
  unfold F16Exact.round16
  dsimp only
  rw [beq_false_of_ne hmNe, hLog]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hn1, hn1Ne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [heVal]
  simp only [hNot16, hGeM14, ↓reduceIte]
  rw [hToNat, hSubF]

/-- For every `neNorm`-invariant FP16 word `u`, `nePoolScaleMul u 0x3c00 = u`. -/
private theorem nePoolScaleMul_one_of_neNorm (u : UInt16) (hNorm : neNorm u = u) :
    nePoolScaleMul u 0x3c00 = u := by
  unfold nePoolScaleMul
  by_cases h31 : (u &&& 0x7c00) = 0x7c00
  · simp only [h31, beq_self_eq_true, ↓reduceIte]
    rcases neNorm_eq_self_exp31 hNorm h31 with rfl | rfl <;> rfl
  · simp only [beq_false_of_ne h31, Bool.false_eq_true, ↓reduceIte]
    have hExpLt31 : ((u >>> 10) &&& 0x1f).toNat < 31 := by
      have h7 := u16_and_7c00_eq_iff u
      rw [beq_false_of_ne h31] at h7
      have hlt : ¬ (31744 ≤ u.toNat % 32768) := by
        intro hge; rw [decide_eq_true hge] at h7; cases h7
      rw [u16_expRaw_toNat]; omega
    rw [f16Exact_ofBits_one]
    unfold F16Exact.ofBits
    dsimp only [PeScalar.mul, Bool.bne_false]
    generalize heDef : ((u >>> 10) &&& 0x1f).toNat = e at hExpLt31 ⊢
    generalize hfDef : (u &&& 0x3ff).toNat = f
    have hfLt : f < 1024 := by
      rw [← hfDef, u16_and_3ff_toNat]; exact Nat.mod_lt _ (by decide)
    have hrec : ((if u >>> 15 == 1 then 0x8000 else 0) + e * 1024 + f).toUInt16 = u := by
      rw [← heDef, ← hfDef]; exact u16_reconstruct u
    by_cases he0 : e = 0
    · simp only [he0, beq_self_eq_true, ↓reduceIte]
      by_cases hf0 : f = 0
      · have hu0 : u = 0x0000 := by
          simp only [he0, hf0, Nat.zero_mul, Nat.add_zero] at hrec
          by_cases hs : (u >>> 15 == 1) = true
          · rw [ite_eq_left hs] at hrec
            exact absurd hrec.symm (neNorm_eq_self_ne_negZero hNorm)
          · rw [ite_eq_right hs] at hrec; exact hrec.symm
        subst hu0
        simp [hf0, F16Exact.round16]
      · rw [show (-24 : Int) + -10 = -34 from rfl, round16_subnormal_mul1024 _ f hf0 hfLt]
        simp only [Bool.bne_false]
        rw [he0, Nat.zero_mul, Nat.add_zero] at hrec
        exact hrec
    · simp only [beq_false_of_ne he0, Bool.false_eq_true, ↓reduceIte]
      rw [round16_normal_mul1024 _ e f (Nat.pos_of_ne_zero he0) hExpLt31 hfLt]
      simp only [Bool.bne_false]
      exact hrec

/-- Unconditional 0-ULP identity: scaling any `q15ToFp16 acc` by `1.0` (`0x3c00`) is the identity. -/
theorem nePoolScaleMul_q15ToFp16_one (acc : MacAcc) :
    nePoolScaleMul (q15ToFp16 acc) 0x3c00 = q15ToFp16 acc :=
  nePoolScaleMul_one_of_neNorm (q15ToFp16 acc) (neNorm_q15ToFp16 acc)

/-- Exact 0-ULP equality between a 1×1 bias-free `evalNeConvPixel` and `evalNeMatmulCell`
    with `scaleBits = 0x3c00` (1.0). -/
theorem evalNeConvPixel_1x1_eq_evalNeMatmulCell
    (s d : Nat) (readIn : Nat → Nat → Nat → UInt16) (weightAt : Nat → Nat → Nat → UInt16)
    (oc ox : Nat) (hox : ox < s) :
    evalNeConvPixel 1 s d 1 1 1 1 0 0 false readIn weightAt (fun _ => 0x0000) oc 0 ox =
    evalNeMatmulCell d 0x3c00 (fun ci => readIn ci 0 ox) (fun ci => weightAt oc ci 0) := by
  unfold evalNeConvPixel evalNeMatmulCell
  rw [nePoolScaleMul_q15ToFp16_one]
  apply congrArg q15ToFp16
  have hTaps : convPhaseTapSlots 1 1 1 1 = #[some 0] := rfl
  have hBias : biasToQ15 0x0000 = { val := 0, posInf := false, negInf := false } := rfl
  rw [hTaps, hBias]
  dsimp only
  apply list_foldl_congr
  intro acc ci _
  rw [← Array.foldl_toList]
  simp only [List.foldl_cons, List.foldl_nil,
    Nat.mul_one, Nat.add_zero, Nat.zero_div, Nat.zero_mod,
    Bool.false_eq_true, ↓reduceIte]
  rw [ite_eq_left (by omega)]
  have h0 : (((0 : Nat) : Int) - ((0 : Nat) : Int)).toNat = 0 := by omega
  have h1 : ((ox : Int) - ((0 : Nat) : Int)).toNat = ox := by omega
  rw [h0, h1]

end Vane.Proofs
