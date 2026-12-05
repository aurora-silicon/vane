module

public import Vane.Proofs.V2.CoreToHwx.Common

public section

/-!
# CoreIR Constant-Operand Binary Ops, `.div`, and Materialized 4D Constants Soundness

Proves:
1. Bit-exact PE scalar-chain vs `peF16Binary` algebraic identities over `F16Exact` (for all finite
   scalar fp16 constants `scBits` and all 65,536 `x : UInt16`):
   - `peF16Chain_scalarAdd_eq`, `peF16Chain_scalarAdd_comm`
   - `peF16Chain_scalarMul_eq`, `peF16Chain_scalarMul_comm`
   - `peF16Chain_scalarSub_eq`
   - `peF16Chain_scalarRSub_eq`
   plus signed-zero (`canonicalZeroF16`) invariance lemmas.
2. Zero-weight `1x1` NE conv constant generator soundness (`evalNeConvPixel_zeroWeights`) and
   full `buildMaterializeConstDagNodes_satisfies` proof (`W ≤ 128`, exact Q15.16 bias roundtrip).
3. `ConstAnchorSatisfied`, `matchesCoreConstAnchor_spec`, `CoreMatStateValid`, and
   `extractCoreConstBinary_step` for `Vane.Proofs.V2.CoreToHwx.Extract`.
-/

namespace Vane.Proofs.V2

open Vane.Float16
open Vane.Pe
open Vane.Lut
open Vane.Tiling
open Vane.IR
open Vane.Ane
open Vane.Backend.ValidateCoreToAne
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs

-- ============================================================================
-- 1. `F16Exact` Rounding & PE Scalar-Chain ↔ `peF16Binary` Bit-Exact Identities
-- ============================================================================

private theorem log2_mul_two_pow {m k : Nat} (hm : 0 < m) :
    Nat.log2 (m * 2 ^ k) = Nat.log2 m + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : 0 < m * 2 ^ k := Nat.mul_pos hm (Nat.two_pow_pos k)
    have hmul : m * 2 ^ (k + 1) = 2 * (m * 2 ^ k) := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]
    have hge2 : 2 ≤ 2 * (m * 2 ^ k) := by omega
    rw [hmul, Nat.log2_def]
    simp only [hge2, ↓reduceIte]
    have hdiv : 2 * (m * 2 ^ k) / 2 = m * 2 ^ k := Nat.mul_div_right _ (by omega)
    rw [hdiv, ih]
    omega

private theorem log2_eq_of_bounds {n k : Nat} (hlo : 2 ^ k ≤ n) (hhi : n < 2 ^ (k + 1)) :
    Nat.log2 n = k := by
  have h1 : k ≤ Nat.log2 n := Nat.le_log2 (by omega) |>.mpr hlo
  have h2 : Nat.log2 n < k + 1 := Nat.log2_lt (by omega) |>.mpr hhi
  omega

private theorem scaleRna_norm_bounds_cb {m : Nat} (hm : m ≠ 0) :
    1024 ≤ scaleRna m (10 - (Nat.log2 m : Int)) ∧
    scaleRna m (10 - (Nat.log2 m : Int)) ≤ 2048 := by
  have hlo : 2 ^ Nat.log2 m ≤ m := Nat.log2_self_le hm
  have hhi : m < 2 ^ (Nat.log2 m + 1) := Nat.lt_log2_self
  unfold scaleRna
  by_cases hge : (10 - (Nat.log2 m : Int)) ≥ 0
  · simp only [hge, ↓reduceIte]
    have hle10 : Nat.log2 m ≤ 10 := by omega
    have hexp : (10 - (Nat.log2 m : Int)).toNat = 10 - Nat.log2 m := by omega
    rw [hexp]
    have hpow : 2 ^ Nat.log2 m * 2 ^ (10 - Nat.log2 m) = 1024 := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' hle10]
    have hpow2 : 2 ^ (Nat.log2 m + 1) * 2 ^ (10 - Nat.log2 m) = 2048 := by
      rw [← Nat.pow_add, show Nat.log2 m + 1 + (10 - Nat.log2 m) = 11 by omega]
    constructor
    · calc 1024 = 2 ^ Nat.log2 m * 2 ^ (10 - Nat.log2 m) := hpow.symm
        _ ≤ m * 2 ^ (10 - Nat.log2 m) := Nat.mul_le_mul_right _ hlo
    · have hlt : m * 2 ^ (10 - Nat.log2 m) < 2048 := by
        calc m * 2 ^ (10 - Nat.log2 m) < 2 ^ (Nat.log2 m + 1) * 2 ^ (10 - Nat.log2 m) :=
              Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos _)
          _ = 2048 := hpow2
      omega
  · simp only [hge, ↓reduceIte]
    have hgt10 : 10 < Nat.log2 m := by omega
    have hexp : (-(10 - (Nat.log2 m : Int))).toNat = Nat.log2 m - 10 := by omega
    rw [hexp]
    let s := Nat.log2 m - 10
    change 1024 ≤ (m + 2 ^ s / 2) / 2 ^ s ∧ (m + 2 ^ s / 2) / 2 ^ s ≤ 2048
    have hsPos : 1 ≤ s := by omega
    have hdPos : 0 < 2 ^ s := Nat.two_pow_pos s
    have hpow1 : 1024 * 2 ^ s = 2 ^ Nat.log2 m := by
      rw [show (1024 : Nat) = 2 ^ 10 from rfl, ← Nat.pow_add, show 10 + s = Nat.log2 m by omega]
    have hpow2 : 2048 * 2 ^ s = 2 ^ (Nat.log2 m + 1) := by
      rw [show (2048 : Nat) = 2 ^ 11 from rfl, ← Nat.pow_add, show 11 + s = Nat.log2 m + 1 by omega]
    constructor
    · rw [Nat.le_div_iff_mul_le hdPos]
      have : 2 ^ Nat.log2 m ≤ m + 2 ^ s / 2 := by omega
      rwa [hpow1]
    · have hHalfLt : 2 ^ s / 2 < 2 ^ s := Nat.div_lt_self hdPos (by omega)
      have hNumLt : m + 2 ^ s / 2 < 2049 * 2 ^ s := by
        have h1 : 2049 * 2 ^ s = 2048 * 2 ^ s + 2 ^ s := by omega
        rw [h1, hpow2]; omega
      have hDivLt : (m + 2 ^ s / 2) / 2 ^ s < 2049 := (Nat.div_lt_iff_lt_mul hdPos).mpr hNumLt
      omega

/-- `round16 (round11 v) = round16 v` for every `v : F16Exact`. -/
theorem round16_round11 (v : F16Exact) :
    F16Exact.round16 (F16Exact.round11 v) = F16Exact.round16 v := by
  unfold F16Exact.round11
  by_cases h0 : v.mag = 0
  · simp [h0]
  · have h0b : (v.mag == 0) = false := beq_false_of_ne h0
    simp only [h0b, Bool.false_eq_true, ↓reduceIte]
    let l := Nat.log2 v.mag
    let n1 := scaleRna v.mag (10 - (l : Int))
    have ⟨hn1Lo, hn1Hi⟩ := scaleRna_norm_bounds_cb h0
    have hn1Lo' : 1024 ≤ n1 := hn1Lo
    have hn1Hi' : n1 ≤ 2048 := hn1Hi
    let r : F16Exact := ⟨v.neg, n1, v.exp + ↑l - 10⟩
    change F16Exact.round16 (if F16Exact.top.le { r with neg := false } = true then { F16Exact.top with neg := v.neg } else r) =
           F16Exact.round16 v
    by_cases hClamp : F16Exact.top.le { r with neg := false } = true
    · simp only [hClamp, ↓reduceIte]
      have hTopVal : F16Exact.round16 { F16Exact.top with neg := v.neg } =
          ((if v.neg then 0x8000 else 0) + 0x7c00).toUInt16 := by
        cases v.neg <;> decide
      rw [hTopVal]
      have hExpGe : (16 : Int) ≤ (l : Int) + v.exp := by
        unfold F16Exact.le F16Exact.top F16Exact.sigAt at hClamp
        simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hClamp
        by_cases hge : (16 : Int) ≤ (l : Int) + v.exp
        · exact hge
        · exfalso
          have hRExpLt : r.exp < 128 := by dsimp only [r]; omega
          have hMin : min (128 : Int) r.exp = r.exp := Int.min_eq_right (by omega)
          rw [hMin] at hClamp
          simp only [Int.sub_self, Int.toNat_zero] at hClamp
          have hDiff : 12 ≤ (128 - r.exp).toNat := by dsimp only [r]; omega
          have hPow : 4096 ≤ 2 ^ (128 - r.exp).toNat :=
            Nat.le_trans (show 4096 ≤ 2 ^ 12 by decide) (Nat.pow_le_pow_right (by omega) hDiff)
          have hClampNat : 2 ^ (128 - r.exp).toNat ≤ n1 := by
            have : ((2 ^ (128 - r.exp).toNat : Nat) : Int) ≤ (n1 : Int) := by simpa [r] using hClamp
            exact Int.ofNat_le.mp this
          omega
      unfold F16Exact.round16
      simp only [h0b, Bool.false_eq_true, ↓reduceIte]
      by_cases h2048 : n1 = 2048
      · have h2048b : (scaleRna v.mag (10 - ↑(Nat.log2 v.mag)) == 2048) = true := beq_iff_eq.mpr h2048
        simp only [h2048b, ↓reduceIte]
        have hGe1 : (Nat.log2 v.mag : Int) + v.exp + 1 ≥ 16 := by omega
        simp only [hGe1, ↓reduceIte]
      · have h2048b : (scaleRna v.mag (10 - ↑(Nat.log2 v.mag)) == 2048) = false := beq_false_of_ne h2048
        simp only [h2048b, Bool.false_eq_true, ↓reduceIte]
        have hGe0 : (Nat.log2 v.mag : Int) + v.exp ≥ 16 := hExpGe
        simp only [hGe0, ↓reduceIte]
    · simp only [hClamp, Bool.false_eq_true, ↓reduceIte]
      by_cases h2048 : n1 = 2048
      · have hLogR : Nat.log2 r.mag = 11 := by simp [r, h2048]
        have hR0 : (r.mag == 0) = false := by simp [r, h2048]
        have hScaleR : scaleRna r.mag (10 - ((11 : Nat) : Int)) = 1024 := by simp [r, h2048, scaleRna]
        have h2048b : (scaleRna v.mag (10 - ↑(Nat.log2 v.mag)) == 2048) = true := beq_iff_eq.mpr h2048
        have hExpEq : ((11 : Nat) : Int) + r.exp = (Nat.log2 v.mag : Int) + v.exp + 1 := by dsimp only [r, l]; omega
        unfold F16Exact.round16
        simp only [hR0, h0b, Bool.false_eq_true, ↓reduceIte]
        rw [hLogR, hScaleR, h2048b, hExpEq]
        simp only [show ((1024 : Nat) == 2048) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        rfl
      · have hn1Lt : n1 < 2048 := by omega
        have hLogR : Nat.log2 r.mag = 10 :=
          log2_eq_of_bounds (show 2 ^ 10 ≤ r.mag by simpa [r] using hn1Lo')
            (show r.mag < 2 ^ 11 by simpa [r] using hn1Lt)
        have hR0 : (r.mag == 0) = false := beq_false_of_ne (by dsimp only [r]; omega)
        have hScaleR : scaleRna r.mag (10 - ((10 : Nat) : Int)) = n1 := by simp [r, scaleRna]
        have h2048b : (n1 == 2048) = false := beq_false_of_ne h2048
        have hExpEq : ((10 : Nat) : Int) + r.exp = (Nat.log2 v.mag : Int) + v.exp := by dsimp only [r, l]; omega
        unfold F16Exact.round16
        simp only [hR0, h0b, Bool.false_eq_true, ↓reduceIte]
        rw [hLogR, hScaleR, h2048b, hExpEq]

private theorem scaleRna_mul_two_pow {m k : Nat} (_hm : 0 < m) :
    scaleRna (m * 2 ^ k) (10 - ((Nat.log2 m + k : Nat) : Int)) =
      scaleRna m (10 - (Nat.log2 m : Int)) := by
  let l := Nat.log2 m
  change scaleRna (m * 2 ^ k) (10 - ((l + k : Nat) : Int)) = scaleRna m (10 - (l : Int))
  unfold scaleRna
  by_cases h1 : (10 - ((l + k : Nat) : Int)) ≥ 0
  · have h2 : (10 - (l : Int)) ≥ 0 := by omega
    simp only [h1, h2, ↓reduceIte]
    have e1 : (10 - ((l + k : Nat) : Int)).toNat = 10 - l - k := by omega
    have e2 : (10 - (l : Int)).toNat = 10 - l := by omega
    rw [e1, e2, Nat.mul_assoc, ← Nat.pow_add, show k + (10 - l - k) = 10 - l by omega]
  · by_cases h2 : (10 - (l : Int)) ≥ 0
    · simp only [h1, h2, ↓reduceIte]
      have e1 : (-(10 - ((l + k : Nat) : Int))).toNat = l + k - 10 := by omega
      have e2 : (10 - (l : Int)).toNat = 10 - l := by omega
      rw [e1, e2]
      let s := l + k - 10
      change (m * 2 ^ k + 2 ^ s / 2) / 2 ^ s = m * 2 ^ (10 - l)
      have hsPos : 1 ≤ s := by omega
      have hsLeK : s ≤ k := by omega
      have hMulSplit : m * 2 ^ k = m * 2 ^ (10 - l) * 2 ^ s := by
        rw [Nat.mul_assoc, ← Nat.pow_add, show 10 - l + s = k by omega]
      rw [hMulSplit, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos s)]
      have hHalf : 2 ^ s / 2 < 2 ^ s := Nat.div_lt_self (Nat.two_pow_pos s) (by omega)
      rw [Nat.div_eq_of_lt hHalf, Nat.zero_add]
    · simp only [h1, h2, ↓reduceIte]
      have e1 : (-(10 - ((l + k : Nat) : Int))).toNat = l - 10 + k := by omega
      have e2 : (-(10 - (l : Int))).toNat = l - 10 := by omega
      rw [e1, e2]
      let s := l - 10
      change (m * 2 ^ k + 2 ^ (s + k) / 2) / 2 ^ (s + k) = (m + 2 ^ s / 2) / 2 ^ s
      have hsPos : 1 ≤ s := by omega
      have hHalfEq : 2 ^ (s + k) / 2 = (2 ^ s / 2) * 2 ^ k := by
        have h1 : 2 ^ s = 2 * 2 ^ (s - 1) := by
          calc 2 ^ s = 2 ^ (s - 1 + 1) := by rw [Nat.sub_add_cancel hsPos]
            _ = 2 ^ (s - 1) * 2 := Nat.pow_succ _ _
            _ = 2 * 2 ^ (s - 1) := Nat.mul_comm _ _
        have h2 : 2 ^ (s + k) = 2 * (2 ^ (s - 1) * 2 ^ k) := by
          rw [Nat.pow_add, h1, Nat.mul_assoc]
        rw [h2, Nat.mul_div_right _ (by omega), h1, Nat.mul_div_right _ (by omega)]
      rw [hHalfEq, ← Nat.add_mul, Nat.pow_add, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos k)]

/-- `F16Exact.round16` is invariant under exact power-of-2 scaling `(mag * 2^k, exp - k)`. -/
theorem round16_scale2 (neg : Bool) (mag : Nat) (exp : Int) (k : Nat) :
    F16Exact.round16 ⟨neg, mag * 2 ^ k, exp - (k : Int)⟩ = F16Exact.round16 ⟨neg, mag, exp⟩ := by
  by_cases hm : mag = 0
  · subst hm; simp [F16Exact.round16]
  · have hmPos : 0 < mag := Nat.pos_of_ne_zero hm
    have hmkPos : 0 < mag * 2 ^ k := Nat.mul_pos hmPos (Nat.two_pow_pos k)
    have hLog := log2_mul_two_pow (k := k) hmPos
    have hScale := scaleRna_mul_two_pow (k := k) hmPos
    unfold F16Exact.round16
    simp only [beq_false_of_ne hm, beq_false_of_ne (Nat.ne_of_gt hmkPos),
      Bool.false_eq_true, ↓reduceIte, hLog, hScale]
    have hExpEq : ((Nat.log2 mag + k : Nat) : Int) + (exp - (k : Int)) = (Nat.log2 mag : Int) + exp := by
      omega
    rw [hExpEq]

private theorem sigAt_shift (v : F16Exact) {e1 e2 : Int} (hle : e2 ≤ e1) (h1 : e1 ≤ v.exp) :
    v.sigAt e2 = v.sigAt e1 * ((2 ^ (e1 - e2).toNat : Nat) : Int) := by
  unfold F16Exact.sigAt
  have hpow : 2 ^ (v.exp - e2).toNat = 2 ^ (v.exp - e1).toNat * 2 ^ (e1 - e2).toNat := by
    rw [← Nat.pow_add, show (v.exp - e1).toNat + (e1 - e2).toNat = (v.exp - e2).toNat by omega]
  have hInt : (((v.mag : Int) * ((2 ^ (v.exp - e2).toNat : Nat) : Int))) =
      ((v.mag : Int) * ((2 ^ (v.exp - e1).toNat : Nat) : Int)) * ((2 ^ (e1 - e2).toNat : Nat) : Int) := by
    rw [hpow, Int.natCast_mul, Int.mul_assoc]
  cases v.neg
  · simpa using hInt
  · simp only [↓reduceIte, Int.neg_mul]; exact congrArg Neg.neg hInt

/-- If `a1` and `a2` denote the same exact dyadic value (`sigAt` agreement at `min a1.exp a2.exp`),
    then `round16 (add a1 b) = round16 (add a2 b)` for every `b : F16Exact`. -/
theorem round16_add_congr {a1 a2 : F16Exact}
    (heq : a1.sigAt (min a1.exp a2.exp) = a2.sigAt (min a1.exp a2.exp)) (b : F16Exact) :
    F16Exact.round16 (F16Exact.add a1 b) = F16Exact.round16 (F16Exact.add a2 b) := by
  let e0 := min a1.exp a2.exp
  let e1 := min a1.exp b.exp
  let e2 := min a2.exp b.exp
  let e := min e0 b.exp
  have heLe1 : e ≤ e1 := by omega
  have heLe2 : e ≤ e2 := by omega
  have heLe0 : e ≤ e0 := by omega
  have hs1 := sigAt_shift a1 heLe1 (by omega)
  have hb1 := sigAt_shift b heLe1 (by omega)
  have hs2 := sigAt_shift a2 heLe2 (by omega)
  have hb2 := sigAt_shift b heLe2 (by omega)
  have ha10 := sigAt_shift a1 heLe0 (by omega)
  have ha20 := sigAt_shift a2 heLe0 (by omega)
  have haEqE : a1.sigAt e = a2.sigAt e := by rw [ha10, ha20, heq]
  let s1 := a1.sigAt e1 + b.sigAt e1
  let s2 := a2.sigAt e2 + b.sigAt e2
  let s := a1.sigAt e + b.sigAt e
  have hScale1 : s = s1 * ((2 ^ (e1 - e).toNat : Nat) : Int) := by
    dsimp only [s, s1]; rw [hs1, hb1, Int.add_mul]
  have hScale2 : s = s2 * ((2 ^ (e2 - e).toNat : Nat) : Int) := by
    dsimp only [s, s2]; rw [haEqE, hs2, hb2, Int.add_mul]
  have hNegMul : ∀ (a : Int) (k : Nat), decide (a * ((2 ^ k : Nat) : Int) < 0) = decide (a < 0) := by
    intro a k
    have hp : (0 : Int) < ((2 ^ k : Nat) : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos k)
    by_cases ha : a < 0
    · have h1 : a * ((2 ^ k : Nat) : Int) < 0 := Int.mul_neg_of_neg_of_pos ha hp
      rw [decide_eq_true h1, decide_eq_true ha]
    · have haGe : 0 ≤ a := Int.not_lt.mp ha
      have h1 : ¬(a * ((2 ^ k : Nat) : Int) < 0) := Int.not_lt.mpr (Int.mul_nonneg haGe (Int.le_of_lt hp))
      rw [decide_eq_false h1, decide_eq_false ha]
  have hNeg1 : decide (s < 0) = decide (s1 < 0) := by rw [hScale1]; exact hNegMul s1 _
  have hNeg2 : decide (s < 0) = decide (s2 < 0) := by rw [hScale2]; exact hNegMul s2 _
  have hAbs1 : s.natAbs = s1.natAbs * 2 ^ (e1 - e).toNat := by
    rw [hScale1, Int.natAbs_mul, Int.natAbs_natCast]
  have hAbs2 : s.natAbs = s2.natAbs * 2 ^ (e2 - e).toNat := by
    rw [hScale2, Int.natAbs_mul, Int.natAbs_natCast]
  have hSub1 : e1 - ((e1 - e).toNat : Int) = e := by omega
  have hSub2 : e2 - ((e2 - e).toNat : Int) = e := by omega
  unfold F16Exact.add
  change F16Exact.round16 ⟨decide (s1 < 0), s1.natAbs, e1⟩ = F16Exact.round16 ⟨decide (s2 < 0), s2.natAbs, e2⟩
  calc F16Exact.round16 ⟨decide (s1 < 0), s1.natAbs, e1⟩
      = F16Exact.round16 ⟨decide (s1 < 0), s1.natAbs * 2 ^ (e1 - e).toNat, e1 - ((e1 - e).toNat : Int)⟩ :=
        (round16_scale2 _ _ _ _).symm
    _ = F16Exact.round16 ⟨decide (s < 0), s.natAbs, e⟩ := by rw [← hNeg1, ← hAbs1, hSub1]
    _ = F16Exact.round16 ⟨decide (s2 < 0), s2.natAbs * 2 ^ (e2 - e).toNat, e2 - ((e2 - e).toNat : Int)⟩ := by
        rw [hNeg2, hAbs2, hSub2]
    _ = F16Exact.round16 ⟨decide (s2 < 0), s2.natAbs, e2⟩ := round16_scale2 _ _ _ _

theorem f16Exact_add_comm (a b : F16Exact) : F16Exact.add a b = F16Exact.add b a := by
  unfold F16Exact.add; dsimp only
  rw [Int.min_comm a.exp b.exp, Int.add_comm (a.sigAt _)]

theorem peF16Binary_add_comm (a b : UInt16) :
    peF16Binary .add a b = peF16Binary .add b a := by
  unfold peF16Binary BinaryOp.apply
  change F16Exact.round16 (F16Exact.ofBits (F16Exact.round16 (F16Exact.add (F16Exact.ofBits a) (F16Exact.ofBits b)))) =
         F16Exact.round16 (F16Exact.ofBits (F16Exact.round16 (F16Exact.add (F16Exact.ofBits b) (F16Exact.ofBits a))))
  rw [f16Exact_add_comm]

theorem peF16Binary_mul_comm (a b : UInt16) :
    peF16Binary .mul a b = peF16Binary .mul b a := by
  unfold peF16Binary BinaryOp.apply
  change F16Exact.round16 (F16Exact.ofBits (F16Exact.round16
      ⟨(F16Exact.ofBits a).neg != (F16Exact.ofBits b).neg,
       (F16Exact.ofBits a).mag * (F16Exact.ofBits b).mag,
       (F16Exact.ofBits a).exp + (F16Exact.ofBits b).exp⟩)) =
         F16Exact.round16 (F16Exact.ofBits (F16Exact.round16
      ⟨(F16Exact.ofBits b).neg != (F16Exact.ofBits a).neg,
       (F16Exact.ofBits b).mag * (F16Exact.ofBits a).mag,
       (F16Exact.ofBits b).exp + (F16Exact.ofBits a).exp⟩))
  have hneg : ((F16Exact.ofBits a).neg != (F16Exact.ofBits b).neg) =
      ((F16Exact.ofBits b).neg != (F16Exact.ofBits a).neg) := by
    cases (F16Exact.ofBits a).neg <;> cases (F16Exact.ofBits b).neg <;> rfl
  rw [hneg, Nat.mul_comm, Int.add_comm]

private theorem ofReg_f16ToF32Bits_eq {h : UInt16}
    (hFin : f16IsFinite h = true) (hRt : f32ToF16 (f16ToF32Bits h) = h) :
    PeScalar.const (α := F16Exact) (f16ToF32Bits h) = F16Exact.ofBits h := by
  change F16Exact.ofReg (f16ToF32Bits h) = F16Exact.ofBits h
  unfold F16Exact.ofReg
  rw [hRt]
  unfold f16IsFinite at hFin
  have hNe : ((h &&& 0x7c00) == 0x7c00) = false := by
    cases hb : ((h &&& 0x7c00) == 0x7c00)
    · rfl
    · simp [bne, hb] at hFin
  simp [hNe]

theorem peF16Chain_scalarAdd_eq {scBits : UInt16}
    (hFin : f16IsFinite scBits = true) (hRt : f32ToF16 (f16ToF32Bits scBits) = scBits) (x : UInt16) :
    evalDagUnaryOp (.peChain none (some scBits) none) x = peF16Binary .add x scBits := by
  unfold evalDagUnaryOp peF16Chain peF16Binary chainApply BinaryOp.apply
  simp only [Option.map_none, Option.map_some, ofReg_f16ToF32Bits_eq hFin hRt]
  change F16Exact.round16 (F16Exact.ofBits (F16Exact.round16 (F16Exact.round11 (F16Exact.add (F16Exact.ofBits x) (F16Exact.ofBits scBits))))) =
         F16Exact.round16 (F16Exact.ofBits (F16Exact.round16 (F16Exact.add (F16Exact.ofBits x) (F16Exact.ofBits scBits))))
  rw [round16_round11]

theorem peF16Chain_scalarMul_eq {scBits : UInt16}
    (hFin : f16IsFinite scBits = true) (hRt : f32ToF16 (f16ToF32Bits scBits) = scBits) (x : UInt16) :
    evalDagUnaryOp (.peChain none none (some scBits)) x = peF16Binary .mul x scBits := by
  unfold evalDagUnaryOp peF16Chain peF16Binary chainApply BinaryOp.apply
  simp only [Option.map_none, Option.map_some, ofReg_f16ToF32Bits_eq hFin hRt]
  change F16Exact.round16 (F16Exact.ofBits (F16Exact.round16 (F16Exact.round11 (PeScalar.mul (F16Exact.ofBits x) (F16Exact.ofBits scBits))))) =
         F16Exact.round16 (F16Exact.ofBits (F16Exact.round16 (PeScalar.mul (F16Exact.ofBits x) (F16Exact.ofBits scBits))))
  rw [round16_round11]

private theorem uint16_and_7fff_zero {w : UInt16} (h : (w &&& 0x7fff) = 0) :
    w = 0 ∨ w = 0x8000 := by
  have hNat : w.toNat % 32768 = 0 := by
    have h1 : (w &&& 0x7fff).toNat = 0 := congrArg UInt16.toNat h
    rw [UInt16.toNat_and] at h1
    change w.toNat &&& (2 ^ 15 - 1) = 0 at h1
    rwa [Nat.and_two_pow_sub_one_eq_mod] at h1
  have hwLt : w.toNat < 65536 := w.toBitVec.isLt
  rcases (show w.toNat = 0 ∨ w.toNat = 32768 by omega) with h0 | h1
  · left; exact UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0)
  · right; exact UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h1)

private theorem ofBits_negF16CanonicalZero_sigAt (b : UInt16) :
    (F16Exact.ofBits (negF16CanonicalZero b)).sigAt
      (min (F16Exact.ofBits (negF16CanonicalZero b)).exp (F16Exact.ofBits b).exp) =
    ({ F16Exact.ofBits b with neg := !(F16Exact.ofBits b).neg }).sigAt
      (min (F16Exact.ofBits (negF16CanonicalZero b)).exp (F16Exact.ofBits b).exp) := by
  unfold negF16CanonicalZero
  by_cases hz : ((b &&& 0x7fff) == 0) = true
  · simp only [hz, ↓reduceIte]
    rcases uint16_and_7fff_zero (beq_iff_eq.mp hz) with rfl | rfl <;> rfl
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    have h32k : ∀ j, j ≠ 15 → Nat.testBit 32768 j = false := fun j hj => by
      rw [show (32768 : Nat) = 2 ^ 15 from rfl, Nat.testBit_two_pow]; simp [Ne.symm hj]
    have hXorF : ((b ^^^ 0x8000) &&& 0x3ff) = (b &&& 0x3ff) := by
      apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change ((b ^^^ 0x8000) &&& 0x3ff).toNat = (b &&& 0x3ff).toNat
      rw [UInt16.toNat_and, UInt16.toNat_and, UInt16.toNat_xor]
      change ((b.toNat ^^^ 32768) &&& 1023) = (b.toNat &&& 1023)
      apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_and, Nat.testBit_xor]
      by_cases hk : k < 10
      · rw [h32k k (by omega)]; cases b.toNat.testBit k <;> rfl
      · have h0 : Nat.testBit 1023 k = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 1023 < 2 ^ 10 by decide)
            (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [h0]
    have hXorE : (((b ^^^ 0x8000) >>> (10 : UInt16)) &&& (0x1f : UInt16)) = ((b >>> (10 : UInt16)) &&& (0x1f : UInt16)) := by
      apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (((b ^^^ 0x8000) >>> (10 : UInt16)) &&& (0x1f : UInt16)).toNat = ((b >>> (10 : UInt16)) &&& (0x1f : UInt16)).toNat
      rw [UInt16.toNat_and, UInt16.toNat_and, UInt16.toNat_shiftRight, UInt16.toNat_shiftRight, UInt16.toNat_xor]
      change (((b.toNat ^^^ 32768) >>> 10) &&& 31) = ((b.toNat >>> 10) &&& 31)
      apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_xor]
      by_cases hk : k < 5
      · rw [h32k (10 + k) (by omega)]; cases b.toNat.testBit (10 + k) <;> rfl
      · have h0 : Nat.testBit 31 k = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 31 < 2 ^ 5 by decide)
            (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [h0]
    have hXorSBit : ((b ^^^ 0x8000) >>> 15) = (b >>> 15) ^^^ 1 := by
      apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change ((b ^^^ 0x8000) >>> 15).toNat = ((b >>> 15) ^^^ 1).toNat
      rw [UInt16.toNat_shiftRight, UInt16.toNat_xor, UInt16.toNat_xor, UInt16.toNat_shiftRight]
      change (b.toNat ^^^ 32768) >>> 15 = (b.toNat >>> 15) ^^^ 1
      apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_shiftRight, Nat.testBit_xor]
      cases k with
      | zero => rfl
      | succ k' =>
        rw [h32k (15 + (k' + 1)) (by omega)]
        have h1 : Nat.testBit 1 (k' + 1) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 1 < 2 ^ 1 by decide)
            (Nat.pow_le_pow_right (by omega) (by omega)))
        rw [h1]
    have hXorS : (((b ^^^ 0x8000) >>> 15) == 1) = !((b >>> 15) == 1) := by
      rw [hXorSBit]
      have hShiftB : (b >>> 15).toNat = b.toNat / 32768 := by
        rw [UInt16.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
      have hbLt : b.toNat < 65536 := b.toBitVec.isLt
      rcases (show (b >>> 15).toNat = 0 ∨ (b >>> 15).toNat = 1 by omega) with h0 | h1
      · have hR : b >>> 15 = 0 := UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0)
        rw [hR]; rfl
      · have hR : b >>> 15 = 1 := UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h1)
        rw [hR]; rfl
    have hOfEq : F16Exact.ofBits (b ^^^ 0x8000) = { F16Exact.ofBits b with neg := !(F16Exact.ofBits b).neg } := by
      unfold F16Exact.ofBits
      rw [hXorE, hXorF, hXorS]
      dsimp only
      split <;> rfl
    rw [hOfEq]

theorem peF16Chain_scalarSub_eq {scBits : UInt16}
    (hFin : f16IsFinite (negF16CanonicalZero scBits) = true)
    (hRt : f32ToF16 (f16ToF32Bits (negF16CanonicalZero scBits)) = negF16CanonicalZero scBits) (x : UInt16) :
    evalDagUnaryOp (.peChain none (some (negF16CanonicalZero scBits)) none) x =
      peF16Binary .sub x scBits := by
  unfold evalDagUnaryOp peF16Chain peF16Binary chainApply BinaryOp.apply
  simp only [Option.map_none, Option.map_some, ofReg_f16ToF32Bits_eq hFin hRt]
  change F16Exact.round16 (F16Exact.ofBits (F16Exact.round16 (F16Exact.round11
      (F16Exact.add (F16Exact.ofBits x) (F16Exact.ofBits (negF16CanonicalZero scBits)))))) =
         F16Exact.round16 (F16Exact.ofBits (F16Exact.round16
      (F16Exact.add (F16Exact.ofBits x) { F16Exact.ofBits scBits with neg := !(F16Exact.ofBits scBits).neg })))
  rw [round16_round11, f16Exact_add_comm (F16Exact.ofBits x),
      f16Exact_add_comm (F16Exact.ofBits x)]
  exact congrArg (fun u => F16Exact.round16 (F16Exact.ofBits u))
    (round16_add_congr (ofBits_negF16CanonicalZero_sigAt scBits) (F16Exact.ofBits x))

private theorem f16NegOne_const_eq :
    PeScalar.const (α := F16Exact) (f16ToF32Bits f16NegOne) = ⟨true, 1024, -10⟩ := by
  decide

private theorem ofBits_bounds (x : UInt16) :
    (F16Exact.ofBits x).mag < 2048 ∧ (F16Exact.ofBits x).exp ≤ 6 := by
  unfold F16Exact.ofBits; dsimp only
  have hf : (x &&& 0x3ff).toNat < 1024 := by
    rw [UInt16.toNat_and]; change (x.toNat &&& (2 ^ 10 - 1)) < 1024
    rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by omega)
  have he : ((x >>> 10) &&& 0x1f).toNat < 32 := by
    rw [UInt16.toNat_and]; change ((x >>> 10).toNat &&& (2 ^ 5 - 1)) < 32
    rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by omega)
  split <;> dsimp only <;> omega

private theorem round11_mul_negOne_sigAt (x : UInt16) :
    let a1 := F16Exact.round11 (PeScalar.mul (F16Exact.ofBits x) ⟨true, 1024, -10⟩)
    let a2 := { F16Exact.ofBits x with neg := !(F16Exact.ofBits x).neg }
    a1.sigAt (min a1.exp a2.exp) = a2.sigAt (min a1.exp a2.exp) := by
  let vx := F16Exact.ofBits x
  have ⟨hMagLt, hExpLe⟩ := ofBits_bounds x
  change (F16Exact.round11 ⟨vx.neg != true, vx.mag * 1024, vx.exp + -10⟩).sigAt
      (min (F16Exact.round11 ⟨vx.neg != true, vx.mag * 1024, vx.exp + -10⟩).exp vx.exp) =
    ({ vx with neg := !vx.neg }).sigAt
      (min (F16Exact.round11 ⟨vx.neg != true, vx.mag * 1024, vx.exp + -10⟩).exp vx.exp)
  have hNegEq : (vx.neg != true) = !vx.neg := by cases vx.neg <;> rfl
  rw [hNegEq]
  by_cases hm0 : vx.mag = 0
  · simp [F16Exact.round11, F16Exact.sigAt, hm0]
  · have hmPos : 0 < vx.mag := Nat.pos_of_ne_zero hm0
    have hLogLt : Nat.log2 vx.mag ≤ 10 := by
      have : Nat.log2 vx.mag < 11 := (Nat.log2_lt hm0).mpr (show vx.mag < 2 ^ 11 by exact hMagLt)
      omega
    have hMulPos : vx.mag * 1024 ≠ 0 := by omega
    have hLogMul : Nat.log2 (vx.mag * 1024) = Nat.log2 vx.mag + 10 :=
      log2_mul_two_pow (k := 10) hmPos
    have hScale : scaleRna (vx.mag * 1024) (10 - ((Nat.log2 vx.mag + 10 : Nat) : Int)) =
        vx.mag * 2 ^ (10 - Nat.log2 vx.mag) := by
      have h1 := scaleRna_mul_two_pow (m := vx.mag) (k := 10) hmPos
      rw [show (2 ^ 10 : Nat) = 1024 from rfl] at h1
      rw [h1]
      unfold scaleRna
      have hge : (10 - (Nat.log2 vx.mag : Int)) ≥ 0 := by omega
      simp only [hge, ↓reduceIte, show (10 - (Nat.log2 vx.mag : Int)).toNat = 10 - Nat.log2 vx.mag by omega]
    let k := 10 - Nat.log2 vx.mag
    have hExpLe' : vx.exp ≤ 6 := hExpLe
    have hExpR : vx.exp + -10 + ((Nat.log2 vx.mag + 10 : Nat) : Int) - 10 = vx.exp - (k : Int) := by omega
    have hNotTop : F16Exact.top.le ⟨false, vx.mag * 2 ^ k, vx.exp - (k : Int)⟩ = false := by
      unfold F16Exact.le F16Exact.top F16Exact.sigAt
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, Int.not_le]
      have hExpRLt : vx.exp - (k : Int) < 128 := by omega
      rw [Int.min_eq_right (by omega : vx.exp - (k : Int) ≤ 128)]
      simp only [Int.sub_self, Int.toNat_zero, Int.pow_zero, Int.mul_one]
      have hKLe10 : k ≤ 10 := by omega
      have hProdLt : vx.mag * 2 ^ k < 2 ^ 21 := by
        calc vx.mag * 2 ^ k < 2048 * 2 ^ k := Nat.mul_lt_mul_of_pos_right hMagLt (Nat.two_pow_pos k)
          _ ≤ 2048 * 2 ^ 10 := Nat.mul_le_mul_left 2048 (Nat.pow_le_pow_right (by omega) hKLe10)
          _ = 2 ^ 21 := by decide
      have hDiffGe : 122 ≤ (128 - (vx.exp - (k : Int))).toNat := by omega
      have hPowGe : 2 ^ 21 ≤ 2 ^ (128 - (vx.exp - (k : Int))).toNat :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hLtNat : vx.mag * 2 ^ k < 2 ^ (128 - (vx.exp - (k : Int))).toNat :=
        Nat.lt_of_lt_of_le hProdLt hPowGe
      have hLtInt := Int.ofNat_lt.mpr hLtNat
      simpa using hLtInt
    have hR11 : F16Exact.round11 ⟨!vx.neg, vx.mag * 1024, vx.exp + -10⟩ =
        ⟨!vx.neg, vx.mag * 2 ^ k, vx.exp - (k : Int)⟩ := by
      unfold F16Exact.round11
      simp only [beq_false_of_ne hMulPos, Bool.false_eq_true, ↓reduceIte]
      rw [hLogMul, hScale, hExpR]
      change (if F16Exact.top.le ⟨false, vx.mag * 2 ^ k, vx.exp - (k : Int)⟩ = true then
          { F16Exact.top with neg := !vx.neg }
        else ⟨!vx.neg, vx.mag * 2 ^ k, vx.exp - (k : Int)⟩) = _
      rw [hNotTop]; rfl
    rw [hR11]
    have hMin : min (vx.exp - (k : Int)) vx.exp = vx.exp - (k : Int) := Int.min_eq_left (by omega)
    rw [hMin]
    unfold F16Exact.sigAt
    simp only [Int.sub_self, Int.toNat_zero, show (vx.exp - (vx.exp - (k : Int))).toNat = k by omega]
    cases !vx.neg <;> simp [Int.natCast_mul]

theorem peF16Chain_scalarRSub_eq {scBits : UInt16}
    (hFin : f16IsFinite scBits = true) (hRt : f32ToF16 (f16ToF32Bits scBits) = scBits) (x : UInt16) :
    evalDagUnaryOp (.peChain (some f16NegOne) (some scBits) none) x =
      peF16Binary .sub scBits x := by
  unfold evalDagUnaryOp peF16Chain peF16Binary chainApply BinaryOp.apply
  simp only [Option.map_none, Option.map_some, f16NegOne_const_eq, ofReg_f16ToF32Bits_eq hFin hRt]
  change F16Exact.round16 (F16Exact.ofBits (F16Exact.round16 (F16Exact.round11
      (F16Exact.add (F16Exact.round11 (PeScalar.mul (F16Exact.ofBits x) ⟨true, 1024, -10⟩))
        (F16Exact.ofBits scBits))))) =
         F16Exact.round16 (F16Exact.ofBits (F16Exact.round16
      (F16Exact.add (F16Exact.ofBits scBits) { F16Exact.ofBits x with neg := !(F16Exact.ofBits x).neg })))
  rw [round16_round11, f16Exact_add_comm (F16Exact.ofBits scBits)]
  exact congrArg (fun u => F16Exact.round16 (F16Exact.ofBits u))
    (round16_add_congr (round11_mul_negOne_sigAt x) (F16Exact.ofBits scBits))

private theorem canonicalZeroF16_sigAt (w : UInt16) :
    (F16Exact.ofBits (canonicalZeroF16 w)).sigAt
      (min (F16Exact.ofBits (canonicalZeroF16 w)).exp (F16Exact.ofBits w).exp) =
    (F16Exact.ofBits w).sigAt
      (min (F16Exact.ofBits (canonicalZeroF16 w)).exp (F16Exact.ofBits w).exp) := by
  unfold canonicalZeroF16
  by_cases hz : ((w &&& 0x7fff) == 0) = true
  · simp only [hz, ↓reduceIte]
    rcases uint16_and_7fff_zero (beq_iff_eq.mp hz) with rfl | rfl <;> rfl
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]

theorem peF16Binary_add_canonicalZero_right (x w : UInt16) :
    peF16Binary .add x (canonicalZeroF16 w) = peF16Binary .add x w := by
  unfold peF16Binary BinaryOp.apply
  change F16Exact.round16 (F16Exact.ofBits (F16Exact.round16 (F16Exact.add (F16Exact.ofBits x) (F16Exact.ofBits (canonicalZeroF16 w))))) =
         F16Exact.round16 (F16Exact.ofBits (F16Exact.round16 (F16Exact.add (F16Exact.ofBits x) (F16Exact.ofBits w))))
  rw [f16Exact_add_comm (F16Exact.ofBits x), f16Exact_add_comm (F16Exact.ofBits x)]
  exact congrArg (fun u => F16Exact.round16 (F16Exact.ofBits u))
    (round16_add_congr (canonicalZeroF16_sigAt w) (F16Exact.ofBits x))

theorem peF16Binary_sub_canonicalZero_right (x w : UInt16) :
    peF16Binary .sub x (canonicalZeroF16 w) = peF16Binary .sub x w := by
  unfold peF16Binary BinaryOp.apply
  change F16Exact.round16 (F16Exact.ofBits (F16Exact.round16
      (F16Exact.add (F16Exact.ofBits x) { F16Exact.ofBits (canonicalZeroF16 w) with neg := !(F16Exact.ofBits (canonicalZeroF16 w)).neg }))) =
         F16Exact.round16 (F16Exact.ofBits (F16Exact.round16
      (F16Exact.add (F16Exact.ofBits x) { F16Exact.ofBits w with neg := !(F16Exact.ofBits w).neg })))
  unfold canonicalZeroF16
  by_cases hz : ((w &&& 0x7fff) == 0) = true
  · simp only [hz, ↓reduceIte]
    rcases uint16_and_7fff_zero (beq_iff_eq.mp hz) with rfl | rfl
    · rfl
    · rw [f16Exact_add_comm (F16Exact.ofBits x), f16Exact_add_comm (F16Exact.ofBits x)]
      exact congrArg (fun u => F16Exact.round16 (F16Exact.ofBits u))
        (round16_add_congr (by decide) (F16Exact.ofBits x))
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]

theorem peF16Binary_sub_canonicalZero_left (w x : UInt16) :
    peF16Binary .sub (canonicalZeroF16 w) x = peF16Binary .sub w x := by
  unfold peF16Binary BinaryOp.apply
  change F16Exact.round16 (F16Exact.ofBits (F16Exact.round16
      (F16Exact.add (F16Exact.ofBits (canonicalZeroF16 w)) { F16Exact.ofBits x with neg := !(F16Exact.ofBits x).neg }))) =
         F16Exact.round16 (F16Exact.ofBits (F16Exact.round16
      (F16Exact.add (F16Exact.ofBits w) { F16Exact.ofBits x with neg := !(F16Exact.ofBits x).neg })))
  exact congrArg (fun u => F16Exact.round16 (F16Exact.ofBits u))
    (round16_add_congr (canonicalZeroF16_sigAt w) { F16Exact.ofBits x with neg := !(F16Exact.ofBits x).neg })

theorem peF16Binary_mul_canonicalZero_right (x w : UInt16) :
    peF16Binary .mul x (canonicalZeroF16 w) = peF16Binary .mul x w := by
  unfold canonicalZeroF16
  by_cases hz : ((w &&& 0x7fff) == 0) = true
  · simp only [hz, ↓reduceIte]
    rcases uint16_and_7fff_zero (beq_iff_eq.mp hz) with rfl | rfl
    · rfl
    · unfold peF16Binary BinaryOp.apply
      change F16Exact.round16 (F16Exact.ofBits (F16Exact.round16
          ⟨(F16Exact.ofBits x).neg != false, (F16Exact.ofBits x).mag * 0, (F16Exact.ofBits x).exp + -24⟩)) =
             F16Exact.round16 (F16Exact.ofBits (F16Exact.round16
          ⟨(F16Exact.ofBits x).neg != true, (F16Exact.ofBits x).mag * 0, (F16Exact.ofBits x).exp + -24⟩))
      simp [F16Exact.round16]
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]

-- ============================================================================
-- 2. Zero-Weight `neConv 1x1` Constant Generator & `buildMaterializeConstDagNodes`
-- ============================================================================

private theorem macAdd_zero_right (b : UInt16) :
    macAdd (biasToQ15 b) { val := 0, posInf := false, negInf := false } = biasToQ15 b := by
  unfold biasToQ15
  by_cases hz : ((b &&& 0x7fff) == 0) = true
  · simp only [hz, ↓reduceIte]; rfl
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    let ebRaw := ((b >>> 10) &&& 0x1f).toNat
    let fb := (b &&& 0x3ff).toNat
    let eb : Int := if ebRaw == 0 then -14 else (ebRaw : Int) - 15
    let mb : Nat := if ebRaw == 0 then fb else 1024 + fb
    let q : Nat :=
      if eb + 6 ≥ 0 then mb <<< (eb + 6).toNat
      else let shift := (-(eb + 6)).toNat; (mb + ((1 : Nat) <<< (shift - 1))) >>> shift
    change macAdd (if q ≥ q15OverflowLimit then
        if ((b >>> 15) == 1) = true then { val := 0, posInf := false, negInf := true }
        else { val := 0, posInf := true, negInf := false }
      else { val := if ((b >>> 15) == 1) = true then -(q : Int) else (q : Int), posInf := false, negInf := false })
      { val := 0, posInf := false, negInf := false } =
      (if q ≥ q15OverflowLimit then
        if ((b >>> 15) == 1) = true then { val := 0, posInf := false, negInf := true }
        else { val := 0, posInf := true, negInf := false }
      else { val := if ((b >>> 15) == 1) = true then -(q : Int) else (q : Int), posInf := false, negInf := false })
    by_cases hq : q ≥ q15OverflowLimit
    · simp only [hq, ↓reduceIte]; unfold macAdd; cases ((b >>> 15) == 1) <;> simp
    · simp only [hq, ↓reduceIte]
      unfold q15OverflowLimit at hq
      unfold macAdd q15MaxVal q15MinVal
      cases ((b >>> 15) == 1) <;> simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, Int.add_zero]
      · split
        · omega
        · split
          · omega
          · rfl
      · split
        · omega
        · split
          · omega
          · rfl

/-- A `1x1` stride-1 pad-0 dense NE convolution with `0x0000` weight outputs `q15ToFp16 (biasToQ15 (biasAt oc))`
    completely independently of the input anchor value. -/
theorem evalNeConvPixel_zeroWeights (readIn : Nat → Nat → Nat → UInt16)
    (weightAt : Nat → Nat → Nat → UInt16) (biasAt : Nat → UInt16) (oc : Nat)
    (hw0 : weightAt oc 0 0 = 0x0000) :
    evalNeConvPixel 1 1 1 1 1 1 1 0 0 false readIn weightAt biasAt oc 0 0 =
      q15ToFp16 (biasToQ15 (biasAt oc)) := by
  unfold evalNeConvPixel
  have hTaps : convPhaseTapSlots 1 1 1 1 = #[some 0] := by decide
  rw [hTaps]
  change q15ToFp16 (macAdd (biasToQ15 (biasAt oc))
    (macProd (if 0 ≤ (0 : Int) ∧ (0 : Int) < 1 ∧ 0 ≤ (0 : Int) ∧ (0 : Int) < 1 then readIn 0 0 0 else 0x0000)
      (weightAt oc 0 0))) = _
  rw [hw0]
  have hProd : ∀ x : UInt16, macProd x 0x0000 = { val := 0, posInf := false, negInf := false } := fun x => by
    unfold macProd; simp
  rw [hProd, macAdd_zero_right]

-- ============================================================================
-- 3. `CoreMatStateValid`
-- ============================================================================

/-- Invariant on `CoreMatState` threaded through `extractCoreDagNodes`. -/
@[expose] def CoreMatStateValid (synthBase nextSynthId : ValueId)
    (sEnv : List (ValueId × TensorDims)) (constEnv : CoreConstEnv)
    (cEnvExt : Env UInt16) (mat : CoreMatState) : Prop :=
  lookupShape sEnv mat.in0Id = some mat.in0Dims ∧
  (∀ av, mat.anchor? = some av →
    synthBase ≤ av ∧ av < nextSynthId ∧
    ∃ tAnc, cEnvExt av = some tAnc ∧ tAnc.shape = [1, 1, 1, 1]) ∧
  (∀ cId cDims matVid, lookupMatConst mat.matCache cId cDims = some matVid →
    synthBase ≤ matVid ∧ matVid < nextSynthId ∧
    ∃ sh ws, lookupCoreConst constEnv cId = some (sh, ws) ∧
      rightAlignTo4D? sh = some cDims ∧
      ws.size = cDims.c * (cDims.h * cDims.w) ∧
      ∃ (tMat : TensorVal UInt16) (hsh : tMat.shape = [1, cDims.c, cDims.h, cDims.w]),
        cEnvExt matVid = some tMat ∧
        ∀ (ch : Fin cDims.c) (r : Fin cDims.h) (col : Fin cDims.w),
          tensorValToTensor cDims tMat hsh ch r col =
            ws.getD (flatIdx4D cDims ch.val r.val col.val) 0x0000)

theorem coreMatStateValid_mono {synthBase nextSynthId nextSynthId' : ValueId}
    {sEnv sEnv' : List (ValueId × TensorDims)} {constEnv constEnv' : CoreConstEnv}
    {cEnvExt cEnvExt' : Env UInt16} {mat : CoreMatState}
    (hNextLe : nextSynthId ≤ nextSynthId')
    (hPresShape : ∀ v d, lookupShape sEnv v = some d → lookupShape sEnv' v = some d)
    (hPresConst : ∀ v sh ws, lookupCoreConst constEnv v = some (sh, ws) → lookupCoreConst constEnv' v = some (sh, ws))
    (hPresSynth : ∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v)
    (hValid : CoreMatStateValid synthBase nextSynthId sEnv constEnv cEnvExt mat) :
    CoreMatStateValid synthBase nextSynthId' sEnv' constEnv' cEnvExt' mat := by
  rcases hValid with ⟨hIn0, hAnc, hCache⟩
  refine ⟨hPresShape _ _ hIn0, ?_, ?_⟩
  · intro av hav
    obtain ⟨hLo, hHi, tAnc, hEnv, hSh⟩ := hAnc av hav
    exact ⟨hLo, Nat.lt_of_lt_of_le hHi hNextLe, tAnc, by rw [hPresSynth av hLo hHi]; exact hEnv, hSh⟩
  · intro cId cDims matVid hlu
    obtain ⟨hLo, hHi, sh, ws, hCLu, hAlign, hWSz, tMat, hsh, hEnv, hData⟩ := hCache cId cDims matVid hlu
    exact ⟨hLo, Nat.lt_of_lt_of_le hHi hNextLe, sh, ws, hPresConst _ _ _ hCLu, hAlign, hWSz,
      tMat, hsh, by rw [hPresSynth matVid hLo hHi]; exact hEnv, hData⟩

-- ============================================================================
-- 4. Soundness of `buildMaterializeConstDagNodes`
-- ============================================================================

private theorem q15BiasRoundtripOk_getD {words : Array UInt16}
    (hOk : q15BiasRoundtripOk words = true) {i : Nat} (hi : i < words.size) :
    q15ToFp16 (biasToQ15 (words.getD i 0x0000)) = words.getD i 0x0000 := by
  unfold q15BiasRoundtripOk at hOk
  have hAll := Array.all_eq_true.mp hOk i hi
  simp only [beq_iff_eq] at hAll
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
  exact hAll

private theorem replicate_getD_zero (n i : Nat) :
    (Array.replicate n (0x0000 : UInt16)).getD i 0x0000 = 0x0000 := by
  rw [Array.getD_eq_getD_getElem?]
  by_cases hi : i < n
  · rw [Array.getElem?_eq_getElem (by simp [hi])]; simp
  · rw [Array.getElem?_eq_none (by simp; omega)]; rfl

private theorem packMatConstWords_getD {ch wc : Nat} {words : Array UInt16}
    {wIdx chIdx : Nat} (hw : wIdx < wc) (hch : chIdx < ch) :
    (packMatConstWords ch wc words).getD (wIdx * ch + chIdx) 0x0000 =
      words.getD (chIdx * wc + wIdx) 0x0000 := by
  have hlt : wIdx * ch + chIdx < ch * wc := by
    have h1 : (wIdx + 1) * ch ≤ wc * ch := Nat.mul_le_mul_right ch hw
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm wc ch] at h1
    omega
  have hchPos : 0 < ch := Nat.lt_of_le_of_lt (Nat.zero_le _) hch
  have hDiv : (wIdx * ch + chIdx) / ch = wIdx := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hchPos, Nat.div_eq_of_lt hch, Nat.zero_add]
  have hMod : (wIdx * ch + chIdx) % ch = chIdx := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hch]
  rw [Array.getD_eq_getD_getElem?]
  unfold packMatConstWords
  rw [Array.getElem?_ofFn, dite_eq_left_of_eq_true (eq_true hlt), Option.getD_some, hDiv, hMod]

/-- Pure soundness of `buildMaterializeConstDagNodes`: extends `cEnvExt` strictly on
    `[nid0, nid1)` with synthetic intermediate tensors so every emitted `DagAneNode` satisfies
    `CoreNodeSatisfied` and the returned `matVid` holds the exact `[1, cDims.c, cDims.h, cDims.w]`
    constant tensor `words`. -/
theorem buildMaterializeConstDagNodes_satisfies
    {synthBase nid0 : ValueId} {ancVid : ValueId}
    {cDims : TensorDims} {words : Array UInt16} {cEnvExt : Env UInt16}
    (hBaseLe : synthBase ≤ nid0)
    (hAncLo : synthBase ≤ ancVid) (hAncLt : ancVid < nid0)
    (hAncEnv : ∃ tAnc, cEnvExt ancVid = some tAnc ∧ tAnc.shape = [1, 1, 1, 1])
    (hPos : 0 < cDims.c ∧ 0 < cDims.h ∧ 0 < cDims.w)
    (hSz : words.size = cDims.c * (cDims.h * cDims.w))
    (hQ15 : q15BiasRoundtripOk words = true) :
    let (nodes, matVid, nid1) := buildMaterializeConstDagNodes ancVid cDims words nid0
    ∃ cEnvExt' : Env UInt16,
      nid0 ≤ nid1 ∧
      synthBase ≤ matVid ∧ matVid < nid1 ∧
      (∀ v < nid0, cEnvExt' v = cEnvExt v) ∧
      (∃ (tMat : TensorVal UInt16) (hsh : tMat.shape = [1, cDims.c, cDims.h, cDims.w]),
        cEnvExt' matVid = some tMat ∧
        ∀ (ch : Fin cDims.c) (r : Fin cDims.h) (col : Fin cDims.w),
          tensorValToTensor cDims tMat hsh ch r col =
            words.getD (flatIdx4D cDims ch.val r.val col.val) 0x0000) ∧
      (∀ cn ∈ nodes,
        CoreNodeSatisfied cEnvExt' cn ∧
        synthBase ≤ cn.outId ∧ cn.outId < nid1 ∧
        ∀ v ∈ cn.inIds, synthBase ≤ v ∧ v < nid1) := by
  rcases hAncEnv with ⟨tAnc, hAncLookup, hAncSh⟩
  rcases hPos with ⟨hcPos, hhPos, hwPos⟩
  unfold buildMaterializeConstDagNodes
  dsimp only
  let cc := cDims.c
  let hc := cDims.h
  let wc := cDims.w
  let ch := cc * hc
  let total := ch * wc
  have hChPos : 0 < ch := Nat.mul_pos hcPos hhPos
  have hTotPos : 0 < total := Nat.mul_pos hChPos hwPos
  have hTotEq : total = cDims.c * (cDims.h * cDims.w) := by
    dsimp only [total, ch, cc, hc, wc]; exact Nat.mul_assoc ..
  have hWordsSz : words.size = total := hSz.trans hTotEq.symm
  by_cases h11 : (cDims.h == 1 && cDims.w == 1) = true
  · simp only [h11, ↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq] at h11
    rcases h11 with ⟨hh1, hw1⟩
    have hdEq : ({ c := cc, h := 1, w := 1 } : TensorDims) = cDims := by
      cases cDims; simp only [cc] at hh1 hw1 ⊢; rw [hh1, hw1]
    let t0 : TensorVal UInt16 := tensorToTensorVal { c := cc, h := 1, w := 1 }
      (fun c0 _ _ => words.getD c0.val 0x0000)
    let env1 := Env.set cEnvExt nid0 t0
    refine ⟨env1, Nat.le_succ _, hBaseLe, Nat.lt_succ_self _,
      fun v hv => by unfold env1 Env.set; simp [beq_false_of_ne (Nat.ne_of_lt hv)], ?_, ?_⟩
    · refine ⟨t0, by rw [← hdEq]; rfl, by simp [env1, Env.set], fun c0 r0 col0 => ?_⟩
      have hr0 : r0.val = 0 := by have := r0.isLt; omega
      have hcol0 : col0.val = 0 := by have := col0.isLt; omega
      have hFlatEq : flatIdx4D cDims c0.val r0.val col0.val = c0.val := by
        unfold flatIdx4D; rw [hr0, hcol0, hh1, hw1]; omega
      have hIdxEq : flatIdx4D cDims c0.val r0.val col0.val =
          flatIdx4D { c := cc, h := 1, w := 1 } c0.val 0 0 := by
        unfold flatIdx4D; rw [hr0, hcol0, hh1, hw1]
        rfl
      dsimp only [tensorValToTensor]
      calc t0.data ⟨flatIdx4D cDims c0.val r0.val col0.val, _⟩
          = t0.data ⟨flatIdx4D { c := cc, h := 1, w := 1 } c0.val 0 0, _⟩ := by
            congr 1; exact Fin.ext hIdxEq
        _ = words.getD c0.val 0x0000 :=
            tensorToTensorVal_data_flatIdx4D { c := cc, h := 1, w := 1 }
              (fun c1 _ _ => words.getD c1.val 0x0000) ⟨c0.val, c0.isLt⟩ ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
        _ = words.getD (flatIdx4D cDims c0.val r0.val col0.val) 0x0000 := by rw [hFlatEq]
    · intro cn hcn
      simp only [List.mem_singleton] at hcn; subst hcn
      refine ⟨?_, hBaseLe, Nat.lt_succ_self _, fun v hv => by
        simp only [DagAneNode.inIds, List.mem_singleton] at hv; subst hv
        exact ⟨hAncLo, Nat.lt_succ_of_lt hAncLt⟩⟩
      refine ⟨some words, rfl, tAnc, t0, hAncSh, rfl, ?_, by simp [env1, Env.set], fun c0 r0 col0 => ?_⟩
      · unfold env1 Env.set; simp [beq_false_of_ne (Nat.ne_of_lt hAncLt), hAncLookup]
      · have hr0 : r0.val = 0 := Nat.lt_one_iff.mp r0.isLt
        have hcol0 : col0.val = 0 := Nat.lt_one_iff.mp col0.isLt
        have hGet := tensorToTensorVal_data_flatIdx4D { c := cc, h := 1, w := 1 }
          (fun c1 _ _ => words.getD c1.val 0x0000) c0 r0 col0
        change t0.data _ = _
        rw [hGet]
        simp only [Bool.false_eq_true, ↓reduceIte, ConvActDesc.eval]
        rw [hr0, hcol0, evalNeConvPixel_zeroWeights _ _ _ c0.val (replicate_getD_zero cc _)]
        have hcLt : c0.val < words.size := by
          have hc0Lt : c0.val < cDims.c := c0.isLt
          rw [hWordsSz]; change c0.val < (cDims.c * cDims.h) * cDims.w
          rw [hh1, hw1]; omega
        exact (q15BiasRoundtripOk_getD hQ15 hcLt).symm
  · simp only [h11, Bool.false_eq_true, ↓reduceIte]
    by_cases hw1 : (cDims.w == 1) = true
    · simp only [hw1, ↓reduceIte]
      have hwEq1 : cDims.w = 1 := beq_iff_eq.mp hw1
      have hdEq : ({ c := cc, h := hc, w := 1 } : TensorDims) = cDims := by
        cases cDims; simp only [cc, hc] at hwEq1 ⊢; rw [hwEq1]
      let flatD : TensorDims := { c := ch, h := 1, w := 1 }
      let t0 : TensorVal UInt16 := tensorToTensorVal flatD (fun c0 _ _ => words.getD c0.val 0x0000)
      let t1 : TensorVal UInt16 := tensorToTensorVal { c := cc, h := hc, w := 1 }
        (fun c0 r0 _ => words.getD (c0.val * hc + r0.val) 0x0000)
      let env1 := Env.set (Env.set cEnvExt nid0 t0) (nid0 + 1) t1
      refine ⟨env1, Nat.le_add_right nid0 2, Nat.le_trans hBaseLe (Nat.le_succ nid0),
        Nat.lt_succ_self (nid0 + 1),
        fun v hv => by
          unfold env1 Env.set
          simp [beq_false_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_lt hv)), beq_false_of_ne (Nat.ne_of_lt hv)],
        ?_, ?_⟩
      · refine ⟨t1, by rw [← hdEq]; rfl, by simp [env1, Env.set], fun c0 r0 col0 => ?_⟩
        have hcol0 : col0.val = 0 := by have := col0.isLt; omega
        have hFlatEq : flatIdx4D cDims c0.val r0.val col0.val = c0.val * hc + r0.val := by
          unfold flatIdx4D; rw [hcol0, hwEq1, Nat.mul_one, Nat.mul_one, Nat.add_zero]
        have hIdxEq : flatIdx4D cDims c0.val r0.val col0.val =
            flatIdx4D { c := cc, h := hc, w := 1 } c0.val r0.val 0 := by
          unfold flatIdx4D; rw [hcol0, hwEq1]
        dsimp only [tensorValToTensor]
        calc t1.data ⟨flatIdx4D cDims c0.val r0.val col0.val, _⟩
            = t1.data ⟨flatIdx4D { c := cc, h := hc, w := 1 } c0.val r0.val 0, _⟩ := by
              congr 1; exact Fin.ext hIdxEq
          _ = words.getD (c0.val * hc + r0.val) 0x0000 :=
              tensorToTensorVal_data_flatIdx4D { c := cc, h := hc, w := 1 } _ ⟨c0.val, c0.isLt⟩ ⟨r0.val, r0.isLt⟩ ⟨0, Nat.zero_lt_one⟩
          _ = words.getD (flatIdx4D cDims c0.val r0.val col0.val) 0x0000 := by rw [hFlatEq]
      · intro cn hcn
        rcases List.mem_cons.mp hcn with rfl | hcn2
        · -- neConv nid0
          refine ⟨?_, hBaseLe, Nat.lt_succ_of_lt (Nat.lt_succ_self nid0), fun v hv => by
            simp only [DagAneNode.inIds, List.mem_singleton] at hv; subst hv
            exact ⟨hAncLo, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hAncLt)⟩⟩
          refine ⟨some words, rfl, tAnc, t0, hAncSh, rfl, ?_, ?_, fun c0 r0 col0 => ?_⟩
          · unfold env1 Env.set
            simp [beq_false_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_lt hAncLt)), beq_false_of_ne (Nat.ne_of_lt hAncLt), hAncLookup]
          · unfold env1 Env.set; simp [beq_false_of_ne (Nat.ne_of_lt (Nat.lt_succ_self nid0))]
          · have hr0 : r0.val = 0 := Nat.lt_one_iff.mp r0.isLt
            have hcol0 : col0.val = 0 := Nat.lt_one_iff.mp col0.isLt
            change t0.data _ = _
            rw [tensorToTensorVal_data_flatIdx4D flatD _ c0 r0 col0]
            simp only [Bool.false_eq_true, ↓reduceIte, ConvActDesc.eval]
            rw [hr0, hcol0, evalNeConvPixel_zeroWeights _ _ _ c0.val (replicate_getD_zero ch _)]
            have hcLt : c0.val < words.size := by
              have hc0Lt : c0.val < ch := c0.isLt
              rw [hWordsSz]; change c0.val < ch * cDims.w; rw [hwEq1]; omega
            exact (q15BiasRoundtripOk_getD hQ15 hcLt).symm
        · simp only [List.mem_singleton] at hcn2; subst hcn2
          -- reshape nid0 -> nid0 + 1
          refine ⟨?_, Nat.le_trans hBaseLe (Nat.le_succ nid0), Nat.lt_succ_self (nid0 + 1), fun v hv => by
            simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
            exact ⟨hBaseLe, Nat.lt_succ_of_lt (Nat.lt_succ_self nid0)⟩⟩
          refine ⟨⟨hChPos, Nat.zero_lt_one, Nat.zero_lt_one⟩, by dsimp only [flatD, ch]; omega,
            t0, t1, rfl, rfl, ?_, by simp [env1, Env.set], fun c0 r0 col0 => ?_⟩
          · unfold env1 Env.set; simp [beq_false_of_ne (Nat.ne_of_lt (Nat.lt_succ_self nid0))]
          · have hcol0 : col0.val = 0 := Nat.lt_one_iff.mp col0.isLt
            change t1.data _ = _
            rw [tensorToTensorVal_data_flatIdx4D { c := cc, h := hc, w := 1 } _ c0 r0 col0]
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_one, Nat.div_one, hcol0, Nat.add_zero]
            have hIdxLt : c0.val * hc + r0.val < ch := by
              have h1 : (c0.val + 1) * hc ≤ cc * hc := Nat.mul_le_mul_right hc c0.isLt
              rw [Nat.add_mul, Nat.one_mul] at h1
              have hrLt : r0.val < hc := r0.isLt
              change c0.val * hc + r0.val < cc * hc; omega
            have hGet0 := tensorToTensorVal_data_flatIdx4D flatD (fun i _ _ => words.getD i.val 0x0000)
              ⟨c0.val * hc + r0.val, hIdxLt⟩ ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
            calc words.getD (c0.val * hc + r0.val) 0x0000
                = t0.data ⟨flatIdx4D flatD (c0.val * hc + r0.val) 0 0, _⟩ := hGet0.symm
              _ = t0.data _ := by congr 1; apply Fin.ext; simp [flatIdx4D, flatD, Nat.mod_one, hc]
    · -- General case: wc > 1
      simp only [hw1, Bool.false_eq_true, ↓reduceIte]
      let packed := packMatConstWords ch wc words
      let flatD : TensorDims := { c := total, h := 1, w := 1 }
      let preTrD : TensorDims := { c := wc, h := ch, w := 1 }
      let postTrD : TensorDims := { c := 1, h := ch, w := wc }
      have hPackedQ15 : ∀ i < total, q15ToFp16 (biasToQ15 (packed.getD i 0x0000)) = packed.getD i 0x0000 := by
        intro i hi
        have hwi : i / ch < wc := Nat.div_lt_of_lt_mul hi
        have hci : i % ch < ch := Nat.mod_lt _ hChPos
        have hEqIdx : (i / ch) * ch + i % ch = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod i ch
        rw [← hEqIdx, packMatConstWords_getD hwi hci]
        have hIdxLt : (i % ch) * wc + i / ch < words.size := by
          rw [hWordsSz]; dsimp only [total]
          have h1 : (i % ch + 1) * wc ≤ ch * wc := Nat.mul_le_mul_right wc hci
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        exact q15BiasRoundtripOk_getD hQ15 hIdxLt
      let t0 : TensorVal UInt16 := tensorToTensorVal flatD (fun i _ _ => packed.getD i.val 0x0000)
      let tPre : TensorVal UInt16 := tensorToTensorVal preTrD
        (fun wIdx chIdx _ => words.getD (chIdx.val * wc + wIdx.val) 0x0000)
      let tPost : TensorVal UInt16 := tensorToTensorVal postTrD
        (fun _ chIdx wIdx => words.getD (chIdx.val * wc + wIdx.val) 0x0000)
      let tFinal : TensorVal UInt16 := tensorToTensorVal cDims
        (fun c0 r0 col0 => words.getD (flatIdx4D cDims c0.val r0.val col0.val) 0x0000)
      let p1 : List DagAneNode × ValueId × ValueId :=
        if ch > 1 then ([DagAneNode.reshape nid0 (nid0 + 1) flatD preTrD false], nid0 + 1, nid0 + 2)
        else ([], nid0, nid0 + 1)
      let rs1Nodes := p1.1
      let curV1 := p1.2.1
      let nid1 := p1.2.2
      let v2 := nid1
      let p2 : List DagAneNode × ValueId × ValueId :=
        if cc > 1 then ([DagAneNode.reshape v2 (v2 + 1) postTrD cDims false], v2 + 1, v2 + 2)
        else ([], v2, v2 + 1)
      let rs2Nodes := p2.1
      let finalV := p2.2.1
      let nid2 := p2.2.2
      let envA := if ch > 1 then Env.set (Env.set cEnvExt nid0 t0) (nid0 + 1) tPre else Env.set cEnvExt nid0 t0
      let envB := Env.set envA v2 tPost
      let envC := if cc > 1 then Env.set envB (v2 + 1) tFinal else envB
      have hNid1Ge : nid0 + 1 ≤ nid1 := by
        dsimp only [nid1, p1]; split <;> dsimp only
        · exact Nat.le_succ (nid0 + 1)
        · exact Nat.le_refl (nid0 + 1)
      have hNid2Ge : v2 + 1 ≤ nid2 := by
        dsimp only [nid2, p2]; split <;> dsimp only
        · exact Nat.le_succ (v2 + 1)
        · exact Nat.le_refl (v2 + 1)
      have hCurV1Lt : curV1 < v2 := by
        dsimp only [curV1, v2, nid1, p1]; split <;> dsimp only
        · exact Nat.lt_succ_self (nid0 + 1)
        · exact Nat.lt_succ_self nid0
      have hCurV1Ge : nid0 ≤ curV1 := by
        dsimp only [curV1, p1]; split <;> dsimp only
        · exact Nat.le_succ nid0
        · exact Nat.le_refl nid0
      have hFinalVGe : v2 ≤ finalV := by
        dsimp only [finalV, p2]; split <;> dsimp only
        · exact Nat.le_succ v2
        · exact Nat.le_refl v2
      have hFinalVLt : finalV < nid2 := by
        dsimp only [finalV, nid2, p2]; split <;> dsimp only
        · exact Nat.lt_succ_self (v2 + 1)
        · exact Nat.lt_succ_self v2
      have hV2Ge : nid0 + 1 ≤ v2 := hNid1Ge
      have hNid0LtV2 : nid0 < v2 := Nat.lt_of_lt_of_le (Nat.lt_succ_self nid0) hV2Ge
      have hNid0LtNid2 : nid0 < nid2 := Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt hNid0LtV2) hNid2Ge
      have hV2LtNid2 : v2 < nid2 := Nat.lt_of_lt_of_le (Nat.lt_succ_self v2) hNid2Ge
      have hAgreeLt : ∀ v < nid0, envC v = cEnvExt v := by
        intro v hv
        have hEnvA : envA v = cEnvExt v := by
          dsimp only [envA]; split
          · unfold Env.set; simp [beq_false_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_lt hv)), beq_false_of_ne (Nat.ne_of_lt hv)]
          · unfold Env.set; simp [beq_false_of_ne (Nat.ne_of_lt hv)]
        have hEnvB : envB v = envA v := by
          unfold envB Env.set; simp [beq_false_of_ne (Nat.ne_of_lt (Nat.lt_trans hv hNid0LtV2))]
        dsimp only [envC]; split
        · unfold Env.set; simp [beq_false_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_lt (Nat.lt_trans hv hNid0LtV2))), hEnvB, hEnvA]
        · rw [hEnvB, hEnvA]
      have hEnvC_anc : envC ancVid = some tAnc := by rw [hAgreeLt ancVid hAncLt]; exact hAncLookup
      have hEnvC_v0 : envC nid0 = some t0 := by
        have hA : envA nid0 = some t0 := by
          dsimp only [envA]; split
          · unfold Env.set; simp [beq_false_of_ne (Nat.ne_of_lt (Nat.lt_succ_self nid0))]
          · unfold Env.set; simp
        have hB : envB nid0 = envA nid0 := by unfold envB Env.set; simp [beq_false_of_ne (Nat.ne_of_lt hNid0LtV2)]
        dsimp only [envC]; split
        · unfold Env.set; simp [beq_false_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_lt hNid0LtV2)), hB, hA]
        · rw [hB, hA]
      have hEnvC_v2 : envC v2 = some tPost := by
        dsimp only [envC]; split
        · simp [envB, Env.set, beq_false_of_ne (Nat.ne_of_lt (Nat.lt_succ_self v2))]
        · simp [envB, Env.set]
      have hEnvC_curV1 : ∃ (tCur : TensorVal UInt16) (hCurSh : tCur.shape = [1, wc, ch, 1]),
          envC curV1 = some tCur ∧
          ∀ (wIdx : Fin wc) (chIdx : Fin ch) (u : Fin 1),
            tensorValToTensor preTrD tCur hCurSh wIdx chIdx u =
              words.getD (chIdx.val * wc + wIdx.val) 0x0000 := by
        by_cases hChGt : ch > 1
        · have hCurEq : curV1 = nid0 + 1 := by dsimp only [curV1, p1]; simp [hChGt]
          have hA : envA curV1 = some tPre := by
            rw [hCurEq]; dsimp only [envA]; simp [hChGt, Env.set]
          have hB : envB curV1 = envA curV1 := by
            unfold envB Env.set; simp [beq_false_of_ne (Nat.ne_of_lt hCurV1Lt)]
          have hC : envC curV1 = some tPre := by
            dsimp only [envC]; split
            · unfold Env.set; simp [beq_false_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_lt hCurV1Lt)), hB, hA]
            · rw [hB, hA]
          exact ⟨tPre, rfl, hC, fun wIdx chIdx u => tensorToTensorVal_data_flatIdx4D preTrD _ wIdx chIdx u⟩
        · have hChEq1 : ch = 1 := by omega
          have hTotEqWc : total = wc := by dsimp only [total]; rw [hChEq1, Nat.one_mul]
          have hCurEq0 : curV1 = nid0 := by dsimp only [curV1, p1]; simp [hChGt]
          have hSh0 : t0.shape = [1, wc, ch, 1] := by
            change [1, total, 1, 1] = [1, wc, ch, 1]; rw [hTotEqWc, hChEq1]
          refine ⟨t0, hSh0, hCurEq0 ▸ hEnvC_v0, fun wIdx chIdx u => ?_⟩
          have hci0 : chIdx.val = 0 := by have := chIdx.isLt; omega
          have hu0 : u.val = 0 := Nat.lt_one_iff.mp u.isLt
          have hIdxEq : flatIdx4D preTrD wIdx.val chIdx.val u.val =
              flatIdx4D flatD wIdx.val 0 0 := by
            unfold flatIdx4D; dsimp only [preTrD, flatD]; rw [hci0, hu0, hChEq1]
          dsimp only [tensorValToTensor]
          calc t0.data ⟨flatIdx4D preTrD wIdx.val chIdx.val u.val, _⟩
              = t0.data ⟨flatIdx4D flatD wIdx.val 0 0, _⟩ := by congr 1; exact Fin.ext hIdxEq
            _ = packed.getD wIdx.val 0x0000 :=
                tensorToTensorVal_data_flatIdx4D flatD _ ⟨wIdx.val, by dsimp only [flatD]; rw [hTotEqWc]; exact wIdx.isLt⟩ ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
            _ = words.getD (chIdx.val * wc + wIdx.val) 0x0000 := by
                have hpk := packMatConstWords_getD (words := words) wIdx.isLt chIdx.isLt
                have hMul : wIdx.val * ch + chIdx.val = wIdx.val := by rw [hci0, hChEq1]; omega
                rwa [hMul] at hpk
      have hEnvC_finalV : ∃ (tMat : TensorVal UInt16) (hsh : tMat.shape = [1, cDims.c, cDims.h, cDims.w]),
          envC finalV = some tMat ∧
          ∀ (c0 : Fin cDims.c) (r0 : Fin cDims.h) (col0 : Fin cDims.w),
            tensorValToTensor cDims tMat hsh c0 r0 col0 =
              words.getD (flatIdx4D cDims c0.val r0.val col0.val) 0x0000 := by
        by_cases hCcGt : cc > 1
        · have hFv : finalV = v2 + 1 := by dsimp only [finalV, p2]; simp [hCcGt]
          have hC : envC finalV = some tFinal := by
            dsimp only [envC]; rw [hFv]; simp [hCcGt, Env.set]
          exact ⟨tFinal, rfl, hC, fun c0 r0 col0 => tensorToTensorVal_data_flatIdx4D cDims _ c0 r0 col0⟩
        · have hCcEq1 : cc = 1 := by omega
          have hChEqHc : ch = hc := by dsimp only [ch]; rw [hCcEq1, Nat.one_mul]
          have hFv : finalV = v2 := by dsimp only [finalV, p2]; simp [hCcGt]
          have hShP : tPost.shape = [1, cDims.c, cDims.h, cDims.w] := by
            change [1, 1, ch, wc] = [1, cc, hc, wc]; rw [hCcEq1, hChEqHc]
          refine ⟨tPost, hShP, hFv ▸ hEnvC_v2, fun c0 r0 col0 => ?_⟩
          have hc0 : c0.val = 0 := by have := c0.isLt; omega
          have hFlat : flatIdx4D cDims c0.val r0.val col0.val = r0.val * wc + col0.val := by
            unfold flatIdx4D; rw [hc0]; change 0 * (cDims.h * wc) + r0.val * wc + col0.val = r0.val * wc + col0.val; omega
          have hIdxEq : flatIdx4D cDims c0.val r0.val col0.val =
              flatIdx4D postTrD 0 r0.val col0.val := by
            unfold flatIdx4D; dsimp only [postTrD]; rw [hc0]; change 0 * (cDims.h * wc) + r0.val * wc + col0.val = 0 * (ch * wc) + r0.val * wc + col0.val; omega
          dsimp only [tensorValToTensor]
          calc tPost.data ⟨flatIdx4D cDims c0.val r0.val col0.val, _⟩
              = tPost.data ⟨flatIdx4D postTrD 0 r0.val col0.val, _⟩ := by congr 1; exact Fin.ext hIdxEq
            _ = words.getD (r0.val * wc + col0.val) 0x0000 :=
                tensorToTensorVal_data_flatIdx4D postTrD _ ⟨0, Nat.zero_lt_one⟩ ⟨r0.val, by dsimp only [postTrD]; rw [hChEqHc]; exact r0.isLt⟩ col0
            _ = words.getD (flatIdx4D cDims c0.val r0.val col0.val) 0x0000 := by rw [hFlat]
      refine ⟨envC, Nat.le_of_lt hNid0LtNid2,
        Nat.le_trans hBaseLe (Nat.le_trans (Nat.le_of_lt hNid0LtV2) hFinalVGe),
        hFinalVLt, hAgreeLt, hEnvC_finalV, ?_⟩
      intro cn hcn
      simp only [List.mem_append, List.mem_singleton] at hcn
      rcases hcn with ((rfl | hRs1) | rfl) | hRs2
      · -- convNd
        refine ⟨?_, hBaseLe, hNid0LtNid2, fun v hv => by
          simp only [DagAneNode.inIds, List.mem_singleton] at hv; subst hv
          exact ⟨hAncLo, Nat.lt_trans hAncLt hNid0LtNid2⟩⟩
        refine ⟨some packed, rfl, tAnc, t0, hAncSh, rfl, hEnvC_anc, hEnvC_v0, fun i r0 col0 => ?_⟩
        have hr0 : r0.val = 0 := Nat.lt_one_iff.mp r0.isLt
        have hcol0 : col0.val = 0 := Nat.lt_one_iff.mp col0.isLt
        change t0.data _ = _
        rw [tensorToTensorVal_data_flatIdx4D flatD _ i r0 col0]
        simp only [Bool.false_eq_true, ↓reduceIte, ConvActDesc.eval]
        rw [hr0, hcol0, evalNeConvPixel_zeroWeights _ _ _ i.val (replicate_getD_zero total _)]
        exact (hPackedQ15 i.val i.isLt).symm
      · -- rs1Nodes
        split at hRs1
        · rename_i hChGt
          have hChGt' : ch > 1 := hChGt
          simp only [List.mem_singleton] at hRs1; subst hRs1
          have hV2Eq : v2 = nid0 + 2 := by dsimp only [v2, nid1, p1]; simp [hChGt']
          have hEnvC_pre : envC (nid0 + 1) = some tPre := by
            have hA : envA (nid0 + 1) = some tPre := by dsimp only [envA]; simp [hChGt', Env.set]
            have hB : envB (nid0 + 1) = envA (nid0 + 1) := by
              unfold envB Env.set; rw [hV2Eq]; simp [beq_false_of_ne (Nat.ne_of_lt (Nat.lt_succ_self (nid0 + 1)))]
            dsimp only [envC]; split
            · unfold Env.set; rw [hV2Eq]; simp [beq_false_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self (nid0 + 1)))), hB, hA]
            · rw [hB, hA]
          have h1LtNid2 : nid0 + 1 < nid2 :=
            Nat.lt_trans (hV2Eq ▸ Nat.lt_succ_self (nid0 + 1)) hV2LtNid2
          refine ⟨?_, Nat.le_trans hBaseLe (Nat.le_succ nid0), h1LtNid2,
            fun v hv => by simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]; exact ⟨hBaseLe, hNid0LtNid2⟩⟩
          refine ⟨⟨hTotPos, Nat.zero_lt_one, Nat.zero_lt_one⟩,
            by dsimp only [flatD, preTrD, total]; rw [Nat.mul_one, Nat.mul_one, Nat.mul_one, Nat.mul_comm],
            t0, tPre, rfl, rfl, hEnvC_v0, hEnvC_pre, fun wIdx chIdx col0 => ?_⟩
          have hcol0 : col0.val = 0 := Nat.lt_one_iff.mp col0.isLt
          change tPre.data _ = _
          rw [tensorToTensorVal_data_flatIdx4D preTrD _ wIdx chIdx col0]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_one, Nat.div_one, hcol0, Nat.add_zero]
          have hFlatIdxLt : wIdx.val * ch + chIdx.val < total := by
            have h1 : (wIdx.val + 1) * ch ≤ wc * ch := Nat.mul_le_mul_right ch wIdx.isLt
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm wc ch] at h1
            have hciLt : chIdx.val < ch := chIdx.isLt
            change wIdx.val * ch + chIdx.val < ch * wc; omega
          have hGet0 := tensorToTensorVal_data_flatIdx4D flatD (fun i _ _ => packed.getD i.val 0x0000)
            ⟨wIdx.val * ch + chIdx.val, hFlatIdxLt⟩ ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
          calc words.getD (chIdx.val * wc + wIdx.val) 0x0000
              = packed.getD (wIdx.val * ch + chIdx.val) 0x0000 := (packMatConstWords_getD wIdx.isLt chIdx.isLt).symm
            _ = t0.data ⟨flatIdx4D flatD (wIdx.val * ch + chIdx.val) 0 0, _⟩ := hGet0.symm
            _ = t0.data _ := by congr 1; apply Fin.ext; simp [flatIdx4D, flatD, Nat.mod_one, ch, cc, hc]
        · cases hRs1
      · -- trNd
        obtain ⟨tCur, hCurSh, hEnvCur, hCurVal⟩ := hEnvC_curV1
        refine ⟨?_, Nat.le_trans hBaseLe (Nat.le_of_lt hNid0LtV2), hV2LtNid2, fun v hv => by
          simp only [DagAneNode.inIds, List.mem_singleton] at hv; subst hv
          exact ⟨Nat.le_trans hBaseLe hCurV1Ge, Nat.lt_trans hCurV1Lt hV2LtNid2⟩⟩
        refine ⟨tCur, tPost, hCurSh, rfl, hEnvCur, hEnvC_v2, fun c0 chIdx wIdx => ?_⟩
        have hc0 : c0.val = 0 := Nat.lt_one_iff.mp c0.isLt
        change tPost.data _ = _
        rw [tensorToTensorVal_data_flatIdx4D postTrD _ c0 chIdx wIdx]
        have htr1 : transposeReadCoord #[0, 3, 2, 1] c0.val chIdx.val wIdx.val 1 = wIdx.val := rfl
        have htr2 : transposeReadCoord #[0, 3, 2, 1] c0.val chIdx.val wIdx.val 2 = chIdx.val := rfl
        have htr3 : transposeReadCoord #[0, 3, 2, 1] c0.val chIdx.val wIdx.val 3 = c0.val := rfl
        have hBnd : wIdx.val < cDims.w ∧ chIdx.val < cDims.c * cDims.h ∧ c0.val < 1 :=
          ⟨wIdx.isLt, chIdx.isLt, c0.isLt⟩
        simp only [htr1, htr2, htr3]
        rw [dite_eq_left_of_eq_true (eq_true hBnd)]
        exact (hCurVal wIdx chIdx c0).symm
      · -- rs2Nodes
        split at hRs2
        · rename_i hCcGt
          have hCcGt' : cc > 1 := hCcGt
          simp only [List.mem_singleton] at hRs2; subst hRs2
          have hEnvC_fin : envC (v2 + 1) = some tFinal := by
            dsimp only [envC]; simp [hCcGt', Env.set]
          have hNid2Eq : nid2 = v2 + 2 := by dsimp only [nid2, p2]; simp [hCcGt']
          refine ⟨?_, Nat.le_trans hBaseLe (Nat.le_trans (Nat.le_of_lt hNid0LtV2) (Nat.le_succ v2)),
            by change v2 + 1 < nid2; rw [hNid2Eq]; exact Nat.lt_succ_self (v2 + 1),
            fun v hv => by simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                           exact ⟨Nat.le_trans hBaseLe (Nat.le_of_lt hNid0LtV2), hV2LtNid2⟩⟩
          refine ⟨⟨Nat.zero_lt_one, hChPos, hwPos⟩,
            by dsimp only [postTrD, ch, cc, hc, wc]; rw [Nat.one_mul],
            tPost, tFinal, rfl, rfl, hEnvC_v2, hEnvC_fin, fun c0 r0 col0 => ?_⟩
          change tFinal.data _ = _
          rw [tensorToTensorVal_data_flatIdx4D cDims _ c0 r0 col0]
          simp only [Bool.false_eq_true, ↓reduceIte]
          let flat := (c0.val * cDims.h + r0.val) * cDims.w + col0.val
          have hFlatEq : flatIdx4D cDims c0.val r0.val col0.val = flat := by
            unfold flatIdx4D; dsimp only [flat]; rw [Nat.add_mul, Nat.mul_assoc]
          have hFlatLt : flat < ch * wc := by
            have := flatIdx4D_lt cDims c0 r0 col0
            rw [shapeProd_dimsToShape4D, hFlatEq, ← Nat.mul_assoc] at this
            exact this
          have hDiv1 : flat / (ch * wc) = 0 := Nat.div_eq_of_lt hFlatLt
          have hMod1 : flat % (ch * wc) = flat := Nat.mod_eq_of_lt hFlatLt
          have hDiv2 : flat / wc = c0.val * hc + r0.val := by
            dsimp only [flat, hc, wc]
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hwPos, Nat.div_eq_of_lt col0.isLt, Nat.zero_add]
          have hMod2 : flat % wc = col0.val := by
            dsimp only [flat, wc]
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt col0.isLt]
          have hResEq : (c0.val * hc + r0.val) * wc + col0.val = flatIdx4D cDims c0.val r0.val col0.val := by
            rw [hFlatEq]
          rw [← hResEq]
          change words.getD ((c0.val * hc + r0.val) * wc + col0.val) 0x0000 = tPost.data _
          have hIdxP : flatIdx4D postTrD (flat / (ch * wc)) (flat % (ch * wc) / wc) (flat % (ch * wc) % wc) =
              flatIdx4D postTrD 0 (c0.val * hc + r0.val) col0.val := by
            rw [hDiv1, hMod1, hDiv2, hMod2]
          have hRowLt : c0.val * hc + r0.val < ch := by
            have h1 : (c0.val + 1) * hc ≤ cc * hc := Nat.mul_le_mul_right hc c0.isLt
            rw [Nat.add_mul, Nat.one_mul] at h1
            have hrLt : r0.val < hc := r0.isLt
            change c0.val * hc + r0.val < cc * hc; omega
          calc words.getD ((c0.val * hc + r0.val) * wc + col0.val) 0x0000
              = tPost.data ⟨flatIdx4D postTrD 0 (c0.val * hc + r0.val) col0.val, _⟩ :=
                (tensorToTensorVal_data_flatIdx4D postTrD (fun _ chIdx wIdx => words.getD (chIdx.val * wc + wIdx.val) 0x0000)
                  ⟨0, Nat.zero_lt_one⟩ ⟨c0.val * hc + r0.val, hRowLt⟩ ⟨col0.val, col0.isLt⟩).symm
            _ = tPost.data _ := by congr 1; exact Fin.ext hIdxP.symm
        · cases hRs2

private theorem extractConstWChunk_size (cDims : TensorDims) (words : Array UInt16) (w0 cw : Nat) :
    (extractConstWChunk cDims words w0 cw).size = cDims.c * (cDims.h * cw) := by
  unfold extractConstWChunk
  simp [Nat.mul_assoc]

private theorem extractConstWChunk_getD {cDims : TensorDims} {words : Array UInt16}
    {w0 cw : Nat} (ch : Fin cDims.c) (r : Fin cDims.h) (col : Fin cw) :
    (extractConstWChunk cDims words w0 cw).getD
        (flatIdx4D { cDims with w := cw } ch.val r.val col.val) 0x0000 =
      words.getD (flatIdx4D cDims ch.val r.val (w0 + col.val)) 0x0000 := by
  have hcwPos : 0 < cw := Nat.lt_of_le_of_lt (Nat.zero_le _) col.isLt
  have hFlatEq : flatIdx4D { cDims with w := cw } ch.val r.val col.val =
      (ch.val * cDims.h + r.val) * cw + col.val := by
    unfold flatIdx4D; dsimp only; rw [Nat.add_mul, Nat.mul_assoc]
  have hlt : flatIdx4D { cDims with w := cw } ch.val r.val col.val < cDims.c * cDims.h * cw := by
    have h1 := flatIdx4D_lt { cDims with w := cw } ch r col
    rw [shapeProd_dimsToShape4D] at h1
    dsimp only at h1
    rwa [Nat.mul_assoc]
  have hDiv : flatIdx4D { cDims with w := cw } ch.val r.val col.val / cw = ch.val * cDims.h + r.val := by
    rw [hFlatEq, Nat.add_comm, Nat.add_mul_div_right _ _ hcwPos, Nat.div_eq_of_lt col.isLt, Nat.zero_add]
  have hMod : flatIdx4D { cDims with w := cw } ch.val r.val col.val % cw = col.val := by
    rw [hFlatEq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt col.isLt]
  have hIdxEq : (ch.val * cDims.h + r.val) * cDims.w + w0 + col.val =
      flatIdx4D cDims ch.val r.val (w0 + col.val) := by
    unfold flatIdx4D; rw [Nat.add_mul, Nat.mul_assoc]; omega
  rw [Array.getD_eq_getD_getElem?]
  unfold extractConstWChunk
  rw [Array.getElem?_ofFn, dite_eq_left_of_eq_true (eq_true hlt), Option.getD_some, hDiv, hMod]
  dsimp only
  rw [hIdxEq]

private theorem q15BiasRoundtripOk_extractConstWChunk {cDims : TensorDims} {words : Array UInt16}
    {w0 cw : Nat} (hcwPos : 0 < cw) (hBound : w0 + cw ≤ cDims.w)
    (hSz : words.size = cDims.c * (cDims.h * cDims.w))
    (hQ15 : q15BiasRoundtripOk words = true) :
    q15BiasRoundtripOk (extractConstWChunk cDims words w0 cw) = true := by
  unfold q15BiasRoundtripOk
  rw [Array.all_eq_true]
  intro i hi
  have hi' : i < cDims.c * cDims.h * cw := by simpa [extractConstWChunk] using hi
  have hChLt : i / cw < cDims.c * cDims.h := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hWiLt : i % cw < cw := Nat.mod_lt _ hcwPos
  have hSrcLt : (i / cw) * cDims.w + w0 + i % cw < words.size := by
    rw [hSz, ← Nat.mul_assoc]
    have h1 : (i / cw + 1) * cDims.w ≤ (cDims.c * cDims.h) * cDims.w := Nat.mul_le_mul_right _ hChLt
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  simp only [extractConstWChunk, Array.getElem_ofFn, beq_iff_eq]
  exact q15BiasRoundtripOk_getD hQ15 hSrcLt

private theorem ceilDiv128_lt {w ci : Nat} (h : ci < ceilDiv w 128) : ci * 128 < w := by
  unfold ceilDiv at h
  simp only [show ((128 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte] at h
  have h1 : (ci + 1) * 128 ≤ (w + 128 - 1) / 128 * 128 := Nat.mul_le_mul_right 128 h
  have hdm := Nat.div_add_mod (w + 128 - 1) 128
  rw [Nat.mul_comm 128] at hdm
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

private theorem ceilDiv128_ge (w : Nat) : w ≤ ceilDiv w 128 * 128 := by
  unfold ceilDiv
  simp only [show ((128 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  have hdm := Nat.div_add_mod (w + 128 - 1) 128
  have hmod : (w + 128 - 1) % 128 < 128 := Nat.mod_lt _ (by omega)
  rw [Nat.mul_comm 128] at hdm
  omega

private theorem buildWideConstChunks_satisfies
    {synthBase : ValueId} {ancVid : ValueId}
    {cDims : TensorDims} {words : Array UInt16}
    (hAncLo : synthBase ≤ ancVid)
    (hPos : 0 < cDims.c ∧ 0 < cDims.h ∧ 0 < cDims.w)
    (hSz : words.size = cDims.c * (cDims.h * cDims.w))
    (hQ15 : q15BiasRoundtripOk words = true) :
    ∀ (rem ci : Nat) (nid0 : ValueId) (cEnvExt : Env UInt16),
      synthBase ≤ nid0 →
      ancVid < nid0 →
      (∃ tAnc, cEnvExt ancVid = some tAnc ∧ tAnc.shape = [1, 1, 1, 1]) →
      ci + rem = ceilDiv cDims.w 128 →
      let (nodes, ids, dims, nid1) := buildWideConstChunks ancVid cDims words ci rem nid0
      ∃ (cEnvExt' : Env UInt16) (ts : List ((d : TensorDims) × Tensor UInt16 d)),
        nid0 ≤ nid1 ∧
        (∀ v < nid0, cEnvExt' v = cEnvExt v) ∧
        CoreConcatInputs cEnvExt' ids dims ts ∧
        (∀ v ∈ ids, synthBase ≤ v ∧ v < nid1) ∧
        (∀ (ch : Fin cDims.c) (r : Fin cDims.h) (col : Fin cDims.w),
          ci * 128 ≤ col.val →
          evalHwConcatPixel 3 cDims ts ch r col (col.val - ci * 128) =
            words.getD (flatIdx4D cDims ch.val r.val col.val) 0x0000) ∧
        (∀ cn ∈ nodes,
          CoreNodeSatisfied cEnvExt' cn ∧
          synthBase ≤ cn.outId ∧ cn.outId < nid1 ∧
          ∀ v ∈ cn.inIds, synthBase ≤ v ∧ v < nid1)
  | 0, ci, nid0, cEnvExt, _, _, _, hSum => by
    have hGe : cDims.w ≤ ci * 128 := by
      have : ci = ceilDiv cDims.w 128 := by omega
      rw [this]; exact ceilDiv128_ge cDims.w
    exact ⟨cEnvExt, [], Nat.le_refl _, fun _ _ => rfl, trivial, (fun _ hm => by cases hm),
      (fun _ _ col hcol => by omega), (fun _ hm => by cases hm)⟩
  | rem + 1, ci, nid0, cEnvExt, hBaseLe, hAncLt, hAncEnv, hSum => by
    unfold buildWideConstChunks
    dsimp only
    let w0 := ci * 128
    let cw := min 128 (cDims.w - w0)
    let chunkD : TensorDims := { cDims with w := cw }
    let subWords := extractConstWChunk cDims words w0 cw
    have hw0Lt : w0 < cDims.w := ceilDiv128_lt (by omega)
    have hcwPos : 0 < cw := by dsimp only [cw]; omega
    have hBound : w0 + cw ≤ cDims.w := by dsimp only [cw]; omega
    have hSubSz : subWords.size = chunkD.c * (chunkD.h * chunkD.w) := extractConstWChunk_size cDims words w0 cw
    have hSubQ15 : q15BiasRoundtripOk subWords = true :=
      q15BiasRoundtripOk_extractConstWChunk hcwPos hBound hSz hQ15
    have hCh := buildMaterializeConstDagNodes_satisfies (synthBase := synthBase) (nid0 := nid0)
      (ancVid := ancVid) (cDims := chunkD) (words := subWords) (cEnvExt := cEnvExt)
      hBaseLe hAncLo hAncLt hAncEnv ⟨hPos.1, hPos.2.1, hcwPos⟩ hSubSz hSubQ15
    rcases hCh with ⟨cEnv1, hNid1Ge, hCvLo, hCvLt, hAgree1, ⟨tCh, hChSh, hChEnv, hChData⟩, hChNodes⟩
    let chRes := buildMaterializeConstDagNodes ancVid chunkD subWords nid0
    let chunkNodes := chRes.1
    let cv := chRes.2.1
    let nid1 := chRes.2.2
    have hAncEnv1 : ∃ tAnc, cEnv1 ancVid = some tAnc ∧ tAnc.shape = [1, 1, 1, 1] := by
      rcases hAncEnv with ⟨tAnc, h1, h2⟩
      exact ⟨tAnc, by rw [hAgree1 ancVid hAncLt]; exact h1, h2⟩
    have hRest := buildWideConstChunks_satisfies hAncLo hPos hSz hQ15 rem (ci + 1) nid1 cEnv1
      (Nat.le_trans hBaseLe hNid1Ge) (Nat.lt_of_lt_of_le hAncLt hNid1Ge) hAncEnv1 (by omega)
    rcases hRest with ⟨cEnv2, tsRest, hNid2Ge, hAgree2, hCciRest, hIdsRest, hPixRest, hRestNodes⟩
    have hAgree12 : ∀ v < nid0, cEnv2 v = cEnvExt v := fun v hv =>
      (hAgree2 v (Nat.lt_of_lt_of_le hv hNid1Ge)).trans (hAgree1 v hv)
    refine ⟨cEnv2, ⟨chunkD, tensorValToTensor chunkD tCh hChSh⟩ :: tsRest,
      Nat.le_trans hNid1Ge hNid2Ge, hAgree12,
      ⟨rfl, ⟨tCh, hChSh, (hAgree2 cv hCvLt).trans hChEnv, fun _ _ _ => rfl⟩, hCciRest⟩,
      ?_, ?_, ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact ⟨hCvLo, Nat.lt_of_lt_of_le hCvLt hNid2Ge⟩
      · exact hIdsRest v hv'
    · intro ch r col hColGe
      unfold evalHwConcatPixel
      simp only [show ((3 : Nat) = 2) = False by decide, ↓reduceIte]
      by_cases hlt : col.val - ci * 128 < cw
      · have hc : col.val - ci * 128 < chunkD.w ∧ chunkD.c = cDims.c ∧ chunkD.h = cDims.h := ⟨hlt, rfl, rfl⟩
        rw [dite_eq_left_of_eq_true (eq_true hc)]
        rw [hChData ch r ⟨col.val - ci * 128, hlt⟩, extractConstWChunk_getD]
        have hAddSub : w0 + (col.val - ci * 128) = col.val := by dsimp only [w0]; omega
        rw [hAddSub]
      · have hc : ¬(col.val - ci * 128 < chunkD.w ∧ chunkD.c = cDims.c ∧ chunkD.h = cDims.h) := fun h => hlt h.1
        rw [dite_eq_right_of_eq_false (eq_false hc)]
        have hCw128 : cw = 128 := by dsimp only [cw, w0] at hlt ⊢; omega
        have hColNext : (ci + 1) * 128 ≤ col.val := by rw [Nat.add_mul, Nat.one_mul]; omega
        have hSubEq : col.val - ci * 128 - chunkD.w = col.val - (ci + 1) * 128 := by
          change col.val - ci * 128 - cw = _; rw [hCw128, Nat.add_mul, Nat.one_mul]; omega
        rw [hSubEq]
        exact hPixRest ch r col hColNext
    · intro cn hcn
      rcases List.mem_append.mp hcn with h1 | h2
      · obtain ⟨hSat1, hOutLo1, hOutLt1, hIn1⟩ := hChNodes cn h1
        exact ⟨coreNodeSatisfied_of_agree hSat1 (hAgree2 cn.outId hOutLt1)
            (fun v hv => hAgree2 v (hIn1 v hv).2),
          hOutLo1, Nat.lt_of_lt_of_le hOutLt1 hNid2Ge,
          fun v hv => ⟨(hIn1 v hv).1, Nat.lt_of_lt_of_le (hIn1 v hv).2 hNid2Ge⟩⟩
      · exact hRestNodes cn h2

/-- Pure soundness of `buildMaterializeConst4DDagNodes` for ANY positive width `cDims.w ≥ 1`
    (single chunk for `W ≤ 128`, or `ceilDiv W 128` chunks + W-axis `.hwConcat` for `W > 128`). -/
theorem buildMaterializeConst4DDagNodes_satisfies
    {synthBase nid0 : ValueId} {ancVid : ValueId}
    {cDims : TensorDims} {words : Array UInt16} {cEnvExt : Env UInt16}
    (hBaseLe : synthBase ≤ nid0)
    (hAncLo : synthBase ≤ ancVid) (hAncLt : ancVid < nid0)
    (hAncEnv : ∃ tAnc, cEnvExt ancVid = some tAnc ∧ tAnc.shape = [1, 1, 1, 1])
    (hPos : 0 < cDims.c ∧ 0 < cDims.h ∧ 0 < cDims.w)
    (hSz : words.size = cDims.c * (cDims.h * cDims.w))
    (hQ15 : q15BiasRoundtripOk words = true) :
    let (nodes, matVid, nid1) := buildMaterializeConst4DDagNodes ancVid cDims words nid0
    ∃ cEnvExt' : Env UInt16,
      nid0 ≤ nid1 ∧
      synthBase ≤ matVid ∧ matVid < nid1 ∧
      (∀ v < nid0, cEnvExt' v = cEnvExt v) ∧
      (∃ (tMat : TensorVal UInt16) (hsh : tMat.shape = [1, cDims.c, cDims.h, cDims.w]),
        cEnvExt' matVid = some tMat ∧
        ∀ (ch : Fin cDims.c) (r : Fin cDims.h) (col : Fin cDims.w),
          tensorValToTensor cDims tMat hsh ch r col =
            words.getD (flatIdx4D cDims ch.val r.val col.val) 0x0000) ∧
      (∀ cn ∈ nodes,
        CoreNodeSatisfied cEnvExt' cn ∧
        synthBase ≤ cn.outId ∧ cn.outId < nid1 ∧
        ∀ v ∈ cn.inIds, synthBase ≤ v ∧ v < nid1) := by
  unfold buildMaterializeConst4DDagNodes
  by_cases hLe : cDims.w ≤ 128
  · simp only [hLe, ↓reduceIte]
    exact buildMaterializeConstDagNodes_satisfies hBaseLe hAncLo hAncLt hAncEnv hPos hSz hQ15
  · simp only [hLe, ↓reduceIte]
    have hChunks := buildWideConstChunks_satisfies hAncLo hPos hSz hQ15
      (ceilDiv cDims.w 128) 0 nid0 cEnvExt hBaseLe hAncLt hAncEnv (by omega)
    rcases hChunks with ⟨cEnv1, ts, hNid1Ge, hAgree1, hCci, hIds, hPix, hChNodes⟩
    let res := buildWideConstChunks ancVid cDims words 0 (ceilDiv cDims.w 128) nid0
    let chunkNodes := res.1
    let chunkIds := res.2.1
    let chunkDims := res.2.2.1
    let nid1 := res.2.2.2
    let tMat : TensorVal UInt16 := tensorToTensorVal cDims
      (fun ch r col => words.getD (flatIdx4D cDims ch.val r.val col.val) 0x0000)
    have hTMatSh : tMat.shape = [1, cDims.c, cDims.h, cDims.w] := rfl
    let cEnv2 := Env.set cEnv1 nid1 tMat
    have hAgree2 : ∀ v < nid1, cEnv2 v = cEnv1 v := fun v hv => by
      unfold cEnv2 Env.set; simp [beq_false_of_ne (Nat.ne_of_lt hv)]
    refine ⟨cEnv2, Nat.le_trans hNid1Ge (Nat.le_succ _), Nat.le_trans hBaseLe hNid1Ge, Nat.lt_succ_self _,
      fun v hv => (hAgree2 v (Nat.lt_of_lt_of_le hv hNid1Ge)).trans (hAgree1 v hv),
      ⟨tMat, hTMatSh, by simp [cEnv2, Env.set, nid1, res], fun ch r col => by
        exact tensorToTensorVal_data_flatIdx4D cDims _ ch r col⟩,
      ?_⟩
    intro cn hcn
    rcases List.mem_append.mp hcn with h1 | h2
    · obtain ⟨hSat1, hOutLo1, hOutLt1, hIn1⟩ := hChNodes cn h1
      exact ⟨coreNodeSatisfied_of_agree hSat1 (hAgree2 cn.outId hOutLt1)
          (fun v hv => hAgree2 v (hIn1 v hv).2),
        hOutLo1, Nat.lt_succ_of_lt hOutLt1,
        fun v hv => ⟨(hIn1 v hv).1, Nat.lt_succ_of_lt (hIn1 v hv).2⟩⟩
    · simp only [List.mem_singleton] at h2; subst h2
      refine ⟨?_, Nat.le_trans hBaseLe hNid1Ge, Nat.lt_succ_self _,
        fun v hv => ⟨(hIds v hv).1, Nat.lt_succ_of_lt (hIds v hv).2⟩⟩
      refine ⟨tMat, hTMatSh, ts, by simp [cEnv2, Env.set, nid1, res],
        coreConcatInputs_of_agree hCci (fun v hv => hAgree2 v (hIds v hv).2),
        fun ch r col => ?_⟩
      simp only [show ((3 : Nat) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      have hVal : tensorValToTensor cDims tMat hTMatSh ch r col =
          words.getD (flatIdx4D cDims ch.val r.val col.val) 0x0000 :=
        tensorToTensorVal_data_flatIdx4D cDims _ ch r col
      rw [hVal]
      have hP := hPix ch r col (by omega)
      simpa using hP.symm

-- ============================================================================
-- 5. Step Soundness for Constant-Operand `CoreOp.elemBinary` (`extractCoreConstBinary_step`)
-- ============================================================================

private theorem uniformFiniteF16_spec {words : Array UInt16} {scBits : UInt16}
    (h : uniformFiniteF16? words = some scBits) :
    f16IsFinite scBits = true ∧
    ∀ i < words.size, canonicalZeroF16 (words.getD i 0x0000) = scBits := by
  unfold uniformFiniteF16? at h
  split at h
  · dsimp only at h
    split at h
    · rename_i hcond
      cases h
      simp only [Bool.and_eq_true] at hcond
      refine ⟨hcond.1, fun i hi => ?_⟩
      have ha := Array.all_eq_true.mp hcond.2 i hi
      simp only [beq_iff_eq] at ha
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
      exact ha
    · cases h
  · cases h

private theorem bget_same_dims {d : TensorDims} (t : Tensor UInt16 d) (hb : BcastValid d d)
    (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    t.bget hb ch r col = t ch r col := by
  unfold Tensor.bget Machine.bcastIdx
  have h1 : (if d.c == 1 then 0 else ch.val) = ch.val := by
    split
    · rename_i hc; have := beq_iff_eq.mp hc; have := ch.isLt; omega
    · rfl
  have h2 : (if d.h == 1 then 0 else r.val) = r.val := by
    split
    · rename_i hr; have := beq_iff_eq.mp hr; have := r.isLt; omega
    · rfl
  have h3 : (if d.w == 1 then 0 else col.val) = col.val := by
    split
    · rename_i hw; have := beq_iff_eq.mp hw; have := col.isLt; omega
    · rfl
  congr 1 <;> (apply Fin.ext; dsimp only; assumption)

theorem extractCoreConstBinary_step
    {synthBase nextSynthId nextSynthId' : ValueId}
    {sEnv : List (ValueId × TensorDims)} {constEnv : CoreConstEnv}
    {mat mat' : CoreMatState}
    {bop : ElemBinaryOp} {outId xId cId : ValueId}
    {outDims xDims : TensorDims} {cSh : List Nat} {cWords : Array UInt16}
    {constOnLeft : Bool} {outTy : TensorType}
    {cNodes1 : List DagAneNode}
    {cEnv cEnvExt : Env UInt16}
    {txVal tcVal tyVal : TensorVal UInt16}
    (hBaseLe : synthBase ≤ nextSynthId)
    (hOutLt : outId < synthBase)
    (hFreshS : lookupShape sEnv outId = none)
    (hXSh : lookupShape sEnv xId = some xDims)
    (hCLu : lookupCoreConst constEnv cId = some (cSh, cWords))
    (hShapeLt : ∀ p ∈ sEnv, p.1 < synthBase)
    (hall : ∀ p ∈ sEnv, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w)
    (htyped : CoreEnvTyped sEnv cEnv)
    (_hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hOutDims : parseDims4D? outTy.shape = some outDims)
    (hFp16 : outTy.dtype = .fp16)
    (hTxEnv : cEnv xId = some txVal) (hTxSh : txVal.shape = [1, xDims.c, xDims.h, xDims.w])
    (_hTcEnv : cEnv cId = some tcVal) (hTcSh : tcVal.shape = cSh)
    (hTcData : ∀ idx : Fin (shapeProd tcVal.shape), tcVal.data idx = cWords.getD idx.val 0x0000)
    (hTySh : tyVal.shape = [1, outDims.c, outDims.h, outDims.w])
    (hExtAgree : ∀ v < synthBase, cEnvExt v = cEnv v)
    (hPresS : ∀ v d, lookupShape sEnv v = some d → Env.set cEnv outId tyVal v = cEnv v)
    (hPresShape : ∀ v d, lookupShape sEnv v = some d → lookupShape ((outId, outDims) :: sEnv) v = some d)
    (hMatValid : CoreMatStateValid synthBase nextSynthId sEnv constEnv cEnvExt mat)
    (hExt : extractCoreConstBinary? bop outId outDims xId xDims cId cSh cWords constOnLeft mat nextSynthId =
      some (cNodes1, mat', nextSynthId'))
    (hEval : evalCoreBinaryVal bop (if constOnLeft then tcVal else txVal)
      (if constOnLeft then txVal else tcVal) outTy = some [tyVal]) :
    ∃ cEnvExt' : Env UInt16,
      nextSynthId ≤ nextSynthId' ∧
      (∀ v < synthBase, cEnvExt' v = Env.set cEnv outId tyVal v) ∧
      (∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v) ∧
      CoreMatStateValid synthBase nextSynthId' ((outId, outDims) :: sEnv) constEnv cEnvExt' mat' ∧
      (∀ cn ∈ cNodes1,
        CoreNodeSatisfied cEnvExt' cn ∧
        cn.outId < nextSynthId' ∧
        (cn.outId < synthBase → (lookupShape ((outId, outDims) :: sEnv) cn.outId).isSome = true) ∧
        (∀ v ∈ cn.inIds, v < nextSynthId' ∧
          (v < synthBase → (lookupShape ((outId, outDims) :: sEnv) v).isSome = true))) := by
  have hBneFp16 : (outTy.dtype != .fp16) = false := by rw [hFp16]; rfl
  have hXLt : xId < synthBase := by
    obtain ⟨p, hp, hpid⟩ := lookupShape_mem_id hXSh; rw [← hpid]; exact hShapeLt p hp
  have hXPos := lookupShape_pos hall hXSh
  have hAlignX : rightAlignTo4D? txVal.shape = some xDims := by
    rw [hTxSh]; unfold rightAlignTo4D?
    have hc : (xDims.c > 0 && xDims.h > 0 && xDims.w > 0) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hXPos.1, hXPos.2.1⟩, hXPos.2.2⟩
    simp only [hc, ↓reduceIte]
  unfold extractCoreConstBinary? at hExt
  cases hAlignC : rightAlignTo4D? cSh with
  | none => simp [hAlignC] at hExt
  | some cDims =>
    simp only [hAlignC] at hExt
    have hCPos := rightAlignTo4D_pos hAlignC
    have hCProd : shapeProd tcVal.shape = cDims.c * (cDims.h * cDims.w) := by
      rw [hTcSh]; exact shapeProd_of_rightAlignTo4D hAlignC
    have hXProd : shapeProd txVal.shape = xDims.c * (xDims.h * xDims.w) := by
      rw [hTxSh]; exact shapeProd_dimsToShape4D xDims
    let lhsDims := if constOnLeft then cDims else xDims
    let rhsDims := if constOnLeft then xDims else cDims
    by_cases hBad : (cWords.size != cDims.c * (cDims.h * cDims.w) ||
        !bcastCompatible (if constOnLeft then cDims else xDims) (if constOnLeft then xDims else cDims) outDims) = true
    · simp only [hBad, ↓reduceIte] at hExt; cases hExt
    · simp only [hBad, Bool.false_eq_true, ↓reduceIte] at hExt
      simp only [Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true', not_or] at hBad
      have hCWordsSz : cWords.size = cDims.c * (cDims.h * cDims.w) := Classical.byContradiction hBad.1
      have hBc : bcastCompatible lhsDims rhsDims outDims = true := by
        cases hb : bcastCompatible lhsDims rhsDims outDims
        · exact absurd hb hBad.2
        · rfl
      have hLhsPos : 0 < lhsDims.c ∧ 0 < lhsDims.h ∧ 0 < lhsDims.w := by
        cases constOnLeft <;> simpa [lhsDims] using ‹_›
      have hRhsPos : 0 < rhsDims.c ∧ 0 < rhsDims.h ∧ 0 < rhsDims.w := by
        cases constOnLeft <;> simpa [rhsDims] using ‹_›
      have ⟨hOutBcast, hBxL, hBxR⟩ := bcastCompatible_props hLhsPos hRhsPos hBc
      have hAlignedXEq : tensorValToTensorAligned xDims txVal hXProd = tensorValToTensor xDims txVal hTxSh := by
        funext ch r col; rfl
      have hAlignedCEq : ∀ (ch : Fin cDims.c) (r : Fin cDims.h) (col : Fin cDims.w),
          tensorValToTensorAligned cDims tcVal hCProd ch r col =
            cWords.getD (flatIdx4D cDims ch.val r.val col.val) 0x0000 := fun ch r col => by
        unfold tensorValToTensorAligned; exact hTcData _
      -- Unpack `hEval` cleanly for both `constOnLeft = false` and `constOnLeft = true`
      have hEvalUnpack :
          (∀ peBin, coreBinaryToPeBinOp? bop = some peBin →
            ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
              tensorValToTensor outDims tyVal hTySh ch r col =
                peF16Binary (peBinOpToMachine peBin)
                  (if hL : constOnLeft = true then
                      (tensorValToTensorAligned cDims tcVal hCProd).bget (by simpa [lhsDims, hL] using hBxL) ch r col
                    else
                      (tensorValToTensor xDims txVal hTxSh).bget (by have hF : constOnLeft = false := Bool.eq_false_iff.mpr hL; simpa [lhsDims, hF] using hBxL) ch r col)
                  (if hL : constOnLeft = true then
                      (tensorValToTensor xDims txVal hTxSh).bget (by simpa [rhsDims, hL] using hBxR) ch r col
                    else
                      (tensorValToTensorAligned cDims tcVal hCProd).bget (by have hF : constOnLeft = false := Bool.eq_false_iff.mpr hL; simpa [rhsDims, hF] using hBxR) ch r col)) ∧
          (coreBinaryToPeBinOp? bop = none →
            ∃ invAct, extractNeActOp? (.lut .inverse) = some invAct ∧
              ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
                tensorValToTensor outDims tyVal hTySh ch r col =
                  peF16Binary .mul
                    (if hL : constOnLeft = true then
                        (tensorValToTensorAligned cDims tcVal hCProd).bget (by simpa [lhsDims, hL] using hBxL) ch r col
                      else
                        (tensorValToTensor xDims txVal hTxSh).bget (by have hF : constOnLeft = false := Bool.eq_false_iff.mpr hL; simpa [lhsDims, hF] using hBxL) ch r col)
                    (invAct.eval (if hL : constOnLeft = true then
                        (tensorValToTensor xDims txVal hTxSh).bget (by simpa [rhsDims, hL] using hBxR) ch r col
                      else
                        (tensorValToTensorAligned cDims tcVal hCProd).bget (by have hF : constOnLeft = false := Bool.eq_false_iff.mpr hL; simpa [rhsDims, hF] using hBxR) ch r col))) := by
        have hAlignC' : rightAlignTo4D? tcVal.shape = some cDims := hTcSh ▸ hAlignC
        cases constOnLeft with
        | false =>
          dsimp only [lhsDims, rhsDims] at hOutBcast hBxL hBxR
          simp only [Bool.false_eq_true, ↓reduceIte, ↓reduceDIte] at hEval ⊢
          unfold evalCoreBinaryVal at hEval
          simp only [hBneFp16, Bool.false_eq_true, ↓reduceIte, hOutDims, hAlignX, hAlignC'] at hEval
          have hc : shapeProd txVal.shape = xDims.c * (xDims.h * xDims.w) ∧
              shapeProd tcVal.shape = cDims.c * (cDims.h * cDims.w) ∧
              outDims = bcastDims xDims cDims := ⟨hXProd, hCProd, hOutBcast⟩
          have hb : BcastValid xDims outDims ∧ BcastValid cDims outDims := ⟨hBxL, hBxR⟩
          rw [dite_eq_left_of_eq_true (h := eq_true hc), dite_eq_left_of_eq_true (h := eq_true hb)] at hEval
          constructor
          · intro peBin hbin ch r col
            simp only [hbin, Option.some.injEq, List.cons.injEq, and_true] at hEval
            subst hEval
            change (tensorToTensorVal outDims _).data ⟨flatIdx4D outDims ch.val r.val col.val, _⟩ = _
            rw [tensorToTensorVal_data_flatIdx4D, hAlignedXEq]
          · intro hnone
            simp only [hnone] at hEval
            cases hInv : extractNeActOp? (.lut .inverse) with
            | none => simp [hInv] at hEval
            | some invAct =>
              simp only [hInv, Option.some.injEq, List.cons.injEq, and_true] at hEval
              refine ⟨invAct, rfl, fun ch r col => ?_⟩
              subst hEval
              change (tensorToTensorVal outDims _).data ⟨flatIdx4D outDims ch.val r.val col.val, _⟩ = _
              rw [tensorToTensorVal_data_flatIdx4D, hAlignedXEq]
        | true =>
          dsimp only [lhsDims, rhsDims] at hOutBcast hBxL hBxR
          simp only [↓reduceIte, ↓reduceDIte] at hEval ⊢
          unfold evalCoreBinaryVal at hEval
          simp only [hBneFp16, Bool.false_eq_true, ↓reduceIte, hOutDims, hAlignX, hAlignC'] at hEval
          have hc : shapeProd tcVal.shape = cDims.c * (cDims.h * cDims.w) ∧
              shapeProd txVal.shape = xDims.c * (xDims.h * xDims.w) ∧
              outDims = bcastDims cDims xDims := ⟨hCProd, hXProd, hOutBcast⟩
          have hb : BcastValid cDims outDims ∧ BcastValid xDims outDims := ⟨hBxL, hBxR⟩
          rw [dite_eq_left_of_eq_true (h := eq_true hc), dite_eq_left_of_eq_true (h := eq_true hb)] at hEval
          constructor
          · intro peBin hbin ch r col
            simp only [hbin, Option.some.injEq, List.cons.injEq, and_true] at hEval
            subst hEval
            change (tensorToTensorVal outDims _).data ⟨flatIdx4D outDims ch.val r.val col.val, _⟩ = _
            rw [tensorToTensorVal_data_flatIdx4D, hAlignedXEq]
          · intro hnone
            simp only [hnone] at hEval
            cases hInv : extractNeActOp? (.lut .inverse) with
            | none => simp [hInv] at hEval
            | some invAct =>
              simp only [hInv, Option.some.injEq, List.cons.injEq, and_true] at hEval
              refine ⟨invAct, rfl, fun ch r col => ?_⟩
              subst hEval
              change (tensorToTensorVal outDims _).data ⟨flatIdx4D outDims ch.val r.val col.val, _⟩ = _
              rw [tensorToTensorVal_data_flatIdx4D, hAlignedXEq]
      -- Case-split on `unifSc?` (scalar/uniform PE chain vs materialized 4D constant)
      cases hUnif : (if outDims == xDims && (bop == .add || bop == .sub || bop == .mul || bop == .div) then
          uniformFiniteF16? cWords else none) with
      | some scBits =>
        simp only [hUnif] at hExt
        have hCondUnif : (outDims == xDims && (bop == .add || bop == .sub || bop == .mul || bop == .div)) = true ∧
            uniformFiniteF16? cWords = some scBits := by
          split at hUnif
          · rename_i hc; exact ⟨hc, hUnif⟩
          · cases hUnif
        have hDimEq : outDims = xDims := tensorDims_eq_of_beq (Bool.and_eq_true _ _ |>.mp hCondUnif.1).1
        have ⟨hScFin, hAllSc⟩ := uniformFiniteF16_spec hCondUnif.2
        have hCValCanon : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w)
            (hbc : BcastValid cDims outDims),
            canonicalZeroF16 ((tensorValToTensorAligned cDims tcVal hCProd).bget hbc ch r col) = scBits := by
          intro ch r col hbc
          unfold Tensor.bget
          rw [hAlignedCEq]
          apply hAllSc
          exact Nat.lt_of_lt_of_eq (flatIdx4D_lt cDims _ _ _) (by rw [shapeProd_dimsToShape4D]; omega)
        -- Helper for single-node unary PE chain outputs
        have finishChain1 : ∀ (dagOp : DagNodeOp),
            (∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
              tensorValToTensor outDims tyVal hTySh ch r col =
                evalDagUnaryOp dagOp (tensorValToTensor outDims txVal (hDimEq ▸ hTxSh) ch r col)) →
            ∃ cEnvExt' : Env UInt16,
              nextSynthId ≤ nextSynthId ∧
              (∀ v < synthBase, cEnvExt' v = Env.set cEnv outId tyVal v) ∧
              (∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v) ∧
              CoreMatStateValid synthBase nextSynthId ((outId, outDims) :: sEnv) constEnv cEnvExt' mat ∧
              (∀ cn ∈ [DagAneNode.unary xId outId outDims dagOp],
                CoreNodeSatisfied cEnvExt' cn ∧
                cn.outId < nextSynthId ∧
                (cn.outId < synthBase → (lookupShape ((outId, outDims) :: sEnv) cn.outId).isSome = true) ∧
                (∀ v ∈ cn.inIds, v < nextSynthId ∧
                  (v < synthBase → (lookupShape ((outId, outDims) :: sEnv) v).isSome = true))) := by
          intro dagOp hEq
          let env1 := Env.set cEnvExt outId tyVal
          have hAgree1 : ∀ v < synthBase, env1 v = Env.set cEnv outId tyVal v := fun v hv => by
            unfold env1 Env.set; by_cases heq : v == outId <;> simp [heq, hExtAgree v hv]
          have hPresSyn1 : ∀ v, synthBase ≤ v → v < nextSynthId → env1 v = cEnvExt v := fun v hlo _ => by
            unfold env1 Env.set; simp [beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hOutLt hlo))]
          refine ⟨env1, Nat.le_refl _, hAgree1, hPresSyn1,
            coreMatStateValid_mono (Nat.le_refl _) hPresShape (fun _ _ _ h => h) hPresSyn1 hMatValid,
            fun cn hcn => ?_⟩
          simp only [List.mem_singleton] at hcn; subst hcn
          refine ⟨?_, Nat.lt_of_lt_of_le hOutLt hBaseLe, fun _ => by simp [DagAneNode.outId, lookupShape],
            fun v hv => by
              simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
              exact ⟨Nat.lt_of_lt_of_le hXLt hBaseLe, fun _ => by rw [hPresShape xId xDims hXSh]; rfl⟩⟩
          refine ⟨txVal, tyVal, hDimEq ▸ hTxSh, hTySh, ?_, by simp [env1, Env.set], hEq⟩
          rw [hAgree1 xId hXLt, hPresS xId xDims hXSh]; exact hTxEnv
        cases bop with
        | add =>
          dsimp only at hExt
          by_cases hRtB : (f32ToF16 (f16ToF32Bits scBits) == scBits) = true
          · simp only [hRtB, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hExt
            rcases hExt with ⟨rfl, rfl, rfl⟩
            have hRt : f32ToF16 (f16ToF32Bits scBits) = scBits := beq_iff_eq.mp hRtB
            refine finishChain1 (.peChain none (some scBits) none) fun ch r col => ?_
            have hEv := hEvalUnpack.1 .add rfl ch r col
            rw [hEv, peF16Chain_scalarAdd_eq hScFin hRt]
            dsimp only [peBinOpToMachine]
            cases constOnLeft with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceDIte]
              have hC := hCValCanon ch r col (by simpa [rhsDims] using hBxR)
              subst hDimEq
              rw [bget_same_dims, ← hC, peF16Binary_add_canonicalZero_right]
            | true =>
              simp only [↓reduceDIte]
              have hC := hCValCanon ch r col (by simpa [lhsDims] using hBxL)
              subst hDimEq
              rw [bget_same_dims, ← hC, peF16Binary_add_canonicalZero_right, peF16Binary_add_comm]
          · simp [hRtB] at hExt
        | mul =>
          dsimp only at hExt
          by_cases hRtB : (f32ToF16 (f16ToF32Bits scBits) == scBits) = true
          · simp only [hRtB, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hExt
            rcases hExt with ⟨rfl, rfl, rfl⟩
            have hRt : f32ToF16 (f16ToF32Bits scBits) = scBits := beq_iff_eq.mp hRtB
            refine finishChain1 (.peChain none none (some scBits)) fun ch r col => ?_
            have hEv := hEvalUnpack.1 .mul rfl ch r col
            rw [hEv, peF16Chain_scalarMul_eq hScFin hRt]
            dsimp only [peBinOpToMachine]
            cases constOnLeft with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceDIte]
              have hC := hCValCanon ch r col (by simpa [rhsDims] using hBxR)
              subst hDimEq
              rw [bget_same_dims, ← hC, peF16Binary_mul_canonicalZero_right]
            | true =>
              simp only [↓reduceDIte]
              have hC := hCValCanon ch r col (by simpa [lhsDims] using hBxL)
              subst hDimEq
              rw [bget_same_dims, ← hC, peF16Binary_mul_canonicalZero_right, peF16Binary_mul_comm]
          · simp [hRtB] at hExt
        | sub =>
          dsimp only at hExt
          cases constOnLeft with
          | true =>
            simp only [↓reduceIte] at hExt
            by_cases hRtB : (f32ToF16 (f16ToF32Bits scBits) == scBits) = true
            · simp only [hRtB, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hExt
              rcases hExt with ⟨rfl, rfl, rfl⟩
              have hRt : f32ToF16 (f16ToF32Bits scBits) = scBits := beq_iff_eq.mp hRtB
              refine finishChain1 (.peChain (some f16NegOne) (some scBits) none) fun ch r col => ?_
              have hEv := hEvalUnpack.1 .sub rfl ch r col
              simp only [↓reduceDIte] at hEv
              rw [hEv, peF16Chain_scalarRSub_eq hScFin hRt]
              dsimp only [peBinOpToMachine]
              have hC := hCValCanon ch r col (by simpa [lhsDims] using hBxL)
              subst hDimEq
              rw [bget_same_dims, ← hC, peF16Binary_sub_canonicalZero_left]
            · simp [hRtB] at hExt
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hExt
            by_cases hCondN : (f16IsFinite (negF16CanonicalZero scBits) &&
                f32ToF16 (f16ToF32Bits (negF16CanonicalZero scBits)) == negF16CanonicalZero scBits) = true
            · simp only [hCondN, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hExt
              rcases hExt with ⟨rfl, rfl, rfl⟩
              simp only [Bool.and_eq_true, beq_iff_eq] at hCondN
              refine finishChain1 (.peChain none (some (negF16CanonicalZero scBits)) none) fun ch r col => ?_
              have hEv := hEvalUnpack.1 .sub rfl ch r col
              simp only [Bool.false_eq_true, ↓reduceDIte] at hEv
              rw [hEv, peF16Chain_scalarSub_eq hCondN.1 hCondN.2]
              dsimp only [peBinOpToMachine]
              have hC := hCValCanon ch r col (by simpa [rhsDims] using hBxR)
              subst hDimEq
              rw [bget_same_dims, ← hC, peF16Binary_sub_canonicalZero_right]
            · simp [hCondN] at hExt
        | div =>
          dsimp only at hExt
          cases hInv : extractNeActOp? (.lut .inverse) with
          | none => simp [hInv] at hExt
          | some invAct =>
            simp only [hInv] at hExt
            obtain ⟨invAct', hInv', hEvDiv⟩ := hEvalUnpack.2 rfl
            rw [hInv] at hInv'; cases hInv'
            cases constOnLeft with
            | false =>
              simp only [Bool.not_false, ↓reduceIte] at hExt
              by_cases hDivCond : (((scBits &&& 0x7fff) != 0) &&
                  f16IsFinite (invAct.eval scBits) &&
                  f32ToF16 (f16ToF32Bits (invAct.eval scBits)) == invAct.eval scBits) = true
              · simp only [hDivCond, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hExt
                rcases hExt with ⟨rfl, rfl, rfl⟩
                simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hDivCond
                rcases hDivCond with ⟨⟨hScNZ, hInvFin⟩, hInvRt⟩
                refine finishChain1 (.peChain none none (some (invAct.eval scBits))) fun ch r col => ?_
                have hEv := hEvDiv ch r col
                simp only [Bool.false_eq_true, ↓reduceDIte] at hEv
                rw [hEv, peF16Chain_scalarMul_eq hInvFin hInvRt]
                have hC := hCValCanon ch r col (by simpa [rhsDims] using hBxR)
                have hCEq : (tensorValToTensorAligned cDims tcVal hCProd).bget (by simpa [rhsDims] using hBxR) ch r col = scBits := by
                  unfold canonicalZeroF16 at hC
                  split at hC
                  · subst hC; exact absurd rfl hScNZ
                  · exact hC
                rw [hCEq]
                subst hDimEq; rw [bget_same_dims]
              · simp [hDivCond] at hExt
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hExt
              by_cases hRtB : (f32ToF16 (f16ToF32Bits scBits) == scBits) = true
              · simp only [hRtB, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hExt
                rcases hExt with ⟨rfl, rfl, rfl⟩
                have hRt : f32ToF16 (f16ToF32Bits scBits) = scBits := beq_iff_eq.mp hRtB
                let tInv : TensorVal UInt16 := tensorToTensorVal outDims
                  (fun ch r col => invAct.eval (tensorValToTensor outDims txVal (hDimEq ▸ hTxSh) ch r col))
                let env1 := Env.set (Env.set cEnvExt nextSynthId tInv) outId tyVal
                have hAgree1 : ∀ v < synthBase, env1 v = Env.set cEnv outId tyVal v := fun v hv => by
                  unfold env1 Env.set
                  by_cases heq : v == outId
                  · simp [heq]
                  · simp [heq, beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hv hBaseLe)), hExtAgree v hv]
                have hPresSyn1 : ∀ v, synthBase ≤ v → v < nextSynthId → env1 v = cEnvExt v := fun v hlo hhi => by
                  unfold env1 Env.set
                  simp [beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hOutLt hlo)),
                        beq_false_of_ne (Nat.ne_of_lt hhi)]
                refine ⟨env1, Nat.le_succ _, hAgree1, hPresSyn1,
                  coreMatStateValid_mono (Nat.le_succ _) hPresShape (fun _ _ _ h => h) hPresSyn1 hMatValid,
                  fun cn hcn => ?_⟩
                rcases List.mem_cons.mp hcn with rfl | hcn2
                · refine ⟨?_, Nat.lt_succ_self _, fun hlt => absurd hlt (Nat.not_lt_of_ge hBaseLe),
                    fun v hv => by
                      simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                      exact ⟨Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hXLt hBaseLe),
                        fun _ => by rw [hPresShape xId xDims hXSh]; rfl⟩⟩
                  refine ⟨txVal, tInv, hDimEq ▸ hTxSh, rfl, ?_, ?_, fun ch r col => ?_⟩
                  · rw [hAgree1 xId hXLt, hPresS xId xDims hXSh]; exact hTxEnv
                  · unfold env1 Env.set; simp [beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hOutLt hBaseLe))]
                  · exact tensorToTensorVal_data_flatIdx4D outDims _ ch r col
                · simp only [List.mem_singleton] at hcn2; subst hcn2
                  refine ⟨?_, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hOutLt hBaseLe),
                    fun _ => by simp [DagAneNode.outId, lookupShape],
                    fun v hv => by
                      simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                      exact ⟨Nat.lt_succ_self _, fun hlt => absurd hlt (Nat.not_lt_of_ge hBaseLe)⟩⟩
                  refine ⟨tInv, tyVal, rfl, hTySh, ?_, by simp [env1, Env.set], fun ch r col => ?_⟩
                  · unfold env1 Env.set; simp [beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hOutLt hBaseLe))]
                  · have hEv := hEvDiv ch r col
                    simp only [↓reduceDIte] at hEv
                    rw [hEv, peF16Chain_scalarMul_eq hScFin hRt]
                    have hTInv : tensorValToTensor outDims tInv rfl ch r col =
                        invAct.eval (tensorValToTensor outDims txVal (hDimEq ▸ hTxSh) ch r col) :=
                      tensorToTensorVal_data_flatIdx4D outDims _ ch r col
                    rw [hTInv]
                    have hC := hCValCanon ch r col (by simpa [lhsDims] using hBxL)
                    subst hDimEq
                    rw [bget_same_dims, ← hC, peF16Binary_mul_canonicalZero_right, peF16Binary_mul_comm]
              · simp [hRtB] at hExt
        | max | min => cases hExt
      | none =>
        -- Materialized 4D constant path (any positive width `cDims.w ≥ 1`, `q15BiasRoundtripOk cWords = true`)
        simp only [hUnif] at hExt
        by_cases hMatBad : (!q15BiasRoundtripOk cWords) = true
        · simp only [hMatBad, ↓reduceIte] at hExt; cases hExt
        · simp only [hMatBad, Bool.false_eq_true, ↓reduceIte] at hExt
          have hQ15 : q15BiasRoundtripOk cWords = true := by
            cases hq : q15BiasRoundtripOk cWords
            · simp [hq] at hMatBad
            · rfl
          -- Materialize or look up cached constant tensor
          have hMatStep :
              let (matNodes, matVid, mat1, nid1) : List DagAneNode × ValueId × CoreMatState × ValueId :=
                match lookupMatConst mat.matCache cId cDims with
                | some existingVid => ([], existingVid, mat, nextSynthId)
                | none =>
                  let (ancNodes, ancVid, ancOpt, nid0) :=
                    match mat.anchor? with
                    | some av => ([], av, some av, nextSynthId)
                    | none =>
                      let av := nextSynthId
                      ([DagAneNode.constAnchor mat.in0Id av mat.in0Dims], av, some av, nextSynthId + 1)
                  let (chunkNodes, mv, nidC) := buildMaterializeConst4DDagNodes ancVid cDims cWords nid0
                  (ancNodes ++ chunkNodes, mv,
                   { mat with anchor? := ancOpt, matCache := (cId, cDims, mv) :: mat.matCache }, nidC)
              ∃ cEnvMat : Env UInt16,
                nextSynthId ≤ nid1 ∧
                synthBase ≤ matVid ∧ matVid < nid1 ∧
                (∀ v < nextSynthId, cEnvMat v = cEnvExt v) ∧
                CoreMatStateValid synthBase nid1 sEnv constEnv cEnvMat mat1 ∧
                (∃ (tMat : TensorVal UInt16) (hsh : tMat.shape = [1, cDims.c, cDims.h, cDims.w]),
                  cEnvMat matVid = some tMat ∧
                  ∀ (ch : Fin cDims.c) (r : Fin cDims.h) (col : Fin cDims.w),
                    tensorValToTensor cDims tMat hsh ch r col =
                      cWords.getD (flatIdx4D cDims ch.val r.val col.val) 0x0000) ∧
                (∀ cn ∈ matNodes,
                  CoreNodeSatisfied cEnvMat cn ∧
                  synthBase ≤ cn.outId ∧ cn.outId < nid1 ∧
                  ∀ v ∈ cn.inIds, v < nid1 ∧ (v < synthBase → (lookupShape sEnv v).isSome = true)) := by
            cases hCacheLu : lookupMatConst mat.matCache cId cDims with
            | some existingVid =>
              obtain ⟨hLo, hHi, sh', ws', hCLu', _, _, tMat, hsh, hEnv, hData⟩ :=
                hMatValid.2.2 cId cDims existingVid hCacheLu
              rw [hCLu] at hCLu'; cases hCLu'
              exact ⟨cEnvExt, Nat.le_refl _, hLo, hHi, fun _ _ => rfl, hMatValid,
                ⟨tMat, hsh, hEnv, hData⟩, fun _ hm => by cases hm⟩
            | none =>
              -- Step A: obtain anchor
              have hAncStep :
                  let (ancNodes, ancVid, ancOpt, nid0) :=
                    match mat.anchor? with
                    | some av => ([], av, some av, nextSynthId)
                    | none =>
                      let av := nextSynthId
                      ([DagAneNode.constAnchor mat.in0Id av mat.in0Dims], av, some av, nextSynthId + 1)
                  ∃ cEnvAnc : Env UInt16,
                    nextSynthId ≤ nid0 ∧
                    synthBase ≤ ancVid ∧ ancVid < nid0 ∧
                    (∀ v < nextSynthId, cEnvAnc v = cEnvExt v) ∧
                    (∃ tAnc, cEnvAnc ancVid = some tAnc ∧ tAnc.shape = [1, 1, 1, 1]) ∧
                    (∀ av, ancOpt = some av →
                      synthBase ≤ av ∧ av < nid0 ∧
                      ∃ tAnc, cEnvAnc av = some tAnc ∧ tAnc.shape = [1, 1, 1, 1]) ∧
                    (∀ cn ∈ ancNodes,
                      CoreNodeSatisfied cEnvAnc cn ∧
                      synthBase ≤ cn.outId ∧ cn.outId < nid0 ∧
                      ∀ v ∈ cn.inIds, v < nid0 ∧ (v < synthBase → (lookupShape sEnv v).isSome = true)) := by
                cases hAnc : mat.anchor? with
                | some av =>
                  obtain ⟨hLo, hHi, tAnc, hEnv, hSh⟩ := hMatValid.2.1 av hAnc
                  exact ⟨cEnvExt, Nat.le_refl _, hLo, hHi, fun _ _ => rfl,
                    ⟨tAnc, hEnv, hSh⟩, fun av' h => by cases h; exact ⟨hLo, hHi, tAnc, hEnv, hSh⟩,
                    fun _ hm => by cases hm⟩
                | none =>
                  have hIn0Sh := hMatValid.1
                  have hIn0Pos := lookupShape_pos hall hIn0Sh
                  have hIn0Lt : mat.in0Id < synthBase := by
                    obtain ⟨p, hp, hpid⟩ := lookupShape_mem_id hIn0Sh; rw [← hpid]; exact hShapeLt p hp
                  obtain ⟨tIn0, hIn0Env, hIn0TSh⟩ := htyped mat.in0Id mat.in0Dims hIn0Sh
                  let tAnc : TensorVal UInt16 := tensorToTensorVal { c := 1, h := 1, w := 1 }
                    (fun _ _ _ => neNorm (tensorValToTensor mat.in0Dims tIn0 hIn0TSh
                      ⟨0, hIn0Pos.1⟩ ⟨0, hIn0Pos.2.1⟩ ⟨0, hIn0Pos.2.2⟩))
                  let envAnc := Env.set cEnvExt nextSynthId tAnc
                  have hAgreeAnc : ∀ v < nextSynthId, envAnc v = cEnvExt v := fun v hv => by
                    unfold envAnc Env.set; simp [beq_false_of_ne (Nat.ne_of_lt hv)]
                  refine ⟨envAnc, Nat.le_succ _, hBaseLe, Nat.lt_succ_self _, hAgreeAnc,
                    ⟨tAnc, by simp [envAnc, Env.set], rfl⟩,
                    fun av' h => by cases h; exact ⟨hBaseLe, Nat.lt_succ_self _, tAnc, by simp [envAnc, Env.set], rfl⟩,
                    fun cn hcn => ?_⟩
                  simp only [List.mem_singleton] at hcn; subst hcn
                  refine ⟨?_, hBaseLe, Nat.lt_succ_self _, fun v hv => by
                    simp only [DagAneNode.inIds, List.mem_singleton] at hv; subst hv
                    exact ⟨Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hIn0Lt hBaseLe), fun _ => by simp [hIn0Sh]⟩⟩
                  refine ⟨hIn0Pos.1, hIn0Pos.2.1, hIn0Pos.2.2, tIn0, tAnc, hIn0TSh, rfl, ?_,
                    by simp [envAnc, Env.set], fun ch r col => ?_⟩
                  · rw [hAgreeAnc mat.in0Id (Nat.lt_of_lt_of_le hIn0Lt hBaseLe), hExtAgree mat.in0Id hIn0Lt]; exact hIn0Env
                  · exact tensorToTensorVal_data_flatIdx4D { c := 1, h := 1, w := 1 } _ ch r col
              rcases hAncStep with ⟨cEnvAnc, hNid0Ge, hAncLo, hAncLt, hAncAgree, hAncEnv, hAncOptV, hAncNodes⟩
              let ancTuple :=
                match mat.anchor? with
                | some av => (([] : List DagAneNode), av, some av, nextSynthId)
                | none =>
                  let av := nextSynthId
                  ([DagAneNode.constAnchor mat.in0Id av mat.in0Dims], av, some av, nextSynthId + 1)
              let ancVid := ancTuple.2.1
              let ancOpt := (ancTuple.2).2.1
              let nid0 := (ancTuple.2).2.2
              have hChunk := buildMaterializeConst4DDagNodes_satisfies (synthBase := synthBase) (nid0 := nid0)
                (ancVid := ancVid) (cDims := cDims) (words := cWords) (cEnvExt := cEnvAnc)
                (Nat.le_trans hBaseLe hNid0Ge) hAncLo hAncLt hAncEnv hCPos hCWordsSz hQ15
              rcases hChunk with ⟨cEnvMat, hNidCGe, hMvLo, hMvLt, hChunkAgree, hMvVal, hChunkNodes⟩
              have hMatAgree : ∀ v < nextSynthId, cEnvMat v = cEnvExt v := fun v hv =>
                (hChunkAgree v (Nat.lt_of_lt_of_le hv hNid0Ge)).trans (hAncAgree v hv)
              let chunkRes := buildMaterializeConst4DDagNodes ancVid cDims cWords nid0
              have hMatValid1 : CoreMatStateValid synthBase (chunkRes.2).2
                  sEnv constEnv cEnvMat
                  { in0Id := mat.in0Id, in0Dims := mat.in0Dims, anchor? := ancOpt,
                    matCache := (cId, cDims, (chunkRes.2).1) :: mat.matCache } := by
                refine ⟨hMatValid.1, ?_, ?_⟩
                · intro av hav
                  obtain ⟨hLo, hHi, tA, hE, hS⟩ := hAncOptV av hav
                  exact ⟨hLo, Nat.lt_of_lt_of_le hHi hNidCGe, tA, by rw [hChunkAgree av hHi]; exact hE, hS⟩
                · intro cId' cDims' matVid' hlu
                  unfold lookupMatConst at hlu
                  by_cases hHit : (cId == cId' && cDims == cDims') = true
                  · simp only [hHit, ↓reduceIte, Option.some.injEq] at hlu
                    simp only [Bool.and_eq_true] at hHit
                    have hIdEq : cId = cId' := beq_iff_eq.mp hHit.1
                    have hDimEq : cDims = cDims' := tensorDims_eq_of_beq hHit.2
                    subst hIdEq; subst hDimEq; subst hlu
                    exact ⟨hMvLo, hMvLt, cSh, cWords, hCLu, hAlignC, hCWordsSz, hMvVal⟩
                  · simp only [hHit, Bool.false_eq_true, ↓reduceIte] at hlu
                    obtain ⟨hLo, hHi, sh', ws', hCLu', hAl', hSz', tM', hsh', hEM', hDM'⟩ :=
                      hMatValid.2.2 cId' cDims' matVid' hlu
                    exact ⟨hLo, Nat.lt_of_lt_of_le hHi (Nat.le_trans hNid0Ge hNidCGe), sh', ws',
                      hCLu', hAl', hSz', tM', hsh', by rw [hMatAgree matVid' hHi]; exact hEM', hDM'⟩
              refine ⟨cEnvMat, Nat.le_trans hNid0Ge hNidCGe, hMvLo, hMvLt, hMatAgree, hMatValid1, hMvVal, ?_⟩
              intro cn hcn
              rcases List.mem_append.mp hcn with hA | hC
              · obtain ⟨hSatA, hOutLoA, hOutLtA, hInA⟩ := hAncNodes cn hA
                refine ⟨coreNodeSatisfied_of_agree hSatA (hChunkAgree cn.outId hOutLtA)
                    (fun v hv => hChunkAgree v (hInA v hv).1),
                  hOutLoA, Nat.lt_of_lt_of_le hOutLtA hNidCGe,
                  fun v hv => ⟨Nat.lt_of_lt_of_le (hInA v hv).1 hNidCGe, (hInA v hv).2⟩⟩
              · obtain ⟨hSatC, hOutLoC, hOutLtC, hInC⟩ := hChunkNodes cn hC
                exact ⟨hSatC, hOutLoC, hOutLtC, fun v hv =>
                  ⟨(hInC v hv).2, fun hlt => absurd hlt (Nat.not_lt_of_ge (hInC v hv).1)⟩⟩
          rcases hMatStep with ⟨cEnvMat, hNid1Ge, hMvLo, hMvLt, hMatAgree, hMatValid1, ⟨tMat, hMatSh, hMatEnv, hMatData⟩, hMatNodes⟩
          let matTuple : List DagAneNode × ValueId × CoreMatState × ValueId :=
            match lookupMatConst mat.matCache cId cDims with
            | some existingVid => ([], existingVid, mat, nextSynthId)
            | none =>
              let (ancNodes, ancVid, ancOpt, nid0) :=
                match mat.anchor? with
                | some av => ([], av, some av, nextSynthId)
                | none =>
                  let av := nextSynthId
                  ([DagAneNode.constAnchor mat.in0Id av mat.in0Dims], av, some av, nextSynthId + 1)
              let (chunkNodes, mv, nidC) := buildMaterializeConst4DDagNodes ancVid cDims cWords nid0
              (ancNodes ++ chunkNodes, mv,
               { mat with anchor? := ancOpt, matCache := (cId, cDims, mv) :: mat.matCache }, nidC)
          let matNodes := matTuple.1
          let matVid := (matTuple.2).1
          let mat1 := ((matTuple.2).2).1
          let nid1 := ((matTuple.2).2).2
          let lhsId := if constOnLeft then matVid else xId
          let rhsId := if constOnLeft then xId else matVid
          have hMatAgreeBase : ∀ v < synthBase, cEnvMat v = cEnv v := fun v hv =>
            (hMatAgree v (Nat.lt_of_lt_of_le hv hBaseLe)).trans (hExtAgree v hv)
          have hMatTensorEq : tensorValToTensor cDims tMat hMatSh = tensorValToTensorAligned cDims tcVal hCProd := by
            funext ch r col
            rw [hMatData ch r col, hAlignedCEq ch r col]
          have hNotOutId : ∀ v, (lookupShape sEnv v).isSome = true → v ≠ outId := by
            intro v hSome hEq; subst hEq; simp [hFreshS] at hSome
          cases hBin : coreBinaryToPeBinOp? bop with
          | some peBin =>
            simp only [hBin, Option.some.injEq, Prod.mk.injEq] at hExt
            rcases hExt with ⟨rfl, rfl, rfl⟩
            let envF := Env.set cEnvMat outId tyVal
            have hAgreeF : ∀ v < synthBase, envF v = Env.set cEnv outId tyVal v := fun v hv => by
              unfold envF Env.set; by_cases heq : v == outId <;> simp [heq, hMatAgreeBase v hv]
            have hPresSynF : ∀ v, synthBase ≤ v → v < nid1 → envF v = cEnvMat v := fun v hlo _ => by
              unfold envF Env.set; simp [beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hOutLt hlo))]
            have hPresSyn0 : ∀ v, synthBase ≤ v → v < nextSynthId → envF v = cEnvExt v := fun v hlo hhi =>
              (hPresSynF v hlo (Nat.lt_of_lt_of_le hhi hNid1Ge)).trans (hMatAgree v hhi)
            refine ⟨envF, hNid1Ge, hAgreeF, hPresSyn0,
              coreMatStateValid_mono (Nat.le_refl _) hPresShape (fun _ _ _ h => h) hPresSynF hMatValid1,
              fun cn hcn => ?_⟩
            rcases List.mem_append.mp hcn with hM | hB
            · obtain ⟨hSatM, hOutLoM, hOutLtM, hInM⟩ := hMatNodes cn hM
              have hInAgreeM : ∀ v ∈ cn.inIds, envF v = cEnvMat v := fun v hv => by
                by_cases hlt : v < synthBase
                · have hne : v ≠ outId := hNotOutId v ((hInM v hv).2 hlt)
                  unfold envF Env.set; simp [beq_false_of_ne hne]
                · exact hPresSynF v (Nat.le_of_not_lt hlt) (hInM v hv).1
              refine ⟨coreNodeSatisfied_of_agree hSatM (hPresSynF cn.outId hOutLoM hOutLtM) hInAgreeM,
                hOutLtM, fun hlt => absurd hlt (Nat.not_lt_of_ge hOutLoM), fun v hv =>
                  ⟨(hInM v hv).1, fun hlt => by
                    have hs := (hInM v hv).2 hlt
                    cases hlv : lookupShape sEnv v with
                    | none => simp [hlv] at hs
                    | some dv => rw [hPresShape v dv hlv]; rfl⟩⟩
            · simp only [List.mem_singleton] at hB; subst hB
              have hXEnvF : envF xId = some txVal := by
                rw [hAgreeF xId hXLt, hPresS xId xDims hXSh]; exact hTxEnv
              have hMatEnvF : envF matVid = some tMat := by
                rw [hPresSynF matVid hMvLo hMvLt]; exact hMatEnv
              refine ⟨?_, Nat.lt_of_lt_of_le hOutLt (Nat.le_trans hBaseLe hNid1Ge),
                fun _ => by simp [DagAneNode.outId, lookupShape], fun v hv => ?_⟩
              · cases constOnLeft with
                | false =>
                  simp only [lhsDims, rhsDims, Bool.false_eq_true, ↓reduceIte] at hBxL hBxR ⊢
                  refine ⟨rfl, txVal, tMat, tyVal, hTxSh, hMatSh, hTySh, hBxL, hBxR,
                    hXEnvF, hMatEnvF, by simp [envF, Env.set], fun ch r col => ?_⟩
                  have hEv := hEvalUnpack.1 peBin hBin ch r col
                  simp only [Bool.false_eq_true, ↓reduceDIte] at hEv
                  rw [hEv, hMatTensorEq]
                | true =>
                  simp only [lhsDims, rhsDims, ↓reduceIte] at hBxL hBxR ⊢
                  refine ⟨rfl, tMat, txVal, tyVal, hMatSh, hTxSh, hTySh, hBxL, hBxR,
                    hMatEnvF, hXEnvF, by simp [envF, Env.set], fun ch r col => ?_⟩
                  have hEv := hEvalUnpack.1 peBin hBin ch r col
                  simp only [↓reduceDIte] at hEv
                  rw [hEv, hMatTensorEq]
              · simp only [DagAneNode.inIds, List.mem_cons, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl
                · cases constOnLeft with
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    exact ⟨Nat.lt_of_lt_of_le hXLt (Nat.le_trans hBaseLe hNid1Ge),
                      fun _ => by rw [hPresShape xId xDims hXSh]; rfl⟩
                  | true =>
                    simp only [↓reduceIte]
                    exact ⟨hMvLt, fun hlt => absurd hlt (Nat.not_lt_of_ge hMvLo)⟩
                · cases constOnLeft with
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    exact ⟨hMvLt, fun hlt => absurd hlt (Nat.not_lt_of_ge hMvLo)⟩
                  | true =>
                    simp only [↓reduceIte]
                    exact ⟨Nat.lt_of_lt_of_le hXLt (Nat.le_trans hBaseLe hNid1Ge),
                      fun _ => by rw [hPresShape xId xDims hXSh]; rfl⟩
          | none =>
            simp only [hBin] at hExt
            cases hInv : extractNeActOp? (.lut .inverse) with
            | none => simp [hInv] at hExt
            | some invAct =>
              simp only [hInv, Option.some.injEq, Prod.mk.injEq] at hExt
              rcases hExt with ⟨rfl, rfl, rfl⟩
              obtain ⟨invAct', hInv', hEvDiv⟩ := hEvalUnpack.2 hBin
              rw [hInv] at hInv'; cases hInv'
              let tRhs : Tensor UInt16 rhsDims :=
                if hCol : constOnLeft = true then
                  (by simp [rhsDims, hCol] : xDims = rhsDims) ▸ tensorValToTensor xDims txVal hTxSh
                else
                  (by have hF : constOnLeft = false := Bool.eq_false_iff.mpr hCol
                      simp [rhsDims, hF] : cDims = rhsDims) ▸ tensorValToTensor cDims tMat hMatSh
              let tInv : TensorVal UInt16 := tensorToTensorVal rhsDims (fun ch r col => invAct.eval (tRhs ch r col))
              let envF := Env.set (Env.set cEnvMat nid1 tInv) outId tyVal
              have hNid1Lt : synthBase ≤ nid1 := Nat.le_trans hBaseLe hNid1Ge
              have hAgreeF : ∀ v < synthBase, envF v = Env.set cEnv outId tyVal v := fun v hv => by
                unfold envF Env.set
                by_cases heq : v == outId
                · simp [heq]
                · simp [heq, beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hv hNid1Lt)), hMatAgreeBase v hv]
              have hPresSynF : ∀ v, synthBase ≤ v → v < nid1 → envF v = cEnvMat v := fun v hlo hhi => by
                unfold envF Env.set
                simp [beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hOutLt hlo)),
                      beq_false_of_ne (Nat.ne_of_lt hhi)]
              have hPresSyn0 : ∀ v, synthBase ≤ v → v < nextSynthId → envF v = cEnvExt v := fun v hlo hhi =>
                (hPresSynF v hlo (Nat.lt_of_lt_of_le hhi hNid1Ge)).trans (hMatAgree v hhi)
              have hXEnvF : envF xId = some txVal := by
                rw [hAgreeF xId hXLt, hPresS xId xDims hXSh]; exact hTxEnv
              have hMatEnvF : envF matVid = some tMat := by
                rw [hPresSynF matVid hMvLo hMvLt]; exact hMatEnv
              have hInvEnvF : envF nid1 = some tInv := by
                unfold envF Env.set
                simp [beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hOutLt hNid1Lt))]
              refine ⟨envF, Nat.le_trans hNid1Ge (Nat.le_succ _), hAgreeF, hPresSyn0,
                coreMatStateValid_mono (Nat.le_succ _) hPresShape (fun _ _ _ h => h) hPresSynF hMatValid1,
                fun cn hcn => ?_⟩
              rcases List.mem_append.mp hcn with hM | hTail
              · obtain ⟨hSatM, hOutLoM, hOutLtM, hInM⟩ := hMatNodes cn hM
                have hInAgreeM : ∀ v ∈ cn.inIds, envF v = cEnvMat v := fun v hv => by
                  by_cases hlt : v < synthBase
                  · have hne : v ≠ outId := hNotOutId v ((hInM v hv).2 hlt)
                    unfold envF Env.set
                    simp [beq_false_of_ne hne, beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt hNid1Lt))]
                  · exact hPresSynF v (Nat.le_of_not_lt hlt) (hInM v hv).1
                refine ⟨coreNodeSatisfied_of_agree hSatM (hPresSynF cn.outId hOutLoM hOutLtM) hInAgreeM,
                  Nat.lt_succ_of_lt hOutLtM, fun hlt => absurd hlt (Nat.not_lt_of_ge hOutLoM), fun v hv =>
                    ⟨Nat.lt_succ_of_lt (hInM v hv).1, fun hlt => by
                      have hs := (hInM v hv).2 hlt
                      cases hlv : lookupShape sEnv v with
                      | none => simp [hlv] at hs
                      | some dv => rw [hPresShape v dv hlv]; rfl⟩⟩
              · rcases List.mem_cons.mp hTail with rfl | hTail2
                · -- inv node: rhsId -> nid1
                  refine ⟨?_, Nat.lt_succ_self _, fun hlt => absurd hlt (Nat.not_lt_of_ge hNid1Lt), fun v hv => ?_⟩
                  · cases constOnLeft with
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      refine ⟨tMat, tInv, hMatSh, by dsimp only [tInv, rhsDims]; rfl, hMatEnvF, hInvEnvF, fun ch r col => ?_⟩
                      dsimp only [tInv, tRhs, rhsDims, evalDagUnaryOp]
                      simp only [Bool.false_eq_true, ↓reduceDIte]
                      exact tensorToTensorVal_data_flatIdx4D cDims _ ch r col
                    | true =>
                      simp only [↓reduceIte]
                      refine ⟨txVal, tInv, hTxSh, by dsimp only [tInv, rhsDims]; rfl, hXEnvF, hInvEnvF, fun ch r col => ?_⟩
                      dsimp only [tInv, tRhs, rhsDims, evalDagUnaryOp]
                      simp only [↓reduceDIte]
                      exact tensorToTensorVal_data_flatIdx4D xDims _ ch r col
                  · simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                    cases constOnLeft with
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      exact ⟨Nat.lt_succ_of_lt hMvLt, fun hlt => absurd hlt (Nat.not_lt_of_ge hMvLo)⟩
                    | true =>
                      simp only [↓reduceIte]
                      exact ⟨Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hXLt hNid1Lt),
                        fun _ => by rw [hPresShape xId xDims hXSh]; rfl⟩
                · simp only [List.mem_singleton] at hTail2; subst hTail2
                  -- mul node: lhsId, nid1 -> outId
                  refine ⟨?_, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hOutLt hNid1Lt),
                    fun _ => by simp [DagAneNode.outId, lookupShape], fun v hv => ?_⟩
                  · cases constOnLeft with
                    | false =>
                      simp only [lhsDims, rhsDims, Bool.false_eq_true, ↓reduceIte] at hBxL hBxR ⊢
                      refine ⟨rfl, txVal, tInv, tyVal, hTxSh, by dsimp only [tInv, rhsDims]; rfl, hTySh, hBxL, hBxR,
                        hXEnvF, hInvEnvF, by simp [envF, Env.set], fun ch r col => ?_⟩
                      have hEv := hEvDiv ch r col
                      simp only [Bool.false_eq_true, ↓reduceDIte] at hEv
                      rw [hEv]
                      dsimp only [peBinOpToMachine]
                      have hBgetInv : (tensorValToTensor cDims tInv (by dsimp only [tInv, rhsDims]; rfl)).bget hBxR ch r col =
                          invAct.eval ((tensorValToTensorAligned cDims tcVal hCProd).bget hBxR ch r col) := by
                        unfold Tensor.bget
                        dsimp only [tInv, tRhs, rhsDims]
                        simp only [Bool.false_eq_true, ↓reduceDIte]
                        change (tensorToTensorVal cDims _).data ⟨flatIdx4D cDims _ _ _, _⟩ = _
                        rw [tensorToTensorVal_data_flatIdx4D, ← hMatTensorEq]
                      rw [hBgetInv]
                    | true =>
                      simp only [lhsDims, rhsDims, ↓reduceIte] at hBxL hBxR ⊢
                      refine ⟨rfl, tMat, tInv, tyVal, hMatSh, by dsimp only [tInv, rhsDims]; rfl, hTySh, hBxL, hBxR,
                        hMatEnvF, hInvEnvF, by simp [envF, Env.set], fun ch r col => ?_⟩
                      have hEv := hEvDiv ch r col
                      simp only [↓reduceDIte] at hEv
                      rw [hEv, hMatTensorEq]
                      dsimp only [peBinOpToMachine]
                      have hBgetInv : (tensorValToTensor xDims tInv (by dsimp only [tInv, rhsDims]; rfl)).bget hBxR ch r col =
                          invAct.eval ((tensorValToTensor xDims txVal hTxSh).bget hBxR ch r col) := by
                        unfold Tensor.bget
                        dsimp only [tInv, tRhs, rhsDims]
                        simp only [↓reduceDIte]
                        change (tensorToTensorVal xDims _).data ⟨flatIdx4D xDims _ _ _, _⟩ = _
                        rw [tensorToTensorVal_data_flatIdx4D]
                      rw [hBgetInv]
                  · simp only [DagAneNode.inIds, List.mem_cons, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl
                    · cases constOnLeft with
                      | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte]
                        exact ⟨Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hXLt hNid1Lt),
                          fun _ => by rw [hPresShape xId xDims hXSh]; rfl⟩
                      | true =>
                        simp only [↓reduceIte]
                        exact ⟨Nat.lt_succ_of_lt hMvLt, fun hlt => absurd hlt (Nat.not_lt_of_ge hMvLo)⟩
                    · exact ⟨Nat.lt_succ_self _, fun hlt => absurd hlt (Nat.not_lt_of_ge hNid1Lt)⟩

end Vane.Proofs.V2
