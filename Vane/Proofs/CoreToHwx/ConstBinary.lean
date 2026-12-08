module

public import Vane.Proofs.CoreToHwx.Common
import Vane.Proofs.Fp16Helpers
import Vane.Proofs.ProofHelpers
import Vane.Proofs.StripHelpers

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
   `extractCoreConstBinary_step` for `Vane.Proofs.CoreToHwx.Extract`.
-/

namespace Vane.Proofs

open Vane.Float16
open Vane.Pe
open Vane.Lut
open Vane.Tiling
open Vane.IR
open Vane.Proofs.Fp16Helpers
open Vane.Proofs.ProofHelpers
open Vane.Ane
open Vane.Backend.ValidateCoreToAne
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs

-- ============================================================================
-- 1. `F16Exact` Rounding & PE Scalar-Chain ↔ `peF16Binary` Bit-Exact Identities
-- ============================================================================

private theorem nat_lt_of_ble {a b : Nat} (h : (a + 1).ble b = true) : a < b := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true h)
private theorem int10_sub_ge {b : Nat} (h : b ≤ 10) : (10 : Int) - (b : Int) ≥ 0 := Int.sub_nonneg.mpr (Int.ofNat_le.mpr h)
private theorem int10_sub_not_ge {b : Nat} (h : 10 < b) : ¬ ((10 : Int) - (b : Int) ≥ 0) :=
  fun hge => Nat.not_le_of_gt h (Int.ofNat_le.mp (Int.sub_nonneg.mp hge))
private theorem int10_sub_toNat {b : Nat} (h : b ≤ 10) : ((10 : Int) - (b : Int)).toNat = 10 - b := by
  change (((10 : Nat) : Int) - (b : Int)).toNat = 10 - b; rw [← Int.ofNat_sub h]; rfl
private theorem int10_neg_sub_toNat {b : Nat} (h : 10 ≤ b) : (-((10 : Int) - (b : Int))).toNat = b - 10 := by
  change (-(((10 : Nat) : Int) - (b : Int))).toNat = b - 10; rw [Int.neg_sub, ← Int.ofNat_sub h]; rfl
private theorem log2_mul_two_pow {m k : Nat} (hm : 0 < m) : Nat.log2 (m * 2 ^ k) = Nat.log2 m + k := by
  induction k with
  | zero => rw [Nat.pow_zero, Nat.mul_one, Nat.add_zero]
  | succ k ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.log2_def]
    simp only [Nat.le_mul_of_pos_right 2 (Nat.mul_pos hm (Nat.two_pow_pos k)), ↓reduceIte,
      Nat.mul_div_right _ Nat.zero_lt_two, ih, Nat.add_assoc]
private theorem log2_eq_of_bounds {n k : Nat} (hlo : 2 ^ k ≤ n) (hhi : n < 2 ^ (k + 1)) : Nat.log2 n = k :=
  have hne : n ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos k) hlo)
  Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.log2_lt hne).mpr hhi)) ((Nat.le_log2 hne).mpr hlo)

private theorem top_le_iff_of_le_128 {m : Nat} {e : Int} (he : e ≤ 128) :
    F16Exact.top.le ⟨false, m, e⟩ = true ↔ 2 ^ (128 - e).toNat ≤ m := by
  unfold F16Exact.le F16Exact.top F16Exact.sigAt
  simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
  rw [Int.min_eq_right he]; simp only [Int.sub_self, Int.toNat_zero, Int.pow_zero, Int.mul_one]
  change ((1 : Nat) : Int) * ((2 : Nat) : Int) ^ (128 - e).toNat ≤ (m : Int) ↔ _
  rw [Int.ofNat_one, Int.one_mul, ← Int.natCast_pow, Int.ofNat_le]

private theorem top_le_false_of_lt {m b : Nat} {e : Int} (he : e + (b : Int) ≤ 128) (hm : m < 2 ^ b) :
    F16Exact.top.le ⟨false, m, e⟩ = false := by
  have he128 : e ≤ 128 := Int.le_trans (Int.le_add_of_nonneg_right (Int.natCast_nonneg b)) he
  have hbLe : b ≤ (128 - e).toNat := Int.ofNat_le.mp (by
    rw [Int.toNat_of_nonneg (Int.sub_nonneg.mpr he128)]
    exact Int.add_sub_cancel (b : Int) e ▸ Int.sub_le_sub_right (Int.add_comm e (b : Int) ▸ he) e)
  exact Bool.eq_false_iff.mpr fun hT =>
    Nat.not_lt_of_ge ((top_le_iff_of_le_128 he128).mp hT) (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right Nat.zero_lt_two hbLe))

/-- `round16 (round11 v) = round16 v` for every `v : F16Exact`. -/
theorem round16_round11 (v : F16Exact) :
    F16Exact.round16 (F16Exact.round11 v) = F16Exact.round16 v := by
  unfold F16Exact.round11
  by_cases h0 : v.mag = 0
  · simp only [beq_iff_eq.mpr h0, ↓reduceIte]
  · have h0b : (v.mag == 0) = false := beq_false_of_ne h0
    simp only [h0b, Bool.false_eq_true, ↓reduceIte]
    let l := Nat.log2 v.mag; let n1 := scaleRna v.mag (10 - (l : Int))
    rcases scaleRna_norm_bounds h0 with ⟨hn1Lo, hn1Hi⟩
    let r : F16Exact := ⟨v.neg, n1, v.exp + ↑l - 10⟩
    change F16Exact.round16 (if F16Exact.top.le { r with neg := false } = true
      then { F16Exact.top with neg := v.neg } else r) = F16Exact.round16 v
    by_cases hClamp : F16Exact.top.le { r with neg := false } = true
    · simp only [hClamp, ↓reduceIte]
      have hTopVal : F16Exact.round16 { F16Exact.top with neg := v.neg } =
          ((if v.neg then 0x8000 else 0) + 0x7c00).toUInt16 := by cases v.neg <;> rfl
      have hExpGe : (Nat.log2 v.mag : Int) + v.exp ≥ 16 := by
        by_cases hge : (Nat.log2 v.mag : Int) + v.exp ≥ 16
        · exact hge
        · have hrLe5 : r.exp ≤ 5 := Int.sub_le_sub_right
            (show v.exp + (l : Int) ≤ 15 from Int.le_of_lt_add_one (Int.add_comm (l : Int) v.exp ▸ Int.lt_of_not_ge hge)) 10
          exact absurd hClamp (Bool.false_ne_true ∘ (top_le_false_of_lt (b := 12)
            (Int.le_trans (Int.add_le_add_right hrLe5 12) (Int.ofNat_le.mpr (Nat.le_of_ble_eq_true rfl)))
            (Nat.lt_of_le_of_lt hn1Hi (nat_lt_of_ble rfl))).symm.trans)
      rw [hTopVal]; unfold F16Exact.round16; simp only [h0b, Bool.false_eq_true, ↓reduceIte]
      by_cases h2048 : n1 = 2048
      · have h2048b : (scaleRna v.mag (10 - ↑(Nat.log2 v.mag)) == 2048) = true := beq_iff_eq.mpr h2048
        have hGe1 : (Nat.log2 v.mag : Int) + v.exp + 1 ≥ 16 := Int.le_trans hExpGe (Int.le_add_of_nonneg_right (Int.natCast_nonneg 1))
        simp only [h2048b, ↓reduceIte, hGe1]
      · have h2048b : (scaleRna v.mag (10 - ↑(Nat.log2 v.mag)) == 2048) = false := beq_false_of_ne h2048
        simp only [h2048b, Bool.false_eq_true, ↓reduceIte, hExpGe]
    · simp only [hClamp, Bool.false_eq_true, ↓reduceIte]; unfold F16Exact.round16
      have hExpEq : ((10 : Nat) : Int) + r.exp = (Nat.log2 v.mag : Int) + v.exp := by
        dsimp only [r, l]; change (10 : Int) + _ = _; rw [Int.add_comm 10, Int.sub_add_cancel, Int.add_comm]
      by_cases h2048 : n1 = 2048
      · have h2048b : (scaleRna v.mag (10 - ↑(Nat.log2 v.mag)) == 2048) = true := beq_iff_eq.mpr h2048
        have hExp11 : ((11 : Nat) : Int) + r.exp = (Nat.log2 v.mag : Int) + v.exp + 1 := by
          rw [show ((11 : Nat) : Int) = ((10 : Nat) : Int) + 1 from rfl, Int.add_right_comm, hExpEq]
        simp only [show (r.mag == 0) = false by rw [show r.mag = 2048 from h2048]; rfl,
          h0b, Bool.false_eq_true, ↓reduceIte,
          show Nat.log2 r.mag = 11 by rw [show r.mag = 2048 from h2048]; rfl,
          show scaleRna r.mag (10 - ((11 : Nat) : Int)) = 1024 by rw [show r.mag = 2048 from h2048]; rfl,
          h2048b, show ((1024 : Nat) == 2048) = false from rfl, hExp11]; rfl
      · have hLogR : Nat.log2 r.mag = 10 :=
          log2_eq_of_bounds (show 2 ^ 10 ≤ r.mag from hn1Lo) (Nat.lt_of_le_of_ne hn1Hi h2048)
        have h2048b : (scaleRna v.mag (10 - ↑(Nat.log2 v.mag)) == 2048) = false := beq_false_of_ne h2048
        have hRNe : r.mag ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1023) hn1Lo)
        simp only [beq_false_of_ne hRNe, h0b, Bool.false_eq_true, ↓reduceIte,
          hLogR, show scaleRna r.mag (10 - ((10 : Nat) : Int)) = n1 by
            change scaleRna n1 0 = n1; unfold scaleRna; exact Nat.mul_one n1,
          h2048b, beq_false_of_ne h2048, hExpEq]; rfl

private theorem scaleRna_mul_two_pow {m k : Nat} (_hm : 0 < m) :
    scaleRna (m * 2 ^ k) (10 - ((Nat.log2 m + k : Nat) : Int)) = scaleRna m (10 - (Nat.log2 m : Int)) := by
  let l := Nat.log2 m
  change scaleRna (m * 2 ^ k) (10 - ((l + k : Nat) : Int)) = scaleRna m (10 - (l : Int))
  unfold scaleRna
  by_cases hlk : l + k ≤ 10
  · have hl : l ≤ 10 := Nat.le_trans (Nat.le_add_right l k) hlk
    simp only [int10_sub_ge hlk, int10_sub_ge hl, ↓reduceIte, int10_sub_toNat hlk, int10_sub_toNat hl]
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_eq, Nat.add_sub_cancel' (Nat.le_sub_of_add_le' hlk)]
  · have hlkGt : 10 < l + k := Nat.lt_of_not_ge hlk
    by_cases hl : l ≤ 10
    · simp only [int10_sub_not_ge hlkGt, int10_sub_ge hl, ↓reduceIte,
        int10_neg_sub_toNat (Nat.le_of_lt hlkGt), int10_sub_toNat hl]
      let s := l + k - 10
      have hMulSplit : m * 2 ^ k = m * 2 ^ (10 - l) * 2 ^ s := by
        rw [Nat.mul_assoc, ← Nat.pow_add, show 10 - l + s = k by
          dsimp only [s]; rw [← Nat.add_sub_assoc (Nat.le_of_lt hlkGt), ← Nat.add_assoc, Nat.sub_add_cancel hl, Nat.add_sub_cancel_left]]
      rw [hMulSplit, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos s),
        Nat.div_eq_of_lt (Nat.div_lt_self (Nat.two_pow_pos s) Nat.one_lt_two), Nat.zero_add]
    · have hlGt : 10 < l := Nat.lt_of_not_ge hl
      simp only [int10_sub_not_ge hlkGt, int10_sub_not_ge hlGt, ↓reduceIte,
        int10_neg_sub_toNat (Nat.le_of_lt hlkGt), int10_neg_sub_toNat (Nat.le_of_lt hlGt)]
      let s := l - 10
      have hsPos : 1 ≤ s := Nat.sub_pos_of_lt hlGt
      have h1s : 2 ^ s = 2 * 2 ^ (s - 1) := by
        conv => lhs; rw [← Nat.sub_add_cancel hsPos, Nat.pow_succ, Nat.mul_comm]
      have hHalfEq : 2 ^ (s + k) / 2 = (2 ^ s / 2) * 2 ^ k := by
        rw [Nat.pow_add, h1s, Nat.mul_assoc, Nat.mul_div_right _ Nat.zero_lt_two, Nat.mul_div_right _ Nat.zero_lt_two]
      rw [Nat.sub_add_comm (Nat.le_of_lt hlGt), hHalfEq, ← Nat.add_mul, Nat.pow_add,
        Nat.mul_div_mul_right _ _ (Nat.two_pow_pos k)]

/-- `F16Exact.round16` is invariant under exact power-of-2 scaling `(mag * 2^k, exp - k)`. -/
theorem round16_scale2 (neg : Bool) (mag : Nat) (exp : Int) (k : Nat) :
    F16Exact.round16 ⟨neg, mag * 2 ^ k, exp - (k : Int)⟩ = F16Exact.round16 ⟨neg, mag, exp⟩ := by
  by_cases hm : mag = 0
  · subst hm; simp only [F16Exact.round16, Nat.zero_mul, beq_self_eq_true, ↓reduceIte]
  · have hmPos : 0 < mag := Nat.pos_of_ne_zero hm
    have hmkPos : 0 < mag * 2 ^ k := Nat.mul_pos hmPos (Nat.two_pow_pos k)
    have hExp : ((Nat.log2 mag + k : Nat) : Int) + (exp - (k : Int)) = (Nat.log2 mag : Int) + exp := by
      rw [Int.natCast_add, Int.add_assoc, Int.add_comm (k : Int), Int.sub_add_cancel]
    unfold F16Exact.round16
    simp only [beq_false_of_ne hm, beq_false_of_ne (Nat.ne_of_gt hmkPos),
      Bool.false_eq_true, ↓reduceIte, log2_mul_two_pow (k := k) hmPos,
      scaleRna_mul_two_pow (k := k) hmPos, hExp]

private theorem sigAt_shift (v : F16Exact) {e1 e2 : Int} (hle : e2 ≤ e1) (h1 : e1 ≤ v.exp) :
    v.sigAt e2 = v.sigAt e1 * ((2 ^ (e1 - e2).toNat : Nat) : Int) := by
  unfold F16Exact.sigAt
  have hpow : 2 ^ (v.exp - e2).toNat = 2 ^ (v.exp - e1).toNat * 2 ^ (e1 - e2).toNat := by
    rw [← Nat.pow_add, ← Int.toNat_add (Int.sub_nonneg.mpr h1) (Int.sub_nonneg.mpr hle),
      ← Int.add_sub_assoc, Int.sub_add_cancel]
  have hInt : ((v.mag : Int) * ((2 ^ (v.exp - e2).toNat : Nat) : Int)) =
      ((v.mag : Int) * ((2 ^ (v.exp - e1).toNat : Nat) : Int)) * ((2 ^ (e1 - e2).toNat : Nat) : Int) := by
    rw [hpow, Int.natCast_mul, Int.mul_assoc]
  cases v.neg
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hInt
  · simp only [↓reduceIte, Int.neg_mul]; exact congrArg Neg.neg hInt

private theorem round16_add_at (a b : F16Exact) {e : Int} (he : e ≤ min a.exp b.exp) :
    let s := a.sigAt e + b.sigAt e
    F16Exact.round16 (F16Exact.add a b) = F16Exact.round16 ⟨decide (s < 0), s.natAbs, e⟩ := by
  let e1 := min a.exp b.exp; let s1 := a.sigAt e1 + b.sigAt e1
  let s := a.sigAt e + b.sigAt e; let k := (e1 - e).toNat
  have hScale : s = s1 * ((2 ^ k : Nat) : Int) := by
    dsimp only [s, s1, k]; rw [sigAt_shift a he (Int.min_le_left ..), sigAt_shift b he (Int.min_le_right ..), Int.add_mul]
  have hp : (0 : Int) < ((2 ^ k : Nat) : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos k)
  have hNeg : decide (s < 0) = decide (s1 < 0) := by
    rw [hScale]; by_cases h : s1 < 0
    · rw [decide_eq_true (Int.mul_neg_of_neg_of_pos h hp), decide_eq_true h]
    · rw [decide_eq_false (Int.not_lt.mpr (Int.mul_nonneg (Int.not_lt.mp h) (Int.le_of_lt hp))), decide_eq_false h]
  have hAbs : s.natAbs = s1.natAbs * 2 ^ k := by rw [hScale, Int.natAbs_mul, Int.natAbs_natCast]
  unfold F16Exact.add
  change F16Exact.round16 ⟨decide (s1 < 0), s1.natAbs, e1⟩ = F16Exact.round16 ⟨decide (s < 0), s.natAbs, e⟩
  rw [← round16_scale2 _ _ _ k, ← hNeg, ← hAbs, Int.toNat_sub_of_le he, Int.sub_sub_self]

/-- If `a1` and `a2` denote the same exact dyadic value (`sigAt` agreement at `min a1.exp a2.exp`),
    then `round16 (add a1 b) = round16 (add a2 b)` for every `b : F16Exact`. -/
theorem round16_add_congr {a1 a2 : F16Exact}
    (heq : a1.sigAt (min a1.exp a2.exp) = a2.sigAt (min a1.exp a2.exp)) (b : F16Exact) :
    F16Exact.round16 (F16Exact.add a1 b) = F16Exact.round16 (F16Exact.add a2 b) := by
  let e := min (min a1.exp a2.exp) b.exp
  have he12 : e ≤ min a1.exp a2.exp := Int.min_le_left ..; have heB : e ≤ b.exp := Int.min_le_right ..
  have haEqE : a1.sigAt e = a2.sigAt e := by
    rw [sigAt_shift a1 he12 (Int.min_le_left ..), sigAt_shift a2 he12 (Int.min_le_right ..), heq]
  rw [round16_add_at a1 b (Int.le_min.mpr ⟨Int.le_trans he12 (Int.min_le_left ..), heB⟩),
    round16_add_at a2 b (Int.le_min.mpr ⟨Int.le_trans he12 (Int.min_le_right ..), heB⟩), haEqE]

private theorem round16_ofBits_add_congr {a1 a2 : F16Exact}
    (heq : a1.sigAt (min a1.exp a2.exp) = a2.sigAt (min a1.exp a2.exp)) (b : F16Exact) :
    F16Exact.round16 (F16Exact.ofBits (F16Exact.round16 (F16Exact.add a1 b))) =
      F16Exact.round16 (F16Exact.ofBits (F16Exact.round16 (F16Exact.add a2 b))) :=
  congrArg (fun u => F16Exact.round16 (F16Exact.ofBits u)) (round16_add_congr heq b)

theorem f16Exact_add_comm (a b : F16Exact) : F16Exact.add a b = F16Exact.add b a := by
  unfold F16Exact.add; dsimp only; rw [Int.min_comm a.exp b.exp, Int.add_comm (a.sigAt _)]

theorem peF16Binary_add_comm (a b : UInt16) :
    peF16Binary .add a b = peF16Binary .add b a := by
  unfold peF16Binary BinaryOp.apply
  exact congrArg (fun v => F16Exact.round16 (F16Exact.ofBits (F16Exact.round16 v))) (f16Exact_add_comm _ _)

theorem peF16Binary_mul_comm (a b : UInt16) :
    peF16Binary .mul a b = peF16Binary .mul b a := by
  unfold peF16Binary BinaryOp.apply
  apply congrArg (fun v => F16Exact.round16 (F16Exact.ofBits (F16Exact.round16 v)))
  change F16Exact.mk ((F16Exact.ofBits a).neg != (F16Exact.ofBits b).neg)
    ((F16Exact.ofBits a).mag * (F16Exact.ofBits b).mag) ((F16Exact.ofBits a).exp + (F16Exact.ofBits b).exp) = _
  rw [show ((F16Exact.ofBits a).neg != (F16Exact.ofBits b).neg) = ((F16Exact.ofBits b).neg != (F16Exact.ofBits a).neg) by
      cases (F16Exact.ofBits a).neg <;> cases (F16Exact.ofBits b).neg <;> rfl, Nat.mul_comm, Int.add_comm]; rfl

private theorem ofReg_f16ToF32Bits_eq {h : UInt16}
    (hFin : f16IsFinite h = true) (hRt : f32ToF16 (f16ToF32Bits h) = h) :
    PeScalar.const (α := F16Exact) (f16ToF32Bits h) = F16Exact.ofBits h := by
  change F16Exact.ofReg (f16ToF32Bits h) = F16Exact.ofBits h; unfold F16Exact.ofReg; rw [hRt]
  unfold f16IsFinite at hFin
  have hNe : ((h &&& 0x7c00) == 0x7c00) = false := by
    cases hb : ((h &&& 0x7c00) == 0x7c00); · rfl
    rw [bne, hb] at hFin; cases hFin
  simp only [hNe, Bool.false_eq_true, ↓reduceIte]

theorem peF16Chain_scalarAdd_eq {scBits : UInt16}
    (hFin : f16IsFinite scBits = true) (hRt : f32ToF16 (f16ToF32Bits scBits) = scBits) (x : UInt16) :
    evalDagUnaryOp (.peChain none (some scBits) none) x = peF16Binary .add x scBits := by
  unfold evalDagUnaryOp peF16Chain peF16Binary chainApply BinaryOp.apply
  simp only [Option.map_none, Option.map_some, ofReg_f16ToF32Bits_eq hFin hRt]
  exact congrArg (fun u => F16Exact.round16 (F16Exact.ofBits u)) (round16_round11 _)

theorem peF16Chain_scalarMul_eq {scBits : UInt16}
    (hFin : f16IsFinite scBits = true) (hRt : f32ToF16 (f16ToF32Bits scBits) = scBits) (x : UInt16) :
    evalDagUnaryOp (.peChain none none (some scBits)) x = peF16Binary .mul x scBits := by
  unfold evalDagUnaryOp peF16Chain peF16Binary chainApply BinaryOp.apply
  simp only [Option.map_none, Option.map_some, ofReg_f16ToF32Bits_eq hFin hRt]
  exact congrArg (fun u => F16Exact.round16 (F16Exact.ofBits u)) (round16_round11 _)

private theorem uint16_eq_of_testBit {a b : UInt16}
    (h : ∀ k, a.toNat.testBit k = b.toNat.testBit k) : a = b :=
  u16_eq_of_toNat (Nat.eq_of_testBit_eq h)

private theorem testBit_32768 {j : Nat} (hj : j ≠ 15) : Nat.testBit 32768 j = false := by
  rw [show (32768 : Nat) = 2 ^ 15 from rfl, Nat.testBit_two_pow, decide_eq_false (Ne.symm hj)]

private theorem testBit_xor_sign_and_mask (b mask : UInt16) {sh w : Nat} (hsh : sh + w ≤ 15)
    (hMaskLt : mask.toNat < 2 ^ w) (k : Nat) :
    ((b.toNat ^^^ (0x8000 : UInt16).toNat).testBit (sh + k) && mask.toNat.testBit k) =
    (b.toNat.testBit (sh + k) && mask.toNat.testBit k) := by
  rw [Nat.testBit_xor]
  by_cases hk : k < w
  · rw [show (0x8000 : UInt16).toNat = 32768 from rfl,
      testBit_32768 (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk sh) hsh)), Bool.xor_false]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hMaskLt (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_of_not_lt hk))),
      Bool.and_false, Bool.and_false]

private theorem ofBits_negF16CanonicalZero_sigAt (b : UInt16) :
    (F16Exact.ofBits (negF16CanonicalZero b)).sigAt
      (min (F16Exact.ofBits (negF16CanonicalZero b)).exp (F16Exact.ofBits b).exp) =
    ({ F16Exact.ofBits b with neg := !(F16Exact.ofBits b).neg }).sigAt
      (min (F16Exact.ofBits (negF16CanonicalZero b)).exp (F16Exact.ofBits b).exp) := by
  unfold negF16CanonicalZero
  by_cases hz : ((b &&& 0x7fff) == 0) = true
  · simp only [hz, ↓reduceIte]; rcases u16_and_7fff_eq_zero (beq_iff_eq.mp hz) with rfl | rfl <;> rfl
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    have hXorF : ((b ^^^ 0x8000) &&& 0x3ff) = (b &&& 0x3ff) := uint16_eq_of_testBit fun k => by
      simp only [UInt16.toNat_and, UInt16.toNat_xor, Nat.testBit_and]
      simpa only [Nat.zero_add] using
        testBit_xor_sign_and_mask b 0x3ff (sh := 0) (w := 10) (Nat.le_of_ble_eq_true rfl) (nat_lt_of_ble rfl) k
    have hXorE : (((b ^^^ 0x8000) >>> (10 : UInt16)) &&& (0x1f : UInt16)) = ((b >>> (10 : UInt16)) &&& (0x1f : UInt16)) :=
      uint16_eq_of_testBit fun k => by
        simp only [UInt16.toNat_and, UInt16.toNat_shiftRight, UInt16.toNat_xor, Nat.testBit_and, Nat.testBit_shiftRight,
          show (10 : UInt16).toNat % 16 = 10 from rfl]
        exact testBit_xor_sign_and_mask b 0x1f (sh := 10) (w := 5) (Nat.le_refl _) (nat_lt_of_ble rfl) k
    have hXorSBit : ((b ^^^ 0x8000) >>> 15) = (b >>> 15) ^^^ 1 := uint16_eq_of_testBit fun k => by
      simp only [UInt16.toNat_shiftRight, UInt16.toNat_xor, Nat.testBit_shiftRight, Nat.testBit_xor]
      cases k with | zero => rfl | succ k' =>
        rw [show (0x8000 : UInt16).toNat = 32768 from rfl, show (15 : UInt16).toNat % 16 = 15 from rfl,
          show (1 : UInt16).toNat = 1 from rfl,
          testBit_32768 (Nat.ne_of_gt (Nat.lt_add_of_pos_right (Nat.succ_pos k'))),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (nat_lt_of_ble rfl : (1 : Nat) < 2 ^ 1)
            (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.succ_pos k'))),
          Bool.xor_false]
    have hXorS : (((b ^^^ 0x8000) >>> 15) == 1) = !((b >>> 15) == 1) := by
      rw [hXorSBit]
      have hShiftLt : (b >>> 15).toNat < 2 := by
        rw [UInt16.toNat_shiftRight, show (15 : UInt16).toNat % 16 = 15 from rfl, Nat.shiftRight_eq_div_pow]
        exact Nat.div_lt_of_lt_mul b.toBitVec.isLt
      rcases h0 : (b >>> 15).toNat with _ | (_ | n)
      · rw [show b >>> 15 = 0 from u16_eq_of_toNat h0]; rfl
      · rw [show b >>> 15 = 1 from u16_eq_of_toNat h0]; rfl
      · exact absurd (h0 ▸ hShiftLt) (Nat.not_lt_of_ge (Nat.le_add_left 2 n))
    rw [show F16Exact.ofBits (b ^^^ 0x8000) = { F16Exact.ofBits b with neg := !(F16Exact.ofBits b).neg } by
      unfold F16Exact.ofBits; rw [hXorE, hXorF, hXorS]; dsimp only
      by_cases h0 : (((b >>> 10) &&& 0x1f).toNat == 0) = true <;> simp only [h0, Bool.false_eq_true, ↓reduceIte]]

theorem peF16Chain_scalarSub_eq {scBits : UInt16}
    (hFin : f16IsFinite (negF16CanonicalZero scBits) = true)
    (hRt : f32ToF16 (f16ToF32Bits (negF16CanonicalZero scBits)) = negF16CanonicalZero scBits) (x : UInt16) :
    evalDagUnaryOp (.peChain none (some (negF16CanonicalZero scBits)) none) x =
      peF16Binary .sub x scBits := by
  unfold evalDagUnaryOp peF16Chain peF16Binary chainApply BinaryOp.apply
  simp only [Option.map_none, Option.map_some, ofReg_f16ToF32Bits_eq hFin hRt]
  change F16Exact.round16 (F16Exact.ofBits (F16Exact.round16 (F16Exact.round11
      (F16Exact.add (F16Exact.ofBits x) (F16Exact.ofBits (negF16CanonicalZero scBits)))))) = _
  rw [round16_round11, f16Exact_add_comm (F16Exact.ofBits x)]
  change _ = F16Exact.round16 (F16Exact.ofBits (F16Exact.round16
      (F16Exact.add (F16Exact.ofBits x) { F16Exact.ofBits scBits with neg := !(F16Exact.ofBits scBits).neg })))
  rw [f16Exact_add_comm (F16Exact.ofBits x)]
  exact round16_ofBits_add_congr (ofBits_negF16CanonicalZero_sigAt scBits) (F16Exact.ofBits x)

private theorem f16NegOne_const_eq :
    PeScalar.const (α := F16Exact) (f16ToF32Bits f16NegOne) = ⟨true, 1024, -10⟩ := rfl

private theorem ofBits_bounds (x : UInt16) :
    (F16Exact.ofBits x).mag < 2048 ∧ (F16Exact.ofBits x).exp ≤ 6 := by
  unfold F16Exact.ofBits; dsimp only
  have hf : (x &&& 0x3ff).toNat < 1024 := u16_and_3ff_toNat x ▸ Nat.mod_lt _ (Nat.zero_lt_succ 1023)
  have he : ((x >>> 10) &&& 0x1f).toNat < 32 :=
    u16_expRaw_toNat x ▸ Nat.div_lt_of_lt_mul (Nat.mod_lt _ (Nat.zero_lt_succ 32767))
  by_cases h0 : (((x >>> 10) &&& 0x1f).toNat == 0) = true
  · simp only [h0, ↓reduceIte]
    exact ⟨Nat.lt_trans hf (nat_lt_of_ble rfl),
      Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg 24)) (Int.natCast_nonneg 6)⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    exact ⟨Nat.add_lt_add_left hf 1024,
      Int.sub_le_sub_right (Int.ofNat_le.mpr (Nat.le_of_lt_succ he)) 25⟩

private theorem round11_mul_negOne_sigAt (x : UInt16) :
    let a1 := F16Exact.round11 (PeScalar.mul (F16Exact.ofBits x) ⟨true, 1024, -10⟩)
    let a2 := { F16Exact.ofBits x with neg := !(F16Exact.ofBits x).neg }
    a1.sigAt (min a1.exp a2.exp) = a2.sigAt (min a1.exp a2.exp) := by
  let vx := F16Exact.ofBits x; rcases ofBits_bounds x with ⟨hMagLt, hExpLe⟩
  change (F16Exact.round11 ⟨vx.neg != true, vx.mag * 1024, vx.exp + -10⟩).sigAt
      (min (F16Exact.round11 ⟨vx.neg != true, vx.mag * 1024, vx.exp + -10⟩).exp vx.exp) =
    ({ vx with neg := !vx.neg }).sigAt (min (F16Exact.round11 ⟨vx.neg != true, vx.mag * 1024, vx.exp + -10⟩).exp vx.exp)
  rw [show (vx.neg != true) = !vx.neg by cases vx.neg <;> rfl]
  by_cases hm0 : vx.mag = 0
  · simp only [F16Exact.round11, F16Exact.sigAt, hm0, Nat.zero_mul, beq_self_eq_true, ↓reduceIte,
      Int.ofNat_zero, Int.zero_mul]
  have hmPos : 0 < vx.mag := Nat.pos_of_ne_zero hm0
  have hLogLe : Nat.log2 vx.mag ≤ 10 := Nat.le_of_lt_succ ((Nat.log2_lt hm0).mpr hMagLt)
  let k := 10 - Nat.log2 vx.mag
  have hScale : scaleRna (vx.mag * 1024) (10 - ((Nat.log2 vx.mag + 10 : Nat) : Int)) = vx.mag * 2 ^ k := by
    rw [show (1024 : Nat) = 2 ^ 10 from rfl, scaleRna_mul_two_pow (m := vx.mag) (k := 10) hmPos]
    unfold scaleRna; simp only [int10_sub_ge hLogLe, ↓reduceIte, int10_sub_toNat hLogLe]; rfl
  have hExpSubLe : vx.exp - (k : Int) ≤ vx.exp := Int.sub_le_self _ (Int.natCast_nonneg k)
  have hNotTop : F16Exact.top.le ⟨false, vx.mag * 2 ^ k, vx.exp - (k : Int)⟩ = false :=
    top_le_false_of_lt (b := 21)
      (Int.le_trans (Int.add_le_add_right (Int.le_trans hExpSubLe hExpLe) 21) (Int.ofNat_le.mpr (Nat.le_of_ble_eq_true rfl)))
      (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hMagLt (Nat.two_pow_pos k))
        (Nat.le_trans (Nat.mul_le_mul_left 2048 (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.sub_le 10 _))) (Nat.le_refl _)))
  have hExpR11 : vx.exp + -10 + ((Nat.log2 vx.mag + 10 : Nat) : Int) - 10 = vx.exp - (k : Int) := by
    rw [show (k : Int) = (10 : Int) - (Nat.log2 vx.mag : Int) from Int.ofNat_sub hLogLe, Int.natCast_add]
    change vx.exp + -10 + ((Nat.log2 vx.mag : Int) + 10) - 10 = _
    rw [Int.add_assoc vx.exp (-10), Int.add_comm (-10 : Int), Int.add_assoc (Nat.log2 vx.mag : Int) 10 (-10),
      show (10 : Int) + -10 = 0 from rfl, Int.add_zero]
    conv => rhs; rw [Int.sub_eq_add_neg, Int.neg_sub, ← Int.add_sub_assoc]
  have hR11 : F16Exact.round11 ⟨!vx.neg, vx.mag * 1024, vx.exp + -10⟩ = ⟨!vx.neg, vx.mag * 2 ^ k, vx.exp - (k : Int)⟩ := by
    unfold F16Exact.round11
    simp only [beq_false_of_ne (Nat.ne_of_gt (Nat.mul_pos hmPos (Nat.zero_lt_succ 1023))),
      Bool.false_eq_true, ↓reduceIte, log2_mul_two_pow (k := 10) hmPos, hScale, hExpR11]
    change (if F16Exact.top.le ⟨false, vx.mag * 2 ^ k, vx.exp - (k : Int)⟩ = true then
      { F16Exact.top with neg := !vx.neg } else ⟨!vx.neg, vx.mag * 2 ^ k, vx.exp - (k : Int)⟩) = _
    rw [hNotTop]; rfl
  rw [hR11, Int.min_eq_left hExpSubLe]; unfold F16Exact.sigAt
  simp only [Int.sub_self, Int.toNat_zero, Int.sub_sub_self, Int.toNat_natCast]
  cases !vx.neg
  · simp only [Bool.false_eq_true, ↓reduceIte, Int.pow_zero, Int.mul_one, Int.natCast_mul]
    exact congrArg ((vx.mag : Int) * ·) (Int.natCast_pow 2 k)
  · simp only [↓reduceIte, Int.pow_zero, Int.mul_one, Int.natCast_mul]
    exact congrArg (fun z => -((vx.mag : Int) * z)) (Int.natCast_pow 2 k)

theorem peF16Chain_scalarRSub_eq {scBits : UInt16}
    (hFin : f16IsFinite scBits = true) (hRt : f32ToF16 (f16ToF32Bits scBits) = scBits) (x : UInt16) :
    evalDagUnaryOp (.peChain (some f16NegOne) (some scBits) none) x =
      peF16Binary .sub scBits x := by
  unfold evalDagUnaryOp peF16Chain peF16Binary chainApply BinaryOp.apply
  simp only [Option.map_none, Option.map_some, f16NegOne_const_eq, ofReg_f16ToF32Bits_eq hFin hRt]
  change F16Exact.round16 (F16Exact.ofBits (F16Exact.round16 (F16Exact.round11
      (F16Exact.add (F16Exact.round11 (PeScalar.mul (F16Exact.ofBits x) ⟨true, 1024, -10⟩)) (F16Exact.ofBits scBits))))) =
    F16Exact.round16 (F16Exact.ofBits (F16Exact.round16
      (F16Exact.add (F16Exact.ofBits scBits) { F16Exact.ofBits x with neg := !(F16Exact.ofBits x).neg })))
  rw [round16_round11, f16Exact_add_comm (F16Exact.ofBits scBits)]
  exact round16_ofBits_add_congr (round11_mul_negOne_sigAt x) (F16Exact.ofBits scBits)

private theorem peF16Binary_canonicalZero_right (op : Machine.BinaryOp) (x w : UInt16) :
    peF16Binary op x (canonicalZeroF16 w) = peF16Binary op x w := by
  rw [canonicalZeroF16, canonicalZero_ite_eq]
  exact ite_negZero_congr (peF16Binary op x) (peF16Binary_negZero_right op x)

theorem peF16Binary_add_canonicalZero_right (x w : UInt16) :
    peF16Binary .add x (canonicalZeroF16 w) = peF16Binary .add x w := peF16Binary_canonicalZero_right .add x w
theorem peF16Binary_sub_canonicalZero_right (x w : UInt16) :
    peF16Binary .sub x (canonicalZeroF16 w) = peF16Binary .sub x w := peF16Binary_canonicalZero_right .sub x w
theorem peF16Binary_sub_canonicalZero_left (w x : UInt16) :
    peF16Binary .sub (canonicalZeroF16 w) x = peF16Binary .sub w x := by
  rw [canonicalZeroF16, canonicalZero_ite_eq]
  exact ite_negZero_congr (peF16Binary .sub · x) (peF16Binary_negZero_left .sub x)
theorem peF16Binary_mul_canonicalZero_right (x w : UInt16) :
    peF16Binary .mul x (canonicalZeroF16 w) = peF16Binary .mul x w := peF16Binary_canonicalZero_right .mul x w

-- ============================================================================
-- 2. Zero-Weight `neConv 1x1` Constant Generator & `buildMaterializeConstDagNodes`
-- ============================================================================

private theorem macAdd_q15_zero (q : Nat) (neg : Bool) :
    let acc : MacAcc := if q ≥ q15OverflowLimit then
        if neg then { val := 0, posInf := false, negInf := true } else { val := 0, posInf := true, negInf := false }
      else { val := if neg then -(q : Int) else (q : Int), posInf := false, negInf := false }
    macAdd acc { val := 0, posInf := false, negInf := false } = acc := by
  by_cases hq : q ≥ q15OverflowLimit
  · simp only [hq, ↓reduceIte]; unfold macAdd; cases neg <;> rfl
  · simp only [hq, ↓reduceIte]
    have hlt : q < 2147483648 := Nat.lt_of_not_ge hq; unfold macAdd q15MaxVal q15MinVal
    have hNoSat : ∀ v : Int, v ≤ 2147483647 → -2147483648 ≤ v →
        (if v + 0 > 2147483647 then ({ val := 0, posInf := true, negInf := false } : MacAcc)
         else if v + 0 < -2147483648 then { val := 0, posInf := false, negInf := true }
         else { val := v + 0, posInf := false, negInf := false }) = { val := v, posInf := false, negInf := false } :=
      fun v h1 h2 => by
        simp only [Int.add_zero, show ¬ (v > 2147483647) from Int.not_lt.mpr h1,
          show ¬ (v < -2147483648) from Int.not_lt.mpr h2, ↓reduceIte]
    cases neg <;> simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    · exact hNoSat _ (Int.ofNat_le.mpr (Nat.le_of_lt_succ hlt))
        (Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg 2147483648)) (Int.natCast_nonneg q))
    · exact hNoSat _ (Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg q)) (Int.natCast_nonneg _))
        (Int.neg_le_neg (Int.ofNat_le.mpr (Nat.le_of_lt hlt)))

private theorem macAdd_zero_right (b : UInt16) :
    macAdd (biasToQ15 b) { val := 0, posInf := false, negInf := false } = biasToQ15 b := by
  unfold biasToQ15; by_cases hz : ((b &&& 0x7fff) == 0) = true
  · simp only [hz, ↓reduceIte]; rfl
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]; exact macAdd_q15_zero _ _

/-- A `1x1` stride-1 pad-0 dense NE convolution with `0x0000` weight outputs `q15ToFp16 (biasToQ15 (biasAt oc))`
    completely independently of the input anchor value. -/
theorem evalNeConvPixel_zeroWeights (readIn : Nat → Nat → Nat → UInt16)
    (weightAt : Nat → Nat → Nat → UInt16) (biasAt : Nat → UInt16) (oc : Nat)
    (hw0 : weightAt oc 0 0 = 0x0000) :
    evalNeConvPixel 1 1 1 1 1 1 1 0 0 false readIn weightAt biasAt oc 0 0 =
      q15ToFp16 (biasToQ15 (biasAt oc)) := by
  unfold evalNeConvPixel
  rw [show convPhaseTapSlots 1 1 1 1 = #[some 0] from rfl]
  change q15ToFp16 (macAdd (biasToQ15 (biasAt oc))
    (macProd (if 0 ≤ (0 : Int) ∧ (0 : Int) < 1 ∧ 0 ≤ (0 : Int) ∧ (0 : Int) < 1 then readIn 0 0 0 else 0x0000)
      (weightAt oc 0 0))) = _
  rw [hw0, show ∀ x : UInt16, macProd x 0x0000 = { val := 0, posInf := false, negInf := false } from
    fun x => by
      unfold macProd
      simp only [show (((0x0000 : UInt16) &&& 0x7fff) == 0) = true from rfl, Bool.or_true, ↓reduceIte],
    macAdd_zero_right]

-- ============================================================================
-- 3. `CoreMatStateValid`
-- ============================================================================

/-- Invariant on `CoreMatState` threaded through `extractCoreDagNodes`. -/
@[expose] def CoreMatStateValid (synthBase nextSynthId : ValueId)
    (sEnv : CoreShapeEnv) (constEnv : CoreConstEnv)
    (cEnvExt : Env UInt16) (mat : CoreMatState) : Prop :=
  (∃ in0Log, lookupLogicalShape sEnv mat.in0Id = some (in0Log, mat.in0Dims)) ∧
  (∀ av, mat.anchor? = some av →
    synthBase ≤ av ∧ av < nextSynthId ∧
    ∃ tAnc, cEnvExt av = some tAnc ∧ tAnc.shape = [1, 1, 1, 1]) ∧
  (∀ cId cDims matVid, lookupMatConst mat.matCache cId cDims = some matVid →
    synthBase ≤ matVid ∧ matVid < nextSynthId ∧
    ∃ sh ws, lookupCoreConst constEnv cId = some (sh, ws) ∧
      ws.size = cDims.c * (cDims.h * cDims.w) ∧
      ∃ (tMat : TensorVal UInt16) (hsh : logicalToDims? tMat.shape = some cDims),
        cEnvExt matVid = some tMat ∧
        ∀ (ch : Fin cDims.c) (r : Fin cDims.h) (col : Fin cDims.w),
          tensorValToTensorLogical cDims tMat hsh ch r col =
            ws.getD (flatIdx4D cDims ch.val r.val col.val) 0x0000)

theorem coreMatStateValid_mono {synthBase nextSynthId nextSynthId' : ValueId}
    {sEnv sEnv' : CoreShapeEnv} {constEnv constEnv' : CoreConstEnv}
    {cEnvExt cEnvExt' : Env UInt16} {mat : CoreMatState}
    (hNextLe : nextSynthId ≤ nextSynthId')
    (hPresShape : ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → lookupLogicalShape sEnv' v = some (logSh, d))
    (hPresConst : ∀ v sh ws, lookupCoreConst constEnv v = some (sh, ws) → lookupCoreConst constEnv' v = some (sh, ws))
    (hPresSynth : ∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v)
    (hValid : CoreMatStateValid synthBase nextSynthId sEnv constEnv cEnvExt mat) :
    CoreMatStateValid synthBase nextSynthId' sEnv' constEnv' cEnvExt' mat := by
  rcases hValid with ⟨⟨in0Log, hIn0⟩, hAnc, hCache⟩
  refine ⟨⟨in0Log, hPresShape _ _ _ hIn0⟩, ?_, ?_⟩
  · intro av hav
    obtain ⟨hLo, hHi, tAnc, hEnv, hSh⟩ := hAnc av hav
    exact ⟨hLo, Nat.lt_of_lt_of_le hHi hNextLe, tAnc, by rw [hPresSynth av hLo hHi]; exact hEnv, hSh⟩
  · intro cId cDims matVid hlu
    obtain ⟨hLo, hHi, sh, ws, hCLu, hWSz, tMat, hsh, hEnv, hData⟩ := hCache cId cDims matVid hlu
    exact ⟨hLo, Nat.lt_of_lt_of_le hHi hNextLe, sh, ws, hPresConst _ _ _ hCLu, hWSz,
      tMat, hsh, by rw [hPresSynth matVid hLo hHi]; exact hEnv, hData⟩

-- ============================================================================
-- 4. Soundness of `buildMaterializeConstDagNodes`
-- ============================================================================

private theorem envSet_self (env : Env UInt16) (k : Nat) (v : TensorVal UInt16) : Env.set env k v k = some v := by
  unfold Env.set; rw [beq_self_eq_true]; rfl
private theorem envSet_ne (env : Env UInt16) {k k' : Nat} (h : k' ≠ k) (v : TensorVal UInt16) : Env.set env k v k' = env k' := by
  unfold Env.set; rw [beq_false_of_ne h]; rfl

private theorem synthNodes_lift {synthBase nid nid' : ValueId} {env env' : Env UInt16}
    {ns : List DagAneNode} (hle : nid ≤ nid') (hAgree : ∀ v < nid, env' v = env v)
    (hNodes : ∀ cn ∈ ns, CoreNodeSatisfied env cn ∧ synthBase ≤ cn.outId ∧ cn.outId < nid ∧
      ∀ v ∈ cn.inIds, synthBase ≤ v ∧ v < nid) :
    ∀ cn ∈ ns, CoreNodeSatisfied env' cn ∧ synthBase ≤ cn.outId ∧ cn.outId < nid' ∧
      ∀ v ∈ cn.inIds, synthBase ≤ v ∧ v < nid' := fun cn hcn => by
  obtain ⟨hSat, hOutLo, hOutLt, hIn⟩ := hNodes cn hcn
  exact ⟨coreNodeSatisfied_of_agree hSat (hAgree cn.outId hOutLt) (fun v hv => hAgree v (hIn v hv).2),
    hOutLo, Nat.lt_of_lt_of_le hOutLt hle, fun v hv => ⟨(hIn v hv).1, Nat.lt_of_lt_of_le (hIn v hv).2 hle⟩⟩

private theorem q15BiasRoundtripOk_getD {words : Array UInt16} (hOk : q15BiasRoundtripOk words = true) {i : Nat} (hi : i < words.size) :
    q15ToFp16 (biasToQ15 (words.getD i 0x0000)) = words.getD i 0x0000 := by
  have hAll := beq_iff_eq.mp (Array.all_eq_true.mp hOk i hi)
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]; exact hAll

private theorem packMatConstWords_getD {ch wc : Nat} {words : Array UInt16} {wIdx chIdx : Nat} (hw : wIdx < wc) (hch : chIdx < ch) :
    (packMatConstWords ch wc words).getD (wIdx * ch + chIdx) 0x0000 = words.getD (chIdx * wc + wIdx) 0x0000 := by
  have hlt : wIdx * ch + chIdx < ch * wc := Nat.mul_comm wc ch ▸ mul_add_lt_mul hw hch
  rw [Array.getD_eq_getD_getElem?]; unfold packMatConstWords
  rw [Array.getElem?_ofFn, dite_eq_left_of_eq_true (eq_true hlt), Option.getD_some, mul_add_div hch, mul_add_mod hch]

private theorem coreNodeSatisfied_zeroWeightConstConv {env : Env UInt16} {ancVid outVid : ValueId} {n : Nat}
    {bias : Array UInt16} {tAnc : TensorVal UInt16} (hnPos : 0 < n)
    (hAncLog : logicalToDims? tAnc.shape = some { c := 1, h := 1, w := 1 }) (hAncEnv : env ancVid = some tAnc)
    (hOutEnv : env outVid = some (tensorToTensorVal { c := n, h := 1, w := 1 } (fun i _ _ => bias.getD i.val 0x0000)))
    (hQ15 : ∀ i < n, q15ToFp16 (biasToQ15 (bias.getD i 0x0000)) = bias.getD i 0x0000) :
    CoreNodeSatisfied env (.neConv ancVid outVid { c := 1, h := 1, w := 1 } { c := n, h := 1, w := 1 }
      1 1 1 1 0 0 false (Array.replicate n 0x0000) (some bias) .none) := by
  refine ⟨some bias, rfl, tAnc, _, hAncLog,
    logicalToDims_of_4D (d := { c := n, h := 1, w := 1 }) ⟨hnPos, Nat.zero_lt_one, Nat.zero_lt_one⟩,
    hAncEnv, hOutEnv, fun c0 r0 col0 => ?_⟩
  change (tensorToTensorVal { c := n, h := 1, w := 1 } _).data _ = _
  rw [tensorToTensorVal_data_flatIdx4D { c := n, h := 1, w := 1 } _ c0 r0 col0]
  simp only [Bool.false_eq_true, ↓reduceIte, ConvActDesc.eval, Nat.lt_one_iff.mp r0.isLt, Nat.lt_one_iff.mp col0.isLt]
  rw [evalNeConvPixel_zeroWeights _ _ _ c0.val (array_replicate_getD n 0x0000 _)]; exact (hQ15 c0.val c0.isLt).symm

private theorem coreNodeSatisfied_reshape_flat11 {env : Env UInt16} {src dst : ValueId} {n cOut hOut : Nat}
    {fIn : Fin n → UInt16} {fOut : Tensor UInt16 { c := cOut, h := hOut, w := 1 }}
    (hnPos : 0 < n) (hcPos : 0 < cOut) (hhPos : 0 < hOut) (hProd : n = cOut * hOut)
    (hInEnv : env src = some (tensorToTensorVal { c := n, h := 1, w := 1 } (fun i _ _ => fIn i)))
    (hOutEnv : env dst = some (tensorToTensorVal { c := cOut, h := hOut, w := 1 } fOut))
    (hPix : ∀ (c0 : Fin cOut) (r0 : Fin hOut) (u : Fin 1) (hlt : c0.val * hOut + r0.val < n),
      fOut c0 r0 u = fIn ⟨c0.val * hOut + r0.val, hlt⟩) :
    CoreNodeSatisfied env (.reshape src dst { c := n, h := 1, w := 1 } { c := cOut, h := hOut, w := 1 } false) := by
  refine ⟨⟨hnPos, Nat.zero_lt_one, Nat.zero_lt_one⟩, by rw [hProd, Nat.mul_one, Nat.mul_one], _, _,
    logicalToDims_of_4D (d := { c := n, h := 1, w := 1 }) ⟨hnPos, Nat.zero_lt_one, Nat.zero_lt_one⟩,
    logicalToDims_of_4D (d := { c := cOut, h := hOut, w := 1 }) ⟨hcPos, hhPos, Nat.zero_lt_one⟩,
    hInEnv, hOutEnv, fun c0 r0 col0 => ?_⟩
  change (tensorToTensorVal { c := cOut, h := hOut, w := 1 } fOut).data _ = _
  rw [tensorToTensorVal_data_flatIdx4D { c := cOut, h := hOut, w := 1 } _ c0 r0 col0]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_one, Nat.div_one, Nat.lt_one_iff.mp col0.isLt, Nat.add_zero]
  have hlt : c0.val * hOut + r0.val < n := hProd ▸ mul_add_lt_mul c0.isLt r0.isLt
  rw [hPix c0 r0 col0 hlt]
  have hGet := tensorToTensorVal_data_flatIdx4D { c := n, h := 1, w := 1 } (fun i _ _ => fIn i)
    ⟨c0.val * hOut + r0.val, hlt⟩ ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
  calc fIn ⟨c0.val * hOut + r0.val, hlt⟩
      = (tensorToTensorVal { c := n, h := 1, w := 1 } _).data ⟨flatIdx4D { c := n, h := 1, w := 1 } (c0.val * hOut + r0.val) 0 0, _⟩ := hGet.symm
    _ = _ := by congr 1; apply Fin.ext; simp only [flatIdx4D, Nat.mul_one, Nat.add_zero, Nat.mod_one]

private theorem tensorValToTensor_cast {d1 d2 : TensorDims} (hd : d1 = d2)
    (f : Tensor UInt16 d1) (ch : Fin d2.c) (r : Fin d2.h) (col : Fin d2.w) :
    tensorValToTensor d2 (tensorToTensorVal d1 f) (by subst hd; rfl) ch r col =
      f ⟨ch.val, hd ▸ ch.isLt⟩ ⟨r.val, hd ▸ r.isLt⟩ ⟨col.val, hd ▸ col.isLt⟩ := by
  subst hd; exact tensorToTensorVal_data_flatIdx4D d1 f ch r col

private theorem envSetOpt2_lt {cond : Prop} [Decidable cond] (e : Env UInt16) (k : Nat) (t0 t1 : TensorVal UInt16) {v : Nat} (hv : v < k) :
    (if cond then Env.set (Env.set e k t0) (k + 1) t1 else Env.set e k t0) v = e v := by
  by_cases hc : cond <;> simp only [hc, ↓reduceIte, envSet_ne _ (Nat.ne_of_lt (Nat.lt_succ_of_lt hv)), envSet_ne _ (Nat.ne_of_lt hv)]

private theorem envSetOpt2_at {cond : Prop} [Decidable cond] (e : Env UInt16) (k : Nat) (t0 t1 : TensorVal UInt16) :
    (if cond then Env.set (Env.set e k t0) (k + 1) t1 else Env.set e k t0) k = some t0 := by
  by_cases hc : cond <;> simp only [hc, ↓reduceIte, envSet_ne _ (Nat.ne_of_lt (Nat.lt_succ_self _)), envSet_self]

private theorem optStep_bnds {α : Type} {cond : Prop} [Decidable cond] (a b : α) (k : ValueId) :
    let p := if cond then (a, k + 1, k + 2) else (b, k, k + 1)
    k ≤ p.2.1 ∧ p.2.1 < p.2.2 ∧ k < p.2.2 := by
  by_cases hc : cond <;> simp only [hc, ↓reduceIte]
  · exact ⟨Nat.le_succ _, Nat.lt_succ_self _, Nat.lt_succ_of_lt (Nat.lt_succ_self _)⟩
  · exact ⟨Nat.le_refl _, Nat.lt_succ_self _, Nat.lt_succ_self _⟩

private theorem inIds_single_ok {v0 lo hi : ValueId} (h1 : lo ≤ v0) (h2 : v0 < hi) :
    ∀ v ∈ [v0], lo ≤ v ∧ v < hi := fun _ hv => List.mem_singleton.mp hv ▸ ⟨h1, h2⟩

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
  have hAncLog : logicalToDims? tAnc.shape = some { c := 1, h := 1, w := 1 } :=
    hAncSh.symm ▸ logicalToDims_of_4D (d := { c := 1, h := 1, w := 1 }) ⟨Nat.zero_lt_one, Nat.zero_lt_one, Nat.zero_lt_one⟩
  rcases cDims with ⟨cc, hc, wc⟩; rcases hPos with ⟨hcPos, hhPos, hwPos⟩
  dsimp only at hcPos hhPos hwPos hSz ⊢; unfold buildMaterializeConstDagNodes; dsimp only
  let ch := cc * hc; let total := ch * wc
  have hChPos : 0 < ch := Nat.mul_pos hcPos hhPos
  have hTotPos : 0 < total := Nat.mul_pos hChPos hwPos
  have hWordsSz : words.size = total := by dsimp only [total, ch]; rw [hSz, Nat.mul_assoc]
  by_cases h11 : (hc == 1 && wc == 1) = true
  · simp only [h11, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at h11; rcases h11 with ⟨rfl, rfl⟩
    let t0 : TensorVal UInt16 := tensorToTensorVal { c := cc, h := 1, w := 1 } (fun c0 _ _ => words.getD c0.val 0x0000)
    refine ⟨Env.set cEnvExt nid0 t0, Nat.le_succ _, hBaseLe, Nat.lt_succ_self _,
      fun v hv => envSet_ne _ (Nat.ne_of_lt hv) _,
      ⟨t0, rfl, envSet_self .., fun c0 r0 col0 => by
        dsimp only [t0, tensorValToTensor]
        rw [tensorToTensorVal_data_flatIdx4D { c := cc, h := 1, w := 1 } _ c0 r0 col0]
        simp only [flatIdx4D, Nat.lt_one_iff.mp r0.isLt, Nat.lt_one_iff.mp col0.isLt, Nat.mul_one, Nat.add_zero]⟩,
      fun cn hcn => by
        simp only [List.mem_singleton] at hcn; subst hcn
        exact ⟨coreNodeSatisfied_zeroWeightConstConv hcPos hAncLog
            (by rw [envSet_ne _ (Nat.ne_of_lt hAncLt), hAncLookup]) (envSet_self ..)
            (fun i hi => q15BiasRoundtripOk_getD hQ15 (by rw [hSz, Nat.mul_one]; exact hi)),
          hBaseLe, Nat.lt_succ_self _, inIds_single_ok hAncLo (Nat.lt_succ_of_lt hAncLt)⟩⟩
  simp only [h11, Bool.false_eq_true, ↓reduceIte]
  by_cases hw1 : (wc == 1) = true
  · simp only [hw1, ↓reduceIte]; have hwEq1 : wc = 1 := beq_iff_eq.mp hw1; subst hwEq1
    let t0 : TensorVal UInt16 := tensorToTensorVal { c := ch, h := 1, w := 1 } (fun c0 _ _ => words.getD c0.val 0x0000)
    let t1 : TensorVal UInt16 := tensorToTensorVal { c := cc, h := hc, w := 1 } (fun c0 r0 _ => words.getD (c0.val * hc + r0.val) 0x0000)
    let env1 := Env.set (Env.set cEnvExt nid0 t0) (nid0 + 1) t1
    have hE0 : env1 nid0 = some t0 := by dsimp only [env1]; rw [envSet_ne _ (Nat.ne_of_lt (Nat.lt_succ_self _)), envSet_self]
    refine ⟨env1, Nat.le_add_right _ 2, Nat.le_trans hBaseLe (Nat.le_succ _), Nat.lt_succ_self _,
      fun v hv => by dsimp only [env1]; rw [envSet_ne _ (Nat.ne_of_lt (Nat.lt_succ_of_lt hv)), envSet_ne _ (Nat.ne_of_lt hv)],
      ⟨t1, rfl, envSet_self .., fun c0 r0 col0 => by
        dsimp only [t1, tensorValToTensor]
        rw [tensorToTensorVal_data_flatIdx4D { c := cc, h := hc, w := 1 } _ c0 r0 col0]
        simp only [flatIdx4D, Nat.lt_one_iff.mp col0.isLt, Nat.mul_one, Nat.add_zero]⟩,
      fun cn hcn => by
        rcases List.mem_cons.mp hcn with rfl | hcn2
        · exact ⟨coreNodeSatisfied_zeroWeightConstConv hChPos hAncLog
              (by dsimp only [env1]; rw [envSet_ne _ (Nat.ne_of_lt (Nat.lt_succ_of_lt hAncLt)), envSet_ne _ (Nat.ne_of_lt hAncLt), hAncLookup])
              hE0 (fun i hi => q15BiasRoundtripOk_getD hQ15 (by rw [hSz, Nat.mul_one]; exact hi)),
            hBaseLe, Nat.lt_succ_of_lt (Nat.lt_succ_self _), inIds_single_ok hAncLo (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hAncLt))⟩
        · simp only [List.mem_singleton] at hcn2; subst hcn2
          exact ⟨coreNodeSatisfied_reshape_flat11 (fIn := fun i => words.getD i.val 0x0000) hChPos hcPos hhPos rfl
              hE0 (envSet_self ..) (fun _ _ _ _ => rfl),
            Nat.le_trans hBaseLe (Nat.le_succ _), Nat.lt_succ_self _, inIds_single_ok hBaseLe (Nat.lt_succ_of_lt (Nat.lt_succ_self _))⟩⟩
  simp only [hw1, Bool.false_eq_true, ↓reduceIte]
  let packed := packMatConstWords ch wc words
  let flatD : TensorDims := { c := total, h := 1, w := 1 }
  let preTrD : TensorDims := { c := wc, h := ch, w := 1 }
  let postTrD : TensorDims := { c := 1, h := ch, w := wc }
  have hPackedQ15 : ∀ i < total, q15ToFp16 (biasToQ15 (packed.getD i 0x0000)) = packed.getD i 0x0000 := fun i hi => by
    have hwi : i / ch < wc := Nat.div_lt_of_lt_mul hi; have hci : i % ch < ch := Nat.mod_lt _ hChPos
    rw [← (show (i / ch) * ch + i % ch = i by rw [Nat.mul_comm]; exact Nat.div_add_mod i ch), packMatConstWords_getD hwi hci]
    exact q15BiasRoundtripOk_getD hQ15 (hWordsSz ▸ mul_add_lt_mul hci hwi)
  let t0 : TensorVal UInt16 := tensorToTensorVal flatD (fun i _ _ => packed.getD i.val 0x0000)
  let tPre : TensorVal UInt16 := tensorToTensorVal preTrD (fun wIdx chIdx _ => words.getD (chIdx.val * wc + wIdx.val) 0x0000)
  let tPost : TensorVal UInt16 := tensorToTensorVal postTrD (fun _ chIdx wIdx => words.getD (chIdx.val * wc + wIdx.val) 0x0000)
  let tFinal : TensorVal UInt16 := tensorToTensorVal { c := cc, h := hc, w := wc }
    (fun c0 r0 col0 => words.getD (flatIdx4D { c := cc, h := hc, w := wc } c0.val r0.val col0.val) 0x0000)
  let p1 : List DagAneNode × ValueId × ValueId :=
    if ch > 1 then ([DagAneNode.reshape nid0 (nid0 + 1) flatD preTrD false], nid0 + 1, nid0 + 2) else ([], nid0, nid0 + 1)
  let curV1 := p1.2.1; let v2 := p1.2.2
  let p2 : List DagAneNode × ValueId × ValueId :=
    if cc > 1 then ([DagAneNode.reshape v2 (v2 + 1) postTrD { c := cc, h := hc, w := wc } false], v2 + 1, v2 + 2) else ([], v2, v2 + 1)
  let finalV := p2.2.1; let nid2 := p2.2.2
  let envA := if ch > 1 then Env.set (Env.set cEnvExt nid0 t0) (nid0 + 1) tPre else Env.set cEnvExt nid0 t0
  let envC := if cc > 1 then Env.set (Env.set envA v2 tPost) (v2 + 1) tFinal else Env.set envA v2 tPost
  rcases optStep_bnds (cond := ch > 1) [DagAneNode.reshape nid0 (nid0 + 1) flatD preTrD false] [] nid0 with ⟨hCurV1Ge, hCurV1Lt, hNid0LtV2⟩
  rcases optStep_bnds (cond := cc > 1) [DagAneNode.reshape v2 (v2 + 1) postTrD { c := cc, h := hc, w := wc } false] [] v2 with ⟨hFinalVGe, hFinalVLt, hV2LtNid2⟩
  have hNid0LtNid2 : nid0 < nid2 := Nat.lt_trans hNid0LtV2 hV2LtNid2
  have hEnvC_of_lt_v2 : ∀ v < v2, envC v = envA v := fun _ hv => envSetOpt2_lt envA v2 tPost tFinal hv
  have hAgreeLt : ∀ v < nid0, envC v = cEnvExt v := fun v hv =>
    (hEnvC_of_lt_v2 v (Nat.lt_trans hv hNid0LtV2)).trans (envSetOpt2_lt cEnvExt nid0 t0 tPre hv)
  have hEnvC_v0 : envC nid0 = some t0 := (hEnvC_of_lt_v2 nid0 hNid0LtV2).trans (envSetOpt2_at cEnvExt nid0 t0 tPre)
  have hEnvC_v2 : envC v2 = some tPost := envSetOpt2_at envA v2 tPost tFinal
  have hEnvC_curV1 : ∃ (tCur : TensorVal UInt16) (hCurSh : tCur.shape = [1, wc, ch, 1]),
      envC curV1 = some tCur ∧ ∀ (wIdx : Fin wc) (chIdx : Fin ch) (u : Fin 1),
        tensorValToTensor preTrD tCur hCurSh wIdx chIdx u = words.getD (chIdx.val * wc + wIdx.val) 0x0000 := by
    by_cases hChGt : ch > 1
    · refine ⟨tPre, rfl, ?_, fun wIdx chIdx u => tensorToTensorVal_data_flatIdx4D preTrD _ wIdx chIdx u⟩
      rw [hEnvC_of_lt_v2 curV1 hCurV1Lt, show curV1 = nid0 + 1 by dsimp only [curV1, p1]; simp only [hChGt, ↓reduceIte]]
      dsimp only [envA]; simp only [hChGt, ↓reduceIte, envSet_self]
    · have hChEq1 : ch = 1 := Nat.le_antisymm (Nat.not_lt.mp hChGt) hChPos
      have hFlatEqPre : flatD = preTrD := by dsimp only [flatD, preTrD, total]; rw [hChEq1, Nat.one_mul]
      refine ⟨t0, by rw [show t0.shape = [1, flatD.c, flatD.h, flatD.w] from rfl, hFlatEqPre],
        (show curV1 = nid0 by dsimp only [curV1, p1]; simp only [hChGt, ↓reduceIte]) ▸ hEnvC_v0, fun wIdx chIdx u => ?_⟩
      rw [tensorValToTensor_cast hFlatEqPre]
      have hci0 : chIdx.val = 0 := Nat.lt_one_iff.mp (hChEq1 ▸ chIdx.isLt)
      have hpk := packMatConstWords_getD (words := words) wIdx.isLt chIdx.isLt
      rwa [show wIdx.val * ch + chIdx.val = wIdx.val by rw [hci0, hChEq1, Nat.mul_one, Nat.add_zero]] at hpk
  have hEnvC_finalV : ∃ (tMat : TensorVal UInt16) (hsh : tMat.shape = [1, cc, hc, wc]),
      envC finalV = some tMat ∧ ∀ (c0 : Fin cc) (r0 : Fin hc) (col0 : Fin wc),
        tensorValToTensor { c := cc, h := hc, w := wc } tMat hsh c0 r0 col0 =
          words.getD (flatIdx4D { c := cc, h := hc, w := wc } c0.val r0.val col0.val) 0x0000 := by
    by_cases hCcGt : cc > 1
    · exact ⟨tFinal, rfl, by rw [show finalV = v2 + 1 by dsimp only [finalV, p2]; simp only [hCcGt, ↓reduceIte]]; dsimp only [envC]; simp only [hCcGt, ↓reduceIte, envSet_self],
        fun c0 r0 col0 => tensorToTensorVal_data_flatIdx4D { c := cc, h := hc, w := wc } _ c0 r0 col0⟩
    · have hCcEq1 : cc = 1 := Nat.le_antisymm (Nat.not_lt.mp hCcGt) hcPos
      have hPostEq : postTrD = { c := cc, h := hc, w := wc } := by dsimp only [postTrD, ch]; rw [hCcEq1, Nat.one_mul]
      refine ⟨tPost, by rw [show tPost.shape = [1, postTrD.c, postTrD.h, postTrD.w] from rfl, hPostEq],
        (show finalV = v2 by dsimp only [finalV, p2]; simp only [hCcGt, ↓reduceIte]) ▸ hEnvC_v2, fun c0 r0 col0 => ?_⟩
      have hc0 : c0.val = 0 := Nat.lt_one_iff.mp (hCcEq1 ▸ c0.isLt)
      rw [tensorValToTensor_cast hPostEq]; simp only [flatIdx4D, hc0, Nat.zero_mul, Nat.zero_add]
  refine ⟨envC, Nat.le_of_lt hNid0LtNid2, Nat.le_trans hBaseLe (Nat.le_trans (Nat.le_of_lt hNid0LtV2) hFinalVGe),
    hFinalVLt, hAgreeLt, hEnvC_finalV, fun cn hcn => ?_⟩
  simp only [List.mem_append, List.mem_singleton] at hcn
  rcases hcn with ((rfl | hRs1) | rfl) | hRs2
  · exact ⟨coreNodeSatisfied_zeroWeightConstConv hTotPos hAncLog (by rw [hAgreeLt ancVid hAncLt, hAncLookup]) hEnvC_v0 hPackedQ15,
      hBaseLe, hNid0LtNid2, inIds_single_ok hAncLo (Nat.lt_trans hAncLt hNid0LtNid2)⟩
  · by_cases hChGt : cc * hc > 1
    · simp only [hChGt, ↓reduceIte, List.mem_singleton] at hRs1; subst hRs1
      have hV2Eq : v2 = nid0 + 2 := by dsimp only [v2, p1, ch]; simp only [hChGt, ↓reduceIte]
      have h1LtV2 : nid0 + 1 < v2 := hV2Eq ▸ Nat.lt_succ_self (nid0 + 1)
      have hEnvC_pre : envC (nid0 + 1) = some tPre := by
        rw [hEnvC_of_lt_v2 (nid0 + 1) h1LtV2]; dsimp only [envA, ch]; simp only [hChGt, ↓reduceIte, envSet_self]
      exact ⟨coreNodeSatisfied_reshape_flat11 (fIn := fun i => packed.getD i.val 0x0000) hTotPos hwPos hChPos (Nat.mul_comm ch wc)
          hEnvC_v0 hEnvC_pre (fun wIdx chIdx _ _ => (packMatConstWords_getD wIdx.isLt chIdx.isLt).symm),
        Nat.le_trans hBaseLe (Nat.le_succ _), Nat.lt_trans h1LtV2 hV2LtNid2, inIds_single_ok hBaseLe hNid0LtNid2⟩
    · simp only [hChGt, ↓reduceIte] at hRs1; cases hRs1
  · obtain ⟨tCur, hCurSh, hEnvCur, hCurVal⟩ := hEnvC_curV1
    refine ⟨⟨tCur, tPost, hCurSh.symm ▸ logicalToDims_of_4D (d := preTrD) ⟨hwPos, hChPos, Nat.zero_lt_one⟩,
        logicalToDims_of_4D (d := postTrD) ⟨Nat.zero_lt_one, hChPos, hwPos⟩, hEnvCur, hEnvC_v2, fun c0 chIdx wIdx => ?_⟩,
      Nat.le_trans hBaseLe (Nat.le_of_lt hNid0LtV2), hV2LtNid2,
      inIds_single_ok (Nat.le_trans hBaseLe hCurV1Ge) (Nat.lt_trans hCurV1Lt hV2LtNid2)⟩
    change tPost.data _ = if h : wIdx.val < wc ∧ chIdx.val < cc * hc ∧ c0.val < 1 then _ else _
    rw [tensorToTensorVal_data_flatIdx4D postTrD _ c0 chIdx wIdx,
      dite_eq_left_of_eq_true (eq_true ⟨wIdx.isLt, chIdx.isLt, c0.isLt⟩)]
    exact (hCurVal wIdx chIdx c0).symm
  · by_cases hCcGt : cc > 1
    · simp only [hCcGt, ↓reduceIte, List.mem_singleton] at hRs2; subst hRs2
      have hEnvC_fin : envC (v2 + 1) = some tFinal := by dsimp only [envC]; simp only [hCcGt, ↓reduceIte, envSet_self]
      have hNid2Eq : nid2 = v2 + 2 := by dsimp only [nid2, p2]; simp only [hCcGt, ↓reduceIte]
      refine ⟨⟨⟨Nat.zero_lt_one, hChPos, hwPos⟩, by dsimp only [postTrD, ch]; rw [Nat.one_mul], tPost, tFinal,
          logicalToDims_of_4D (d := postTrD) ⟨Nat.zero_lt_one, hChPos, hwPos⟩,
          logicalToDims_of_4D (d := { c := cc, h := hc, w := wc }) ⟨hcPos, hhPos, hwPos⟩,
          hEnvC_v2, hEnvC_fin, fun c0 r0 col0 => ?_⟩,
        Nat.le_trans hBaseLe (Nat.le_trans (Nat.le_of_lt hNid0LtV2) (Nat.le_succ _)),
        by change v2 + 1 < nid2; rw [hNid2Eq]; exact Nat.lt_succ_self _,
        inIds_single_ok (Nat.le_trans hBaseLe (Nat.le_of_lt hNid0LtV2)) hV2LtNid2⟩
      change tFinal.data _ = _; rw [tensorToTensorVal_data_flatIdx4D { c := cc, h := hc, w := wc } _ c0 r0 col0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      let flat := (c0.val * hc + r0.val) * wc + col0.val
      have hFlatEq : flatIdx4D { c := cc, h := hc, w := wc } c0.val r0.val col0.val = flat := by
        unfold flatIdx4D; dsimp only [flat]; rw [Nat.add_mul, Nat.mul_assoc]
      have hFlatLt : flat < ch * wc := by
        have := flatIdx4D_lt { c := cc, h := hc, w := wc } c0 r0 col0
        rw [shapeProd_dimsToShape4D, hFlatEq, ← Nat.mul_assoc] at this; exact this
      have hIdxP : flatIdx4D postTrD (flat / (ch * wc)) (flat % (ch * wc) / wc) (flat % (ch * wc) % wc) =
          flatIdx4D postTrD 0 (c0.val * hc + r0.val) col0.val := by
        rw [Nat.div_eq_of_lt hFlatLt, Nat.mod_eq_of_lt hFlatLt, mul_add_div col0.isLt, mul_add_mod col0.isLt]
      rw [hFlatEq]
      calc words.getD flat 0x0000
          = tPost.data ⟨flatIdx4D postTrD 0 (c0.val * hc + r0.val) col0.val, _⟩ :=
            (tensorToTensorVal_data_flatIdx4D postTrD (fun _ chIdx wIdx => words.getD (chIdx.val * wc + wIdx.val) 0x0000)
              ⟨0, Nat.zero_lt_one⟩ ⟨c0.val * hc + r0.val, mul_add_lt_mul c0.isLt r0.isLt⟩ col0).symm
        _ = tPost.data _ := by congr 1; exact Fin.ext hIdxP.symm
    · simp only [hCcGt, ↓reduceIte] at hRs2; cases hRs2

private theorem extractConstWChunk_size (cDims : TensorDims) (words : Array UInt16) (w0 cw : Nat) :
    (extractConstWChunk cDims words w0 cw).size = cDims.c * (cDims.h * cw) := by
  unfold extractConstWChunk; rw [Array.size_ofFn, Nat.mul_assoc]

private theorem extractConstWChunk_getD {cDims : TensorDims} {words : Array UInt16}
    {w0 cw : Nat} (ch : Fin cDims.c) (r : Fin cDims.h) (col : Fin cw) :
    (extractConstWChunk cDims words w0 cw).getD (flatIdx4D { cDims with w := cw } ch.val r.val col.val) 0x0000 =
      words.getD (flatIdx4D cDims ch.val r.val (w0 + col.val)) 0x0000 := by
  have hFlatEq : flatIdx4D { cDims with w := cw } ch.val r.val col.val = (ch.val * cDims.h + r.val) * cw + col.val := by
    unfold flatIdx4D; dsimp only; rw [Nat.add_mul, Nat.mul_assoc]
  have hlt : flatIdx4D { cDims with w := cw } ch.val r.val col.val < cDims.c * cDims.h * cw := by
    have h1 := flatIdx4D_lt { cDims with w := cw } ch r col
    rw [shapeProd_dimsToShape4D] at h1; dsimp only at h1; rwa [Nat.mul_assoc]
  rw [Array.getD_eq_getD_getElem?]; unfold extractConstWChunk
  rw [Array.getElem?_ofFn, dite_eq_left_of_eq_true (eq_true hlt), Option.getD_some]; dsimp only
  rw [hFlatEq, mul_add_div col.isLt, mul_add_mod col.isLt,
    show (ch.val * cDims.h + r.val) * cDims.w + w0 + col.val = flatIdx4D cDims ch.val r.val (w0 + col.val) by
      unfold flatIdx4D; rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]]

private theorem q15BiasRoundtripOk_extractConstWChunk {cDims : TensorDims} {words : Array UInt16}
    {w0 cw : Nat} (hcwPos : 0 < cw) (hBound : w0 + cw ≤ cDims.w)
    (hSz : words.size = cDims.c * (cDims.h * cDims.w)) (hQ15 : q15BiasRoundtripOk words = true) :
    q15BiasRoundtripOk (extractConstWChunk cDims words w0 cw) = true := by
  unfold q15BiasRoundtripOk; rw [Array.all_eq_true]; intro i hi
  have hi' : i < cDims.c * cDims.h * cw := by rwa [extractConstWChunk, Array.size_ofFn] at hi
  have hSrcLt : (i / cw) * cDims.w + w0 + i % cw < words.size := by
    rw [hSz, ← Nat.mul_assoc, Nat.add_assoc]
    exact mul_add_lt_mul (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]))
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt _ hcwPos) w0) hBound)
  simp only [extractConstWChunk, Array.getElem_ofFn, beq_iff_eq]; exact q15BiasRoundtripOk_getD hQ15 hSrcLt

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
          ∀ v ∈ cn.inIds, synthBase ≤ v ∧ v < nid1) := by
  intro rem
  induction rem with
  | zero =>
    intro ci nid0 cEnvExt _ _ _ hSum
    have hGe : cDims.w ≤ ci * 128 := by
      rw [show ci = ceilDiv cDims.w 128 from Nat.add_zero ci ▸ hSum]
      exact StripHelpers.ceilDiv_mul_ge (Nat.zero_lt_succ 127)
    exact ⟨cEnvExt, [], Nat.le_refl _, fun _ _ => rfl, trivial, (fun _ hm => by cases hm),
      (fun _ _ col hcol => absurd col.isLt (Nat.not_lt_of_ge (Nat.le_trans hGe hcol))), (fun _ hm => by cases hm)⟩
  | succ rem ih =>
    intro ci nid0 cEnvExt hBaseLe hAncLt hAncEnv hSum
    unfold buildWideConstChunks; dsimp only
    let w0 := ci * 128
    let cw := min 128 (cDims.w - w0)
    let chunkD : TensorDims := { cDims with w := cw }
    let subWords := extractConstWChunk cDims words w0 cw
    have hw0Lt : w0 < cDims.w :=
      StripHelpers.stripOutBand_lt_full (Nat.zero_lt_succ 127) (hSum ▸ Nat.lt_add_of_pos_right (Nat.succ_pos rem))
    have hcwPos : 0 < cw := Nat.lt_min.mpr ⟨Nat.zero_lt_succ 127, Nat.sub_pos_of_lt hw0Lt⟩
    have hcwBound : w0 + cw ≤ cDims.w :=
      calc w0 + cw ≤ w0 + (cDims.w - w0) := Nat.add_le_add_left (Nat.min_le_right 128 _) w0
        _ = cDims.w := Nat.add_sub_of_le (Nat.le_of_lt hw0Lt)
    have hCh := buildMaterializeConstDagNodes_satisfies (synthBase := synthBase) (nid0 := nid0)
      (ancVid := ancVid) (cDims := chunkD) (words := subWords) (cEnvExt := cEnvExt)
      hBaseLe hAncLo hAncLt hAncEnv ⟨hPos.1, hPos.2.1, hcwPos⟩
      (extractConstWChunk_size cDims words w0 cw)
      (q15BiasRoundtripOk_extractConstWChunk hcwPos hcwBound hSz hQ15)
    generalize hChRes : buildMaterializeConstDagNodes ancVid chunkD subWords nid0 = chRes at hCh ⊢
    rcases chRes with ⟨chNodes, chVid, nid1⟩; dsimp only at hCh ⊢
    rcases hCh with ⟨cEnv1, hNid1Ge, hCvLo, hCvLt, hAgree1, ⟨tCh, hChSh, hChEnv, hChData⟩, hChNodes⟩
    have hAncEnv1 : ∃ tAnc, cEnv1 ancVid = some tAnc ∧ tAnc.shape = [1, 1, 1, 1] := by
      rcases hAncEnv with ⟨tAnc, h1, h2⟩; exact ⟨tAnc, (hAgree1 ancVid hAncLt).trans h1, h2⟩
    have hRest := ih (ci + 1) nid1 cEnv1 (Nat.le_trans hBaseLe hNid1Ge) (Nat.lt_of_lt_of_le hAncLt hNid1Ge) hAncEnv1
      ((Nat.add_right_comm ci 1 rem).trans hSum)
    generalize hRestR : buildWideConstChunks ancVid cDims words (ci + 1) rem nid1 = restRes at hRest ⊢
    rcases restRes with ⟨restNodes, restIds, restDims, nid2⟩; dsimp only at hRest ⊢
    rcases hRest with ⟨cEnv2, tsRest, hNid2Ge, hAgree2, hCciRest, hIdsRest, hPixRest, hRestNodes⟩
    have hChLog : logicalToDims? tCh.shape = some chunkD :=
      hChSh.symm ▸ logicalToDims_of_4D (d := chunkD) ⟨hPos.1, hPos.2.1, hcwPos⟩
    refine ⟨cEnv2, ⟨chunkD, tensorValToTensorLogical chunkD tCh hChLog⟩ :: tsRest,
      Nat.le_trans hNid1Ge hNid2Ge,
      fun v hv => (hAgree2 v (Nat.lt_of_lt_of_le hv hNid1Ge)).trans (hAgree1 v hv),
      ⟨rfl, ⟨tCh, hChLog, (hAgree2 chVid hCvLt).trans hChEnv, fun _ _ _ => rfl⟩, hCciRest⟩,
      fun v hv => by
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact ⟨hCvLo, Nat.lt_of_lt_of_le hCvLt hNid2Ge⟩
        · exact hIdsRest v hv',
      fun ch r col hColGe => ?_,
      fun cn hcn => by
        rcases List.mem_append.mp hcn with h1 | h2
        · exact synthNodes_lift hNid2Ge hAgree2 hChNodes cn h1
        · exact hRestNodes cn h2⟩
    unfold evalHwConcatPixel
    simp only [show (3 : Nat) ≠ 2 from Nat.succ_ne_self 2, ↓reduceIte]
    by_cases hlt : col.val - ci * 128 < cw
    · rw [dite_eq_left_of_eq_true (eq_true ⟨hlt, rfl, rfl⟩)]
      change tensorValToTensor chunkD tCh hChSh ch r ⟨col.val - ci * 128, hlt⟩ = _
      rw [hChData ch r ⟨col.val - ci * 128, hlt⟩, extractConstWChunk_getD,
        Nat.add_sub_of_le hColGe]
    · rw [dite_eq_right_of_eq_false (eq_false fun h => hlt h.1)]
      have hcwLe : cw ≤ col.val - ci * 128 := Nat.le_of_not_lt hlt
      have hCw128 : cw = 128 := by
        by_cases h128 : 128 ≤ cDims.w - w0
        · exact Nat.min_eq_left h128
        · exact absurd col.isLt (Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_eq (Nat.add_sub_of_le (Nat.le_of_lt hw0Lt)).symm)
            (Nat.le_trans (Nat.add_le_add_left (Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge h128)) ▸ hcwLe) w0)
              (Nat.le_of_eq (Nat.add_sub_of_le hColGe)))))
      have hColGe1 : (ci + 1) * 128 ≤ col.val := by
        rw [Nat.add_mul, Nat.one_mul, ← Nat.add_sub_of_le hColGe]
        exact Nat.add_le_add_left (hCw128 ▸ hcwLe) (ci * 128)
      rw [show col.val - ci * 128 - chunkD.w = col.val - (ci + 1) * 128 by
        change col.val - ci * 128 - cw = _; rw [hCw128, Nat.sub_sub, ← Nat.succ_mul]]
      exact hPixRest ch r col hColGe1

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
      (ceilDiv cDims.w 128) 0 nid0 cEnvExt hBaseLe hAncLt hAncEnv (Nat.zero_add _)
    generalize hRes : buildWideConstChunks ancVid cDims words 0 (ceilDiv cDims.w 128) nid0 = res at hChunks ⊢
    rcases res with ⟨chNodes, chIds, chDims, nid1⟩; dsimp only at hChunks ⊢
    rcases hChunks with ⟨cEnv1, ts, hNid1Ge, hAgree1, hCci, hIds, hPix, hChNodes⟩
    let tMat : TensorVal UInt16 := tensorToTensorVal cDims
      (fun ch r col => words.getD (flatIdx4D cDims ch.val r.val col.val) 0x0000)
    have hTMatLog : logicalToDims? tMat.shape = some cDims := logicalToDims_of_4D hPos
    let cEnv2 := Env.set cEnv1 nid1 tMat
    have hAgree2 : ∀ v < nid1, cEnv2 v = cEnv1 v := fun v hv => envSet_ne _ (Nat.ne_of_lt hv) _
    refine ⟨cEnv2, Nat.le_trans hNid1Ge (Nat.le_succ _), Nat.le_trans hBaseLe hNid1Ge, Nat.lt_succ_self _,
      fun v hv => (hAgree2 v (Nat.lt_of_lt_of_le hv hNid1Ge)).trans (hAgree1 v hv),
      ⟨tMat, rfl, envSet_self .., fun ch r col => tensorToTensorVal_data_flatIdx4D cDims _ ch r col⟩,
      fun cn hcn => ?_⟩
    rcases List.mem_append.mp hcn with h1 | h2
    · exact synthNodes_lift (Nat.le_succ _) hAgree2 hChNodes cn h1
    · simp only [List.mem_singleton] at h2; subst h2
      refine ⟨⟨tMat, hTMatLog, ts, envSet_self ..,
          coreConcatInputs_of_agree hCci (fun v hv => hAgree2 v (hIds v hv).2),
          fun ch r col => ?_⟩,
        Nat.le_trans hBaseLe hNid1Ge, Nat.lt_succ_self _,
        fun v hv => ⟨(hIds v hv).1, Nat.lt_succ_of_lt (hIds v hv).2⟩⟩
      simp only [show ((3 : Nat) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      rw [show tensorValToTensorLogical cDims tMat hTMatLog ch r col =
        words.getD (flatIdx4D cDims ch.val r.val col.val) 0x0000 from
        tensorToTensorVal_data_flatIdx4D cDims _ ch r col]
      have h0 := hPix ch r col (Nat.zero_le _)
      rw [Nat.zero_mul, Nat.sub_zero] at h0; exact h0.symm

-- ============================================================================
-- 5. Step Soundness for Constant-Operand `CoreOp.elemBinary` (`extractCoreConstBinary_step`)
-- ============================================================================

private theorem uniformFiniteF16_spec {words : Array UInt16} {scBits : UInt16} (h : uniformFiniteF16? words = some scBits) :
    f16IsFinite scBits = true ∧ ∀ i < words.size, canonicalZeroF16 (words.getD i 0x0000) = scBits := by
  unfold uniformFiniteF16? at h; rcases option_dite_some h with ⟨_, h⟩
  rcases option_ite_some_none h with ⟨hcond, hEq⟩; cases hEq; simp only [Bool.and_eq_true] at hcond
  refine ⟨hcond.1, fun i hi => ?_⟩
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
  exact beq_iff_eq.mp (Array.all_eq_true.mp hcond.2 i hi)

private theorem bget_same_dims {d : TensorDims} (t : Tensor UInt16 d) (hb : BcastValid d d) (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    t.bget hb ch r col = t ch r col := by
  unfold Tensor.bget Machine.bcastIdx
  have h1 : ∀ (n : Nat) (i : Fin n), (if n == 1 then 0 else i.val) = i.val := fun n i => by
    by_cases h : (n == 1) = true
    · simp only [h, ↓reduceIte]; exact (Nat.lt_one_iff.mp (beq_iff_eq.mp h ▸ i.isLt)).symm
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
  congr 1 <;> (apply Fin.ext; dsimp only; exact h1 _ _)

private theorem eval_opt_dep_match_eq {α β : Type} {M : ∀ (o : Option α), (o = none → β) → ((a : α) → o = some a → β) → β}
    {x : Option α} {a : α} {r : β} {f0 : x = none → β} {f1 : (a' : α) → x = some a' → β}
    (hx : x = some a) (h : M x f0 f1 = r) :
    M (some a) (fun h => f0 (hx.trans h)) (fun a' h => f1 a' (hx.trans h)) = r := by subst hx; exact h

private theorem evalCoreBinaryVal_unpack
    {bop : ElemBinaryOp} {lhsVal rhsVal tyVal : TensorVal UInt16} {outTy : TensorType}
    {lhsDims rhsDims outDims : TensorDims} (hFp16 : outTy.dtype = .fp16)
    (hMaxLen : max lhsVal.shape.length rhsVal.shape.length = outTy.shape.toList.length)
    (hOutLog : logicalToDims? outTy.shape.toList = some outDims)
    (hAlignL : alignToLogical? lhsVal.shape outTy.shape.toList = some lhsDims)
    (hAlignR : alignToLogical? rhsVal.shape outTy.shape.toList = some rhsDims)
    (hLProd : shapeProd lhsVal.shape = lhsDims.c * (lhsDims.h * lhsDims.w))
    (hRProd : shapeProd rhsVal.shape = rhsDims.c * (rhsDims.h * rhsDims.w))
    (hOutBcast : outDims = bcastDims lhsDims rhsDims) (hBxL : BcastValid lhsDims outDims)
    (hBxR : BcastValid rhsDims outDims) (hTyLog : logicalToDims? tyVal.shape = some outDims)
    (hEval : evalCoreBinaryVal bop lhsVal rhsVal outTy = some [tyVal]) :
    (∀ peBin, coreBinaryToPeBinOp? bop = some peBin →
      ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        tensorValToTensorLogical outDims tyVal hTyLog ch r col =
          peF16Binary (peBinOpToMachine peBin)
            ((tensorValToTensorAligned lhsDims lhsVal hLProd).bget hBxL ch r col)
            ((tensorValToTensorAligned rhsDims rhsVal hRProd).bget hBxR ch r col)) ∧
    (coreBinaryToPeBinOp? bop = none →
      ∃ invAct, extractNeActOp? (.lut .inverse) = some invAct ∧
        ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
          tensorValToTensorLogical outDims tyVal hTyLog ch r col =
            peF16Binary .mul
              ((tensorValToTensorAligned lhsDims lhsVal hLProd).bget hBxL ch r col)
              (invAct.eval ((tensorValToTensorAligned rhsDims rhsVal hRProd).bget hBxR ch r col))) := by
  unfold evalCoreBinaryVal at hEval
  simp only [show (outTy.dtype != .fp16) = false by rw [hFp16]; rfl,
    show (max lhsVal.shape.length rhsVal.shape.length != outTy.shape.toList.length) = false by
      rw [hMaxLen]; exact bne_self_eq_false _,
    Bool.false_eq_true, ↓reduceIte] at hEval
  have hEval := eval_opt_dep_match_eq hOutLog hEval
  dsimp only at hEval
  rw [hAlignL, hAlignR] at hEval; dsimp only at hEval
  rw [dite_eq_left_of_eq_true (h := eq_true ⟨hLProd, hRProd, hOutBcast⟩),
    dite_eq_left_of_eq_true (h := eq_true ⟨hBxL, hBxR⟩)] at hEval
  refine ⟨fun peBin hbin ch r col => ?_, fun hnone => ?_⟩
  · rw [hbin] at hEval; dsimp only at hEval
    have hEq := List.cons.inj (Option.some.inj hEval) |>.1; subst hEq
    rw [tensorValToTensorLogical_tensorToTensorValLogical]
  · rw [hnone] at hEval; dsimp only at hEval
    cases hInv : extractNeActOp? (.lut .inverse) with
    | none => rw [hInv] at hEval; cases hEval
    | some invAct =>
      rw [hInv] at hEval; dsimp only at hEval
      have hEq := List.cons.inj (Option.some.inj hEval) |>.1; subst hEq
      exact ⟨invAct, rfl, fun ch r col => by rw [tensorValToTensorLogical_tensorToTensorValLogical]⟩

private theorem option_ite_some_eq {α : Type} {c : Bool} {x y : α} (h : (if c = true then some x else none) = some y) :
    c = true ∧ x = y := ⟨(option_ite_some_none h).1, Option.some.inj (option_ite_some_none h).2⟩

private def ancStepTuple (mat : CoreMatState) (nextSynthId : ValueId) : List DagAneNode × ValueId × Option ValueId × ValueId :=
  match mat.anchor? with
  | some av => ([], av, some av, nextSynthId)
  | none => ([DagAneNode.constAnchor mat.in0Id nextSynthId mat.in0Dims], nextSynthId, some nextSynthId, nextSynthId + 1)

private def matStepTuple (mat : CoreMatState) (cId : ValueId) (cDims : TensorDims) (cWords : Array UInt16) (nextSynthId : ValueId) :
    List DagAneNode × ValueId × CoreMatState × ValueId :=
  match lookupMatConst mat.matCache cId cDims with
  | some existingVid => ([], existingVid, mat, nextSynthId)
  | none =>
    let (ancNodes, ancVid, ancOpt, nid0) := ancStepTuple mat nextSynthId
    let (chunkNodes, mv, nidC) := buildMaterializeConst4DDagNodes ancVid cDims cWords nid0
    (ancNodes ++ chunkNodes, mv, { mat with anchor? := ancOpt, matCache := (cId, cDims, mv) :: mat.matCache }, nidC)

private theorem ensureAnchor_step {synthBase nextSynthId : ValueId} {sEnv : CoreShapeEnv} {constEnv : CoreConstEnv}
    {cEnv cEnvExt : Env UInt16} {mat : CoreMatState} (hBaseLe : synthBase ≤ nextSynthId)
    (hShapeLt : ∀ p ∈ sEnv, p.1 < synthBase) (htyped : CoreEnvTyped sEnv cEnv)
    (hExtAgree : ∀ v < synthBase, cEnvExt v = cEnv v) (hMatValid : CoreMatStateValid synthBase nextSynthId sEnv constEnv cEnvExt mat) :
    let (ancNodes, ancVid, ancOpt, nid0) := ancStepTuple mat nextSynthId
    ∃ cEnvAnc : Env UInt16, nextSynthId ≤ nid0 ∧ synthBase ≤ ancVid ∧ ancVid < nid0 ∧
      (∀ v < nextSynthId, cEnvAnc v = cEnvExt v) ∧ (∃ tAnc, cEnvAnc ancVid = some tAnc ∧ tAnc.shape = [1, 1, 1, 1]) ∧
      (∀ av, ancOpt = some av → synthBase ≤ av ∧ av < nid0 ∧ ∃ tAnc, cEnvAnc av = some tAnc ∧ tAnc.shape = [1, 1, 1, 1]) ∧
      (∀ cn ∈ ancNodes, CoreNodeSatisfied cEnvAnc cn ∧ synthBase ≤ cn.outId ∧ cn.outId < nid0 ∧
        ∀ v ∈ cn.inIds, v < nid0 ∧ (v < synthBase → (lookupLogicalShape sEnv v).isSome = true)) := by
  unfold ancStepTuple; cases hAnc : mat.anchor? with
  | some av =>
    obtain ⟨hLo, hHi, tAnc, hEnv, hSh⟩ := hMatValid.2.1 av hAnc
    exact ⟨cEnvExt, Nat.le_refl _, hLo, hHi, fun _ _ => rfl, ⟨tAnc, hEnv, hSh⟩,
      fun _ h => by cases h; exact ⟨hLo, hHi, tAnc, hEnv, hSh⟩, fun _ hm => by cases hm⟩
  | none =>
    obtain ⟨in0Log, hIn0Sh⟩ := hMatValid.1; obtain ⟨tIn0, hIn0Env, _, hIn0Log⟩ := htyped mat.in0Id in0Log mat.in0Dims hIn0Sh
    have hIn0Pos := logicalToDims_pos hIn0Log
    have hIn0Lt : mat.in0Id < synthBase := by obtain ⟨p, hp, hpid⟩ := lookupLogicalShape_mem_id hIn0Sh; rw [← hpid]; exact hShapeLt p hp
    let tAnc : TensorVal UInt16 := tensorToTensorVal { c := 1, h := 1, w := 1 }
      (fun _ _ _ => neNorm (tensorValToTensorLogical mat.in0Dims tIn0 hIn0Log ⟨0, hIn0Pos.1⟩ ⟨0, hIn0Pos.2.1⟩ ⟨0, hIn0Pos.2.2⟩))
    let envAnc := Env.set cEnvExt nextSynthId tAnc
    have hAgreeAnc : ∀ v < nextSynthId, envAnc v = cEnvExt v := fun v hv => envSet_ne _ (Nat.ne_of_lt hv) _
    refine ⟨envAnc, Nat.le_succ _, hBaseLe, Nat.lt_succ_self _, hAgreeAnc, ⟨tAnc, envSet_self .., rfl⟩,
      fun _ h => by cases h; exact ⟨hBaseLe, Nat.lt_succ_self _, tAnc, envSet_self .., rfl⟩, fun cn hcn => ?_⟩
    cases List.mem_singleton.mp hcn
    exact ⟨⟨hIn0Pos.1, hIn0Pos.2.1, hIn0Pos.2.2, tIn0, tAnc, hIn0Log,
        logicalToDims_of_4D (d := { c := 1, h := 1, w := 1 }) ⟨Nat.zero_lt_one, Nat.zero_lt_one, Nat.zero_lt_one⟩,
        by rw [hAgreeAnc mat.in0Id (Nat.lt_of_lt_of_le hIn0Lt hBaseLe), hExtAgree mat.in0Id hIn0Lt]; exact hIn0Env,
        envSet_self .., fun ch r col => tensorToTensorVal_data_flatIdx4D { c := 1, h := 1, w := 1 } _ ch r col⟩,
      hBaseLe, Nat.lt_succ_self _, fun v hv => by
        cases List.mem_singleton.mp hv
        exact ⟨Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hIn0Lt hBaseLe), fun _ => by rw [hIn0Sh]; rfl⟩⟩

private theorem materializeConst_step {synthBase nextSynthId : ValueId} {sEnv : CoreShapeEnv} {constEnv : CoreConstEnv}
    {cEnv cEnvExt : Env UInt16} {mat : CoreMatState} {cId : ValueId} {cDims : TensorDims} {cSh : List Nat} {cWords : Array UInt16}
    (hBaseLe : synthBase ≤ nextSynthId) (hShapeLt : ∀ p ∈ sEnv, p.1 < synthBase) (htyped : CoreEnvTyped sEnv cEnv)
    (hExtAgree : ∀ v < synthBase, cEnvExt v = cEnv v) (hCLu : lookupCoreConst constEnv cId = some (cSh, cWords))
    (hCPos : 0 < cDims.c ∧ 0 < cDims.h ∧ 0 < cDims.w) (hCWordsSz : cWords.size = cDims.c * (cDims.h * cDims.w))
    (hQ15 : q15BiasRoundtripOk cWords = true) (hMatValid : CoreMatStateValid synthBase nextSynthId sEnv constEnv cEnvExt mat) :
    let (matNodes, matVid, mat1, nid1) := matStepTuple mat cId cDims cWords nextSynthId
    ∃ cEnvMat : Env UInt16, nextSynthId ≤ nid1 ∧ synthBase ≤ matVid ∧ matVid < nid1 ∧
      (∀ v < nextSynthId, cEnvMat v = cEnvExt v) ∧ CoreMatStateValid synthBase nid1 sEnv constEnv cEnvMat mat1 ∧
      (∃ (tMat : TensorVal UInt16) (hsh : logicalToDims? tMat.shape = some cDims),
        cEnvMat matVid = some tMat ∧ ∀ (ch : Fin cDims.c) (r : Fin cDims.h) (col : Fin cDims.w),
          tensorValToTensorLogical cDims tMat hsh ch r col = cWords.getD (flatIdx4D cDims ch.val r.val col.val) 0x0000) ∧
      (∀ cn ∈ matNodes, CoreNodeSatisfied cEnvMat cn ∧ synthBase ≤ cn.outId ∧ cn.outId < nid1 ∧
        ∀ v ∈ cn.inIds, v < nid1 ∧ (v < synthBase → (lookupLogicalShape sEnv v).isSome = true)) := by
  unfold matStepTuple
  cases hCacheLu : lookupMatConst mat.matCache cId cDims with
  | some existingVid =>
    obtain ⟨hLo, hHi, sh', ws', hCLu', _, tMat, hsh, hEnv, hData⟩ :=
      hMatValid.2.2 cId cDims existingVid hCacheLu
    rw [hCLu] at hCLu'; cases hCLu'
    exact ⟨cEnvExt, Nat.le_refl _, hLo, hHi, fun _ _ => rfl, hMatValid,
      ⟨tMat, hsh, hEnv, hData⟩, fun _ hm => by cases hm⟩
  | none =>
    have hAnc := ensureAnchor_step hBaseLe hShapeLt htyped hExtAgree hMatValid
    generalize hAncT : ancStepTuple mat nextSynthId = ancTuple at hAnc ⊢
    rcases ancTuple with ⟨ancNodes, ancVid, ancOpt, nid0⟩; dsimp only at hAnc ⊢
    obtain ⟨cEnvAnc, hNid0Ge, hAncLo, hAncLt, hAncAgree, hAncEnv, hAncOptV, hAncNodes⟩ := hAnc
    have hChunk := buildMaterializeConst4DDagNodes_satisfies (synthBase := synthBase) (nid0 := nid0)
      (ancVid := ancVid) (cDims := cDims) (words := cWords) (cEnvExt := cEnvAnc)
      (Nat.le_trans hBaseLe hNid0Ge) hAncLo hAncLt hAncEnv hCPos hCWordsSz hQ15
    generalize hChunkT : buildMaterializeConst4DDagNodes ancVid cDims cWords nid0 = chunkRes at hChunk ⊢
    rcases chunkRes with ⟨chunkNodes, mv, nidC⟩; dsimp only at hChunk ⊢
    obtain ⟨cEnvMat, hNidCGe, hMvLo, hMvLt, hChunkAgree, ⟨tMv, hMvSh, hMvEnv, hMvData⟩, hChunkNodes⟩ := hChunk
    have hMvLog : logicalToDims? tMv.shape = some cDims := hMvSh.symm ▸ logicalToDims_of_4D hCPos
    have hMatAgree : ∀ v < nextSynthId, cEnvMat v = cEnvExt v := fun v hv =>
      (hChunkAgree v (Nat.lt_of_lt_of_le hv hNid0Ge)).trans (hAncAgree v hv)
    have hMatValid1 : CoreMatStateValid synthBase nidC sEnv constEnv cEnvMat
        { mat with anchor? := ancOpt, matCache := (cId, cDims, mv) :: mat.matCache } := by
      refine ⟨hMatValid.1, fun av hav => ?_, fun cId' cDims' matVid' hlu => ?_⟩
      · obtain ⟨hLo, hHi, tA, hE, hS⟩ := hAncOptV av hav
        exact ⟨hLo, Nat.lt_of_lt_of_le hHi hNidCGe, tA, (hChunkAgree av hHi).trans hE, hS⟩
      · unfold lookupMatConst at hlu
        by_cases hHit : (cId == cId' && cDims == cDims') = true
        · simp only [hHit, ↓reduceIte, Option.some.injEq] at hlu
          simp only [Bool.and_eq_true] at hHit
          cases beq_iff_eq.mp hHit.1; cases tensorDims_eq_of_beq hHit.2; subst hlu
          exact ⟨hMvLo, hMvLt, cSh, cWords, hCLu, hCWordsSz, tMv, hMvLog, hMvEnv, hMvData⟩
        · simp only [hHit, Bool.false_eq_true, ↓reduceIte] at hlu
          obtain ⟨hLo, hHi, sh', ws', hCLu', hSz', tM', hsh', hEM', hDM'⟩ := hMatValid.2.2 cId' cDims' matVid' hlu
          exact ⟨hLo, Nat.lt_of_lt_of_le hHi (Nat.le_trans hNid0Ge hNidCGe), sh', ws',
            hCLu', hSz', tM', hsh', (hMatAgree matVid' hHi).trans hEM', hDM'⟩
    refine ⟨cEnvMat, Nat.le_trans hNid0Ge hNidCGe, hMvLo, hMvLt, hMatAgree, hMatValid1,
      ⟨tMv, hMvLog, hMvEnv, hMvData⟩, fun cn hcn => ?_⟩
    rcases List.mem_append.mp hcn with hA | hC
    · obtain ⟨hSatA, hOutLoA, hOutLtA, hInA⟩ := hAncNodes cn hA
      exact ⟨coreNodeSatisfied_of_agree hSatA (hChunkAgree cn.outId hOutLtA) (fun v hv => hChunkAgree v (hInA v hv).1),
        hOutLoA, Nat.lt_of_lt_of_le hOutLtA hNidCGe, fun v hv => ⟨Nat.lt_of_lt_of_le (hInA v hv).1 hNidCGe, (hInA v hv).2⟩⟩
    · obtain ⟨hSatC, hOutLoC, hOutLtC, hInC⟩ := hChunkNodes cn hC
      exact ⟨hSatC, hOutLoC, hOutLtC, fun v hv => ⟨(hInC v hv).2, fun hlt => absurd hlt (Nat.not_lt_of_ge (hInC v hv).1)⟩⟩

private theorem envSet_agree_base {synthBase outId : ValueId} {cEnv baseEnv : Env UInt16} {tyVal : TensorVal UInt16}
    (hAgree : ∀ v < synthBase, baseEnv v = cEnv v) :
    ∀ v < synthBase, Env.set baseEnv outId tyVal v = Env.set cEnv outId tyVal v := fun v hv => by
  unfold Env.set; by_cases heq : (v == outId) = true
  · simp only [heq, ↓reduceIte]
  · simp only [heq, Bool.false_eq_true, ↓reduceIte, hAgree v hv]

private theorem envSet_synth_agree_base {synthBase nid outId : ValueId} {cEnv baseEnv : Env UInt16} {tSynth tyVal : TensorVal UInt16}
    (hNidGe : synthBase ≤ nid) (hAgree : ∀ v < synthBase, baseEnv v = cEnv v) :
    ∀ v < synthBase, Env.set (Env.set baseEnv nid tSynth) outId tyVal v = Env.set cEnv outId tyVal v :=
  envSet_agree_base fun v hv => (envSet_ne _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le hv hNidGe)) _).trans (hAgree v hv)

private theorem envSet_synth_pres {synthBase nid outId : ValueId} {baseEnv : Env UInt16} {tSynth tyVal : TensorVal UInt16} (hOutLt : outId < synthBase) :
    (∀ v, synthBase ≤ v → v < nid → Env.set (Env.set baseEnv nid tSynth) outId tyVal v = baseEnv v) ∧
    (synthBase ≤ nid → Env.set (Env.set baseEnv nid tSynth) outId tyVal nid = some tSynth) :=
  ⟨fun v hlo hhi => by rw [envSet_ne _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hOutLt hlo)), envSet_ne _ (Nat.ne_of_lt hhi)],
   fun hge => by rw [envSet_ne _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hOutLt hge)), envSet_self]⟩

private theorem matNodes_lift_final
    {synthBase nid1 nidF : ValueId} {sEnv sEnv' : CoreShapeEnv}
    {cEnvMat envF : Env UInt16} {matNodes : List DagAneNode}
    (hNidLe : nid1 ≤ nidF)
    (hPresShape : ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) →
      lookupLogicalShape sEnv' v = some (logSh, d))
    (hPresSyn : ∀ v, synthBase ≤ v → v < nid1 → envF v = cEnvMat v)
    (hPresIn : ∀ v, v < synthBase → (lookupLogicalShape sEnv v).isSome = true → envF v = cEnvMat v)
    (hMatNodes : ∀ cn ∈ matNodes,
      CoreNodeSatisfied cEnvMat cn ∧ synthBase ≤ cn.outId ∧ cn.outId < nid1 ∧
      ∀ v ∈ cn.inIds, v < nid1 ∧ (v < synthBase → (lookupLogicalShape sEnv v).isSome = true)) :
    ∀ cn ∈ matNodes,
      CoreNodeSatisfied envF cn ∧ cn.outId < nidF ∧
      (cn.outId < synthBase → (lookupLogicalShape sEnv' cn.outId).isSome = true) ∧
      ∀ v ∈ cn.inIds, v < nidF ∧ (v < synthBase → (lookupLogicalShape sEnv' v).isSome = true) :=
  fun cn hcn => by
    obtain ⟨hSatM, hOutLoM, hOutLtM, hInM⟩ := hMatNodes cn hcn
    have hInAgree : ∀ v ∈ cn.inIds, envF v = cEnvMat v := fun v hv => by
      by_cases hlt : v < synthBase
      · exact hPresIn v hlt ((hInM v hv).2 hlt)
      · exact hPresSyn v (Nat.le_of_not_lt hlt) (hInM v hv).1
    exact ⟨coreNodeSatisfied_of_agree hSatM (hPresSyn cn.outId hOutLoM hOutLtM) hInAgree,
      Nat.lt_of_lt_of_le hOutLtM hNidLe,
      fun hlt => absurd hlt (Nat.not_lt_of_ge hOutLoM),
      fun v hv => ⟨Nat.lt_of_lt_of_le (hInM v hv).1 hNidLe, fun hlt => by
        have hs := (hInM v hv).2 hlt
        cases hlv : lookupLogicalShape sEnv v with
        | none => rw [hlv] at hs; cases hs
        | some entry => rw [hPresShape v entry.1 entry.2 hlv]; rfl⟩⟩

section ConstBinFinish

variable {synthBase nextSynthId nid1 outId : ValueId} {outLog : List Nat} {outDims : TensorDims}
  {sEnv : CoreShapeEnv} {constEnv : CoreConstEnv} {mat1 : CoreMatState}
  {cEnv cEnvExt cEnvMat : Env UInt16} {tyVal : TensorVal UInt16} {matNodes : List DagAneNode}

private def CoreConstBinPost (synthBase nextSynthId nextSynthId' outId : ValueId)
    (outLog : List Nat) (outDims : TensorDims) (sEnv : CoreShapeEnv) (constEnv : CoreConstEnv)
    (mat' : CoreMatState) (cEnv cEnvExt : Env UInt16) (tyVal : TensorVal UInt16) (cNodes1 : List DagAneNode) : Prop :=
  ∃ cEnvExt' : Env UInt16, nextSynthId ≤ nextSynthId' ∧
    (∀ v < synthBase, cEnvExt' v = Env.set cEnv outId tyVal v) ∧
    (∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v) ∧
    CoreMatStateValid synthBase nextSynthId' ((outId, outLog, outDims) :: sEnv) constEnv cEnvExt' mat' ∧
    (∀ cn ∈ cNodes1, CoreNodeSatisfied cEnvExt' cn ∧ cn.outId < nextSynthId' ∧
      (cn.outId < synthBase → (lookupLogicalShape ((outId, outLog, outDims) :: sEnv) cn.outId).isSome = true) ∧
      (∀ v ∈ cn.inIds, v < nextSynthId' ∧ (v < synthBase → (lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v).isSome = true)))

private def mkInvTensor {invDims : TensorDims} (invAct : NeActOpDesc) (invTv : TensorVal UInt16)
    (hInvLog : logicalToDims? invTv.shape = some invDims) : TensorVal UInt16 :=
  tensorToTensorVal invDims (fun ch r col => invAct.eval (tensorValToTensorLogical invDims invTv hInvLog ch r col))

variable (hNid1Ge : nextSynthId ≤ nid1)
  (hPresShape : ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v = some (logSh, d))
  (hMatAgree : ∀ v < nextSynthId, cEnvMat v = cEnvExt v)
  (hMatValid1 : CoreMatStateValid synthBase nid1 sEnv constEnv cEnvMat mat1)
  (hMatNodes : ∀ cn ∈ matNodes, CoreNodeSatisfied cEnvMat cn ∧ synthBase ≤ cn.outId ∧ cn.outId < nid1 ∧
    ∀ v ∈ cn.inIds, v < nid1 ∧ (v < synthBase → (lookupLogicalShape sEnv v).isSome = true))
  (hBaseLe : synthBase ≤ nextSynthId) (hOutLt : outId < synthBase)
  (hFreshS : lookupLogicalShape sEnv outId = none) (hExtAgree : ∀ v < synthBase, cEnvExt v = cEnv v)

include hNid1Ge hPresShape hMatAgree hMatValid1 hMatNodes hBaseLe hOutLt hFreshS hExtAgree

private theorem finishConstBin {nidF : ValueId} {envF : Env UInt16} {extra : List DagAneNode} {lastNode : DagAneNode}
    (hNidFGe : nid1 ≤ nidF)
    (hAgreeMat : ∀ v < synthBase, envF v = Env.set cEnvMat outId tyVal v)
    (hPresSyn : ∀ v, synthBase ≤ v → v < nid1 → envF v = cEnvMat v)
    (hExtra : ∀ cn ∈ extra, CoreNodeSatisfied envF cn ∧ cn.outId < nidF ∧
      (cn.outId < synthBase → (lookupLogicalShape ((outId, outLog, outDims) :: sEnv) cn.outId).isSome = true) ∧
      ∀ v ∈ cn.inIds, v < nidF ∧ (v < synthBase → (lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v).isSome = true))
    (hLastOut : lastNode.outId = outId) (hSatLast : CoreNodeSatisfied envF lastNode)
    (hInLast : ∀ v ∈ lastNode.inIds, v < nidF ∧ (v < synthBase → (lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v).isSome = true)) :
    CoreConstBinPost synthBase nextSynthId nidF outId outLog outDims sEnv constEnv mat1 cEnv cEnvExt tyVal
      (matNodes ++ (extra ++ [lastNode])) :=
  ⟨envF, Nat.le_trans hNid1Ge hNidFGe,
    fun v hv => (hAgreeMat v hv).trans (envSet_agree_base (fun u hu => (hMatAgree u (Nat.lt_of_lt_of_le hu hBaseLe)).trans (hExtAgree u hu)) v hv),
    fun v hlo hhi => (hPresSyn v hlo (Nat.lt_of_lt_of_le hhi hNid1Ge)).trans (hMatAgree v hhi),
    coreMatStateValid_mono hNidFGe hPresShape (fun _ _ _ h => h) hPresSyn hMatValid1,
    fun cn hcn => (List.mem_append.mp hcn).elim
      (matNodes_lift_final hNidFGe hPresShape hPresSyn
        (fun v hv hs => (hAgreeMat v hv).trans (envSet_ne _ (fun hEq => by subst hEq; simp only [hFreshS, Option.isSome_none, Bool.false_eq_true] at hs) _))
        hMatNodes cn)
      fun hTail => (List.mem_append.mp hTail).elim (hExtra cn) fun h => by
        cases List.mem_singleton.mp h
        exact ⟨hSatLast, hLastOut ▸ Nat.lt_of_lt_of_le hOutLt (Nat.le_trans hBaseLe (Nat.le_trans hNid1Ge hNidFGe)),
          fun _ => by rw [hLastOut]; simp only [lookupLogicalShape, beq_self_eq_true, ↓reduceIte, Option.isSome_some], hInLast⟩⟩

private theorem finishSingleNode {lastNode : DagAneNode} (hLastOut : lastNode.outId = outId)
    (hSatLast : CoreNodeSatisfied (Env.set cEnvMat outId tyVal) lastNode)
    (hInLast : ∀ v ∈ lastNode.inIds, v < nid1 ∧ (v < synthBase → (lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v).isSome = true)) :
    CoreConstBinPost synthBase nextSynthId nid1 outId outLog outDims sEnv constEnv mat1 cEnv cEnvExt tyVal (matNodes ++ [lastNode]) :=
  finishConstBin (extra := []) hNid1Ge hPresShape hMatAgree hMatValid1 hMatNodes hBaseLe hOutLt hFreshS hExtAgree (Nat.le_refl _)
    (fun _ _ => rfl) (fun _ hlo _ => envSet_ne _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hOutLt hlo)) _) (fun _ h => by cases h) hLastOut hSatLast hInLast

private theorem finishInvPair {invInId : ValueId} {invDims : TensorDims} {invTv : TensorVal UInt16}
    {invAct : NeActOpDesc} {lastNode : DagAneNode}
    (hInvLog : logicalToDims? invTv.shape = some invDims) (hInvPos : 0 < invDims.c ∧ 0 < invDims.h ∧ 0 < invDims.w)
    (hLastOut : lastNode.outId = outId)
    (hInvInBnd : invInId < nid1 ∧ (invInId < synthBase → (lookupLogicalShape ((outId, outLog, outDims) :: sEnv) invInId).isSome = true))
    (hInLast : ∀ v ∈ lastNode.inIds, v < nid1 + 1 ∧ (v < synthBase → (lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v).isSome = true))
    (hInvInEnv : Env.set (Env.set cEnvMat nid1 (mkInvTensor invAct invTv hInvLog)) outId tyVal invInId = some invTv)
    (hSatLast : let tInv := mkInvTensor invAct invTv hInvLog; let envF := Env.set (Env.set cEnvMat nid1 tInv) outId tyVal
      ∀ (hTInvLog : logicalToDims? tInv.shape = some invDims), envF nid1 = some tInv →
        (∀ ch r col, tensorValToTensorLogical invDims tInv hTInvLog ch r col =
          invAct.eval (tensorValToTensorLogical invDims invTv hInvLog ch r col)) → CoreNodeSatisfied envF lastNode) :
    CoreConstBinPost synthBase nextSynthId (nid1 + 1) outId outLog outDims sEnv constEnv mat1 cEnv cEnvExt tyVal
      (matNodes ++ [.unary invInId nid1 invDims (.neAct invAct), lastNode]) := by
  let tInv := mkInvTensor invAct invTv hInvLog; have hTInvLog := logicalToDims_of_4D (d := invDims) hInvPos
  have hNid1GeBase : synthBase ≤ nid1 := Nat.le_trans hBaseLe hNid1Ge
  rcases envSet_synth_pres (nid := nid1) (baseEnv := cEnvMat) (tSynth := tInv) (tyVal := tyVal) hOutLt with ⟨hPresSynF, hInvEnvF'⟩
  have hTInvPix : ∀ ch r col, tensorValToTensorLogical invDims tInv hTInvLog ch r col =
      invAct.eval (tensorValToTensorLogical invDims invTv hInvLog ch r col) := fun ch r col => tensorToTensorVal_data_flatIdx4D invDims _ ch r col
  exact finishConstBin (extra := [.unary invInId nid1 invDims (.neAct invAct)])
    hNid1Ge hPresShape hMatAgree hMatValid1 hMatNodes hBaseLe hOutLt hFreshS hExtAgree (Nat.le_succ _)
    (envSet_synth_agree_base hNid1GeBase fun _ _ => rfl) hPresSynF
    (fun _ h => by
      cases List.mem_singleton.mp h
      exact ⟨⟨invTv, tInv, hInvLog, hTInvLog, hInvInEnv, hInvEnvF' hNid1GeBase, hTInvPix⟩,
        Nat.lt_succ_self _, fun hlt => absurd hlt (Nat.not_lt_of_ge hNid1GeBase),
        fun _ hv => by cases List.mem_singleton.mp hv; exact ⟨Nat.lt_succ_of_lt hInvInBnd.1, hInvInBnd.2⟩⟩)
    hLastOut (hSatLast hTInvLog (hInvEnvF' hNid1GeBase) hTInvPix) hInLast

end ConstBinFinish

theorem extractCoreConstBinary_step
    {synthBase nextSynthId nextSynthId' : ValueId}
    {sEnv : CoreShapeEnv} {constEnv : CoreConstEnv}
    {mat mat' : CoreMatState}
    {bop : ElemBinaryOp} {outId xId cId : ValueId}
    {outLog xLog rxLog : List Nat} {outDims xDims : TensorDims}
    {cSh : List Nat} {cWords : Array UInt16}
    {constOnLeft : Bool} {outTy : TensorType}
    {cNodes1 : List DagAneNode}
    {cEnv cEnvExt : Env UInt16}
    {rxVal txVal tcVal tyVal : TensorVal UInt16}
    (hBaseLe : synthBase ≤ nextSynthId)
    (hOutLt : outId < synthBase)
    (hFreshS : lookupLogicalShape sEnv outId = none)
    (hXSh : lookupLogicalShape sEnv xId = some (rxLog, xDims))
    (hCLu : lookupCoreConst constEnv cId = some (cSh, cWords))
    (hShapeLt : ∀ p ∈ sEnv, p.1 < synthBase)
    (_hall : ∀ p ∈ sEnv, 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w)
    (htyped : CoreEnvTyped sEnv cEnv)
    (_hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hOutEq : outTy.shape.toList = outLog)
    (hOutLog : logicalToDims? outTy.shape.toList = some outDims)
    (hFp16 : outTy.dtype = .fp16)
    (hRxEnv : cEnv xId = some rxVal)
    (hRxLog : logicalToDims? rxVal.shape = some xDims)
    (hTxSh : txVal.shape = xLog)
    (hTxLog : logicalToDims? txVal.shape = some xDims)
    (hXPix : ∀ ch r col, tensorValToTensorLogical xDims rxVal hRxLog ch r col =
      tensorValToTensorLogical xDims txVal hTxLog ch r col)
    (_hTcEnv : cEnv cId = some tcVal) (hTcSh : tcVal.shape = cSh)
    (hTcData : ∀ idx : Fin (shapeProd tcVal.shape), tcVal.data idx = cWords.getD idx.val 0x0000)
    (hTyLog : logicalToDims? tyVal.shape = some outDims)
    (hExtAgree : ∀ v < synthBase, cEnvExt v = cEnv v)
    (hPresS : ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → Env.set cEnv outId tyVal v = cEnv v)
    (hPresShape : ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) →
      lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v = some (logSh, d))
    (hMatValid : CoreMatStateValid synthBase nextSynthId sEnv constEnv cEnvExt mat)
    (hExt : extractCoreConstBinary? bop outId outLog outDims xId xLog xDims cId cSh cWords constOnLeft mat nextSynthId =
      some (cNodes1, mat', nextSynthId'))
    (hEval : evalCoreBinaryVal bop (if constOnLeft then tcVal else txVal)
      (if constOnLeft then txVal else tcVal) outTy = some [tyVal]) :
    ∃ cEnvExt' : Env UInt16,
      nextSynthId ≤ nextSynthId' ∧
      (∀ v < synthBase, cEnvExt' v = Env.set cEnv outId tyVal v) ∧
      (∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v) ∧
      CoreMatStateValid synthBase nextSynthId' ((outId, outLog, outDims) :: sEnv) constEnv cEnvExt' mat' ∧
      (∀ cn ∈ cNodes1,
        CoreNodeSatisfied cEnvExt' cn ∧
        cn.outId < nextSynthId' ∧
        (cn.outId < synthBase → (lookupLogicalShape ((outId, outLog, outDims) :: sEnv) cn.outId).isSome = true) ∧
        (∀ v ∈ cn.inIds, v < nextSynthId' ∧
          (v < synthBase → (lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v).isSome = true))) := by
  have hXLt : xId < synthBase := by obtain ⟨p, hp, hpid⟩ := lookupLogicalShape_mem_id hXSh; rw [← hpid]; exact hShapeLt p hp
  have hXPos := logicalToDims_pos hTxLog
  unfold extractCoreConstBinary? at hExt
  obtain ⟨hMaxBad, hExt1⟩ := option_ite_none_some hExt; obtain ⟨_, hExt2⟩ := option_ite_none_some hExt1
  have hMaxLen : max xLog.length cSh.length = outLog.length := bne_eq_false_iff_eq.mp hMaxBad
  cases hAlignX : alignToLogical? xLog outLog with
  | none => cases hAlignC : alignToLogical? cSh outLog <;> (rw [hAlignX, hAlignC] at hExt2; cases hExt2)
  | some xAlDims =>
  cases hAlignC : alignToLogical? cSh outLog with
  | none => rw [hAlignX, hAlignC] at hExt2; cases hExt2
  | some cDims =>
  rw [hAlignX, hAlignC] at hExt2; dsimp only at hExt2
  obtain ⟨hAlNe, hExt3⟩ := option_ite_none_some hExt2
  have hAlEq : xAlDims = xDims := tensorDims_eq_of_not_bne_c2a (fun h => Bool.false_ne_true (hAlNe.symm.trans h))
  subst xAlDims; clear hExt hExt1 hExt2 hMaxBad hAlNe
  have hCPos := alignToLogical_pos hAlignC
  have hCProd : shapeProd tcVal.shape = cDims.c * (cDims.h * cDims.w) := hTcSh ▸ shapeProd_of_alignToLogical hAlignC
  have hXProd : shapeProd txVal.shape = xDims.c * (xDims.h * xDims.w) := shapeProd_of_logicalToDims hTxLog
  let lhsVal := if constOnLeft then tcVal else txVal; let rhsVal := if constOnLeft then txVal else tcVal
  let lhsDims := if constOnLeft then cDims else xDims; let rhsDims := if constOnLeft then xDims else cDims
  obtain ⟨hBad, hExt4⟩ := option_ite_none_some hExt3; have hBad' := Bool.or_eq_false_iff.mp hBad
  have hCWordsSz : cWords.size = cDims.c * (cDims.h * cDims.w) := bne_eq_false_iff_eq.mp hBad'.1
  have hBc : bcastCompatible lhsDims rhsDims outDims = true := by have h2 := hBad'.2; rw [Bool.not_eq_false'] at h2; exact h2
  clear hExt3 hBad hBad'
  have ⟨hLhsPos, hRhsPos, hMaxLR, hAlignL, hAlignR, hLProd, hRProd⟩ :
      (0 < lhsDims.c ∧ 0 < lhsDims.h ∧ 0 < lhsDims.w) ∧ (0 < rhsDims.c ∧ 0 < rhsDims.h ∧ 0 < rhsDims.w) ∧
      max lhsVal.shape.length rhsVal.shape.length = outTy.shape.toList.length ∧
      alignToLogical? lhsVal.shape outTy.shape.toList = some lhsDims ∧
      alignToLogical? rhsVal.shape outTy.shape.toList = some rhsDims ∧
      shapeProd lhsVal.shape = lhsDims.c * (lhsDims.h * lhsDims.w) ∧
      shapeProd rhsVal.shape = rhsDims.c * (rhsDims.h * rhsDims.w) := by
    cases constOnLeft
    · exact ⟨hXPos, hCPos, by rw [show lhsVal = txVal from rfl, show rhsVal = tcVal from rfl, hTxSh, hTcSh, hOutEq, hMaxLen],
        hTxSh.symm ▸ hOutEq.symm ▸ hAlignX, hTcSh.symm ▸ hOutEq.symm ▸ hAlignC, hXProd, hCProd⟩
    · exact ⟨hCPos, hXPos, by rw [show lhsVal = tcVal from rfl, show rhsVal = txVal from rfl, hTxSh, hTcSh, hOutEq, Nat.max_comm, hMaxLen],
        hTcSh.symm ▸ hOutEq.symm ▸ hAlignC, hTxSh.symm ▸ hOutEq.symm ▸ hAlignX, hCProd, hXProd⟩
  rcases bcastCompatible_props hLhsPos hRhsPos hBc with ⟨hOutBcast, hBxL, hBxR⟩
  have hEvalUnpack := evalCoreBinaryVal_unpack hFp16 hMaxLR hOutLog hAlignL hAlignR
    hLProd hRProd hOutBcast hBxL hBxR hTyLog hEval
  clear hMaxLen hMaxLR hAlignX hAlignC hAlignL hAlignR hFp16 hOutEq hOutLog hOutBcast hBc hEval hTxSh hTcSh
  have hAlignedXEq : tensorValToTensorAligned xDims txVal hXProd = tensorValToTensorLogical xDims rxVal hRxLog :=
    funext fun ch => funext fun r => funext fun col => (hXPix ch r col).symm
  have hAlignedCEq : ∀ (ch : Fin cDims.c) (r : Fin cDims.h) (col : Fin cDims.w),
      tensorValToTensorAligned cDims tcVal hCProd ch r col = cWords.getD (flatIdx4D cDims ch.val r.val col.val) 0x0000 :=
    fun _ _ _ => hTcData _
  clear hXPix hTcData
  generalize hUnifDef : (if outDims == xDims && (bop == .add || bop == .sub || bop == .mul || bop == .div) then
      uniformFiniteF16? cWords else none) = unifSc? at hExt4
  cases unifSc? with
  | some scBits =>
    have hCondUnif : (outDims == xDims && (bop == .add || bop == .sub || bop == .mul || bop == .div)) = true ∧
        uniformFiniteF16? cWords = some scBits := option_ite_some_none hUnifDef
    have hDimEq : outDims = xDims := tensorDims_eq_of_beq (Bool.and_eq_true _ _ |>.mp hCondUnif.1).1
    rcases uniformFiniteF16_spec hCondUnif.2 with ⟨hScFin, hAllSc⟩
    clear hUnifDef hCondUnif htyped hShapeLt hCLu hCPos hLhsPos hRhsPos hXPos
    have hCValCanon : ∀ ch r col (hbc : BcastValid cDims outDims),
        canonicalZeroF16 ((tensorValToTensorAligned cDims tcVal hCProd).bget hbc ch r col) = scBits := fun ch r col hbc => by
      unfold Tensor.bget; rw [hAlignedCEq]
      exact hAllSc _ (hCWordsSz ▸ shapeProd_dimsToShape4D cDims ▸ flatIdx4D_lt cDims _ _ _)
    have hXBget : ∀ ch r col (hbc : BcastValid xDims outDims),
        (tensorValToTensorAligned xDims txVal hXProd).bget hbc ch r col =
          tensorValToTensorLogical outDims rxVal (hDimEq ▸ hRxLog) ch r col := fun ch r col hbc => by
      subst hDimEq; rw [hAlignedXEq, bget_same_dims]
    have hLRFalse : constOnLeft = false → ∀ ch r col,
        (tensorValToTensorAligned lhsDims lhsVal hLProd).bget hBxL ch r col = tensorValToTensorLogical outDims rxVal (hDimEq ▸ hRxLog) ch r col ∧
        canonicalZeroF16 ((tensorValToTensorAligned rhsDims rhsVal hRProd).bget hBxR ch r col) = scBits :=
      fun h ch r col => by subst h; exact ⟨hXBget ch r col hBxL, hCValCanon ch r col hBxR⟩
    have hLRTrue : constOnLeft = true → ∀ ch r col,
        canonicalZeroF16 ((tensorValToTensorAligned lhsDims lhsVal hLProd).bget hBxL ch r col) = scBits ∧
        (tensorValToTensorAligned rhsDims rhsVal hRProd).bget hBxR ch r col = tensorValToTensorLogical outDims rxVal (hDimEq ▸ hRxLog) ch r col :=
      fun h ch r col => by subst h; exact ⟨hCValCanon ch r col hBxL, hXBget ch r col hBxR⟩
    have hXBnd0 : xId < nextSynthId ∧
        (xId < synthBase → (lookupLogicalShape ((outId, outLog, outDims) :: sEnv) xId).isSome = true) :=
      ⟨Nat.lt_of_lt_of_le hXLt hBaseLe, fun _ => by rw [hPresShape xId rxLog xDims hXSh]; rfl⟩
    have finishChain1 := fun (dagOp : DagNodeOp)
        (hEq : ∀ ch r col, tensorValToTensorLogical outDims tyVal hTyLog ch r col =
          evalDagUnaryOp dagOp (tensorValToTensorLogical outDims rxVal (hDimEq ▸ hRxLog) ch r col)) =>
      finishSingleNode (matNodes := []) (lastNode := .unary xId outId outDims dagOp)
        (Nat.le_refl _) hPresShape (fun _ _ => rfl) hMatValid (fun _ h => by cases h) hBaseLe hOutLt hFreshS hExtAgree rfl
        ⟨rxVal, tyVal, hDimEq ▸ hRxLog, hTyLog,
          (envSet_agree_base (outId := outId) (tyVal := tyVal) hExtAgree xId hXLt).trans
            ((hPresS xId rxLog xDims hXSh).trans hRxEnv), envSet_self .., hEq⟩
        (fun _ hv => by cases List.mem_singleton.mp hv; exact hXBnd0)
    have finishComm := fun (peBin : PeBinOp) (dagOp : DagNodeOp) (hBin : coreBinaryToPeBinOp? bop = some peBin)
        (hScEq : ∀ x, evalDagUnaryOp dagOp x = peF16Binary (peBinOpToMachine peBin) x scBits)
        (hCanon : ∀ x w, peF16Binary (peBinOpToMachine peBin) x (canonicalZeroF16 w) = peF16Binary (peBinOpToMachine peBin) x w)
        (hCm : ∀ a b, peF16Binary (peBinOpToMachine peBin) a b = peF16Binary (peBinOpToMachine peBin) b a) =>
      finishChain1 dagOp fun ch r col => by
        rw [hEvalUnpack.1 peBin hBin ch r col, hScEq]; cases hcol : constOnLeft
        · obtain ⟨hx, hc⟩ := hLRFalse hcol ch r col; rw [hx, ← hc, hCanon]
        · obtain ⟨hc, hx⟩ := hLRTrue hcol ch r col; rw [hx, ← hc, hCanon, hCm]
    cases bop with
    | add =>
      obtain ⟨hRtB, hEq⟩ := option_ite_some_eq hExt4; cases hEq
      exact finishComm .add _ rfl (peF16Chain_scalarAdd_eq hScFin (beq_iff_eq.mp hRtB))
        peF16Binary_add_canonicalZero_right peF16Binary_add_comm
    | mul =>
      obtain ⟨hRtB, hEq⟩ := option_ite_some_eq hExt4; cases hEq
      exact finishComm .mul _ rfl (peF16Chain_scalarMul_eq hScFin (beq_iff_eq.mp hRtB))
        peF16Binary_mul_canonicalZero_right peF16Binary_mul_comm
    | sub =>
      cases hcol : constOnLeft with
      | true =>
        simp only [hcol, ↓reduceIte] at hExt4; obtain ⟨hRtB, hEq⟩ := option_ite_some_eq hExt4; cases hEq
        refine finishChain1 (.peChain (some f16NegOne) (some scBits) none) fun ch r col => ?_
        rw [hEvalUnpack.1 .sub rfl ch r col, peF16Chain_scalarRSub_eq hScFin (beq_iff_eq.mp hRtB)]
        obtain ⟨hc, hx⟩ := hLRTrue hcol ch r col; rw [hx, ← hc, peF16Binary_sub_canonicalZero_left]; rfl
      | false =>
        simp only [hcol, Bool.false_eq_true, ↓reduceIte] at hExt4
        obtain ⟨hCondN, hEq⟩ := option_ite_some_eq hExt4; cases hEq; simp only [Bool.and_eq_true, beq_iff_eq] at hCondN
        refine finishChain1 (.peChain none (some (negF16CanonicalZero scBits)) none) fun ch r col => ?_
        rw [hEvalUnpack.1 .sub rfl ch r col, peF16Chain_scalarSub_eq hCondN.1 hCondN.2]
        obtain ⟨hx, hc⟩ := hLRFalse hcol ch r col; rw [hx, ← hc, peF16Binary_sub_canonicalZero_right]; rfl
    | div =>
      cases hInv : extractNeActOp? (.lut .inverse) with
      | none => rw [hInv] at hExt4; cases hExt4
      | some invAct =>
      rw [hInv] at hExt4; dsimp only at hExt4
      obtain ⟨invAct', hInv', hEvDiv⟩ := hEvalUnpack.2 rfl; rw [hInv] at hInv'; cases hInv'
      cases hcol : constOnLeft with
      | false =>
        simp only [hcol, Bool.not_false, ↓reduceIte] at hExt4
        obtain ⟨hDivCond, hEq⟩ := option_ite_some_eq hExt4; cases hEq
        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hDivCond; rcases hDivCond with ⟨⟨hScNZ, hInvFin⟩, hInvRt⟩
        refine finishChain1 (.peChain none none (some (invAct.eval scBits))) fun ch r col => ?_
        rw [hEvDiv ch r col, peF16Chain_scalarMul_eq hInvFin hInvRt]
        obtain ⟨hx, hc⟩ := hLRFalse hcol ch r col
        have hCEq : (tensorValToTensorAligned rhsDims rhsVal hRProd).bget hBxR ch r col = scBits := by
          unfold canonicalZeroF16 at hc
          cases hz : ((((tensorValToTensorAligned rhsDims rhsVal hRProd).bget hBxR ch r col) &&& 0x7fff) == 0)
          · simpa only [hz, Bool.false_eq_true, ↓reduceIte] using hc
          · simp only [hz, ↓reduceIte] at hc; subst hc; exact absurd rfl hScNZ
        rw [hx, hCEq]
      | true =>
        simp only [hcol, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hExt4
        obtain ⟨hRtB, hEq⟩ := option_ite_some_eq hExt4; cases hEq
        refine finishInvPair (matNodes := []) (invInId := xId) (invDims := outDims) (invAct := invAct)
          (invTv := rxVal) (lastNode := .unary nextSynthId outId outDims (.peChain none none (some scBits)))
          (Nat.le_refl _) hPresShape (fun _ _ => rfl) hMatValid (fun _ h => by cases h) hBaseLe hOutLt hFreshS hExtAgree
          (hDimEq ▸ hRxLog) _hOutPos rfl hXBnd0
          (fun _ hv => by cases List.mem_singleton.mp hv; exact ⟨Nat.lt_succ_self _, fun hlt => absurd hlt (Nat.not_lt_of_ge hBaseLe)⟩)
          ((envSet_synth_agree_base hBaseLe hExtAgree xId hXLt).trans ((hPresS xId rxLog xDims hXSh).trans hRxEnv))
          fun hTInvLog hInvEnvF hTInvPix => ⟨_, tyVal, hTInvLog, hTyLog, hInvEnvF, envSet_self .., fun ch r col => by
            rw [hEvDiv ch r col, peF16Chain_scalarMul_eq hScFin (beq_iff_eq.mp hRtB), hTInvPix]
            obtain ⟨hc, hx⟩ := hLRTrue hcol ch r col
            rw [hx, ← hc, peF16Binary_mul_canonicalZero_right, peF16Binary_mul_comm]⟩
    | max | min => cases hExt4
  | none =>
    obtain ⟨hMatBad, hExt5⟩ := option_ite_none_some hExt4
    have hQ15 : q15BiasRoundtripOk cWords = true := by rw [Bool.not_eq_false'] at hMatBad; exact hMatBad
    clear hUnifDef hExt4 hMatBad
    have hMatStep := materializeConst_step hBaseLe hShapeLt htyped hExtAgree hCLu hCPos hCWordsSz hQ15 hMatValid
    change (match matStepTuple mat cId cDims cWords nextSynthId with
      | (matNodes, matVid, mat', nid1) =>
        match (if constOnLeft then (matVid, xId) else (xId, matVid)) with
        | (lhsId, rhsId) => match coreBinaryToPeBinOp? bop with
          | some peBin => some (matNodes ++ [DagAneNode.binary lhsId rhsId outId lhsDims rhsDims outDims peBin false], mat', nid1)
          | none => match extractNeActOp? (.lut .inverse) with
            | none => none
            | some invAct => some (matNodes ++ [DagAneNode.unary rhsId nid1 rhsDims (.neAct invAct),
                DagAneNode.binary lhsId nid1 outId lhsDims rhsDims outDims .mul false], mat', nid1 + 1)) = _ at hExt5
    generalize hMatT : matStepTuple mat cId cDims cWords nextSynthId = matTuple at hExt5 hMatStep
    rcases matTuple with ⟨matNodes, matVid, mat1, nid1⟩; dsimp only at hExt5 hMatStep
    obtain ⟨cEnvMat, hNid1Ge, hMvLo, hMvLt, hMatAgree, hMatValid1, ⟨tMat, hMatLog, hMatEnv, hMatData⟩, hMatNodes⟩ := hMatStep
    clear hMatT htyped hShapeLt hCLu hQ15 hCWordsSz hCPos hXPos
    let lr := if constOnLeft then (matVid, xId) else (xId, matVid)
    let lhsId := lr.1; let rhsId := lr.2
    let lhsTv := if constOnLeft then tMat else rxVal; let rhsTv := if constOnLeft then rxVal else tMat
    have hNid1GeBase : synthBase ≤ nid1 := Nat.le_trans hBaseLe hNid1Ge
    have hMatAgreeBase : ∀ v < synthBase, cEnvMat v = cEnv v := fun v hv =>
      (hMatAgree v (Nat.lt_of_lt_of_le hv hBaseLe)).trans (hExtAgree v hv)
    have hMatTensorEq : tensorValToTensorLogical cDims tMat hMatLog = tensorValToTensorAligned cDims tcVal hCProd :=
      funext fun ch => funext fun r => funext fun col => by rw [hMatData, hAlignedCEq]
    let inBnd (v : ValueId) : Prop :=
      v < nid1 ∧ (v < synthBase → (lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v).isSome = true)
    have hXBnd : inBnd xId := ⟨Nat.lt_of_lt_of_le hXLt hNid1GeBase, fun _ => by rw [hPresShape xId rxLog xDims hXSh]; rfl⟩
    have hMvBnd : inBnd matVid := ⟨hMvLt, fun hlt => absurd hlt (Nat.not_lt_of_ge hMvLo)⟩
    have ⟨hLhsLog, hRhsLog, hLhsBnd, hRhsBnd, hLhsEq, hRhsEq⟩ :
        ∃ (hL : logicalToDims? lhsTv.shape = some lhsDims) (hR : logicalToDims? rhsTv.shape = some rhsDims),
        inBnd lhsId ∧ inBnd rhsId ∧
        tensorValToTensorLogical lhsDims lhsTv hL = tensorValToTensorAligned lhsDims lhsVal hLProd ∧
        tensorValToTensorLogical rhsDims rhsTv hR = tensorValToTensorAligned rhsDims rhsVal hRProd := by
      cases constOnLeft
      · exact ⟨hRxLog, hMatLog, hXBnd, hMvBnd, hAlignedXEq.symm, hMatTensorEq⟩
      · exact ⟨hMatLog, hRxLog, hMvBnd, hXBnd, hMatTensorEq, hAlignedXEq.symm⟩
    cases hBin : coreBinaryToPeBinOp? bop with
    | some peBin =>
      rw [hBin] at hExt5; dsimp only at hExt5
      rcases Prod.mk.inj (Option.some.inj hExt5) with ⟨rfl, hEq⟩; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      have hXEnvF : Env.set cEnvMat outId tyVal xId = some rxVal :=
        (envSet_agree_base (outId := outId) (tyVal := tyVal) hMatAgreeBase xId hXLt).trans ((hPresS xId rxLog xDims hXSh).trans hRxEnv)
      have hMatEnvF : Env.set cEnvMat outId tyVal matVid = some tMat :=
        (envSet_ne _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hOutLt hMvLo)) _).trans hMatEnv
      exact finishSingleNode (lastNode := .binary lhsId rhsId outId lhsDims rhsDims outDims peBin false)
        hNid1Ge hPresShape hMatAgree hMatValid1 hMatNodes hBaseLe hOutLt hFreshS hExtAgree rfl
        ⟨rfl, lhsTv, rhsTv, tyVal, hLhsLog, hRhsLog, hTyLog, hBxL, hBxR,
          by cases constOnLeft <;> assumption, by cases constOnLeft <;> assumption, envSet_self ..,
          fun ch r col => by rw [hEvalUnpack.1 peBin hBin ch r col, hLhsEq, hRhsEq]⟩
        fun _ hv => (List.mem_cons.mp hv).elim (· ▸ hLhsBnd) (fun h => List.mem_singleton.mp h ▸ hRhsBnd)
    | none =>
      rw [hBin] at hExt5; dsimp only at hExt5
      cases hInv : extractNeActOp? (.lut .inverse) with
      | none => rw [hInv] at hExt5; cases hExt5
      | some invAct =>
      rw [hInv] at hExt5; dsimp only at hExt5
      rcases Prod.mk.inj (Option.some.inj hExt5) with ⟨rfl, hEq⟩; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      obtain ⟨invAct', hInv', hEvDiv⟩ := hEvalUnpack.2 hBin; rw [hInv] at hInv'; cases hInv'
      let tInv := mkInvTensor invAct rhsTv hRhsLog
      have hXEnvF : Env.set (Env.set cEnvMat nid1 tInv) outId tyVal xId = some rxVal :=
        (envSet_synth_agree_base hNid1GeBase hMatAgreeBase xId hXLt).trans ((hPresS xId rxLog xDims hXSh).trans hRxEnv)
      have hMatEnvF : Env.set (Env.set cEnvMat nid1 tInv) outId tyVal matVid = some tMat :=
        ((envSet_synth_pres (nid := nid1) (baseEnv := cEnvMat) (tSynth := tInv) (tyVal := tyVal) hOutLt).1 matVid hMvLo hMvLt).trans hMatEnv
      exact finishInvPair (invInId := rhsId) (invDims := rhsDims) (invAct := invAct) (invTv := rhsTv)
        (lastNode := .binary lhsId nid1 outId lhsDims rhsDims outDims .mul false)
        hNid1Ge hPresShape hMatAgree hMatValid1 hMatNodes hBaseLe hOutLt hFreshS hExtAgree
        hRhsLog hRhsPos rfl hRhsBnd
        (fun _ hv => (List.mem_cons.mp hv).elim
          (fun h => h ▸ ⟨Nat.lt_succ_of_lt hLhsBnd.1, hLhsBnd.2⟩)
          (fun h => by cases List.mem_singleton.mp h; exact ⟨Nat.lt_succ_self _, fun hlt => absurd hlt (Nat.not_lt_of_ge hNid1GeBase)⟩))
        (by cases constOnLeft <;> assumption)
        fun hTInvLog hInvEnvF hTInvPix => ⟨rfl, lhsTv, tInv, tyVal, hLhsLog, hTInvLog, hTyLog, hBxL, hBxR,
          by cases constOnLeft <;> assumption, hInvEnvF, envSet_self .., fun ch r col => by
            rw [hEvDiv ch r col, hLhsEq]; dsimp only [peBinOpToMachine]
            rw [show (tensorValToTensorLogical rhsDims tInv hTInvLog).bget hBxR ch r col =
                invAct.eval ((tensorValToTensorAligned rhsDims rhsVal hRProd).bget hBxR ch r col) by
              unfold Tensor.bget; rw [hTInvPix, hRhsEq]]⟩

end Vane.Proofs
