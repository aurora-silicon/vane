module

import Vane.Proofs.Fp16Helpers
import Vane.Proofs.ProofHelpers
public import Vane.Proofs.CoreToHwx.Common.DagInvariants
import Vane.Proofs.CoreToHwx.Common.Fp16Lift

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
-- 2. Static Constant Binding State (`CoreMatStateValid`, `bindStaticConst_step`)
-- ============================================================================

private theorem envSet_self (env : Env UInt16) (k : ValueId) (v : TensorVal UInt16) :
    Env.set env k v k = some v := by
  unfold Env.set; simp only [beq_self_eq_true, ↓reduceIte]

private theorem envSet_ne (env : Env UInt16) {k w : ValueId} (h : w ≠ k) (v : TensorVal UInt16) :
    Env.set env k v w = env w := by
  unfold Env.set; simp only [beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ↓reduceIte]

/-- Invariant for `CoreMatState`: every static constant input bound in `mat.staticInputs`
    and every deduplicated cache entry in `mat.staticCache` is a synthetic `ValueId` in
    `[synthBase, nextSynthId)` bound in `cEnvExt` to the exact 4D FP16 tensor of its words. -/
@[expose] def CoreMatStateValid (synthBase nextSynthId : ValueId)
    (_sEnv : CoreShapeEnv) (constEnv : CoreConstEnv)
    (cEnvExt : Env UInt16) (mat : CoreMatState) : Prop :=
  (∀ inp ∈ mat.staticInputs,
    synthBase ≤ inp.id ∧ inp.id < nextSynthId ∧
    (0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w) ∧
    ∃ ws : Array UInt16, inp.staticData? = some ws ∧
      ws.size = inp.dims.c * (inp.dims.h * inp.dims.w) ∧
      ∃ (tMat : TensorVal UInt16) (hsh : logicalToDims? tMat.shape = some inp.dims),
        cEnvExt inp.id = some tMat ∧
        ∀ (ch : Fin inp.dims.c) (r : Fin inp.dims.h) (col : Fin inp.dims.w),
          tensorValToTensorLogical inp.dims tMat hsh ch r col =
            ws.getD (flatIdx4D inp.dims ch.val r.val col.val) 0x0000) ∧
  (∀ cId cDims vid, lookupMatConst mat.staticCache cId cDims = some vid →
    synthBase ≤ vid ∧ vid < nextSynthId ∧
    ∃ cSh cWords, lookupCoreConst constEnv cId = some (cSh, cWords) ∧
      ∃ (tMat : TensorVal UInt16) (hsh : logicalToDims? tMat.shape = some cDims),
        cEnvExt vid = some tMat ∧
        ∀ (ch : Fin cDims.c) (r : Fin cDims.h) (col : Fin cDims.w),
          tensorValToTensorLogical cDims tMat hsh ch r col =
            cWords.getD (flatIdx4D cDims ch.val r.val col.val) 0x0000)

theorem coreMatStateValid_mono {synthBase nextSynthId nextSynthId' : ValueId}
    {sEnv sEnv' : CoreShapeEnv} {constEnv constEnv' : CoreConstEnv}
    {cEnvExt cEnvExt' : Env UInt16} {mat : CoreMatState}
    (hLe : nextSynthId ≤ nextSynthId')
    (_hPresS : ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) →
      lookupLogicalShape sEnv' v = some (logSh, d))
    (hPresC : ∀ v sh ws, lookupCoreConst constEnv v = some (sh, ws) →
      lookupCoreConst constEnv' v = some (sh, ws))
    (hPresSyn : ∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v)
    (hValid : CoreMatStateValid synthBase nextSynthId sEnv constEnv cEnvExt mat) :
    CoreMatStateValid synthBase nextSynthId' sEnv' constEnv' cEnvExt' mat := by
  refine ⟨fun inp hMem => ?_, fun cId cDims vid hLu => ?_⟩
  · obtain ⟨hLo, hHi, hPos, ws, hSd, hSz, tMat, hsh, hEnv, hPix⟩ := hValid.1 inp hMem
    exact ⟨hLo, Nat.lt_of_lt_of_le hHi hLe, hPos, ws, hSd, hSz, tMat, hsh,
      (hPresSyn inp.id hLo hHi).trans hEnv, hPix⟩
  · obtain ⟨hLo, hHi, cSh, cWords, hCLu, tMat, hsh, hEnv, hPix⟩ := hValid.2 cId cDims vid hLu
    exact ⟨hLo, Nat.lt_of_lt_of_le hHi hLe, cSh, cWords, hPresC cId cSh cWords hCLu,
      tMat, hsh, (hPresSyn vid hLo hHi).trans hEnv, hPix⟩

theorem bindStaticConst_qEnv (mat : CoreMatState) (cId : ValueId) (cDims : TensorDims)
    (cWords : Array UInt16) (nextSynthId : ValueId) :
    (bindStaticConst mat cId cDims cWords nextSynthId).2.1.qEnv = mat.qEnv := by
  unfold bindStaticConst; cases lookupMatConst mat.staticCache cId cDims <;> rfl

theorem bindStaticConst_step
    {synthBase nextSynthId : ValueId} {sEnv : CoreShapeEnv} {constEnv : CoreConstEnv}
    {cEnvExt : Env UInt16} {mat : CoreMatState}
    {cId : ValueId} {cSh : List Nat} {cDims : TensorDims} {cWords : Array UInt16}
    (hBaseLe : synthBase ≤ nextSynthId)
    (hCLu : lookupCoreConst constEnv cId = some (cSh, cWords))
    (hCPos : 0 < cDims.c ∧ 0 < cDims.h ∧ 0 < cDims.w)
    (hCWordsSz : cWords.size = cDims.c * (cDims.h * cDims.w))
    (hMatValid : CoreMatStateValid synthBase nextSynthId sEnv constEnv cEnvExt mat) :
    let (vid, mat1, nid1) := bindStaticConst mat cId cDims cWords nextSynthId
    ∃ cEnvMat : Env UInt16,
      nextSynthId ≤ nid1 ∧ synthBase ≤ vid ∧ vid < nid1 ∧
      (∀ v < nextSynthId, cEnvMat v = cEnvExt v) ∧
      CoreMatStateValid synthBase nid1 sEnv constEnv cEnvMat mat1 ∧
      ∃ (tMat : TensorVal UInt16) (hMatLog : logicalToDims? tMat.shape = some cDims),
        cEnvMat vid = some tMat ∧
        ∀ (ch : Fin cDims.c) (r : Fin cDims.h) (col : Fin cDims.w),
          tensorValToTensorLogical cDims tMat hMatLog ch r col =
            cWords.getD (flatIdx4D cDims ch.val r.val col.val) 0x0000 := by
  unfold bindStaticConst
  cases hCache : lookupMatConst mat.staticCache cId cDims with
  | some existingVid =>
    dsimp only
    obtain ⟨hLo, hHi, cSh', cWords', hCLu', tMat, hsh, hEnv, hPix⟩ := hMatValid.2 cId cDims existingVid hCache
    rw [hCLu] at hCLu'
    rcases Prod.mk.inj (Option.some.inj hCLu') with ⟨_, rfl⟩
    exact ⟨cEnvExt, Nat.le_refl _, hLo, hHi, fun _ _ => rfl, hMatValid, tMat, hsh, hEnv, hPix⟩
  | none =>
    dsimp only
    let tMat : TensorVal UInt16 :=
      tensorToTensorVal cDims (fun ch r col => cWords.getD (flatIdx4D cDims ch.val r.val col.val) 0x0000)
    have hTMatLog : logicalToDims? tMat.shape = some cDims := logicalToDims_of_4D hCPos
    have hTMatPix : ∀ (ch : Fin cDims.c) (r : Fin cDims.h) (col : Fin cDims.w),
        tensorValToTensorLogical cDims tMat hTMatLog ch r col =
          cWords.getD (flatIdx4D cDims ch.val r.val col.val) 0x0000 :=
      fun ch r col => tensorToTensorVal_data_flatIdx4D cDims _ ch r col
    let cEnvMat := Env.set cEnvExt nextSynthId tMat
    have hAgree : ∀ v < nextSynthId, cEnvMat v = cEnvExt v :=
      fun v hv => envSet_ne cEnvExt (Nat.ne_of_lt hv) tMat
    refine ⟨cEnvMat, Nat.le_succ _, hBaseLe, Nat.lt_succ_self _, hAgree, ⟨?_, ?_⟩,
      tMat, hTMatLog, envSet_self .., hTMatPix⟩
    · intro inp hMem
      rcases List.mem_append.mp hMem with hOld | hNew
      · obtain ⟨hLo, hHi, hPos, ws, hSd, hSz, tOld, hshOld, hEnvOld, hPixOld⟩ := hMatValid.1 inp hOld
        exact ⟨hLo, Nat.lt_succ_of_lt hHi, hPos, ws, hSd, hSz, tOld, hshOld,
          (hAgree inp.id hHi).trans hEnvOld, hPixOld⟩
      · cases List.mem_singleton.mp hNew
        exact ⟨hBaseLe, Nat.lt_succ_self _, hCPos, cWords, rfl, hCWordsSz,
          tMat, hTMatLog, envSet_self .., hTMatPix⟩
    · intro cId' cDims' vid' hLu
      dsimp only [lookupMatConst] at hLu
      by_cases hHit : (cId == cId' && cDims == cDims') = true
      · simp only [hHit, ↓reduceIte] at hLu
        cases hLu
        have ⟨hIdEq, hDimEq⟩ := Bool.and_eq_true _ _ |>.mp hHit
        have hIdEq' : cId = cId' := beq_iff_eq.mp hIdEq
        have hDimEq' : cDims = cDims' := tensorDims_eq_of_beq hDimEq
        subst hIdEq'; subst hDimEq'
        exact ⟨hBaseLe, Nat.lt_succ_self _, cSh, cWords, hCLu, tMat, hTMatLog, envSet_self .., hTMatPix⟩
      · simp only [Bool.eq_false_iff.mpr hHit, Bool.false_eq_true, ↓reduceIte] at hLu
        obtain ⟨hLo, hHi, cSh', cWords', hCLu', tOld, hshOld, hEnvOld, hPixOld⟩ := hMatValid.2 cId' cDims' vid' hLu
        exact ⟨hLo, Nat.lt_succ_of_lt hHi, cSh', cWords', hCLu', tOld, hshOld,
          (hAgree vid' hHi).trans hEnvOld, hPixOld⟩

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

section ConstBinFinish

variable {synthBase nextSynthId nid1 outId : ValueId} {outLog : List Nat} {outDims : TensorDims}
  {sEnv : CoreShapeEnv} {constEnv : CoreConstEnv} {mat1 : CoreMatState}
  {cEnv cEnvExt cEnvMat : Env UInt16} {tyVal : TensorVal UInt16}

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
  (hBaseLe : synthBase ≤ nextSynthId) (hOutLt : outId < synthBase)
  (hExtAgree : ∀ v < synthBase, cEnvExt v = cEnv v)

include hNid1Ge hPresShape hMatAgree hMatValid1 hBaseLe hOutLt hExtAgree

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
      (extra ++ [lastNode]) :=
  ⟨envF, Nat.le_trans hNid1Ge hNidFGe,
    fun v hv => (hAgreeMat v hv).trans (envSet_agree_base (fun u hu => (hMatAgree u (Nat.lt_of_lt_of_le hu hBaseLe)).trans (hExtAgree u hu)) v hv),
    fun v hlo hhi => (hPresSyn v hlo (Nat.lt_of_lt_of_le hhi hNid1Ge)).trans (hMatAgree v hhi),
    coreMatStateValid_mono hNidFGe hPresShape (fun _ _ _ h => h) hPresSyn hMatValid1,
    fun cn hcn => (List.mem_append.mp hcn).elim (hExtra cn) fun h => by
      cases List.mem_singleton.mp h
      exact ⟨hSatLast, hLastOut ▸ Nat.lt_of_lt_of_le hOutLt (Nat.le_trans hBaseLe (Nat.le_trans hNid1Ge hNidFGe)),
        fun _ => by rw [hLastOut]; simp only [lookupLogicalShape, beq_self_eq_true, ↓reduceIte, Option.isSome_some], hInLast⟩⟩

private theorem finishSingleNode {lastNode : DagAneNode} (hLastOut : lastNode.outId = outId)
    (hSatLast : CoreNodeSatisfied (Env.set cEnvMat outId tyVal) lastNode)
    (hInLast : ∀ v ∈ lastNode.inIds, v < nid1 ∧ (v < synthBase → (lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v).isSome = true)) :
    CoreConstBinPost synthBase nextSynthId nid1 outId outLog outDims sEnv constEnv mat1 cEnv cEnvExt tyVal [lastNode] :=
  finishConstBin (extra := []) hNid1Ge hPresShape hMatAgree hMatValid1 hBaseLe hOutLt hExtAgree (Nat.le_refl _)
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
      [.unary invInId nid1 invDims (.neAct invAct), lastNode] := by
  let tInv := mkInvTensor invAct invTv hInvLog; have hTInvLog := logicalToDims_of_4D (d := invDims) hInvPos
  have hNid1GeBase : synthBase ≤ nid1 := Nat.le_trans hBaseLe hNid1Ge
  rcases envSet_synth_pres (nid := nid1) (baseEnv := cEnvMat) (tSynth := tInv) (tyVal := tyVal) hOutLt with ⟨hPresSynF, hInvEnvF'⟩
  have hTInvPix : ∀ ch r col, tensorValToTensorLogical invDims tInv hTInvLog ch r col =
      invAct.eval (tensorValToTensorLogical invDims invTv hInvLog ch r col) := fun ch r col => tensorToTensorVal_data_flatIdx4D invDims _ ch r col
  exact finishConstBin (extra := [.unary invInId nid1 invDims (.neAct invAct)])
    hNid1Ge hPresShape hMatAgree hMatValid1 hBaseLe hOutLt hExtAgree (Nat.le_succ _)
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
    (_hFreshS : lookupLogicalShape sEnv outId = none)
    (hXSh : lookupLogicalShape sEnv xId = some (rxLog, xDims))
    (hCLu : lookupCoreConst constEnv cId = some (cSh, cWords))
    (hShapeLt : ∀ p ∈ sEnv, p.1 < synthBase)
    (_hall : ∀ p ∈ sEnv, 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w)
    (_htyped : CoreEnvTyped sEnv cEnv)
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
    clear hUnifDef hCondUnif hShapeLt hCLu hCPos hLhsPos hRhsPos hXPos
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
      finishSingleNode (lastNode := .unary xId outId outDims dagOp)
        (Nat.le_refl _) hPresShape (fun _ _ => rfl) hMatValid hBaseLe hOutLt hExtAgree rfl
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
        refine finishInvPair (invInId := xId) (invDims := outDims) (invAct := invAct)
          (invTv := rxVal) (lastNode := .unary nextSynthId outId outDims (.peChain none none (some scBits)))
          (Nat.le_refl _) hPresShape (fun _ _ => rfl) hMatValid hBaseLe hOutLt hExtAgree
          (hDimEq ▸ hRxLog) _hOutPos rfl hXBnd0
          (fun _ hv => by cases List.mem_singleton.mp hv; exact ⟨Nat.lt_succ_self _, fun hlt => absurd hlt (Nat.not_lt_of_ge hBaseLe)⟩)
          ((envSet_synth_agree_base hBaseLe hExtAgree xId hXLt).trans ((hPresS xId rxLog xDims hXSh).trans hRxEnv))
          fun hTInvLog hInvEnvF hTInvPix => ⟨_, tyVal, hTInvLog, hTyLog, hInvEnvF, envSet_self .., fun ch r col => by
            rw [hEvDiv ch r col, peF16Chain_scalarMul_eq hScFin (beq_iff_eq.mp hRtB), hTInvPix]
            obtain ⟨hc, hx⟩ := hLRTrue hcol ch r col
            rw [hx, ← hc, peF16Binary_mul_canonicalZero_right, peF16Binary_mul_comm]⟩
    | max | min => cases hExt4
  | none =>
    obtain ⟨_, hExt5⟩ := option_ite_none_some hExt4
    clear hUnifDef hExt4
    have hMatStep := bindStaticConst_step hBaseLe hCLu hCPos hCWordsSz hMatValid
    generalize hMatT : bindStaticConst mat cId cDims cWords nextSynthId = matTuple at hExt5 hMatStep
    rcases matTuple with ⟨matVid, mat1, nid1⟩; dsimp only at hExt5 hMatStep
    obtain ⟨cEnvMat, hNid1Ge, hMvLo, hMvLt, hMatAgree, hMatValid1, ⟨tMat, hMatLog, hMatEnv, hMatData⟩⟩ := hMatStep
    clear hMatT hShapeLt hCLu hCWordsSz hCPos hXPos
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
        hNid1Ge hPresShape hMatAgree hMatValid1 hBaseLe hOutLt hExtAgree rfl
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
        hNid1Ge hPresShape hMatAgree hMatValid1 hBaseLe hOutLt hExtAgree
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
