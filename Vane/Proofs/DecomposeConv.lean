module

public import Vane.IR.Passes.DecomposeConv
import all Vane.IR.Passes.DecomposeConv

public section

namespace Vane.Proofs.DecomposeConv

open Vane.IR

-- ============================================================================
-- C4 Formal Soundness Proofs: Exact Sign-Monotone Shift-Conv Decomposition
-- ============================================================================

/-- Pure 1D zero-padded spatial shift: `shift1D n x zero s i` evaluates `x[i + s]`
    when `0 ≤ i + s < n`, and returns `zero` outside `[0, n)`. -/
def shift1D {α : Type} (n : Nat) (x : Nat → α) (zero : α) (s : Int) (i : Nat) : α :=
  if 0 ≤ (i : Int) + s ∧ (i : Int) + s < (n : Int) then
    x ((i : Int) + s).toNat
  else
    zero

/-- Zero shift is the identity on all in-bounds positions `i < n`. -/
theorem shift1D_zero {α : Type} (n : Nat) (x : Nat → α) (zero : α) (i : Nat) (hi : i < n) :
    shift1D n x zero 0 i = x i := by
  unfold shift1D
  simp only [Int.add_zero, Int.natCast_nonneg i, Int.ofNat_lt.mpr hi, and_self, ↓reduceIte,
    Int.toNat_natCast]

private theorem shift1D_compose_of_mid {α : Type} (n : Nat) (x : Nat → α) (zero : α)
    (a b : Int) (i : Nat)
    (hMid : 0 ≤ (i : Int) + (a + b) ∧ (i : Int) + (a + b) < (n : Int) →
            0 ≤ (i : Int) + b ∧ (i : Int) + b < (n : Int)) :
    shift1D n (shift1D n x zero a) zero b i = shift1D n x zero (a + b) i := by
  unfold shift1D
  by_cases hb : 0 ≤ (i : Int) + b ∧ (i : Int) + b < (n : Int)
  · simp only [hb, and_self, ↓reduceIte, Int.toNat_of_nonneg hb.1, Int.add_assoc, Int.add_comm b a]
  · simp only [hb, show ¬ (0 ≤ (i : Int) + (a + b) ∧ (i : Int) + (a + b) < (n : Int)) from
      fun hsum => hb (hMid hsum), ↓reduceIte]

/-- Sign-preserving composition (non-negative shifts `a ≥ 0, b ≥ 0`):
    composing two non-negative zero-padded shifts never drops an in-bounds pixel. -/
theorem shift1D_compose_nonneg {α : Type} (n : Nat) (x : Nat → α) (zero : α)
    (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (i : Nat) :
    shift1D n (shift1D n x zero a) zero b i = shift1D n x zero (a + b) i :=
  shift1D_compose_of_mid n x zero a b i fun hsum =>
    ⟨Int.add_nonneg (Int.natCast_nonneg i) hb,
     Int.lt_of_le_of_lt (Int.add_le_add_left (Int.le_add_of_nonneg_left ha) (i : Int)) hsum.2⟩

/-- Sign-preserving composition (non-positive shifts `a ≤ 0, b ≤ 0` on in-bounds `i < n`):
    composing two non-positive zero-padded shifts never drops an in-bounds pixel. -/
theorem shift1D_compose_nonpos {α : Type} (n : Nat) (x : Nat → α) (zero : α)
    (a b : Int) (ha : a ≤ 0) (hb : b ≤ 0) (i : Nat) (hi : i < n) :
    shift1D n (shift1D n x zero a) zero b i = shift1D n x zero (a + b) i :=
  shift1D_compose_of_mid n x zero a b i fun hsum =>
    ⟨Int.le_trans hsum.1 (Int.add_le_add_left (by have h := Int.add_le_add_right ha b; rwa [Int.zero_add] at h) (i : Int)),
     Int.lt_of_le_of_lt (by have h := Int.add_le_add_left hb (i : Int); rwa [Int.add_zero] at h)
       (Int.ofNat_lt.mpr hi)⟩

private theorem nat_mod2_split (m : Nat) :
    ((m % 2 == 0) = true ∧ 2 * (m / 2) = m) ∨
    ((m % 2 == 0) = false ∧ 2 * (m / 2) + 1 = m) := by
  have hdiv := Nat.div_add_mod m 2
  have hlt : m % 2 < 2 := Nat.mod_lt m (Nat.zero_lt_succ 1)
  cases hmod : m % 2 with
  | zero => rw [hmod, Nat.add_zero] at hdiv; exact Or.inl ⟨rfl, hdiv⟩
  | succ k =>
    rw [hmod] at hlt hdiv
    have hk0 : k = 0 := Nat.lt_one_iff.mp (Nat.lt_of_succ_lt_succ hlt)
    subst hk0; exact Or.inr ⟨rfl, hdiv⟩

private theorem assignConvAxisShiftTap_spec (basePad : Nat) (minD maxD d : Int) :
    let st := assignConvAxisShiftTap basePad minD maxD d
    let bp : Int := if basePad == 1 then 1 else 0
    st.2 < 3 ∧
    st.1 + ((st.2 : Int) - bp) = d ∧
    (st.1 < 0 → (st.2 : Int) - bp ≤ 0) ∧
    (st.1 > 0 → 0 ≤ (st.2 : Int) - bp) := by
  have hNeg1Le : (-1 : Int) ≤ 0 := Int.negSucc_le_zero 0
  unfold assignConvAxisShiftTap
  cases hbp : (basePad == 1) with
  | true =>
    simp only [↓reduceIte]
    by_cases h1 : (-1 ≤ d && d ≤ 1) = true
    · simp only [h1, ↓reduceIte]
      have ⟨hdLo, hdHi⟩ := Bool.and_eq_true_iff.mp h1
      have hto : ((d + 1).toNat : Int) = d + 1 :=
        Int.toNat_of_nonneg (Int.add_le_add_right (of_decide_eq_true hdLo) 1)
      refine ⟨Int.ofNat_lt.mp (hto.symm ▸ Int.lt_of_le_of_lt
          (Int.add_le_add_right (of_decide_eq_true hdHi) 1) (Int.ofNat_lt.mpr (Nat.lt_succ_self 2))),
        by rw [Int.zero_add, hto, Int.add_sub_cancel],
        fun h => absurd h (Int.lt_irrefl 0), fun h => absurd h (Int.lt_irrefl 0)⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : d < -1
      · simp only [h2, ↓reduceIte]
        by_cases h3 : (minD == -2 && d == -2) = true
        · simp only [h3, ↓reduceIte]
          have hdEq : d = -2 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h3).2
          subst hdEq
          exact ⟨Nat.zero_lt_succ 2, rfl, fun _ => hNeg1Le, fun h => absurd h (Int.not_lt.mpr hNeg1Le)⟩
        · simp only [h3, Bool.false_eq_true, ↓reduceIte]
          have hmEq : ((-d).toNat : Int) = -d :=
            Int.toNat_of_nonneg (Int.neg_nonneg_of_nonpos (Int.le_of_lt (Int.lt_trans h2 (Int.negSucc_lt_zero 0))))
          have hnotPos : ¬ -((2 * ((-d).toNat / 2) : Nat) : Int) > 0 :=
            Int.not_lt.mpr (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _))
          rcases nat_mod2_split (-d).toNat with ⟨hmod, hdiv⟩ | ⟨hmod, hdiv⟩
          · simp only [hmod, ↓reduceIte]
            exact ⟨Nat.lt_succ_of_lt (Nat.lt_succ_self 1),
              by rw [show ((1 : Nat) : Int) - 1 = 0 from rfl, Int.add_zero, hdiv, hmEq, Int.neg_neg],
              fun _ => Int.le_refl 0, fun h => absurd h hnotPos⟩
          · simp only [hmod, Bool.false_eq_true, ↓reduceIte]
            exact ⟨Nat.zero_lt_succ 2,
              by rw [show ((0 : Nat) : Int) - 1 = -((1 : Nat) : Int) from rfl, ← Int.neg_add,
                  ← Int.natCast_add, hdiv, hmEq, Int.neg_neg],
              fun _ => hNeg1Le, fun h => absurd h hnotPos⟩
      · simp only [h2, ↓reduceIte]
        by_cases h3 : (maxD == 2 && d == 2) = true
        · simp only [h3, ↓reduceIte]
          have hdEq : d = 2 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h3).2
          subst hdEq
          exact ⟨Nat.lt_succ_self 2, rfl,
            fun h => absurd h (Int.not_lt.mpr (Int.natCast_nonneg 1)), fun _ => Int.natCast_nonneg 1⟩
        · simp only [h3, Bool.false_eq_true, ↓reduceIte]
          have hdGt1 : 1 < d := Int.not_le.mp fun hle =>
            h1 (Bool.and_eq_true_iff.mpr ⟨decide_eq_true (Int.not_lt.mp h2), decide_eq_true hle⟩)
          have hmEq : (d.toNat : Int) = d :=
            Int.toNat_of_nonneg (Int.le_of_lt (Int.lt_trans Int.zero_lt_one hdGt1))
          have hnotNeg : ¬ ((2 * (d.toNat / 2) : Nat) : Int) < 0 :=
            Int.not_lt.mpr (Int.natCast_nonneg _)
          rcases nat_mod2_split d.toNat with ⟨hmod, hdiv⟩ | ⟨hmod, hdiv⟩
          · simp only [hmod, ↓reduceIte]
            exact ⟨Nat.lt_succ_of_lt (Nat.lt_succ_self 1),
              by rw [show ((1 : Nat) : Int) - 1 = 0 from rfl, Int.add_zero, hdiv, hmEq],
              fun h => absurd h hnotNeg, fun _ => Int.le_refl 0⟩
          · simp only [hmod, Bool.false_eq_true, ↓reduceIte]
            exact ⟨Nat.lt_succ_self 2,
              by rw [show ((2 : Nat) : Int) - 1 = ((1 : Nat) : Int) from rfl, ← Int.natCast_add, hdiv, hmEq],
              fun h => absurd h hnotNeg, fun _ => Int.natCast_nonneg 1⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : (0 ≤ d && d ≤ 2) = true
    · simp only [h1, ↓reduceIte]
      have ⟨hdLo, hdHi⟩ := Bool.and_eq_true_iff.mp h1
      have hto : (d.toNat : Int) = d := Int.toNat_of_nonneg (of_decide_eq_true hdLo)
      refine ⟨Int.ofNat_lt.mp (hto.symm ▸ Int.lt_of_le_of_lt (of_decide_eq_true hdHi)
          (Int.ofNat_lt.mpr (Nat.lt_succ_self 2))),
        by rw [Int.zero_add, Int.sub_zero, hto],
        fun h => absurd h (Int.lt_irrefl 0), fun h => absurd h (Int.lt_irrefl 0)⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : d < 0
      · simp only [h2, ↓reduceIte]
        exact ⟨Nat.zero_lt_succ 2, by rw [Int.sub_zero, Int.natCast_zero, Int.add_zero],
          fun _ => Int.le_refl 0, fun h => absurd h (Int.not_lt.mpr (Int.le_of_lt h2))⟩
      · simp only [h2, ↓reduceIte]
        have hmul : (3 : Int) * ((d.toNat : Int) / 3) = ((3 * (d.toNat / 3) : Nat) : Int) := by
          rw [Int.natCast_mul, Int.natCast_ediv]; rfl
        refine ⟨Nat.mod_lt _ (Nat.zero_lt_succ 2), ?_,
          fun h => absurd (hmul ▸ h) (Int.not_lt.mpr (Int.natCast_nonneg _)),
          fun _ => by rw [Int.sub_zero]; exact Int.natCast_nonneg _⟩
        rw [Int.sub_zero, hmul, ← Int.natCast_add, Nat.div_add_mod, Int.toNat_of_nonneg (Int.not_lt.mp h2)]

/-- Every tap index produced by `assignConvAxisShiftTap` lies strictly in `{0, 1, 2}`. -/
theorem assignConvAxisShiftTap_tap_lt3 (basePad : Nat) (minD maxD d : Int) :
    (assignConvAxisShiftTap basePad minD maxD d).2 < 3 :=
  (assignConvAxisShiftTap_spec basePad minD maxD d).1

/-- Exact relative-offset conservation: for every hardware `basePad ∈ {0, 1}` and tap offset `d`,
    `shift + (tap - basePad) = d`. -/
theorem assignConvAxisShiftTap_offset_exact (basePad : Nat) (hPad : basePad = 0 ∨ basePad = 1)
    (minD maxD d : Int) :
    (assignConvAxisShiftTap basePad minD maxD d).1 +
      (((assignConvAxisShiftTap basePad minD maxD d).2 : Int) - (basePad : Int)) = d := by
  rcases hPad with rfl | rfl <;> exact (assignConvAxisShiftTap_spec _ minD maxD d).2.1

/-- Sign-monotone negative invariant: whenever `assignConvAxisShiftTap` assigns a negative shift
    `shift < 0`, the relative 3x3 tap offset `tap - basePad` is non-positive (`≤ 0`). -/
theorem assignConvAxisShiftTap_monotone_neg (basePad : Nat) (hPad : basePad = 0 ∨ basePad = 1)
    (minD maxD d : Int)
    (hNeg : (assignConvAxisShiftTap basePad minD maxD d).1 < 0) :
    ((assignConvAxisShiftTap basePad minD maxD d).2 : Int) - (basePad : Int) ≤ 0 := by
  rcases hPad with rfl | rfl <;> exact (assignConvAxisShiftTap_spec _ minD maxD d).2.2.1 hNeg

/-- Sign-monotone positive invariant: whenever `assignConvAxisShiftTap` assigns a positive shift
    `shift > 0`, the relative 3x3 tap offset `tap - basePad` is non-negative (`≥ 0`). -/
theorem assignConvAxisShiftTap_monotone_pos (basePad : Nat) (hPad : basePad = 0 ∨ basePad = 1)
    (minD maxD d : Int)
    (hPos : (assignConvAxisShiftTap basePad minD maxD d).1 > 0) :
    0 ≤ ((assignConvAxisShiftTap basePad minD maxD d).2 : Int) - (basePad : Int) := by
  rcases hPad with rfl | rfl <;> exact (assignConvAxisShiftTap_spec _ minD maxD d).2.2.2 hPos

/-- End-to-end exact boundary soundness of `assignConvAxisShiftTap`:
    for every `basePad ∈ {0, 1}`, tap offset `d`, and in-bounds index `i < n`,
    applying the 3x3 hardware tap `tap - basePad` to the shifted signal `shift1D n x zero shift`
    produces the exact zero-padded signal `shift1D n x zero d i`. -/
theorem assignConvAxisShiftTap_shift_sound {α : Type} (n : Nat) (x : Nat → α) (zero : α)
    (basePad : Nat) (hPad : basePad = 0 ∨ basePad = 1) (minD maxD d : Int)
    (i : Nat) (hi : i < n) :
    let st := assignConvAxisShiftTap basePad minD maxD d
    shift1D n (shift1D n x zero st.1) zero ((st.2 : Int) - (basePad : Int)) i =
      shift1D n x zero d i := by
  intro st
  have hExact : st.1 + ((st.2 : Int) - (basePad : Int)) = d :=
    assignConvAxisShiftTap_offset_exact basePad hPad minD maxD d
  by_cases hZero : st.1 = 0
  · have hEq : (st.2 : Int) - (basePad : Int) = d := by rwa [hZero, Int.zero_add] at hExact
    rw [hZero, hEq]; unfold shift1D
    by_cases hb : 0 ≤ (i : Int) + d ∧ (i : Int) + d < (n : Int)
    · simp only [hb, and_self, ↓reduceIte, Int.add_zero, Int.toNat_of_nonneg hb.1]
    · simp only [hb, ↓reduceIte]
  · by_cases hNeg : st.1 < 0
    · rw [shift1D_compose_nonpos n x zero st.1 ((st.2 : Int) - (basePad : Int))
        (Int.le_of_lt hNeg) (assignConvAxisShiftTap_monotone_neg basePad hPad minD maxD d hNeg) i hi, hExact]
    · have hPos : st.1 > 0 :=
        Int.not_le.mp fun hle => hZero (Int.le_antisymm hle (Int.not_lt.mp hNeg))
      rw [shift1D_compose_nonneg n x zero st.1 ((st.2 : Int) - (basePad : Int))
        (Int.le_of_lt hPos) (assignConvAxisShiftTap_monotone_pos basePad hPad minD maxD d hPos) i, hExact]

end Vane.Proofs.DecomposeConv
