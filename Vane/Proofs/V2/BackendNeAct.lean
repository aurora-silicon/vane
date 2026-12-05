module

public import Vane.Spec.FrozenBackendNeAct
public import Vane.Backend.ValidateNeAct
public import Vane.Backend.SyncAndEmit
public import Vane.Proofs.V2.BackendPe

@[expose] public section

/-!
# Verified Translation Validation soundness for C2 single-task standalone NE activation compilation

Proves `Vane.Proofs.V2.backend_neact_sound : Vane.Spec.S_c2_neAct` (and its unfolded form
`Vane.Proofs.V2.s_c2_neact_unfolded`) by composing:
1. `pwlLut_eval_eq_op`: for each of the 8 exact PWL LUT ops, `PwlLut.eval` on the validated
   128-byte hardware LUT table agrees bit-for-bit with the mathematical `NeActOpDesc.eval`
   for every `u : UInt16` (pure `UInt16`/`Int` proof, zero `Float` reasoning).
2. `validateSingleNeActHwx_sound`: any `(hwx, info)` accepted by
   `ValidateNeAct.validateSingleNeActHwx` for a `SingleNeActAneProgram` executes cleanly under
   `Vane.Spec.Machine.runNeAct` and computes `Vane.Spec.neActAneSem` at every output coordinate.
3. `compileAneProgram_neact_validated`: every single-task `.ok` return path of
   `SyncAndEmit.compileAneProgram` passes through `finalizeAneCompile`, hence satisfies
   `ValidateNeAct.validateSingleNeActHwx`.
-/

namespace Vane.Proofs.V2

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Verify
open Vane.Lut
open Vane.Ane
open Vane.Backend.ValidatePe
open Vane.Backend.ValidateNeAct
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine

-- ============================================================================
-- 1. Pure `UInt16`/`Int` Lemmas for `neNorm`, `f16Ord`, and `PwlLut.eval`
-- ============================================================================

private theorem u16_and_7fff_toNat (u : UInt16) : (u &&& 0x7fff).toNat = u.toNat % 32768 := by
  rw [UInt16.toNat_and]
  have h : (0x7fff : UInt16).toNat = 2 ^ 15 - 1 := by decide
  rw [h, Nat.and_two_pow_sub_one_eq_mod]

private theorem testBit_32768 (k : Nat) : (32768 : Nat).testBit k = decide (k = 15) := by
  rcases Nat.lt_or_ge k 16 with hk | hk
  · have h : ∀ j : Fin 16, (32768 : Nat).testBit j.val = decide (j.val = 15) := by decide
    exact h ⟨k, hk⟩
  · have hlt : (32768 : Nat) < 2 ^ k :=
      Nat.lt_of_lt_of_le (by decide : 32768 < 2 ^ 16) (Nat.pow_le_pow_right (by omega) hk)
    rw [Nat.testBit_lt_two_pow hlt]; simp; omega

private theorem testBit_31744 (k : Nat) : (31744 : Nat).testBit k = decide (10 ≤ k ∧ k < 15) := by
  rcases Nat.lt_or_ge k 16 with hk | hk
  · have h : ∀ j : Fin 16, (31744 : Nat).testBit j.val = decide (10 ≤ j.val ∧ j.val < 15) := by decide
    exact h ⟨k, hk⟩
  · have hlt : (31744 : Nat) < 2 ^ k :=
      Nat.lt_of_lt_of_le (by decide : 31744 < 2 ^ 16) (Nat.pow_le_pow_right (by omega) hk)
    rw [Nat.testBit_lt_two_pow hlt]; simp; omega

private theorem testBit_64512 (k : Nat) : (64512 : Nat).testBit k = decide (10 ≤ k ∧ k < 16) := by
  rcases Nat.lt_or_ge k 16 with hk | hk
  · have h : ∀ j : Fin 16, (64512 : Nat).testBit j.val = decide (10 ≤ j.val ∧ j.val < 16) := by decide
    exact h ⟨k, hk⟩
  · have hlt : (64512 : Nat) < 2 ^ k :=
      Nat.lt_of_lt_of_le (by decide : 64512 < 2 ^ 16) (Nat.pow_le_pow_right (by omega) hk)
    rw [Nat.testBit_lt_two_pow hlt]; simp; omega

private theorem u16_and_8000_toNat (u : UInt16) :
    (u &&& 0x8000).toNat = if u.toNat < 32768 then 0 else 32768 := by
  have hlt : u.toNat < 65536 := u.toBitVec.isLt
  rw [UInt16.toNat_and]
  have hmask : (0x8000 : UInt16).toNat = 32768 := by decide
  rw [hmask]
  by_cases hs : u.toNat < 32768
  · simp only [hs, ↓reduceIte]
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, testBit_32768, Nat.zero_testBit]
    by_cases hk : k = 15
    · subst hk
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hd : u.toNat / 2 ^ 15 = 0 := by omega
      simp [hd]
    · simp [hk]
  · simp only [hs, ↓reduceIte]
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, testBit_32768]
    by_cases hk : k = 15
    · subst hk
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hd : u.toNat / 2 ^ 15 = 1 := by omega
      simp [hd]
    · simp [hk]

private theorem u16_and_8000_ne_zero (u : UInt16) :
    ((u &&& 0x8000) != 0) = decide (32768 ≤ u.toNat) := by
  have h := u16_and_8000_toNat u
  by_cases hlt : u.toNat < 32768
  · have h0 : u &&& 0x8000 = 0 :=
      UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simpa [hlt] using h))
    have hge : ¬(32768 ≤ u.toNat) := by omega
    simp [h0, hge]
  · have hge : 32768 ≤ u.toNat := by omega
    have hne : u &&& 0x8000 ≠ 0 := by
      intro heq
      have h0 : (u &&& 0x8000).toNat = 0 := by rw [heq]; rfl
      rw [h] at h0; simp [hlt] at h0
    simp [bne_iff_ne, hne, hge]

private theorem testBit_ge_31744 {n : Nat} :
    (∀ k, 10 ≤ k ∧ k < 15 → n.testBit k = true) ↔ 31744 ≤ n % 32768 := by
  have h1014 : ∀ k, 10 ≤ k ∧ k < 15 → (n.testBit k = true ↔ ((n % 32768) / 1024).testBit (k - 10) = true) := by
    intro k ⟨h1, h2⟩
    simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    have hk : k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 := by omega
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega
  have hFin : ∀ q : Fin 32, (∀ j : Fin 5, q.val.testBit j.val = true) ↔ q.val = 31 := by decide
  have hqLt : (n % 32768) / 1024 < 32 := by omega
  constructor
  · intro hall
    have hq : (n % 32768) / 1024 = 31 := (hFin ⟨_, hqLt⟩).mp fun j =>
      (h1014 (j.val + 10) ⟨by omega, by omega⟩).mp (hall (j.val + 10) ⟨by omega, by omega⟩)
    omega
  · intro hge k hk
    have hq : (n % 32768) / 1024 = 31 := by omega
    exact (h1014 k hk).mpr ((hFin ⟨_, hqLt⟩).mpr hq ⟨k - 10, by omega⟩)

private theorem u16_and_7c00_eq_iff (u : UInt16) :
    ((u &&& 0x7c00) == 0x7c00) = decide (31744 ≤ u.toNat % 32768) := by
  have hlt : u.toNat < 65536 := u.toBitVec.isLt
  have hbits : ∀ k, (u.toNat &&& 31744).testBit k = (31744 : Nat).testBit k ↔
      (10 ≤ k ∧ k < 15 → u.toNat.testBit k = true) := by
    intro k
    rw [Nat.testBit_and, testBit_31744]
    by_cases hk : 10 ≤ k ∧ k < 15 <;> simp [hk]
  have heq : (u &&& 0x7c00 = 0x7c00) ↔ 31744 ≤ u.toNat % 32768 := by
    rw [← testBit_ge_31744]
    constructor
    · intro h k hk
      have hnat : u.toNat &&& 31744 = 31744 := by
        have := congrArg UInt16.toNat h
        simpa [UInt16.toNat_and] using this
      exact (hbits k).mp (by rw [hnat]) hk
    · intro hall
      apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (u &&& 0x7c00).toNat = (0x7c00 : UInt16).toNat
      rw [UInt16.toNat_and]
      apply Nat.eq_of_testBit_eq; intro k
      exact (hbits k).mpr (hall k)
  by_cases h : 31744 ≤ u.toNat % 32768
  · simp [heq.mpr h, h]
  · have hu : u &&& 0x7c00 ≠ 0x7c00 := fun h' => h (heq.mp h')
    simp [hu, h]

private theorem u16_and_fc00_of_ge (u : UInt16) (hge : 31744 ≤ u.toNat % 32768) :
    u &&& 0xfc00 = if u.toNat < 32768 then 0x7c00 else 0xfc00 := by
  have hlt : u.toNat < 65536 := u.toBitVec.isLt
  have hall := testBit_ge_31744.mpr hge
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  by_cases hs : u.toNat < 32768
  · simp only [hs, ↓reduceIte]
    change (u &&& 0xfc00).toNat = (0x7c00 : UInt16).toNat
    rw [UInt16.toNat_and]
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, show (0xfc00 : UInt16).toNat = 64512 by decide,
      show (0x7c00 : UInt16).toNat = 31744 by decide, testBit_64512, testBit_31744]
    by_cases h1 : 10 ≤ k ∧ k < 15
    · simp [h1, hall k h1, show 10 ≤ k ∧ k < 16 by omega]
    · by_cases h15 : k = 15
      · subst h15
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hd : u.toNat / 2 ^ 15 = 0 := by omega
        simp [hd]
      · have hnot : ¬(10 ≤ k ∧ k < 16) := by omega
        simp [h1, hnot]
  · simp only [hs, ↓reduceIte]
    change (u &&& 0xfc00).toNat = (0xfc00 : UInt16).toNat
    rw [UInt16.toNat_and]
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, show (0xfc00 : UInt16).toNat = 64512 by decide, testBit_64512]
    by_cases h1 : 10 ≤ k ∧ k < 15
    · simp [hall k h1, show 10 ≤ k ∧ k < 16 by omega]
    · by_cases h15 : k = 15
      · subst h15
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hd : u.toNat / 2 ^ 15 = 1 := by omega
        simp [hd]
      · have hnot : ¬(10 ≤ k ∧ k < 16) := by omega
        simp [hnot]

private theorem f16Ord_eq (u : UInt16) :
    f16Ord u = if u.toNat < 32768 then (u.toNat : Int) else -((u.toNat - 32768 : Nat) : Int) := by
  have hlt : u.toNat < 65536 := u.toBitVec.isLt
  unfold f16Ord
  rw [u16_and_7fff_toNat, u16_and_8000_ne_zero]
  by_cases hs : u.toNat < 32768
  · have hge : ¬(32768 ≤ u.toNat) := by omega
    have hmod : u.toNat % 32768 = u.toNat := Nat.mod_eq_of_lt hs
    simp [hs, hge, hmod]
  · have hge : 32768 ≤ u.toNat := by omega
    have hmod : u.toNat % 32768 = u.toNat - 32768 := by omega
    simp [hs, hge, hmod]

private theorem neNorm_cases (u : UInt16) :
    let x := neNorm u
    x = 0x0000 ∨ x = 0x7c00 ∨ x = 0xfc00 ∨
    (1 ≤ x.toNat ∧ x.toNat ≤ 31743) ∨
    (32769 ≤ x.toNat ∧ x.toNat ≤ 64511) := by
  have hlt : u.toNat < 65536 := u.toBitVec.isLt
  dsimp only
  unfold neNorm
  by_cases hnz : u == 0x8000
  · simp [hnz]
  · simp only [hnz, Bool.false_eq_true, ↓reduceIte]
    have hne : u.toNat ≠ 32768 := by
      intro h; apply hnz
      have : u = 0x8000 := UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)
      simp [this]
    rw [u16_and_7c00_eq_iff]
    by_cases hge : 31744 ≤ u.toNat % 32768
    · simp only [hge, decide_true, ↓reduceIte, u16_and_fc00_of_ge u hge]
      by_cases hs : u.toNat < 32768 <;> simp [hs]
    · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hz : u.toNat = 0
      · left; exact UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hz)
      · by_cases hs : u.toNat < 32768
        · right; right; right; left; omega
        · right; right; right; right; omega

private theorem finiteNorm_ord_bounds {v : UInt16} (hv : isFiniteNormF16 v = true) :
    -31743 ≤ f16Ord v ∧ f16Ord v ≤ 31743 := by
  unfold isFiniteNormF16 f16IsFinite at hv
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hv
  rcases hv with ⟨hfin, _⟩
  have hlt : v.toNat < 65536 := v.toBitVec.isLt
  have h7c : ¬(31744 ≤ v.toNat % 32768) := by
    intro hge
    have hEq := u16_and_7c00_eq_iff v
    simp only [hge, decide_true] at hEq
    exact hfin (beq_iff_eq.mp hEq)
  rw [f16Ord_eq]
  split <;> omega

private theorem f16Ord_0 : f16Ord 0x0000 = 0 := by decide
private theorem f16Ord_posInf : f16Ord 0x7c00 = 31744 := by decide
private theorem f16Ord_negInf : f16Ord 0xfc00 = -31744 := by decide
private theorem f16Ord_negMinSub : f16Ord 0x8001 = -1 := by decide
private theorem f16Ord_posMinSub : f16Ord 0x0001 = 1 := by decide

private theorem pwl_unit_eval {lo hi outLo outHi f0 : UInt16} {u : UInt16} :
    ({ lo := lo, hi := hi, outLo := outLo, outHi := outHi, f0 := f0,
       ls := 0x3c00, rs := 0x3c00, mode := 0x0001 } : Machine.PwlLut).eval u =
    let x := neNorm u
    if f16Ord x ≤ f16Ord lo then outLo
    else if f16Ord hi ≤ f16Ord x then outHi
    else if x == 0x0000 then f0
    else x := by
  unfold Machine.PwlLut.eval
  simp only [show ((0x0001 : UInt16) == 0x0021) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    ge_iff_le]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split <;> simp [show ((0x3c00 : UInt16) == 0x0000) = false from rfl]

private theorem pwl_upper_unbounded_eval {a outLo f0 : UInt16}
    (ha : isFiniteNormF16 a = true)
    (hf0 : ¬(f16Ord 0x0000 ≤ f16Ord a) → f0 = 0x0000) (u : UInt16) :
    ({ lo := a, hi := 0x7c00, outLo := outLo, outHi := 0x7c00, f0 := f0,
       ls := 0x3c00, rs := 0x3c00, mode := 0x0001 } : Machine.PwlLut).eval u =
    let x := neNorm u
    if f16Ord x ≤ f16Ord a then outLo else x := by
  have ⟨hALo, _⟩ := finiteNorm_ord_bounds ha
  rw [pwl_unit_eval]
  dsimp only
  by_cases hle : f16Ord (neNorm u) ≤ f16Ord a
  · simp [hle]
  · simp only [hle, ↓reduceIte, f16Ord_posInf]
    rcases neNorm_cases u with hx | hx | hx | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hx] at hle ⊢
      simp [f16Ord_0, hf0 hle]
    · simp [hx, f16Ord_posInf]
    · exfalso; rw [hx, f16Ord_negInf] at hle; omega
    · have hord : f16Ord (neNorm u) = ((neNorm u).toNat : Int) := by
        rw [f16Ord_eq]; split <;> omega
      have hne0 : (neNorm u == 0x0000) = false := by
        simp only [beq_eq_false_iff_ne]; intro heq; rw [heq] at h1; exact absurd h1 (by decide)
      simp [hord, show ¬(31744 ≤ ((neNorm u).toNat : Int)) by omega, hne0]
    · have hord : f16Ord (neNorm u) = -(((neNorm u).toNat - 32768 : Nat) : Int) := by
        rw [f16Ord_eq]; split <;> omega
      have hne0 : (neNorm u == 0x0000) = false := by
        simp only [beq_eq_false_iff_ne]; intro heq; rw [heq] at h1; exact absurd h1 (by decide)
      simp [hord, show ¬(31744 ≤ -(((neNorm u).toNat - 32768 : Nat) : Int)) by omega, hne0]

/-- Equivalence between the decoded 128-byte hardware PWL LUT evaluation and the high-level
    mathematical op semantics for all 8 LUT ops and all 65,536 fp16 bit patterns. -/
theorem pwlLut_eval_eq_op {op : NeActOpDesc} {pwl : Machine.PwlLut}
    (hValid : op.Valid) (hExp : expectedPwlLut? op = some pwl) (u : UInt16) :
    pwl.eval u = op.eval u := by
  cases op with
  | copy => simp [expectedPwlLut?] at hExp
  | relu => simp [expectedPwlLut?] at hExp
  | relu6 =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp
    rw [pwl_unit_eval]
    unfold NeActOpDesc.eval f16Clamp
    simp only [ge_iff_le]
    by_cases hle : f16Ord (neNorm u) ≤ f16Ord 0x0000
    · simp [hle]
    · by_cases hge : f16Ord 0x4600 ≤ f16Ord (neNorm u)
      · simp [hle, hge]
      · simp only [hle, hge, ↓reduceIte]
        split
        · next hz => exact (beq_iff_eq.mp hz).symm
        · rfl
  | clip lo hi =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp
    rw [pwl_unit_eval]
    unfold NeActOpDesc.eval f16Clamp
    simp only [ge_iff_le]
    by_cases hle : f16Ord (neNorm u) ≤ f16Ord lo
    · simp [hle]
    · by_cases hge : f16Ord hi ≤ f16Ord (neNorm u)
      · simp [hle, hge]
      · simp only [hle, hge, ↓reduceIte]
        split
        · next hz =>
          have hzEq : neNorm u = 0x0000 := beq_iff_eq.mp hz
          rw [hzEq] at hle hge ⊢
          simp [hle, hge]
        · rfl
  | abs =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp
    unfold Machine.PwlLut.eval NeActOpDesc.eval
    simp only [beq_self_eq_true, ↓reduceIte, ge_iff_le, f16Ord_negInf, f16Ord_posInf]
    rcases neNorm_cases u with hx | hx | hx | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [hx, show ((0x0000 : UInt16) &&& 0x7fff) = 0x0000 from rfl, f16Ord_0]
    · simp [hx, show ((0x7c00 : UInt16) &&& 0x7fff) = 0x7c00 from rfl, f16Ord_posInf]
    · simp [hx, show ((0xfc00 : UInt16) &&& 0x7fff) = 0x7c00 from rfl, f16Ord_posInf]
    · have haNat : (neNorm u &&& 0x7fff).toNat = (neNorm u).toNat := by
        rw [u16_and_7fff_toNat]; omega
      have hord : f16Ord (neNorm u &&& 0x7fff) = ((neNorm u).toNat : Int) := by
        rw [f16Ord_eq, haNat]; split <;> omega
      have hne0 : ((neNorm u &&& 0x7fff) == 0x0000) = false := by
        simp only [beq_eq_false_iff_ne]
        intro heq; have := congrArg UInt16.toNat heq; rw [haNat] at this
        have : (0x0000 : UInt16).toNat = 0 := rfl; omega
      have hs : (((neNorm u &&& 0x7fff) &&& 0x8000) != 0) = false := by
        rw [u16_and_8000_ne_zero, haNat]; simp; omega
      simp only [hord, show ¬(((neNorm u).toNat : Int) ≤ -31744) by omega,
        show ¬(31744 ≤ ((neNorm u).toNat : Int)) by omega, hne0, hs, Bool.false_eq_true,
        ↓reduceIte, show ((0x3c00 : UInt16) == 0x0000) = false from rfl, beq_self_eq_true]
    · have haNat : (neNorm u &&& 0x7fff).toNat = (neNorm u).toNat - 32768 := by
        rw [u16_and_7fff_toNat]; omega
      have hord : f16Ord (neNorm u &&& 0x7fff) = (((neNorm u).toNat - 32768 : Nat) : Int) := by
        rw [f16Ord_eq, haNat]; split <;> omega
      have hne0 : ((neNorm u &&& 0x7fff) == 0x0000) = false := by
        simp only [beq_eq_false_iff_ne]
        intro heq; have := congrArg UInt16.toNat heq; rw [haNat] at this
        have : (0x0000 : UInt16).toNat = 0 := rfl; omega
      have hs : (((neNorm u &&& 0x7fff) &&& 0x8000) != 0) = false := by
        rw [u16_and_8000_ne_zero, haNat]; simp; omega
      simp only [hord, show ¬((((neNorm u).toNat - 32768 : Nat) : Int) ≤ -31744) by omega,
        show ¬(31744 ≤ (((neNorm u).toNat - 32768 : Nat) : Int)) by omega, hne0, hs,
        Bool.false_eq_true, ↓reduceIte, show ((0x3c00 : UInt16) == 0x0000) = false from rfl,
        beq_self_eq_true]
  | sign =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp
    unfold Machine.PwlLut.eval NeActOpDesc.eval
    simp only [show ((0x0001 : UInt16) == 0x0021) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      ge_iff_le, f16Ord_negMinSub, f16Ord_posMinSub]
    rcases neNorm_cases u with hx | hx | hx | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [hx, f16Ord_0]
    · simp [hx, f16Ord_posInf]
    · simp [hx, f16Ord_negInf]
    · have hord : f16Ord (neNorm u) = ((neNorm u).toNat : Int) := by
        rw [f16Ord_eq]; split <;> omega
      simp only [hord, show ¬(((neNorm u).toNat : Int) ≤ -1) by omega,
        show (1 : Int) ≤ ((neNorm u).toNat : Int) by omega,
        show ¬(((neNorm u).toNat : Int) < 0) by omega,
        show ((neNorm u).toNat : Int) > 0 by omega, ↓reduceIte]
    · have hord : f16Ord (neNorm u) = -(((neNorm u).toNat - 32768 : Nat) : Int) := by
        rw [f16Ord_eq]; split <;> omega
      simp only [hord, show -(((neNorm u).toNat - 32768 : Nat) : Int) ≤ -1 by omega,
        show -(((neNorm u).toNat - 32768 : Nat) : Int) < 0 by omega, ↓reduceIte]
  | threshold a =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp
    exact pwl_upper_unbounded_eval hValid (fun h => by simp [h]) u
  | thresholdedRelu a =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp
    exact pwl_upper_unbounded_eval hValid (fun _ => rfl) u
  | clampMax v =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp
    exact pwl_upper_unbounded_eval hValid (fun h => by simp [h]) u
  | clampMin v =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp
    have ⟨hVLo, hVHi⟩ := finiteNorm_ord_bounds hValid
    rw [pwl_unit_eval]
    unfold NeActOpDesc.eval
    simp only [ge_iff_le, f16Ord_negInf]
    rcases neNorm_cases u with hx | hx | hx | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hx]
      simp only [f16Ord_0, show ¬((0 : Int) ≤ -31744) by omega, beq_self_eq_true, ↓reduceIte]
      by_cases hge : f16Ord v ≤ 0
      · simp [hge]
      · simp [hge]
    · rw [hx]
      have hge : f16Ord v ≤ 31744 := by omega
      simp [f16Ord_posInf, hge]
    · rw [hx]
      have hnge : ¬(f16Ord v ≤ -31744) := by omega
      simp [f16Ord_negInf, hnge]
    · have hord : f16Ord (neNorm u) = ((neNorm u).toNat : Int) := by
        rw [f16Ord_eq]; split <;> omega
      have hne0 : (neNorm u == 0x0000) = false := by
        simp only [beq_eq_false_iff_ne]; intro heq; rw [heq] at h1; exact absurd h1 (by decide)
      by_cases hge : f16Ord v ≤ f16Ord (neNorm u)
      · rw [hord] at hge
        simp only [hord, show ¬(((neNorm u).toNat : Int) ≤ -31744) by omega, hge, ↓reduceIte]
      · rw [hord] at hge
        simp only [hord, show ¬(((neNorm u).toNat : Int) ≤ -31744) by omega, hge, hne0,
          Bool.false_eq_true, ↓reduceIte]
    · have hord : f16Ord (neNorm u) = -(((neNorm u).toNat - 32768 : Nat) : Int) := by
        rw [f16Ord_eq]; split <;> omega
      have hne0 : (neNorm u == 0x0000) = false := by
        simp only [beq_eq_false_iff_ne]; intro heq; rw [heq] at h1; exact absurd h1 (by decide)
      by_cases hge : f16Ord v ≤ f16Ord (neNorm u)
      · rw [hord] at hge
        simp only [hord, show ¬(-(((neNorm u).toNat - 32768 : Nat) : Int) ≤ -31744) by omega,
          hge, ↓reduceIte]
      · rw [hord] at hge
        simp only [hord, show ¬(-(((neNorm u).toNat - 32768 : Nat) : Int) ≤ -31744) by omega,
          hge, hne0, Bool.false_eq_true, ↓reduceIte]
  | generalLut _ _ _ => simp [expectedPwlLut?] at hExp

-- ============================================================================
-- 1b. General 128-byte NE LUT (`ExtF16`, `LutTable.eval`, and PWL Reduction)
-- ============================================================================

private theorem neNorm_eq_self_of_toNat_neact {u : UInt16}
    (hNotNegZero : u ≠ 0x8000) (hLt : u.toNat % 32768 < 31744) : neNorm u = u := by
  unfold neNorm
  have hnz : (u == 0x8000) = false := beq_eq_false_iff_ne.mpr hNotNegZero
  rw [hnz, u16_and_7c00_eq_iff]
  simp [show ¬(31744 ≤ u.toNat % 32768) by omega]

private theorem neNorm_neNorm_neact (u : UInt16) : neNorm (neNorm u) = neNorm u := by
  rcases neNorm_cases u with h | h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h]; rfl
  · rw [h]; decide
  · rw [h]; decide
  · apply neNorm_eq_self_of_toNat_neact
    · intro heq; rw [heq] at h2; exact absurd h2 (by decide)
    · omega
  · apply neNorm_eq_self_of_toNat_neact
    · intro heq; rw [heq] at h1; exact absurd h1 (by decide)
    · omega

private theorem nat_toUInt16_toNat_neact (n : Nat) : n.toUInt16.toNat = n % 65536 := rfl

private theorem nat_testBit_add_two_pow_mul_neact {a b k : Nat} (ha : a < 2 ^ k) (i : Nat) :
    (a + 2 ^ k * b).testBit i = if i < k then a.testBit i else b.testBit (i - k) := by
  by_cases hi : i < k
  · simp only [hi, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hi)]
    have heven : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := by
      rw [Nat.mul_comm, ← Nat.pow_succ, show (k - i - 1).succ = k - i by omega]
    have hdiv : (a + 2 ^ k * b) / 2 ^ i = a / 2 ^ i + 2 * (2 ^ (k - i - 1) * b) := by
      rw [hpow, heven, show 2 ^ i * (2 * 2 ^ (k - i - 1)) * b = 2 ^ i * (2 * (2 ^ (k - i - 1) * b)) by
        simp [Nat.mul_assoc]]
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
    rw [hdiv, Nat.add_mul_mod_self_left]
  · simp only [hi, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have hle : k ≤ i := Nat.le_of_not_lt hi
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hle]
    have hdiv : (a + 2 ^ k * b) / 2 ^ i = b / 2 ^ (i - k) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
        Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [hdiv]

private theorem u16_or_disjoint_toNat {a b k : Nat} (ha : a < 2 ^ k) (hTot : a + 2 ^ k * b < 65536) :
    ((2 ^ k * b).toUInt16 ||| a.toUInt16).toNat = 2 ^ k * b + a := by
  rw [UInt16.toNat_or, nat_toUInt16_toNat_neact, nat_toUInt16_toNat_neact,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.add_comm (2 ^ k * b) a, nat_testBit_add_two_pow_mul_neact ha]
  by_cases hi : i < k
  · have hb0 : (2 ^ k * b).testBit i = false := by
      rw [Nat.mul_comm, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
      simp [show ¬(k ≤ i) by omega]
    simp [hi, hb0]
  · have ha0 : a.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [ha0, Bool.or_false, Nat.mul_comm, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
    simp [hi, show k ≤ i by omega]

private theorem u16_xor_8000_toNat (u : UInt16) :
    (u ^^^ 0x8000).toNat = if u.toNat < 32768 then u.toNat + 32768 else u.toNat - 32768 := by
  have hlt : u.toNat < 65536 := u.toBitVec.isLt
  rw [UInt16.toNat_xor, show (0x8000 : UInt16).toNat = 32768 by decide]
  by_cases hs : u.toNat < 32768
  · simp only [hs, ↓reduceIte]
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_xor, testBit_32768,
      show u.toNat + 32768 = u.toNat + 2 ^ 15 * 1 by omega,
      nat_testBit_add_two_pow_mul_neact (show u.toNat < 2 ^ 15 by omega)]
    by_cases hk : k < 15
    · simp [hk, show k ≠ 15 by omega]
    · by_cases hk15 : k = 15
      · subst hk15
        have hu15 : u.toNat.testBit 15 = false :=
          Nat.testBit_lt_two_pow (show u.toNat < 2 ^ 15 by omega)
        simp [hu15]
      · have hu0 : u.toNat.testBit k = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show u.toNat < 2 ^ 15 by omega)
            (Nat.pow_le_pow_right (by omega) (by omega)))
        have h10 : (1 : Nat).testBit (k - 15) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
            (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [hk, hk15, hu0, h10]
  · simp only [hs, ↓reduceIte]
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_xor, testBit_32768]
    have hsplit : u.toNat = (u.toNat - 32768) + 2 ^ 15 * 1 := by omega
    have htb := congrArg (·.testBit k) hsplit
    rw [nat_testBit_add_two_pow_mul_neact (show u.toNat - 32768 < 2 ^ 15 by omega)] at htb
    rw [htb]
    by_cases hk : k < 15
    · simp [hk, show k ≠ 15 by omega]
    · by_cases hk15 : k = 15
      · subst hk15
        have hsub15 : (u.toNat - 32768).testBit 15 = false :=
          Nat.testBit_lt_two_pow (show u.toNat - 32768 < 2 ^ 15 by omega)
        simp [hsub15]
      · have h10 : (1 : Nat).testBit (k - 15) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
            (Nat.pow_le_pow_right (by omega) (by omega)))
        have hsub0 : (u.toNat - 32768).testBit k = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show u.toNat - 32768 < 2 ^ 15 by omega)
            (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [hk, hk15, h10, hsub0]

private theorem neNorm_xor_8000 {w : UInt16} (hw : neNorm w = w) (hne : w ≠ 0x0000) :
    neNorm (w ^^^ 0x8000) = w ^^^ 0x8000 := by
  have hc := neNorm_cases w
  rw [hw] at hc
  rcases hc with h | h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact absurd h hne
  · rw [h]; decide
  · rw [h]; decide
  · have hnat : (w ^^^ 0x8000).toNat = w.toNat + 32768 := by
      rw [u16_xor_8000_toNat]; split <;> omega
    apply neNorm_eq_self_of_toNat_neact
    · intro heq; have := congrArg UInt16.toNat heq; rw [hnat] at this
      have : (0x8000 : UInt16).toNat = 32768 := by decide
      omega
    · omega
  · have hnat : (w ^^^ 0x8000).toNat = w.toNat - 32768 := by
      rw [u16_xor_8000_toNat]; split <;> omega
    apply neNorm_eq_self_of_toNat_neact
    · intro heq; have := congrArg UInt16.toNat heq; rw [hnat] at this
      have : (0x8000 : UInt16).toNat = 32768 := by decide
      omega
    · omega

/-- Well-formedness invariant on `ExtF16`: any finite non-zero value has an exact 11-bit
    significand `mant ∈ [1024, 2047]`. -/
private def ExtF16.Wf (x : ExtF16) : Prop :=
  x.isInf = false → x.mant = 0 ∨ (1024 ≤ x.mant ∧ x.mant < 2048)

private theorem extZero_wf : ExtF16.Wf extZero := fun _ => Or.inl rfl

private theorem extInf_wf (s : Bool) : ExtF16.Wf (extInf s) := fun h => by cases h

private theorem normRtaz_wf (sign : Bool) (m : Nat) (e : Int) : ExtF16.Wf (normRtaz sign m e) := by
  unfold normRtaz
  by_cases hm0 : m == 0
  · simp only [hm0, ↓reduceIte]; exact extZero_wf
  · simp only [hm0, Bool.false_eq_true, ↓reduceIte]
    have hmNe : m ≠ 0 := by simpa using hm0
    have hlo : 2 ^ Nat.log2 m ≤ m := Nat.log2_self_le hmNe
    have hhi : m < 2 ^ (Nat.log2 m + 1) := (Nat.log2_lt hmNe).mp (Nat.lt_succ_self _)
    by_cases hmsb : Nat.log2 m ≤ 10
    · simp only [hmsb, ↓reduceIte]
      intro _; right
      dsimp only
      rw [Nat.shiftLeft_eq]
      have h1 : 2 ^ Nat.log2 m * 2 ^ (10 - Nat.log2 m) = 1024 := by
        rw [← Nat.pow_add, show Nat.log2 m + (10 - Nat.log2 m) = 10 by omega]
      have h2 : 2 ^ (Nat.log2 m + 1) * 2 ^ (10 - Nat.log2 m) = 2048 := by
        rw [← Nat.pow_add, show Nat.log2 m + 1 + (10 - Nat.log2 m) = 11 by omega]
      have hL := Nat.mul_le_mul_right (2 ^ (10 - Nat.log2 m)) hlo
      have hR := Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos (10 - Nat.log2 m))
      omega
    · simp only [hmsb, ↓reduceIte]
      have hsPos : 0 < 2 ^ (Nat.log2 m - 10) := Nat.two_pow_pos (Nat.log2 m - 10)
      have h1 : 1024 * 2 ^ (Nat.log2 m - 10) = 2 ^ Nat.log2 m := by
        rw [show (1024 : Nat) = 2 ^ 10 by decide, ← Nat.pow_add, show 10 + (Nat.log2 m - 10) = Nat.log2 m by omega]
      have h2 : 2048 * 2 ^ (Nat.log2 m - 10) = 2 ^ (Nat.log2 m + 1) := by
        rw [show (2048 : Nat) = 2 ^ 11 by decide, ← Nat.pow_add, show 11 + (Nat.log2 m - 10) = Nat.log2 m + 1 by omega]
      have hrEq : (m + 1 <<< (Nat.log2 m - 10 - 1)) >>> (Nat.log2 m - 10) =
          (m + 2 ^ (Nat.log2 m - 10 - 1)) / 2 ^ (Nat.log2 m - 10) := by
        rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_eq_div_pow]
      have h2pow : 2 ^ (Nat.log2 m - 10 - 1) < 2 ^ (Nat.log2 m - 10) :=
        Nat.pow_lt_pow_right (by omega) (by omega)
      have hrLo : 1024 ≤ (m + 1 <<< (Nat.log2 m - 10 - 1)) >>> (Nat.log2 m - 10) := by
        rw [hrEq, Nat.le_div_iff_mul_le hsPos, h1]
        exact Nat.le_trans hlo (Nat.le_add_right m _)
      have hrHi : (m + 1 <<< (Nat.log2 m - 10 - 1)) >>> (Nat.log2 m - 10) ≤ 2048 := by
        have : (m + 2 ^ (Nat.log2 m - 10 - 1)) / 2 ^ (Nat.log2 m - 10) < 2049 := by
          rw [Nat.div_lt_iff_lt_mul hsPos,
            show 2049 * 2 ^ (Nat.log2 m - 10) = 2048 * 2 ^ (Nat.log2 m - 10) + 2 ^ (Nat.log2 m - 10) by omega, h2]
          omega
        rw [hrEq]; exact Nat.le_of_lt_succ this
      by_cases hq : (m + 1 <<< (Nat.log2 m - 10 - 1)) >>> (Nat.log2 m - 10) ≥ 2048
      · simp only [hq, ↓reduceIte]
        intro _; right; dsimp only
        have hqEq : (m + 1 <<< (Nat.log2 m - 10 - 1)) >>> (Nat.log2 m - 10) = 2048 := by omega
        rw [hqEq]; exact ⟨by decide, by decide⟩
      · simp only [hq, ↓reduceIte]
        intro _; right; dsimp only; omega

private theorem u16_and_3ff_toNat (u : UInt16) : (u &&& 0x3ff).toNat = u.toNat % 1024 := by
  rw [UInt16.toNat_and, show (0x3ff : UInt16).toNat = 2 ^ 10 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem u16_expRaw_toNat (u : UInt16) :
    ((u >>> 10) &&& 0x1f).toNat = (u.toNat % 32768) / 1024 := by
  have hlt : u.toNat < 65536 := u.toBitVec.isLt
  rw [UInt16.toNat_and, UInt16.toNat_shiftRight,
    show (10 : UInt16).toNat % 16 = 10 by decide,
    Nat.shiftRight_eq_div_pow, show (2 ^ 10 : Nat) = 1024 by decide,
    show (0x1f : UInt16).toNat = 2 ^ 5 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem f16ToExt_wf (u : UInt16) : ExtF16.Wf (f16ToExt u) := by
  unfold f16ToExt
  dsimp only
  by_cases hz : neNorm u == 0
  · simp only [hz, ↓reduceIte]; exact extZero_wf
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    have hne0 : neNorm u ≠ 0x0000 := by simpa using hz
    have hcases := neNorm_cases u
    by_cases h31 : ((neNorm u >>> 10) &&& 0x1f).toNat == 31
    · simp only [h31, ↓reduceIte]; exact extInf_wf _
    · simp only [h31, Bool.false_eq_true, ↓reduceIte]
      by_cases h0 : ((neNorm u >>> 10) &&& 0x1f).toNat == 0
      · simp only [h0, ↓reduceIte]
        intro _; right
        have hexp0 : (neNorm u).toNat % 32768 / 1024 = 0 := by
          rw [← u16_expRaw_toNat]; exact beq_iff_eq.mp h0
        have hfracEq : (neNorm u &&& 0x3ff).toNat = (neNorm u).toNat % 1024 := u16_and_3ff_toNat _
        have hfracPos : 0 < (neNorm u &&& 0x3ff).toNat := by
          rw [hfracEq]
          rcases hcases with h | h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact absurd h hne0
          · rw [h] at hexp0; exact absurd hexp0 (by decide)
          · rw [h] at hexp0; exact absurd hexp0 (by decide)
          · omega
          · omega
        have hfracLt : (neNorm u &&& 0x3ff).toNat < 1024 := by rw [hfracEq]; omega
        have hfNe : (neNorm u &&& 0x3ff).toNat ≠ 0 := by omega
        have hmsbLe : Nat.log2 (neNorm u &&& 0x3ff).toNat ≤ 9 := by
          have : Nat.log2 (neNorm u &&& 0x3ff).toNat < 10 :=
            (Nat.log2_lt hfNe).mpr (show (neNorm u &&& 0x3ff).toNat < 2 ^ 10 by omega)
          omega
        have hlo : 2 ^ Nat.log2 (neNorm u &&& 0x3ff).toNat ≤ (neNorm u &&& 0x3ff).toNat := Nat.log2_self_le hfNe
        have hhi : (neNorm u &&& 0x3ff).toNat < 2 ^ (Nat.log2 (neNorm u &&& 0x3ff).toNat + 1) :=
          (Nat.log2_lt hfNe).mp (Nat.lt_succ_self _)
        dsimp only
        rw [Nat.shiftLeft_eq]
        have h1 : 2 ^ Nat.log2 (neNorm u &&& 0x3ff).toNat * 2 ^ (10 - Nat.log2 (neNorm u &&& 0x3ff).toNat) = 1024 := by
          rw [← Nat.pow_add, show Nat.log2 (neNorm u &&& 0x3ff).toNat + (10 - Nat.log2 (neNorm u &&& 0x3ff).toNat) = 10 by omega]
        have h2 : 2 ^ (Nat.log2 (neNorm u &&& 0x3ff).toNat + 1) * 2 ^ (10 - Nat.log2 (neNorm u &&& 0x3ff).toNat) = 2048 := by
          rw [← Nat.pow_add, show Nat.log2 (neNorm u &&& 0x3ff).toNat + 1 + (10 - Nat.log2 (neNorm u &&& 0x3ff).toNat) = 11 by omega]
        have hL := Nat.mul_le_mul_right (2 ^ (10 - Nat.log2 (neNorm u &&& 0x3ff).toNat)) hlo
        have hR := Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos (10 - Nat.log2 (neNorm u &&& 0x3ff).toNat))
        omega
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        intro _; right; dsimp only
        have hfracLt : (neNorm u &&& 0x3ff).toNat < 1024 := by rw [u16_and_3ff_toNat]; omega
        omega

private theorem extAbs_wf {x : ExtF16} (h : ExtF16.Wf x) : ExtF16.Wf (extAbs x) := h

private theorem extNeg_wf {x : ExtF16} (h : ExtF16.Wf x) : ExtF16.Wf (extNeg x) := by
  unfold extNeg; split
  · exact extZero_wf
  · exact h

private theorem extMul_wf (a b : ExtF16) : ExtF16.Wf (extMul a b) := by
  unfold extMul
  split
  · split
    · exact extZero_wf
    · exact extInf_wf _
  · split
    · exact extZero_wf
    · exact normRtaz_wf _ _ _

private theorem extAdd_wf {a b : ExtF16} (ha : ExtF16.Wf a) (hb : ExtF16.Wf b) :
    ExtF16.Wf (extAdd a b) := by
  unfold extAdd
  split
  · split
    · exact extZero_wf
    · split
      · exact ha
      · exact hb
  · split
    · exact hb
    · split
      · exact ha
      · dsimp only
        by_cases hexp : a.exp ≥ b.exp
        · simp only [hexp, ↓reduceIte]
          split
          · exact ha
          · split
            · exact normRtaz_wf _ _ _
            · split
              · exact extZero_wf
              · split <;> exact normRtaz_wf _ _ _
        · simp only [hexp, ↓reduceIte]
          split
          · exact hb
          · split
            · exact normRtaz_wf _ _ _
            · split
              · exact extZero_wf
              · split <;> exact normRtaz_wf _ _ _

private theorem extSub_wf {a b : ExtF16} (ha : ExtF16.Wf a) (hb : ExtF16.Wf b) :
    ExtF16.Wf (extSub a b) := extAdd_wf ha (extNeg_wf hb)

private theorem intToExt_wf (n : Int) : ExtF16.Wf (intToExt n) := by
  unfold intToExt; split
  · exact extZero_wf
  · exact normRtaz_wf _ _ _

private theorem neNorm_extToF16 {x : ExtF16} (hwf : ExtF16.Wf x) :
    neNorm (extToF16 x) = extToF16 x := by
  unfold extToF16
  cases hinf : x.isInf with
  | true =>
    simp only [↓reduceIte]
    cases x.sign <;> decide
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hm0 : x.mant == 0
    · simp only [hm0, ↓reduceIte]; rfl
    · simp only [hm0, Bool.false_eq_true, ↓reduceIte]
      have hmBounds : 1024 ≤ x.mant ∧ x.mant < 2048 := by
        rcases hwf hinf with h0 | hb
        · simp [h0] at hm0
        · exact hb
      let signBit : UInt16 := if x.sign then 0x8000 else 0x0000
      have hSignCase : signBit = 0x0000 ∨ signBit = 0x8000 := by
        cases x.sign <;> simp [signBit]
      by_cases h31 : x.exp + 25 ≥ 31
      · simp only [h31, ↓reduceIte]
        rcases hSignCase with hs | hs <;> simp only [signBit] at hs <;> rw [hs] <;> decide
      · simp only [h31, ↓reduceIte]
        by_cases h1 : x.exp + 25 ≥ 1
        · simp only [h1, ↓reduceIte]
          let eNat : Nat := (x.exp + 25).toNat
          have heLo : 1 ≤ eNat := by omega
          have heHi : eNat < 31 := by omega
          have hSh : eNat.toUInt16 <<< 10 = (2 ^ 10 * eNat).toUInt16 := by
            apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
            change (eNat.toUInt16 <<< 10).toNat = (2 ^ 10 * eNat).toUInt16.toNat
            rw [UInt16.toNat_shiftLeft, nat_toUInt16_toNat_neact, nat_toUInt16_toNat_neact,
              show (10 : UInt16).toNat % 16 = 10 by decide,
              Nat.mod_eq_of_lt (by omega : eNat < 65536), Nat.shiftLeft_eq,
              Nat.mul_comm eNat (2 ^ 10), Nat.mod_eq_of_lt (by omega : 2 ^ 10 * eNat < 65536)]
          have hBody : (eNat.toUInt16 <<< 10) ||| (x.mant - 1024).toUInt16 =
              (2 ^ 10 * eNat + (x.mant - 1024)).toUInt16 := by
            rw [hSh]
            apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
            change ((2 ^ 10 * eNat).toUInt16 ||| (x.mant - 1024).toUInt16).toNat =
              (2 ^ 10 * eNat + (x.mant - 1024)).toUInt16.toNat
            rw [u16_or_disjoint_toNat (show x.mant - 1024 < 2 ^ 10 by omega) (by omega),
              nat_toUInt16_toNat_neact, Nat.mod_eq_of_lt (by omega)]
          let body : Nat := 2 ^ 10 * eNat + (x.mant - 1024)
          have hBodyLo : 1024 ≤ body := by dsimp only [body]; omega
          have hBodyHi : body < 31744 := by dsimp only [body]; omega
          change neNorm (signBit ||| (eNat.toUInt16 <<< 10) ||| (x.mant - 1024).toUInt16) = _
          rw [UInt16.or_assoc, hBody]
          have hNat : (signBit ||| body.toUInt16).toNat = signBit.toNat + body := by
            rcases hSignCase with hs | hs
            · rw [hs]; simp [Nat.mod_eq_of_lt (by omega : body < 65536)]
            · rw [hs]
              have h8000 : (0x8000 : UInt16) = (2 ^ 15 * 1).toUInt16 := by decide
              rw [h8000, u16_or_disjoint_toNat (show body < 2 ^ 15 by omega) (by omega)]
              rfl
          apply neNorm_eq_self_of_toNat_neact
          · intro heq; have := congrArg UInt16.toNat heq; rw [hNat] at this
            rcases hSignCase with hs | hs <;> rw [hs] at this <;> simp at this <;> omega
          · rw [hNat]
            rcases hSignCase with hs | hs <;> rw [hs] <;> simp <;> omega
        · simp only [h1, ↓reduceIte]
          by_cases hsh12 : (-24 - x.exp).toNat > 12
          · simp only [hsh12, ↓reduceIte]; rfl
          · simp only [hsh12, ↓reduceIte]
            by_cases hq0 : ((x.mant + 1 <<< ((-24 - x.exp).toNat - 1)) >>> (-24 - x.exp).toNat == 0)
            · simp only [hq0, ↓reduceIte]; rfl
            · simp only [hq0, Bool.false_eq_true, ↓reduceIte]
              by_cases hq1024 : (x.mant + 1 <<< ((-24 - x.exp).toNat - 1)) >>> (-24 - x.exp).toNat ≥ 1024
              · simp only [hq1024, ↓reduceIte]
                rcases hSignCase with hs | hs <;> simp only [signBit] at hs <;> rw [hs] <;> decide
              · simp only [hq1024, ↓reduceIte]
                have hqPos : 1 ≤ (x.mant + 1 <<< ((-24 - x.exp).toNat - 1)) >>> (-24 - x.exp).toNat :=
                  Nat.pos_of_ne_zero (by intro h; simp [h] at hq0)
                have hqLt : (x.mant + 1 <<< ((-24 - x.exp).toNat - 1)) >>> (-24 - x.exp).toNat < 1024 := by omega
                let q := (x.mant + 1 <<< ((-24 - x.exp).toNat - 1)) >>> (-24 - x.exp).toNat
                change neNorm (signBit ||| q.toUInt16) = _
                have hNat : (signBit ||| q.toUInt16).toNat = signBit.toNat + q := by
                  rcases hSignCase with hs | hs
                  · rw [hs]; simp [Nat.mod_eq_of_lt (by omega : q < 65536)]
                  · rw [hs]
                    have h8000 : (0x8000 : UInt16) = (2 ^ 15 * 1).toUInt16 := by decide
                    rw [h8000, u16_or_disjoint_toNat (show q < 2 ^ 15 by omega) (by omega)]
                    rfl
                apply neNorm_eq_self_of_toNat_neact
                · intro heq; have := congrArg UInt16.toNat heq; rw [hNat] at this
                  rcases hSignCase with hs | hs <;> rw [hs] at this <;> simp at this <;> omega
                · rw [hNat]
                  rcases hSignCase with hs | hs <;> rw [hs] <;> simp <;> omega

private theorem ite_wf {c : Prop} [Decidable c] {a b : ExtF16}
    (ha : ExtF16.Wf a) (hb : ExtF16.Wf b) : ExtF16.Wf (if c then a else b) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact ha
  · simp only [h, ↓reduceIte]; exact hb

private theorem ite_snd_wf {α : Type} {c : Prop} [Decidable c] {a b : α × ExtF16}
    (ha : ExtF16.Wf a.2) (hb : ExtF16.Wf b.2) : ExtF16.Wf (if c then a else b).2 := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact ha
  · simp only [h, ↓reduceIte]; exact hb

private theorem neNorm_lutPost (c0 negOut : Bool) (res : ExtF16) (hWf : ExtF16.Wf res) :
    neNorm (if c0 = true then 0x0000 else
      let out := extToF16 res
      if (negOut && out != 0x0000) = true then out ^^^ 0x8000 else out) =
    (if c0 = true then 0x0000 else
      let out := extToF16 res
      if (negOut && out != 0x0000) = true then out ^^^ 0x8000 else out) := by
  cases c0 with
  | true => simp; rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hOut := neNorm_extToF16 hWf
    by_cases h : (negOut && extToF16 res != 0x0000) = true
    · simp only [h, ↓reduceIte]
      exact neNorm_xor_8000 hOut (bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp h).2)
    · simp only [h]
      exact hOut

private theorem resSigned_wf (c1 c2 s : Bool) (r : ExtF16) (h : ExtF16.Wf r) :
    ExtF16.Wf (if c1 = true then if c2 = true then { r with sign := s } else r else r) :=
  ite_wf (ite_wf h h) h

/-- Every output of `LutTable.eval` is a fixed point of `neNorm`. -/
theorem neNorm_lutTable_eval (t : LutTable) (preScale : UInt16)
    (inputShift? : Option UInt16) (u : UInt16) (fromConv : Bool := false) :
    neNorm (t.eval preScale inputShift? u fromConv) = t.eval preScale inputShift? u fromConv := by
  unfold LutTable.eval
  dsimp only
  apply neNorm_lutPost
  apply resSigned_wf
  have hLerp : ∀ (i1 i2 : Nat) (fr : ExtF16),
      ExtF16.Wf (if fr.mant == 0 then f16ToExt (t.ys.getD i1 0x0000)
        else extAdd (f16ToExt (t.ys.getD i1 0x0000))
          (extMul fr (extSub (f16ToExt (t.ys.getD i2 0x0000)) (f16ToExt (t.ys.getD i1 0x0000))))) :=
    fun _ _ _ => ite_wf (f16ToExt_wf _) (extAdd_wf (f16ToExt_wf _) (extMul_wf _ _))
  apply ite_wf (f16ToExt_wf _)
  apply ite_wf (f16ToExt_wf _)
  apply ite_wf
  · -- 0x01
    exact ite_wf (f16ToExt_wf _)
      (ite_wf (extAdd_wf (extMul_wf _ _) (f16ToExt_wf _)) (extAdd_wf (extMul_wf _ _) (f16ToExt_wf _)))
  apply ite_wf
  · -- 0x00
    exact ite_wf (extAdd_wf (extMul_wf _ _) (f16ToExt_wf _))
      (ite_wf (extAdd_wf (extMul_wf _ _) (f16ToExt_wf _))
        (ite_wf (extAdd_wf (extMul_wf _ _) (f16ToExt_wf _)) (hLerp _ _ _)))
  apply ite_wf
  · -- 0x02
    exact ite_wf (extAdd_wf (extMul_wf _ _) (f16ToExt_wf _))
      (ite_wf (extAdd_wf (extMul_wf _ _) (f16ToExt_wf _))
        (ite_wf (extAdd_wf (extMul_wf _ _) (f16ToExt_wf _)) (hLerp _ _ _)))
  apply ite_wf
  · -- 0x11
    exact ite_wf (ite_wf (extAdd_wf (extMul_wf _ _) (f16ToExt_wf _)) (extAdd_wf (extMul_wf _ _) (f16ToExt_wf _)))
      (ite_wf (ite_wf (extAdd_wf (extMul_wf _ _) (f16ToExt_wf _)) (extAdd_wf (extMul_wf _ _) (f16ToExt_wf _)))
        (ite_wf (f16ToExt_wf _) (ite_wf (hLerp _ _ _) (hLerp _ _ _))))
  apply ite_wf
  · -- 0x05 / 0x06
    exact ite_wf (f16ToExt_wf _) (ite_wf (ite_wf (extInf_wf false) extZero_wf) (ite_wf (hLerp _ _ _) (hLerp _ _ _)))
  apply ite_wf
  · -- 0x07
    exact ite_wf (extInf_wf false) (ite_wf extZero_wf (ite_wf (hLerp _ _ _) (hLerp _ _ _)))
  apply ite_wf
  · -- 0x09
    exact ite_wf (f16ToExt_wf _) (ite_wf (extInf_wf false) (extAdd_wf (intToExt_wf _) (hLerp _ _ _)))
  apply ite_wf
  · -- 0x0a
    apply ite_wf (f16ToExt_wf _)
    apply ite_wf (ite_wf extZero_wf (extInf_wf false))
    have hValWf : ∀ (p : Int × ExtF16), ExtF16.Wf p.2 →
        ExtF16.Wf (if p.2.isInf || p.2.mant == 0 then p.2 else { p.2 with exp := p.2.exp + p.1 }) :=
      fun p hp => ite_wf hp hp
    apply hValWf
    exact ite_snd_wf (hLerp _ _ _) (ite_snd_wf (f16ToExt_wf _) (hLerp _ _ _))
  exact extZero_wf

/-- `LutTable.eval` is invariant under `neNorm` on any non-NaN input
    (`neNorm u = if u == 0x8000 then 0x0000 else u`). -/
theorem lutTable_eval_neNorm (t : LutTable) (preScale : UInt16)
    (inputShift? : Option UInt16) {u : UInt16}
    (h : neNorm u = if u == 0x8000 then 0x0000 else u)
    (fromConv : Bool := false) :
    t.eval preScale inputShift? (neNorm u) fromConv = t.eval preScale inputShift? u fromConv := by
  rw [h]
  by_cases h0 : (u == 0x8000) = true
  · have hu : u = 0x8000 := beq_iff_eq.mp h0
    subst hu
    unfold LutTable.eval
    simp only [beq_self_eq_true, ↓reduceIte,
      show neNorm 0x0000 = 0x0000 from rfl, show neNorm 0x8000 = 0x0000 from rfl,
      show f16ToExt 0x0000 = extZero from rfl, show f16ToExt 0x8000 = extZero from rfl,
      show f16ToExtRaw 0x0000 = extZero from rfl, show f16ToExtRaw 0x8000 = extZero from rfl]
  · simp [h0]

private theorem extToF16_subnorm (s : Bool) (m : Nat) (e : Int)
    (hm : m ≠ 0) (he1 : ¬(e + 25 ≥ 31)) (he2 : ¬(e + 25 ≥ 1)) (hsh : ¬((-24 - e).toNat > 12)) :
    extToF16 { sign := s, isInf := false, mant := m, exp := e } =
      let signBit : UInt16 := if s then 0x8000 else 0x0000
      let sh := (-24 - e).toNat
      let q := (m + (1 <<< (sh - 1))) >>> sh
      if q == 0 then 0x0000
      else if q ≥ 1024 then signBit ||| 0x0400
      else signBit ||| q.toUInt16 := by
  unfold extToF16
  dsimp only
  simp only [Bool.false_eq_true, beq_eq_false_iff_ne.mpr hm, he1, he2, hsh, ↓reduceIte]

private theorem extToF16_f16ToExt (u : UInt16) : extToF16 (f16ToExt u) = neNorm u := by
  unfold f16ToExt
  dsimp only
  have hxCases := neNorm_cases u
  generalize neNorm u = x at hxCases ⊢
  by_cases hz : (x == 0) = true
  · simp only [hz, ↓reduceIte]
    exact (beq_iff_eq.mp hz).symm
  · simp only [hz]
    have hne0 : x ≠ 0x0000 := by simpa using hz
    have hExpEq : ((x >>> 10) &&& 0x1f).toNat = (x.toNat % 32768) / 1024 := u16_expRaw_toNat x
    have hFracEq : (x &&& 0x3ff).toNat = x.toNat % 1024 := u16_and_3ff_toNat x
    have hSignEq : ((x &&& 0x8000) != 0) = decide (32768 ≤ x.toNat) := u16_and_8000_ne_zero x
    by_cases h31 : ((x >>> 10) &&& 0x1f).toNat == 31
    · simp only [h31, ↓reduceIte, extToF16, extInf]
      have h31' : (x.toNat % 32768) / 1024 = 31 := by rw [← hExpEq]; exact beq_iff_eq.mp h31
      rcases hxCases with h | h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd h hne0
      · rw [h]; decide
      · rw [h]; decide
      · omega
      · omega
    · simp only [h31, Bool.false_eq_true, ↓reduceIte]
      have hFin : (1 ≤ x.toNat ∧ x.toNat ≤ 31743) ∨ (32769 ≤ x.toNat ∧ x.toNat ≤ 64511) := by
        rcases hxCases with h | h | h | h | h
        · exact absurd h hne0
        · rw [h] at h31; exact absurd (by decide : (((0x7c00 : UInt16) >>> 10) &&& 0x1f).toNat == 31) h31
        · rw [h] at h31; exact absurd (by decide : (((0xfc00 : UInt16) >>> 10) &&& 0x1f).toNat == 31) h31
        · exact Or.inl h
        · exact Or.inr h
      by_cases h0 : ((x >>> 10) &&& 0x1f).toNat == 0
      · simp only [h0, ↓reduceIte]
        have hexp0 : (x.toNat % 32768) / 1024 = 0 := by rw [← hExpEq]; exact beq_iff_eq.mp h0
        have hfEq : (x &&& 0x3ff).toNat = x.toNat % 32768 := by rw [hFracEq]; omega
        have hfPos : 1 ≤ (x &&& 0x3ff).toNat := by rcases hFin with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        have hfLt : (x &&& 0x3ff).toNat < 1024 := by rw [hFracEq]; omega
        have hfNe : (x &&& 0x3ff).toNat ≠ 0 := by omega
        have hmsbLe : Nat.log2 (x &&& 0x3ff).toNat ≤ 9 := by
          have : Nat.log2 (x &&& 0x3ff).toNat < 10 :=
            (Nat.log2_lt hfNe).mpr (show (x &&& 0x3ff).toNat < 2 ^ 10 by omega)
          omega
        have hshPos : 1 ≤ 10 - Nat.log2 (x &&& 0x3ff).toNat := by omega
        have hshLe : 10 - Nat.log2 (x &&& 0x3ff).toNat ≤ 10 := by omega
        have hmPos : 0 < (x &&& 0x3ff).toNat <<< (10 - Nat.log2 (x &&& 0x3ff).toNat) := by
          rw [Nat.shiftLeft_eq]; exact Nat.mul_pos (by omega) (Nat.two_pow_pos _)
        have hmNe0 : ((x &&& 0x3ff).toNat <<< (10 - Nat.log2 (x &&& 0x3ff).toNat) == 0) = false := by
          simp only [beq_eq_false_iff_ne]; omega
        have hexpNeg : ¬(-24 - (((10 - Nat.log2 (x &&& 0x3ff).toNat : Nat)) : Int) + 25 ≥ 31) := by omega
        have hexpNonPos : ¬(-24 - (((10 - Nat.log2 (x &&& 0x3ff).toNat : Nat)) : Int) + 25 ≥ 1) := by omega
        have hshBack : (-24 - (-24 - (((10 - Nat.log2 (x &&& 0x3ff).toNat : Nat)) : Int))).toNat =
            10 - Nat.log2 (x &&& 0x3ff).toNat := by omega
        have hshNotGt12 : ¬(10 - Nat.log2 (x &&& 0x3ff).toNat > 12) := by omega
        have hqEq : (((x &&& 0x3ff).toNat <<< (10 - Nat.log2 (x &&& 0x3ff).toNat)) +
            1 <<< (10 - Nat.log2 (x &&& 0x3ff).toNat - 1)) >>> (10 - Nat.log2 (x &&& 0x3ff).toNat) =
            (x &&& 0x3ff).toNat := by
          rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_eq_div_pow,
            Nat.mul_comm _ (2 ^ (10 - Nat.log2 (x &&& 0x3ff).toNat)),
            Nat.mul_add_div (Nat.two_pow_pos _),
            Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega)), Nat.add_zero]
        rw [extToF16_subnorm _ _ _ (by omega) hexpNeg hexpNonPos (by rw [hshBack]; exact hshNotGt12)]
        dsimp only
        rw [hshBack, hqEq]
        simp only [beq_eq_false_iff_ne.mpr hfNe, Bool.false_eq_true, show ¬((x &&& 0x3ff).toNat ≥ 1024) by omega, ↓reduceIte]
        apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        rcases hFin with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hsF : ((x &&& 0x8000) != 0) = false := by rw [hSignEq]; simp; omega
          simp only [hsF, Bool.false_eq_true, ↓reduceIte]
          change (0x0000 ||| (x &&& 0x3ff).toNat.toUInt16).toNat = x.toNat
          simp [hfEq, Nat.mod_eq_of_lt (by omega : x.toNat < 32768)]
        · have hsT : ((x &&& 0x8000) != 0) = true := by rw [hSignEq]; simp; omega
          simp only [hsT, ↓reduceIte]
          change (0x8000 ||| (x &&& 0x3ff).toNat.toUInt16).toNat = x.toNat
          have h8000 : (0x8000 : UInt16) = (2 ^ 15 * 1).toUInt16 := by decide
          rw [h8000, u16_or_disjoint_toNat (show (x &&& 0x3ff).toNat < 2 ^ 15 by omega) (by omega)]
          omega
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        have heRawGe1 : 1 ≤ ((x >>> 10) &&& 0x1f).toNat := by
          have : ((x >>> 10) &&& 0x1f).toNat ≠ 0 := by simpa using h0
          omega
        have heRawLe30 : ((x >>> 10) &&& 0x1f).toNat ≤ 30 := by
          have : ((x >>> 10) &&& 0x1f).toNat ≠ 31 := by simpa using h31
          have : ((x >>> 10) &&& 0x1f).toNat < 32 := by rw [hExpEq]; omega
          omega
        have hfLt : (x &&& 0x3ff).toNat < 1024 := by rw [hFracEq]; omega
        unfold extToF16
        dsimp only
        simp only [Bool.false_eq_true, ↓reduceIte,
          show (1024 + (x &&& 0x3ff).toNat == 0) = false by simp,
          show ¬(((((x >>> 10) &&& 0x1f).toNat : Int) - 25 + 25) ≥ 31) by omega,
          show ((((x >>> 10) &&& 0x1f).toNat : Int) - 25 + 25) ≥ 1 by omega,
          show ((((x >>> 10) &&& 0x1f).toNat : Int) - 25 + 25).toNat = ((x >>> 10) &&& 0x1f).toNat by omega,
          show 1024 + (x &&& 0x3ff).toNat - 1024 = (x &&& 0x3ff).toNat by omega]
        have hSh : ((x >>> 10) &&& 0x1f).toNat.toUInt16 <<< 10 = (2 ^ 10 * ((x >>> 10) &&& 0x1f).toNat).toUInt16 := by
          apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
          change (((x >>> 10) &&& 0x1f).toNat.toUInt16 <<< 10).toNat = (2 ^ 10 * ((x >>> 10) &&& 0x1f).toNat).toUInt16.toNat
          rw [UInt16.toNat_shiftLeft, nat_toUInt16_toNat_neact, nat_toUInt16_toNat_neact,
            show (10 : UInt16).toNat % 16 = 10 by decide,
            Nat.mod_eq_of_lt (by omega : ((x >>> 10) &&& 0x1f).toNat < 65536), Nat.shiftLeft_eq,
            Nat.mul_comm _ (2 ^ 10), Nat.mod_eq_of_lt (by omega : 2 ^ 10 * ((x >>> 10) &&& 0x1f).toNat < 65536)]
        have hBody : (((x >>> 10) &&& 0x1f).toNat.toUInt16 <<< 10) ||| (x &&& 0x3ff).toNat.toUInt16 =
            (x.toNat % 32768).toUInt16 := by
          rw [hSh]
          apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
          change ((2 ^ 10 * ((x >>> 10) &&& 0x1f).toNat).toUInt16 ||| (x &&& 0x3ff).toNat.toUInt16).toNat =
            (x.toNat % 32768).toUInt16.toNat
          rw [u16_or_disjoint_toNat (show (x &&& 0x3ff).toNat < 2 ^ 10 by omega) (by omega),
            nat_toUInt16_toNat_neact, Nat.mod_eq_of_lt (by omega)]
          rw [hExpEq, hFracEq]; omega
        rw [UInt16.or_assoc, hBody]
        apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        rcases hFin with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hsF : ((x &&& 0x8000) != 0) = false := by rw [hSignEq]; simp; omega
          simp only [hsF, Bool.false_eq_true, ↓reduceIte]
          change (0x0000 ||| (x.toNat % 32768).toUInt16).toNat = x.toNat
          simp [Nat.mod_eq_of_lt (by omega : x.toNat < 32768)]
        · have hsT : ((x &&& 0x8000) != 0) = true := by rw [hSignEq]; simp; omega
          simp only [hsT, ↓reduceIte]
          change (0x8000 ||| (x.toNat % 32768).toUInt16).toNat = x.toNat
          have h8000 : (0x8000 : UInt16) = (2 ^ 15 * 1).toUInt16 := by decide
          rw [h8000, u16_or_disjoint_toNat (show x.toNat % 32768 < 2 ^ 15 by omega) (by omega)]
          omega

private theorem extAbs_f16ToExt (u : UInt16) :
    extAbs (f16ToExt u) = f16ToExt (neNorm u &&& 0x7fff) := by
  have hc := neNorm_cases u
  have hNormAnd : neNorm (neNorm u &&& 0x7fff) = neNorm u &&& 0x7fff := by
    rcases hc with h | h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h]; decide
    · rw [h]; decide
    · rw [h]; decide
    · have ha : (neNorm u &&& 0x7fff).toNat = (neNorm u).toNat := by rw [u16_and_7fff_toNat]; omega
      apply neNorm_eq_self_of_toNat_neact
      · intro heq; have := congrArg UInt16.toNat heq; rw [ha] at this
        have : (0x8000 : UInt16).toNat = 32768 := by decide
        omega
      · omega
    · have ha : (neNorm u &&& 0x7fff).toNat = (neNorm u).toNat - 32768 := by rw [u16_and_7fff_toNat]; omega
      apply neNorm_eq_self_of_toNat_neact
      · intro heq; have := congrArg UInt16.toNat heq; rw [ha] at this
        have : (0x8000 : UInt16).toNat = 32768 := by decide
        omega
      · omega
  unfold f16ToExt
  rw [hNormAnd]
  dsimp only
  rcases hc with h | h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h]; decide
  · rw [h]; decide
  · rw [h]; decide
  · have hEq : neNorm u &&& 0x7fff = neNorm u := by
      apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (neNorm u &&& 0x7fff).toNat = (neNorm u).toNat
      rw [u16_and_7fff_toNat]; omega
    have hSign : ((neNorm u &&& 0x8000) != 0) = false := by rw [u16_and_8000_ne_zero]; simp; omega
    rw [hEq, hSign]
    split
    · rfl
    · split
      · rfl
      · split <;> rfl
  · have ha : (neNorm u &&& 0x7fff).toNat = (neNorm u).toNat - 32768 := by rw [u16_and_7fff_toNat]; omega
    have hne1 : (neNorm u == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro heq; rw [heq] at h1; exact absurd h1 (by decide)
    have hne2 : ((neNorm u &&& 0x7fff) == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro heq
      have := congrArg UInt16.toNat heq; rw [ha] at this
      have : (0 : UInt16).toNat = 0 := rfl; omega
    have hExp : (((neNorm u &&& 0x7fff) >>> 10) &&& 0x1f).toNat = ((neNorm u >>> 10) &&& 0x1f).toNat := by
      rw [u16_expRaw_toNat, u16_expRaw_toNat, ha]; omega
    have hFrac : ((neNorm u &&& 0x7fff) &&& 0x3ff).toNat = (neNorm u &&& 0x3ff).toNat := by
      rw [u16_and_3ff_toNat, u16_and_3ff_toNat, ha]; omega
    have hSign0 : (((neNorm u &&& 0x7fff) &&& 0x8000) != 0) = false := by
      rw [u16_and_8000_ne_zero, ha]; simp; omega
    simp only [hne1, hne2, hExp, hFrac, hSign0, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · split <;> rfl

private theorem ite_true_eq {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp only [h, ↓reduceIte]

private theorem ite_false_eq {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by simp only [h, ↓reduceIte]

private theorem nat_compare_def (a b : Nat) :
    compare a b = if a < b then .lt else if a = b then .eq else .gt := rfl

private theorem int_compare_def (a b : Int) :
    compare a b = if a < b then .lt else if a = b then .eq else .gt := rfl

/-- Compare magnitudes of two finite non-zero normalized fp16 words via `f16ToExt`. -/
private theorem extMag_cmp_eq {a b : UInt16}
    (ha : (1 ≤ a.toNat ∧ a.toNat ≤ 31743) ∨ (32769 ≤ a.toNat ∧ a.toNat ≤ 64511))
    (hb : (1 ≤ b.toNat ∧ b.toNat ≤ 31743) ∨ (32769 ≤ b.toNat ∧ b.toNat ≤ 64511))
    (haN : neNorm a = a) (hbN : neNorm b = b) :
    (match compare (f16ToExt a).exp (f16ToExt b).exp with
     | .eq => compare (f16ToExt a).mant (f16ToExt b).mant
     | o => o) = compare (a.toNat % 32768) (b.toNat % 32768) := by
  have hPair : ∀ (x : UInt16),
      ((1 ≤ x.toNat ∧ x.toNat ≤ 31743) ∨ (32769 ≤ x.toNat ∧ x.toNat ≤ 64511)) →
      neNorm x = x →
      let m := x.toNat % 32768
      (m < 1024 ∧ (f16ToExt x).exp = (Nat.log2 m : Int) - 34 ∧
        (f16ToExt x).mant = m * 2 ^ (10 - Nat.log2 m)) ∨
      (1024 ≤ m ∧ (f16ToExt x).exp = ((m / 1024 : Nat) : Int) - 25 ∧
        (f16ToExt x).mant = 1024 + m % 1024) := by
    intro x hx hxN
    have hne : (x == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro heq; rw [heq] at hx
      rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd h1 (by decide)
    have h31 : (((x >>> 10) &&& 0x1f).toNat == 31) = false := by
      rw [u16_expRaw_toNat]; simp only [beq_eq_false_iff_ne]; rcases hx with ⟨_, h2⟩ | ⟨h1, h2⟩ <;> omega
    unfold f16ToExt
    rw [hxN]
    simp only [hne, h31, Bool.false_eq_true, ↓reduceIte]
    rw [u16_expRaw_toNat, u16_and_3ff_toNat]
    by_cases h0 : x.toNat % 32768 / 1024 == 0
    · simp only [h0, ↓reduceIte]
      have hdiv0 : x.toNat % 32768 / 1024 = 0 := beq_iff_eq.mp h0
      have hmodEq : x.toNat % 1024 = x.toNat % 32768 := by omega
      have hmPos : 1 ≤ x.toNat % 32768 := by rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      have hmsbLe : Nat.log2 (x.toNat % 32768) ≤ 9 := by
        have := (Nat.log2_lt (by omega)).mpr (show x.toNat % 32768 < 2 ^ 10 by omega); omega
      left
      refine ⟨by omega, ?_, ?_⟩
      · simp only [hmodEq]; omega
      · simp only [hmodEq, Nat.shiftLeft_eq]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      have hdivNe : x.toNat % 32768 / 1024 ≠ 0 := by simpa using h0
      right
      refine ⟨by omega, trivial, ?_⟩
      simp only [show x.toNat % 1024 = (x.toNat % 32768) % 1024 by omega]
  have hA := hPair a ha haN
  have hB := hPair b hb hbN
  have hmaPos : 1 ≤ a.toNat % 32768 := by rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hmbPos : 1 ≤ b.toNat % 32768 := by rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  rcases hA with ⟨haLt, haE, haM⟩ | ⟨haGe, haE, haM⟩ <;>
  rcases hB with ⟨hbLt, hbE, hbM⟩ | ⟨hbGe, hbE, hbM⟩
  · -- both subnormal
    rw [haE, hbE, haM, hbM]
    have hmaNe : a.toNat % 32768 ≠ 0 := by omega
    have hmbNe : b.toNat % 32768 ≠ 0 := by omega
    have haLogLe : Nat.log2 (a.toNat % 32768) ≤ 9 := by
      have := (Nat.log2_lt hmaNe).mpr (show a.toNat % 32768 < 2 ^ 10 by omega); omega
    have hbLogLe : Nat.log2 (b.toNat % 32768) ≤ 9 := by
      have := (Nat.log2_lt hmbNe).mpr (show b.toNat % 32768 < 2 ^ 10 by omega); omega
    have haLo : 2 ^ Nat.log2 (a.toNat % 32768) ≤ a.toNat % 32768 := Nat.log2_self_le hmaNe
    have haHi : a.toNat % 32768 < 2 ^ (Nat.log2 (a.toNat % 32768) + 1) :=
      (Nat.log2_lt hmaNe).mp (Nat.lt_succ_self _)
    have hbLo : 2 ^ Nat.log2 (b.toNat % 32768) ≤ b.toNat % 32768 := Nat.log2_self_le hmbNe
    have hbHi : b.toNat % 32768 < 2 ^ (Nat.log2 (b.toNat % 32768) + 1) :=
      (Nat.log2_lt hmbNe).mp (Nat.lt_succ_self _)
    by_cases hlt : Nat.log2 (a.toNat % 32768) < Nat.log2 (b.toNat % 32768)
    · have hPow : 2 ^ (Nat.log2 (a.toNat % 32768) + 1) ≤ 2 ^ Nat.log2 (b.toNat % 32768) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hmLt : a.toNat % 32768 < b.toNat % 32768 := by omega
      rw [int_compare_def, ite_true_eq (by omega)]; dsimp only
      rw [nat_compare_def, ite_true_eq hmLt]
    · by_cases hgt : Nat.log2 (b.toNat % 32768) < Nat.log2 (a.toNat % 32768)
      · have hPow : 2 ^ (Nat.log2 (b.toNat % 32768) + 1) ≤ 2 ^ Nat.log2 (a.toNat % 32768) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hmGt : b.toNat % 32768 < a.toNat % 32768 := by omega
        rw [int_compare_def, ite_false_eq (by omega), ite_false_eq (by omega)]; dsimp only
        rw [nat_compare_def, ite_false_eq (by omega), ite_false_eq (by omega)]
      · have hEq : Nat.log2 (a.toNat % 32768) = Nat.log2 (b.toNat % 32768) := by omega
        rw [hEq]
        have hp : 0 < 2 ^ (10 - Nat.log2 (b.toNat % 32768)) := Nat.two_pow_pos _
        rw [int_compare_def, nat_compare_def, nat_compare_def]
        rw [ite_false_eq (Int.lt_irrefl _), ite_true_eq rfl]
        dsimp only
        by_cases h1 : a.toNat % 32768 < b.toNat % 32768
        · have h1' := Nat.mul_lt_mul_of_pos_right h1 hp
          rw [ite_true_eq h1', ite_true_eq h1]
        · by_cases h2 : a.toNat % 32768 = b.toNat % 32768
          · rw [h2, ite_false_eq (Nat.lt_irrefl _), ite_true_eq rfl, ite_false_eq (Nat.lt_irrefl _), ite_true_eq rfl]
          · have hgt' : b.toNat % 32768 < a.toNat % 32768 := by omega
            have hgt'' := Nat.mul_lt_mul_of_pos_right hgt' hp
            rw [ite_false_eq (by omega), ite_false_eq (by omega), ite_false_eq h1, ite_false_eq h2]
  · -- subnormal < normal
    rw [haE, hbE, int_compare_def]
    have haLogLe : Nat.log2 (a.toNat % 32768) ≤ 9 := by
      have := (Nat.log2_lt (by omega)).mpr (show a.toNat % 32768 < 2 ^ 10 by omega); omega
    rw [ite_true_eq (by omega)]; dsimp only; rw [nat_compare_def, ite_true_eq (by omega)]
  · -- normal > subnormal
    rw [haE, hbE, int_compare_def]
    have hbLogLe : Nat.log2 (b.toNat % 32768) ≤ 9 := by
      have := (Nat.log2_lt (by omega)).mpr (show b.toNat % 32768 < 2 ^ 10 by omega); omega
    rw [ite_false_eq (by omega), ite_false_eq (by omega)]; dsimp only
    rw [nat_compare_def, ite_false_eq (by omega), ite_false_eq (by omega)]
  · -- both normal
    rw [haE, hbE, haM, hbM, int_compare_def, nat_compare_def, nat_compare_def]
    by_cases h1 : ((a.toNat % 32768 / 1024 : Nat) : Int) - 25 < ((b.toNat % 32768 / 1024 : Nat) : Int) - 25
    · rw [ite_true_eq h1]; dsimp only; rw [ite_true_eq (by omega)]
    · by_cases h2 : ((a.toNat % 32768 / 1024 : Nat) : Int) - 25 = ((b.toNat % 32768 / 1024 : Nat) : Int) - 25
      · rw [ite_false_eq h1, ite_true_eq h2]; dsimp only
        by_cases h3 : a.toNat % 32768 % 1024 < b.toNat % 32768 % 1024
        · rw [ite_true_eq (by omega), ite_true_eq (by omega)]
        · by_cases h4 : a.toNat % 32768 % 1024 = b.toNat % 32768 % 1024
          · rw [ite_false_eq (by omega), ite_true_eq (by omega), ite_false_eq (by omega), ite_true_eq (by omega)]
          · rw [ite_false_eq (by omega), ite_false_eq (by omega), ite_false_eq (by omega), ite_false_eq (by omega)]
      · rw [ite_false_eq h1, ite_false_eq h2]; dsimp only
        rw [ite_false_eq (by omega), ite_false_eq (by omega)]

private theorem f16ToExt_sign_inf_zero {x : UInt16}
    (hx : (1 ≤ x.toNat ∧ x.toNat ≤ 31743) ∨ (32769 ≤ x.toNat ∧ x.toNat ≤ 64511))
    (hxN : neNorm x = x) :
    (f16ToExt x).isInf = false ∧
    (f16ToExt x).mant ≠ 0 ∧
    (f16ToExt x).sign = decide (32768 ≤ x.toNat) := by
  have hne : (x == 0) = false := by
    simp only [beq_eq_false_iff_ne]; intro heq; rw [heq] at hx
    rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd h1 (by decide)
  have h31 : (((x >>> 10) &&& 0x1f).toNat == 31) = false := by
    rw [u16_expRaw_toNat]; simp only [beq_eq_false_iff_ne]; rcases hx with ⟨_, h2⟩ | ⟨h1, h2⟩ <;> omega
  unfold f16ToExt
  rw [hxN]
  simp only [hne, h31, Bool.false_eq_true, ↓reduceIte, u16_and_8000_ne_zero]
  by_cases h0 : ((x >>> 10) &&& 0x1f).toNat == 0
  · simp only [h0, ↓reduceIte]
    have hdiv0 : x.toNat % 32768 / 1024 = 0 := by rw [← u16_expRaw_toNat]; exact beq_iff_eq.mp h0
    have hfPos : 0 < (x &&& 0x3ff).toNat := by
      rw [u16_and_3ff_toNat]; rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    refine ⟨trivial, ?_, trivial⟩
    rw [Nat.shiftLeft_eq]
    have := Nat.mul_pos hfPos (Nat.two_pow_pos (10 - Nat.log2 (x &&& 0x3ff).toNat))
    omega
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, by omega, trivial⟩

private theorem extCmp_f16ToExt_spec (x y : UInt16)
    (hx : x = 0x0000 ∨ x = 0x7c00 ∨ x = 0xfc00) (hbN : neNorm y = y)
    (hcb : y = 0x0000 ∨ y = 0x7c00 ∨ y = 0xfc00 ∨
      (1 ≤ y.toNat ∧ y.toNat ≤ 31743) ∨ (32769 ≤ y.toNat ∧ y.toNat ≤ 64511)) :
    extCmp (f16ToExt x) (f16ToExt y) = compare (f16Ord x) (f16Ord y) := by
  rcases hx with rfl | rfl | rfl <;>
  rcases hcb with rfl | rfl | rfl | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
  · decide
  · decide
  · decide
  · have ⟨hI, hM, hS⟩ := f16ToExt_sign_inf_zero (Or.inl ⟨hb1, hb2⟩) hbN
    have hSF : (f16ToExt y).sign = false := by rw [hS]; simp; omega
    rw [f16Ord_0, f16Ord_eq, int_compare_def]
    simp only [extCmp, extIsZero, show f16ToExt 0x0000 = extZero from rfl, extZero, hI, hSF,
      show ((f16ToExt y).mant == 0) = false by simp [hM],
      show y.toNat < 32768 by omega, show (0 : Int) < y.toNat by omega,
      Bool.not_false, Bool.true_and, beq_self_eq_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  · have ⟨hI, hM, hS⟩ := f16ToExt_sign_inf_zero (Or.inr ⟨hb1, hb2⟩) hbN
    have hST : (f16ToExt y).sign = true := by rw [hS]; simp; omega
    rw [f16Ord_0, f16Ord_eq, int_compare_def]
    simp only [extCmp, extIsZero, show f16ToExt 0x0000 = extZero from rfl, extZero, hI, hST,
      show ((f16ToExt y).mant == 0) = false by simp [hM],
      show ¬(y.toNat < 32768) by omega,
      show ¬((0 : Int) < -((y.toNat - 32768 : Nat) : Int)) by omega,
      show ¬((0 : Int) = -((y.toNat - 32768 : Nat) : Int)) by omega,
      Bool.not_false, Bool.true_and, beq_self_eq_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  · decide
  · decide
  · decide
  · have ⟨hI, hM, hS⟩ := f16ToExt_sign_inf_zero (Or.inl ⟨hb1, hb2⟩) hbN
    have hSF : (f16ToExt y).sign = false := by rw [hS]; simp; omega
    rw [f16Ord_posInf, f16Ord_eq, int_compare_def]
    simp only [extCmp, extIsZero, show f16ToExt 0x7c00 = extInf false from rfl, extInf, hI, hSF,
      show ((f16ToExt y).mant == 0) = false by simp [hM],
      show y.toNat < 32768 by omega,
      show ¬((31744 : Int) < y.toNat) by omega, show ¬((31744 : Int) = y.toNat) by omega,
      Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and, Bool.false_eq_true, bne_self_eq_false, ↓reduceIte]
  · have ⟨hI, hM, hS⟩ := f16ToExt_sign_inf_zero (Or.inr ⟨hb1, hb2⟩) hbN
    have hST : (f16ToExt y).sign = true := by rw [hS]; simp; omega
    rw [f16Ord_posInf, f16Ord_eq, int_compare_def]
    simp only [extCmp, extIsZero, show f16ToExt 0x7c00 = extInf false from rfl, extInf, hI, hST,
      show ((f16ToExt y).mant == 0) = false by simp [hM],
      show ¬(y.toNat < 32768) by omega,
      show ¬((31744 : Int) < -((y.toNat - 32768 : Nat) : Int)) by omega,
      show ¬((31744 : Int) = -((y.toNat - 32768 : Nat) : Int)) by omega,
      Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and, Bool.false_eq_true, Bool.false_bne, ↓reduceIte]
  · decide
  · decide
  · decide
  · have ⟨hI, hM, hS⟩ := f16ToExt_sign_inf_zero (Or.inl ⟨hb1, hb2⟩) hbN
    have hSF : (f16ToExt y).sign = false := by rw [hS]; simp; omega
    rw [f16Ord_negInf, f16Ord_eq, int_compare_def]
    simp only [extCmp, extIsZero, show f16ToExt 0xfc00 = extInf true from rfl, extInf, hI, hSF,
      show ((f16ToExt y).mant == 0) = false by simp [hM],
      show y.toNat < 32768 by omega, show (-31744 : Int) < y.toNat by omega,
      Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and, Bool.false_eq_true, Bool.true_bne, ↓reduceIte]
  · have ⟨hI, hM, hS⟩ := f16ToExt_sign_inf_zero (Or.inr ⟨hb1, hb2⟩) hbN
    have hST : (f16ToExt y).sign = true := by rw [hS]; simp; omega
    rw [f16Ord_negInf, f16Ord_eq, int_compare_def]
    simp only [extCmp, extIsZero, show f16ToExt 0xfc00 = extInf true from rfl, extInf, hI, hST,
      show ((f16ToExt y).mant == 0) = false by simp [hM],
      show ¬(y.toNat < 32768) by omega, show (-31744 : Int) < -((y.toNat - 32768 : Nat) : Int) by omega,
      Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and, Bool.false_eq_true, bne_self_eq_false, ↓reduceIte,
      Ordering.swap]

private theorem extCmp_f16ToExt_pos (x y : UInt16)
    (haN : neNorm x = x) (hbN : neNorm y = y)
    (ha1 : 1 ≤ x.toNat) (ha2 : x.toNat ≤ 31743)
    (hcb : y = 0x0000 ∨ y = 0x7c00 ∨ y = 0xfc00 ∨
      (1 ≤ y.toNat ∧ y.toNat ≤ 31743) ∨ (32769 ≤ y.toNat ∧ y.toNat ≤ 64511)) :
    extCmp (f16ToExt x) (f16ToExt y) = compare (f16Ord x) (f16Ord y) := by
  rcases hcb with rfl | rfl | rfl | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
  · have ⟨hI, hM, hS⟩ := f16ToExt_sign_inf_zero (Or.inl ⟨ha1, ha2⟩) haN
    have hSF : (f16ToExt x).sign = false := by rw [hS]; simp; omega
    rw [f16Ord_0, f16Ord_eq, int_compare_def]
    simp only [extCmp, extIsZero, show f16ToExt 0x0000 = extZero from rfl, extZero, hI, hSF,
      show ((f16ToExt x).mant == 0) = false by simp [hM],
      show x.toNat < 32768 by omega,
      show ¬((x.toNat : Int) < 0) by omega, show ¬((x.toNat : Int) = 0) by omega,
      Bool.not_false, Bool.true_and, beq_self_eq_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · have ⟨hI, hM, hS⟩ := f16ToExt_sign_inf_zero (Or.inl ⟨ha1, ha2⟩) haN
    have hSF : (f16ToExt x).sign = false := by rw [hS]; simp; omega
    rw [f16Ord_posInf, f16Ord_eq, int_compare_def]
    simp only [extCmp, extIsZero, show f16ToExt 0x7c00 = extInf false from rfl, extInf, hI, hSF,
      show ((f16ToExt x).mant == 0) = false by simp [hM],
      show x.toNat < 32768 by omega, show (x.toNat : Int) < 31744 by omega,
      Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and, Bool.false_eq_true, bne_self_eq_false, ↓reduceIte]
  · have ⟨hI, hM, hS⟩ := f16ToExt_sign_inf_zero (Or.inl ⟨ha1, ha2⟩) haN
    have hSF : (f16ToExt x).sign = false := by rw [hS]; simp; omega
    rw [f16Ord_negInf, f16Ord_eq, int_compare_def]
    simp only [extCmp, extIsZero, show f16ToExt 0xfc00 = extInf true from rfl, extInf, hI, hSF,
      show ((f16ToExt x).mant == 0) = false by simp [hM],
      show x.toNat < 32768 by omega,
      show ¬((x.toNat : Int) < -31744) by omega, show ¬((x.toNat : Int) = -31744) by omega,
      Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and, Bool.false_eq_true, Bool.false_bne, ↓reduceIte]
  · have ⟨hIa, hMa, hSa⟩ := f16ToExt_sign_inf_zero (Or.inl ⟨ha1, ha2⟩) haN
    have ⟨hIb, hMb, hSb⟩ := f16ToExt_sign_inf_zero (Or.inl ⟨hb1, hb2⟩) hbN
    have hSaF : (f16ToExt x).sign = false := by rw [hSa]; simp; omega
    have hSbF : (f16ToExt y).sign = false := by rw [hSb]; simp; omega
    have hMag := extMag_cmp_eq (Or.inl ⟨ha1, ha2⟩) (Or.inl ⟨hb1, hb2⟩) haN hbN
    rw [f16Ord_eq, f16Ord_eq]
    simp only [extCmp, extIsZero, hIa, hIb, hSaF, hSbF,
      show ((f16ToExt x).mant == 0) = false by simp [hMa],
      show ((f16ToExt y).mant == 0) = false by simp [hMb],
      show x.toNat < 32768 by omega, show y.toNat < 32768 by omega,
      bne_self_eq_false, Bool.not_false, Bool.true_and, Bool.and_self,
      Bool.false_eq_true, ↓reduceIte]
    have hMod : compare (x.toNat % 32768) (y.toNat % 32768) = compare (x.toNat : Int) (y.toNat : Int) := by
      rw [Nat.mod_eq_of_lt (by omega : x.toNat < 32768), Nat.mod_eq_of_lt (by omega : y.toNat < 32768),
        nat_compare_def, int_compare_def]
      by_cases h1 : x.toNat < y.toNat
      · simp only [h1, show (x.toNat : Int) < (y.toNat : Int) by omega, ↓reduceIte]
      · by_cases h2 : x.toNat = y.toNat
        · simp only [h2, Nat.lt_irrefl, Int.lt_irrefl, ↓reduceIte]
        · simp only [h1, h2, show ¬((x.toNat : Int) < (y.toNat : Int)) by omega,
            show ¬((x.toNat : Int) = (y.toNat : Int)) by omega, ↓reduceIte]
    cases hc : compare (f16ToExt x).exp (f16ToExt y).exp <;>
      (rw [hc] at hMag; dsimp only at hMag ⊢; exact hMag.trans hMod)
  · have ⟨hIa, hMa, hSa⟩ := f16ToExt_sign_inf_zero (Or.inl ⟨ha1, ha2⟩) haN
    have ⟨hIb, hMb, hSb⟩ := f16ToExt_sign_inf_zero (Or.inr ⟨hb1, hb2⟩) hbN
    have hSaF : (f16ToExt x).sign = false := by rw [hSa]; simp; omega
    have hSbT : (f16ToExt y).sign = true := by rw [hSb]; simp; omega
    rw [f16Ord_eq, f16Ord_eq, int_compare_def]
    simp only [extCmp, extIsZero, hIa, hIb, hSaF, hSbT,
      show ((f16ToExt x).mant == 0) = false by simp [hMa],
      show ((f16ToExt y).mant == 0) = false by simp [hMb],
      show x.toNat < 32768 by omega, show ¬(y.toNat < 32768) by omega,
      show ¬((x.toNat : Int) < -((y.toNat - 32768 : Nat) : Int)) by omega,
      show ¬((x.toNat : Int) = -((y.toNat - 32768 : Nat) : Int)) by omega,
      Bool.not_false, Bool.true_and, Bool.and_self, Bool.false_bne, Bool.false_eq_true, ↓reduceIte]

private theorem swap_compare_nat_eq_neg_int (p q : Nat) :
    (compare p q).swap = compare (-(p : Int)) (-(q : Int)) := by
  rw [nat_compare_def, int_compare_def]
  by_cases h1 : p < q
  · rw [ite_true_eq h1, ite_false_eq (by omega), ite_false_eq (by omega)]; rfl
  · by_cases h2 : p = q
    · subst h2; rw [ite_false_eq (Nat.lt_irrefl _), ite_true_eq rfl,
        ite_false_eq (Int.lt_irrefl _), ite_true_eq rfl]; rfl
    · rw [ite_false_eq h1, ite_false_eq h2, ite_true_eq (by omega)]; rfl

private theorem extCmp_f16ToExt_neg_neg (x y : UInt16)
    (haN : neNorm x = x) (hbN : neNorm y = y)
    (ha1 : 32769 ≤ x.toNat) (ha2 : x.toNat ≤ 64511)
    (hb1 : 32769 ≤ y.toNat) (hb2 : y.toNat ≤ 64511) :
    extCmp (f16ToExt x) (f16ToExt y) = compare (f16Ord x) (f16Ord y) := by
  have ⟨hIa, hMa, hSa⟩ := f16ToExt_sign_inf_zero (Or.inr ⟨ha1, ha2⟩) haN
  have ⟨hIb, hMb, hSb⟩ := f16ToExt_sign_inf_zero (Or.inr ⟨hb1, hb2⟩) hbN
  have hSaT : (f16ToExt x).sign = true := by rw [hSa]; simp; omega
  have hSbT : (f16ToExt y).sign = true := by rw [hSb]; simp; omega
  have hMag := extMag_cmp_eq (Or.inr ⟨ha1, ha2⟩) (Or.inr ⟨hb1, hb2⟩) haN hbN
  rw [f16Ord_eq, f16Ord_eq]
  simp only [extCmp, extIsZero, hIa, hIb, hSaT, hSbT,
    show ((f16ToExt x).mant == 0) = false by simp [hMa],
    show ((f16ToExt y).mant == 0) = false by simp [hMb],
    show ¬(x.toNat < 32768) by omega, show ¬(y.toNat < 32768) by omega,
    bne_self_eq_false, Bool.not_false, Bool.true_and, Bool.and_self,
    Bool.false_eq_true, ↓reduceIte]
  have hMod : (compare (x.toNat % 32768) (y.toNat % 32768)).swap =
      compare (-((x.toNat - 32768 : Nat) : Int)) (-((y.toNat - 32768 : Nat) : Int)) := by
    have hxMod : x.toNat % 32768 = x.toNat - 32768 := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hyMod : y.toNat % 32768 = y.toNat - 32768 := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hxMod, hyMod]
    exact swap_compare_nat_eq_neg_int (x.toNat - 32768) (y.toNat - 32768)
  cases hc : compare (f16ToExt x).exp (f16ToExt y).exp <;>
    (rw [hc] at hMag; dsimp only at hMag ⊢; exact (congrArg Ordering.swap hMag).trans hMod)

private theorem extCmp_f16ToExt_neg (x y : UInt16)
    (haN : neNorm x = x) (hbN : neNorm y = y)
    (ha1 : 32769 ≤ x.toNat) (ha2 : x.toNat ≤ 64511)
    (hcb : y = 0x0000 ∨ y = 0x7c00 ∨ y = 0xfc00 ∨
      (1 ≤ y.toNat ∧ y.toNat ≤ 31743) ∨ (32769 ≤ y.toNat ∧ y.toNat ≤ 64511)) :
    extCmp (f16ToExt x) (f16ToExt y) = compare (f16Ord x) (f16Ord y) := by
  rcases hcb with rfl | rfl | rfl | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
  · have ⟨hI, hM, hS⟩ := f16ToExt_sign_inf_zero (Or.inr ⟨ha1, ha2⟩) haN
    have hST : (f16ToExt x).sign = true := by rw [hS]; simp; omega
    rw [f16Ord_0, f16Ord_eq, int_compare_def]
    simp only [extCmp, extIsZero, show f16ToExt 0x0000 = extZero from rfl, extZero, hI, hST,
      show ((f16ToExt x).mant == 0) = false by simp [hM],
      show ¬(x.toNat < 32768) by omega, show -((x.toNat - 32768 : Nat) : Int) < 0 by omega,
      Bool.not_false, Bool.true_and, beq_self_eq_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · have ⟨hI, hM, hS⟩ := f16ToExt_sign_inf_zero (Or.inr ⟨ha1, ha2⟩) haN
    have hST : (f16ToExt x).sign = true := by rw [hS]; simp; omega
    rw [f16Ord_posInf, f16Ord_eq, int_compare_def]
    simp only [extCmp, extIsZero, show f16ToExt 0x7c00 = extInf false from rfl, extInf, hI, hST,
      show ((f16ToExt x).mant == 0) = false by simp [hM],
      show ¬(x.toNat < 32768) by omega, show -((x.toNat - 32768 : Nat) : Int) < 31744 by omega,
      Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and, Bool.true_bne, Bool.false_eq_true, ↓reduceIte]
  · have ⟨hI, hM, hS⟩ := f16ToExt_sign_inf_zero (Or.inr ⟨ha1, ha2⟩) haN
    have hST : (f16ToExt x).sign = true := by rw [hS]; simp; omega
    rw [f16Ord_negInf, f16Ord_eq, int_compare_def]
    simp only [extCmp, extIsZero, show f16ToExt 0xfc00 = extInf true from rfl, extInf, hI, hST,
      show ((f16ToExt x).mant == 0) = false by simp [hM],
      show ¬(x.toNat < 32768) by omega,
      show ¬(-((x.toNat - 32768 : Nat) : Int) < -31744) by omega,
      show ¬(-((x.toNat - 32768 : Nat) : Int) = -31744) by omega,
      Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      Ordering.swap]
  · have ⟨hIa, hMa, hSa⟩ := f16ToExt_sign_inf_zero (Or.inr ⟨ha1, ha2⟩) haN
    have ⟨hIb, hMb, hSb⟩ := f16ToExt_sign_inf_zero (Or.inl ⟨hb1, hb2⟩) hbN
    have hSaT : (f16ToExt x).sign = true := by rw [hSa]; simp; omega
    have hSbF : (f16ToExt y).sign = false := by rw [hSb]; simp; omega
    rw [f16Ord_eq, f16Ord_eq, int_compare_def]
    simp only [extCmp, extIsZero, hIa, hIb, hSaT, hSbF,
      show ((f16ToExt x).mant == 0) = false by simp [hMa],
      show ((f16ToExt y).mant == 0) = false by simp [hMb],
      show ¬(x.toNat < 32768) by omega, show y.toNat < 32768 by omega,
      show -((x.toNat - 32768 : Nat) : Int) < (y.toNat : Int) by omega,
      Bool.not_false, Bool.true_and, Bool.and_self, Bool.true_bne, Bool.false_eq_true, ↓reduceIte]
  · exact extCmp_f16ToExt_neg_neg x y haN hbN ha1 ha2 hb1 hb2

private theorem extCmp_f16ToExt (a b : UInt16) :
    extCmp (f16ToExt a) (f16ToExt b) = compare (f16Ord (neNorm a)) (f16Ord (neNorm b)) := by
  have hFa : f16ToExt a = f16ToExt (neNorm a) := by simp only [f16ToExt, neNorm_neNorm_neact]
  have hFb : f16ToExt b = f16ToExt (neNorm b) := by simp only [f16ToExt, neNorm_neNorm_neact]
  rw [hFa, hFb]
  have haN : neNorm (neNorm a) = neNorm a := neNorm_neNorm_neact a
  have hbN : neNorm (neNorm b) = neNorm b := neNorm_neNorm_neact b
  have hca := neNorm_cases a
  have hcb := neNorm_cases b
  generalize neNorm a = x at haN hca ⊢
  generalize neNorm b = y at hbN hcb ⊢
  rcases hca with h | h | h | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
  · exact extCmp_f16ToExt_spec x y (Or.inl h) hbN hcb
  · exact extCmp_f16ToExt_spec x y (Or.inr (Or.inl h)) hbN hcb
  · exact extCmp_f16ToExt_spec x y (Or.inr (Or.inr h)) hbN hcb
  · exact extCmp_f16ToExt_pos x y haN hbN ha1 ha2 hcb
  · exact extCmp_f16ToExt_neg x y haN hbN ha1 ha2 hcb

private theorem extAdd_zero_right {a : ExtF16} (ha : a = extZero ∨ (a.isInf = false ∧ a.mant ≠ 0)) :
    extAdd a extZero = a := by
  rcases ha with rfl | ⟨hinf, hm⟩
  · rfl
  · unfold extAdd extZero
    simp only [hinf, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      show (a.mant == 0) = false by simp [hm], beq_self_eq_true]

private theorem extMul_one_left {y : ExtF16} (hwf : ExtF16.Wf y)
    (hNotInf : y.isInf = false) (hmNe : y.mant ≠ 0) :
    extMul (f16ToExt 0x3c00) y = y := by
  cases y with | mk s i m e =>
  simp only at hNotInf hmNe; subst hNotInf
  have hmB : 1024 ≤ m ∧ m < 2048 := by
    rcases hwf rfl with h0 | hb; exact absurd h0 hmNe; exact hb
  have h1 : f16ToExt 0x3c00 = { sign := false, isInf := false, mant := 1024, exp := -10 } := rfl
  rw [h1]; unfold extMul
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_bne,
    show (1024 == 0) = false from rfl, show (m == 0) = false by simp [hmNe], Bool.or_self]
  unfold normRtaz
  have hmMulNe : 1024 * m ≠ 0 := by omega
  have hmsb : Nat.log2 (1024 * m) = 20 := by
    have hlo : 20 ≤ Nat.log2 (1024 * m) :=
      (Nat.le_log2 hmMulNe).mpr (show 2 ^ 20 ≤ 1024 * m by omega)
    have hhi : Nat.log2 (1024 * m) < 21 :=
      (Nat.log2_lt hmMulNe).mpr (show 1024 * m < 2 ^ 21 by omega)
    omega
  have hq : (1024 * m + 1 <<< (20 - 10 - 1)) >>> (20 - 10) = m := by
    rw [show 20 - 10 - 1 = 9 by decide, show 20 - 10 = 10 by decide,
      Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_eq_div_pow,
      show (2 ^ 10 : Nat) = 1024 by decide, show (2 ^ 9 : Nat) = 512 by decide,
      Nat.mul_add_div (by omega), show 512 / 1024 = 0 by decide, Nat.add_zero]
  simp only [show (1024 * m == 0) = false by simp [hmMulNe], hmsb,
    show ¬(20 ≤ 10) by omega, hq, show ¬(m ≥ 2048) by omega,
    Bool.false_eq_true, ↓reduceIte, ExtF16.mk.injEq, true_and]
  omega

private theorem extMul_negOne_left {y : ExtF16} (hwf : ExtF16.Wf y)
    (hNotInf : y.isInf = false) (hmNe : y.mant ≠ 0) :
    extMul (f16ToExt 0xbc00) y = { y with sign := !y.sign } := by
  cases y with | mk s i m e =>
  simp only at hNotInf hmNe; subst hNotInf
  have hmB : 1024 ≤ m ∧ m < 2048 := by
    rcases hwf rfl with h0 | hb; exact absurd h0 hmNe; exact hb
  have h1 : f16ToExt 0xbc00 = { sign := true, isInf := false, mant := 1024, exp := -10 } := rfl
  rw [h1]; unfold extMul
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_bne,
    show (1024 == 0) = false from rfl, show (m == 0) = false by simp [hmNe], Bool.or_self]
  unfold normRtaz
  have hmMulNe : 1024 * m ≠ 0 := by omega
  have hmsb : Nat.log2 (1024 * m) = 20 := by
    have hlo : 20 ≤ Nat.log2 (1024 * m) :=
      (Nat.le_log2 hmMulNe).mpr (show 2 ^ 20 ≤ 1024 * m by omega)
    have hhi : Nat.log2 (1024 * m) < 21 :=
      (Nat.log2_lt hmMulNe).mpr (show 1024 * m < 2 ^ 21 by omega)
    omega
  have hq : (1024 * m + 1 <<< (20 - 10 - 1)) >>> (20 - 10) = m := by
    rw [show 20 - 10 - 1 = 9 by decide, show 20 - 10 = 10 by decide,
      Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_eq_div_pow,
      show (2 ^ 10 : Nat) = 1024 by decide, show (2 ^ 9 : Nat) = 512 by decide,
      Nat.mul_add_div (by omega), show 512 / 1024 = 0 by decide, Nat.add_zero]
  simp only [show (1024 * m == 0) = false by simp [hmMulNe], hmsb,
    show ¬(20 ≤ 10) by omega, hq, show ¬(m ≥ 2048) by omega,
    Bool.false_eq_true, ↓reduceIte, ExtF16.mk.injEq, true_and]
  omega

private theorem extToF16_neg_f16ToExt {x : UInt16}
    (hx : (1 ≤ x.toNat ∧ x.toNat ≤ 31743) ∨ (32769 ≤ x.toNat ∧ x.toNat ≤ 64511))
    (hxN : neNorm x = x) :
    extToF16 { f16ToExt x with sign := !(f16ToExt x).sign } = x ^^^ 0x8000 := by
  have hXorN : neNorm (x ^^^ 0x8000) = x ^^^ 0x8000 := by
    apply neNorm_xor_8000 hxN
    intro h0; rw [h0] at hx; rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd h1 (by decide)
  have hExtEq : { f16ToExt x with sign := !(f16ToExt x).sign } = f16ToExt (x ^^^ 0x8000) := by
    have hNat : (x ^^^ 0x8000).toNat = if x.toNat < 32768 then x.toNat + 32768 else x.toNat - 32768 :=
      u16_xor_8000_toNat x
    have hne1 : (x == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro heq; rw [heq] at hx
      rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd h1 (by decide)
    have hne2 : ((x ^^^ 0x8000) == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro heq
      have := congrArg UInt16.toNat heq; rw [hNat] at this
      have h0 : (0 : UInt16).toNat = 0 := rfl
      rw [h0] at this
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [show x.toNat < 32768 by omega, ↓reduceIte] at this; omega
      · simp only [show ¬(x.toNat < 32768) by omega, ↓reduceIte] at this; omega
    have hExp : (((x ^^^ 0x8000) >>> 10) &&& 0x1f).toNat = ((x >>> 10) &&& 0x1f).toNat := by
      rw [u16_expRaw_toNat, u16_expRaw_toNat, hNat]
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> split <;> omega
    have hFrac : ((x ^^^ 0x8000) &&& 0x3ff).toNat = (x &&& 0x3ff).toNat := by
      rw [u16_and_3ff_toNat, u16_and_3ff_toNat, hNat]
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> split <;> omega
    have hSign : (((x ^^^ 0x8000) &&& 0x8000) != 0) = !((x &&& 0x8000) != 0) := by
      rw [u16_and_8000_ne_zero, u16_and_8000_ne_zero, hNat]
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [show x.toNat < 32768 by omega, show ¬(32768 ≤ x.toNat) by omega,
          show 32768 ≤ x.toNat + 32768 by omega]
      · simp [show ¬(x.toNat < 32768) by omega, show 32768 ≤ x.toNat by omega,
          show ¬(32768 ≤ x.toNat - 32768) by omega]
    unfold f16ToExt
    rw [hxN, hXorN]
    simp only [hne1, hne2, hExp, hFrac, hSign, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · split <;> rfl
  rw [hExtEq, extToF16_f16ToExt, hXorN]

private theorem f16ToExt_neNorm_eq (u : UInt16) : f16ToExt (neNorm u) = f16ToExt u := by
  unfold f16ToExt
  rw [neNorm_neNorm_neact]

private theorem lutTable_eval_preScale_one_none (t : LutTable) (u : UInt16) (fromConv : Bool) :
    t.eval 0x3c00 none u fromConv = t.eval 0x3c00 none u true := by
  cases fromConv
  · unfold LutTable.eval
    simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, f16ToExt_neNorm_eq]
  · rfl

/-- Reduction lemma: for every valid exact `PwlLut` (`mode ∈ {0x0001, 0x0021}`, normalized words,
    `ls ∈ {0, +1, -1}`, `rs ∈ {0, +1}`), general `LutTable.eval` on `pwlToLutTable p` with
    `preScale = 0x3c00` and `inputShift? = none` agrees bit-for-bit with `PwlLut.eval` for both
    `fromConv = false` and `fromConv = true`. -/
private theorem lutTable_eval_pwl_eq {p : PwlLut}
    (hMode : p.mode = 0x0001 ∨ p.mode = 0x0021)
    (hOutLo : neNorm p.outLo = p.outLo) (hOutHi : neNorm p.outHi = p.outHi)
    (hLo : neNorm p.lo = p.lo) (hHi : neNorm p.hi = p.hi) (hF0 : neNorm p.f0 = p.f0)
    (hLs : p.ls = 0x0000 ∨ p.ls = 0x3c00 ∨ p.ls = 0xbc00)
    (hRs : p.rs = 0x0000 ∨ p.rs = 0x3c00)
    (u : UInt16) (fromConv : Bool) :
    (pwlToLutTable p).eval 0x3c00 none u fromConv = p.eval u := by
  rw [lutTable_eval_preScale_one_none]
  unfold LutTable.eval PwlLut.eval pwlToLutTable
  simp only [beq_self_eq_true, ↓reduceIte]
  have hSymBase :
      ((p.mode &&& 0xe0) = 0x00 ∧ (p.mode &&& 0x1f) = 0x01 ∧ (p.mode == 0x0021) = false) ∨
      ((p.mode &&& 0xe0) = 0x20 ∧ (p.mode &&& 0x1f) = 0x01 ∧ (p.mode == 0x0021) = true) := by
    rcases hMode with h | h <;> rw [h]
    · left; decide
    · right; decide
  let x : UInt16 := if p.mode == 0x0021 then neNorm u &&& 0x7fff else neNorm u
  have hxNorm : neNorm x = x := by
    rcases hSymBase with ⟨_, _, hm⟩ | ⟨_, _, hm⟩
    · simp only [x, hm, Bool.false_eq_true, ↓reduceIte]; exact neNorm_neNorm_neact u
    · simp only [x, hm, ↓reduceIte]
      rcases neNorm_cases u with h | h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h]; decide
      · rw [h]; decide
      · rw [h]; decide
      · have ha : (neNorm u &&& 0x7fff).toNat = (neNorm u).toNat := by rw [u16_and_7fff_toNat]; omega
        apply neNorm_eq_self_of_toNat_neact
        · intro heq; have := congrArg UInt16.toNat heq; rw [ha] at this
          have : (0x8000 : UInt16).toNat = 32768 := by decide
          omega
        · omega
      · have ha : (neNorm u &&& 0x7fff).toNat = (neNorm u).toNat - 32768 := by rw [u16_and_7fff_toNat]; omega
        apply neNorm_eq_self_of_toNat_neact
        · intro heq; have := congrArg UInt16.toNat heq; rw [ha] at this
          have : (0x8000 : UInt16).toNat = 32768 := by decide
          omega
        · omega
  have hXpEq :
      (if (p.mode &&& 0xe0) == 0x00 then (f16ToExt (neNorm u), false)
       else if (p.mode &&& 0xe0) == 0x20 then (extAbs (f16ToExt (neNorm u)), false)
       else if (p.mode &&& 0xe0) == 0x60 then
         if ((f16ToExt (neNorm u)).sign && ((f16ToExt (neNorm u)).isInf || (f16ToExt (neNorm u)).mant != 0)) = true
         then (extAbs (f16ToExt (neNorm u)), true) else (f16ToExt (neNorm u), false)
       else if (p.mode &&& 0xe0) == 0x80 then (f16ToExt (neNorm u), false)
       else if (p.mode &&& 0xe0) == 0xa0 then
         if ((f16ToExt (neNorm u)).sign && ((f16ToExt (neNorm u)).isInf || (f16ToExt (neNorm u)).mant != 0)) = true
         then (extAbs (f16ToExt (neNorm u)), false) else (f16ToExt (neNorm u), true)
       else (f16ToExt (neNorm u), false)) = (f16ToExt x, false) := by
    rcases hSymBase with ⟨hs, _, hm⟩ | ⟨hs, _, hm⟩
    · simp only [hs, x, hm, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    · simp only [hs, x, hm, show ((0x20 : UInt16) == 0x00) = false from rfl, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte]
      rw [extAbs_f16ToExt, neNorm_neNorm_neact]
  have hNotC0 : ((p.mode &&& 0xe0) == 0xc0) = false := by
    rcases hSymBase with ⟨hs, _, _⟩ | ⟨hs, _, _⟩ <;> rw [hs] <;> rfl
  have hNot80 : ((p.mode &&& 0xe0) == 0x80) = false := by
    rcases hSymBase with ⟨hs, _, _⟩ | ⟨hs, _, _⟩ <;> rw [hs] <;> rfl
  have hBase1 : (p.mode &&& 0x1f) = 0x01 := by
    rcases hSymBase with ⟨_, hb, _⟩ | ⟨_, hb, _⟩ <;> exact hb
  simp only [hNotC0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [hXpEq]
  dsimp only
  simp only [hNot80, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hBase1, beq_self_eq_true]
  change extToF16 (if (extCmp (f16ToExt x) (f16ToExt p.lo) != Ordering.gt) = true then f16ToExt p.outLo
      else if (extCmp (f16ToExt x) (f16ToExt p.hi) != Ordering.lt) = true then f16ToExt p.outHi
      else if (!((f16ToExt x).isInf) && (f16ToExt x).mant == 0) = true then
        f16ToExt ((Array.replicate 33 p.f0).getD 0 0)
      else if ((f16ToExt x).sign && ((f16ToExt x).isInf || (f16ToExt x).mant != 0)) = true then
        extAdd (extMul (f16ToExt p.ls) (f16ToExt x)) (f16ToExt 0)
      else extAdd (extMul (f16ToExt p.rs) (f16ToExt x)) (f16ToExt 0)) =
    if f16Ord x ≤ f16Ord p.lo then p.outLo
    else if f16Ord x ≥ f16Ord p.hi then p.outHi
    else if x == 0x0000 then p.f0
    else
      let slope := if (x &&& 0x8000) != 0 then p.ls else p.rs
      if slope == 0x0000 then 0x0000
      else if slope == 0x3c00 then x
      else x ^^^ 0x8000
  rw [extCmp_f16ToExt, extCmp_f16ToExt, hxNorm, hLo, hHi]
  have hCmpLe : (compare (f16Ord x) (f16Ord p.lo) != .gt) = decide (f16Ord x ≤ f16Ord p.lo) := by
    rw [int_compare_def]
    by_cases h1 : f16Ord x < f16Ord p.lo
    · rw [ite_true_eq h1]; simp [show f16Ord x ≤ f16Ord p.lo by omega]
    · by_cases h2 : f16Ord x = f16Ord p.lo
      · rw [ite_false_eq h1, ite_true_eq h2]; simp [show f16Ord x ≤ f16Ord p.lo by omega]
      · rw [ite_false_eq h1, ite_false_eq h2]; simp [show ¬(f16Ord x ≤ f16Ord p.lo) by omega]
  have hCmpGe : (compare (f16Ord x) (f16Ord p.hi) != .lt) = decide (f16Ord p.hi ≤ f16Ord x) := by
    rw [int_compare_def]
    by_cases h1 : f16Ord x < f16Ord p.hi
    · rw [ite_true_eq h1]; simp [show ¬(f16Ord p.hi ≤ f16Ord x) by omega]
    · by_cases h2 : f16Ord x = f16Ord p.hi
      · rw [ite_false_eq h1, ite_true_eq h2]; simp [show f16Ord p.hi ≤ f16Ord x by omega]
      · rw [ite_false_eq h1, ite_false_eq h2]; simp [show f16Ord p.hi ≤ f16Ord x by omega]
  rw [hCmpLe, hCmpGe]
  by_cases hle : f16Ord x ≤ f16Ord p.lo
  · simp only [hle, decide_true, ↓reduceIte, extToF16_f16ToExt, hOutLo]
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, ge_iff_le]
    by_cases hge : f16Ord p.hi ≤ f16Ord x
    · simp only [hge, decide_true, ↓reduceIte, extToF16_f16ToExt, hOutHi]
    · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hxC := neNorm_cases x
      rw [hxNorm] at hxC
      have hLoBound : -31744 ≤ f16Ord p.lo := by
        have hloC := neNorm_cases p.lo; rw [hLo] at hloC
        rcases hloC with h | h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h, f16Ord_0]; omega
        · rw [h, f16Ord_posInf]; omega
        · rw [h, f16Ord_negInf]; omega
        · rw [f16Ord_eq]; split <;> omega
        · rw [f16Ord_eq]; split <;> omega
      have hHiBound : f16Ord p.hi ≤ 31744 := by
        have hhiC := neNorm_cases p.hi; rw [hHi] at hhiC
        rcases hhiC with h | h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h, f16Ord_0]; omega
        · rw [h, f16Ord_posInf]; omega
        · rw [h, f16Ord_negInf]; omega
        · rw [f16Ord_eq]; split <;> omega
        · rw [f16Ord_eq]; split <;> omega
      rcases hxC with hx0 | hxPosInf | hxNegInf | ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
      · rw [hx0]
        have hf0Get : (Array.replicate 33 p.f0).getD 0 0 = p.f0 := by
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; simp
        simp only [show f16ToExt 0x0000 = extZero from rfl, extZero, Bool.not_false,
          beq_self_eq_true, Bool.and_self, ↓reduceIte, hf0Get, extToF16_f16ToExt, hF0]
      · exfalso; rw [hxPosInf, f16Ord_posInf] at hge; omega
      · exfalso; rw [hxNegInf, f16Ord_negInf] at hle; omega
      · -- positive finite x
        have ⟨hI, hM, hS⟩ := f16ToExt_sign_inf_zero (Or.inl ⟨hx1, hx2⟩) hxNorm
        have hSF : (f16ToExt x).sign = false := by rw [hS]; simp; omega
        have hxNe0 : (x == 0x0000) = false := by
          simp only [beq_eq_false_iff_ne]; intro heq; rw [heq] at hx1; exact absurd hx1 (by decide)
        have hxSignF : ((x &&& 0x8000) != 0) = false := by rw [u16_and_8000_ne_zero]; simp; omega
        have h0Ext : f16ToExt 0 = extZero := rfl
        simp only [hI, hSF, hxNe0, hxSignF, show ((f16ToExt x).mant == 0) = false by simp [hM],
          Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, h0Ext]
        rcases hRs with hRs0 | hRs1
        · rw [hRs0]; simp [show f16ToExt 0x0000 = extZero from rfl, extMul, extAdd, extZero, extToF16]
        · rw [hRs1]
          have hmul : extMul (f16ToExt 0x3c00) (f16ToExt x) = f16ToExt x :=
            extMul_one_left (f16ToExt_wf x) hI hM
          rw [hmul, extAdd_zero_right (Or.inr ⟨hI, hM⟩), extToF16_f16ToExt, hxNorm]
          simp [show ((0x3c00 : UInt16) == 0x0000) = false from rfl]
      · -- negative finite x
        have ⟨hI, hM, hS⟩ := f16ToExt_sign_inf_zero (Or.inr ⟨hx1, hx2⟩) hxNorm
        have hST : (f16ToExt x).sign = true := by rw [hS]; simp; omega
        have hxNe0 : (x == 0x0000) = false := by
          simp only [beq_eq_false_iff_ne]; intro heq; rw [heq] at hx1; exact absurd hx1 (by decide)
        have hxSignT : ((x &&& 0x8000) != 0) = true := by rw [u16_and_8000_ne_zero]; simp; omega
        have h0Ext : f16ToExt 0 = extZero := rfl
        simp only [hI, hST, hxNe0, hxSignT, show ((f16ToExt x).mant == 0) = false by simp [hM],
          show ((f16ToExt x).mant != 0) = true by simp [hM],
          Bool.and_false, Bool.false_or, Bool.true_and, Bool.false_eq_true, ↓reduceIte, h0Ext]
        rcases hLs with hLs0 | hLs1 | hLsN1
        · rw [hLs0]; simp [show f16ToExt 0x0000 = extZero from rfl, extMul, extAdd, extZero, extToF16]
        · rw [hLs1]
          have hmul : extMul (f16ToExt 0x3c00) (f16ToExt x) = f16ToExt x :=
            extMul_one_left (f16ToExt_wf x) hI hM
          rw [hmul, extAdd_zero_right (Or.inr ⟨hI, hM⟩), extToF16_f16ToExt, hxNorm]
          simp [show ((0x3c00 : UInt16) == 0x0000) = false from rfl]
        · rw [hLsN1]
          have hmul : extMul (f16ToExt 0xbc00) (f16ToExt x) =
              { f16ToExt x with sign := !(f16ToExt x).sign } :=
            extMul_negOne_left (f16ToExt_wf x) hI hM
          rw [hmul, extAdd_zero_right (a := { f16ToExt x with sign := !(f16ToExt x).sign }) (Or.inr ⟨hI, hM⟩),
            extToF16_neg_f16ToExt (Or.inr ⟨hx1, hx2⟩) hxNorm]
          simp [show ((0xbc00 : UInt16) == 0x0000) = false from rfl,
            show ((0xbc00 : UInt16) == 0x3c00) = false from rfl]

private theorem neNorm_of_isFiniteNorm_neact {h : UInt16} (hf : isFiniteNormF16 h = true) :
    neNorm h = h := by
  unfold isFiniteNormF16 at hf
  simp only [Bool.and_eq_true, beq_iff_eq] at hf
  exact hf.2

private theorem neNorm_zero_neact : neNorm 0x0000 = 0x0000 := rfl
private theorem neNorm_posInf_neact : neNorm 0x7c00 = 0x7c00 := by decide
private theorem neNorm_negInf_neact : neNorm 0xfc00 = 0xfc00 := by decide
private theorem neNorm_six_neact : neNorm 0x4600 = 0x4600 := by decide
private theorem neNorm_negMinSub_neact : neNorm 0x8001 = 0x8001 := by decide
private theorem neNorm_posMinSub_neact : neNorm 0x0001 = 0x0001 := by decide
private theorem neNorm_posOne_neact : neNorm 0x3c00 = 0x3c00 := by decide
private theorem neNorm_negOne_neact : neNorm 0xbc00 = 0xbc00 := by decide

private theorem expectedPwlLut_props {op : NeActOpDesc} {p : PwlLut}
    (hValid : op.Valid) (hExp : expectedPwlLut? op = some p) :
    (p.mode = 0x0001 ∨ p.mode = 0x0021) ∧
    neNorm p.outLo = p.outLo ∧ neNorm p.outHi = p.outHi ∧
    neNorm p.lo = p.lo ∧ neNorm p.hi = p.hi ∧ neNorm p.f0 = p.f0 ∧
    (p.ls = 0x0000 ∨ p.ls = 0x3c00 ∨ p.ls = 0xbc00) ∧
    (p.rs = 0x0000 ∨ p.rs = 0x3c00) := by
  cases op with
  | copy | relu | generalLut _ _ _ => simp [expectedPwlLut?] at hExp
  | relu6 =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp
    exact ⟨Or.inl rfl, rfl, neNorm_six_neact, rfl, neNorm_six_neact, rfl, Or.inr (Or.inl rfl), Or.inr rfl⟩
  | clip lo hi =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp
    have hlo := neNorm_of_isFiniteNorm_neact hValid.1
    have hhi := neNorm_of_isFiniteNorm_neact hValid.2.1
    have hf0 : neNorm (f16Clamp 0x0000 lo hi) = f16Clamp 0x0000 lo hi := by
      unfold f16Clamp; split; exact hlo; split; exact hhi; rfl
    exact ⟨Or.inl rfl, hlo, hhi, hlo, hhi, hf0, Or.inr (Or.inl rfl), Or.inr rfl⟩
  | abs =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp
    exact ⟨Or.inr rfl, neNorm_posInf_neact, neNorm_posInf_neact, neNorm_negInf_neact, neNorm_posInf_neact, rfl,
      Or.inr (Or.inr rfl), Or.inr rfl⟩
  | sign =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp
    exact ⟨Or.inl rfl, neNorm_negOne_neact, neNorm_posOne_neact, neNorm_negMinSub_neact, neNorm_posMinSub_neact, rfl, Or.inl rfl, Or.inl rfl⟩
  | threshold a =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp
    have ha := neNorm_of_isFiniteNorm_neact hValid
    have hf0 : neNorm (if f16Ord 0x0000 ≤ f16Ord a then a else 0x0000) =
        (if f16Ord 0x0000 ≤ f16Ord a then a else 0x0000) := by split; exact ha; rfl
    exact ⟨Or.inl rfl, ha, neNorm_posInf_neact, ha, neNorm_posInf_neact, hf0, Or.inr (Or.inl rfl), Or.inr rfl⟩
  | thresholdedRelu a =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp
    have ha := neNorm_of_isFiniteNorm_neact hValid
    exact ⟨Or.inl rfl, neNorm_zero_neact, neNorm_posInf_neact, ha, neNorm_posInf_neact, neNorm_zero_neact, Or.inr (Or.inl rfl), Or.inr rfl⟩
  | clampMax v =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp
    have hv := neNorm_of_isFiniteNorm_neact hValid
    have hf0 : neNorm (if f16Ord 0x0000 ≤ f16Ord v then v else 0x0000) =
        (if f16Ord 0x0000 ≤ f16Ord v then v else 0x0000) := by split; exact hv; rfl
    exact ⟨Or.inl rfl, hv, neNorm_posInf_neact, hv, neNorm_posInf_neact, hf0, Or.inr (Or.inl rfl), Or.inr rfl⟩
  | clampMin v =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp
    have hv := neNorm_of_isFiniteNorm_neact hValid
    have hf0 : neNorm (if f16Ord 0x0000 ≥ f16Ord v then v else 0x0000) =
        (if f16Ord 0x0000 ≥ f16Ord v then v else 0x0000) := by split; exact hv; rfl
    exact ⟨Or.inl rfl, neNorm_negInf_neact, hv, neNorm_negInf_neact, hv, hf0, Or.inr (Or.inl rfl), Or.inr rfl⟩

private theorem lutTable_eval_eq_op_pwl {op : NeActOpDesc} {tbl : Machine.LutTable}
    {preScale : UInt16} {shift? : Option UInt16}
    (hValid : op.Valid)
    (hMap : (expectedPwlLut? op).map (fun pwl => (pwlToLutTable pwl, (0x3c00 : UInt16), (none : Option UInt16))) =
      some (tbl, preScale, shift?)) (u : UInt16) :
    tbl.eval preScale shift? u false = op.eval u := by
  cases hp : expectedPwlLut? op with
  | none => simp [hp] at hMap
  | some pwl =>
    simp only [hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hMap
    rcases hMap with ⟨rfl, rfl, rfl⟩
    have ⟨hM, hOL, hOH, hL, hH, hF0, hLs, hRs⟩ := expectedPwlLut_props hValid hp
    rw [lutTable_eval_pwl_eq hM hOL hOH hL hH hF0 hLs hRs u false]
    exact pwlLut_eval_eq_op hValid hp u

private theorem lutTable_eval_eq_opPostConv_pwl {op : NeActOpDesc} {tbl : Machine.LutTable}
    {preScale : UInt16} {shift? : Option UInt16}
    (hValid : op.Valid)
    (hMap : (expectedPwlLut? op).map (fun pwl => (pwlToLutTable pwl, (0x3c00 : UInt16), (none : Option UInt16))) =
      some (tbl, preScale, shift?)) (u : UInt16) :
    tbl.eval preScale none u true = op.eval u := by
  cases hp : expectedPwlLut? op with
  | none => simp [hp] at hMap
  | some pwl =>
    simp only [hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hMap
    rcases hMap with ⟨rfl, rfl, rfl⟩
    have ⟨hM, hOL, hOH, hL, hH, hF0, hLs, hRs⟩ := expectedPwlLut_props hValid hp
    rw [lutTable_eval_pwl_eq hM hOL hOH hL hH hF0 hLs hRs u true]
    exact pwlLut_eval_eq_op hValid hp u

/-- General LUT evaluation soundness for standalone `neAct` (`fromConv := false`): for every
    LUT-backed `NeActOpDesc` (all 8 exact PWL ops + all 15 smooth/transcendental ops),
    `LutTable.eval` on the validated `(tbl, preScale, shift?)` agrees bit-for-bit with
    `NeActOpDesc.eval` for every `u : UInt16`. -/
theorem lutTable_eval_eq_op {op : NeActOpDesc} {tbl : Machine.LutTable}
    {preScale : UInt16} {shift? : Option UInt16}
    (hValid : op.Valid) (hExp : expectedLutConfig? op = some (tbl, preScale, shift?)) (u : UInt16) :
    tbl.eval preScale shift? u false = op.eval u := by
  cases op with
  | generalLut t ps sh =>
    simp only [expectedLutConfig?, Option.some.injEq, Prod.mk.injEq] at hExp
    rcases hExp with ⟨rfl, rfl, rfl⟩
    rfl
  | copy | relu => simp [expectedLutConfig?, expectedPwlLut?] at hExp
  | relu6 | clip _ _ | abs | sign | threshold _ | thresholdedRelu _ | clampMax _ | clampMin _ =>
    exact lutTable_eval_eq_op_pwl hValid hExp u

/-- General LUT evaluation soundness for fused `neConv + LUT` (`inputShift? = none`,
    `fromConv := true`): agrees bit-for-bit with `NeActOpDesc.evalPostConv` for every `u : UInt16`. -/
theorem lutTable_eval_eq_opPostConv {op : NeActOpDesc} {tbl : Machine.LutTable}
    {preScale : UInt16} {shift? : Option UInt16}
    (hValid : op.Valid) (hExp : expectedLutConfig? op = some (tbl, preScale, shift?)) (u : UInt16) :
    tbl.eval preScale none u true = op.evalPostConv u := by
  cases op with
  | generalLut t ps sh =>
    simp only [expectedLutConfig?, Option.some.injEq, Prod.mk.injEq] at hExp
    rcases hExp with ⟨rfl, rfl, rfl⟩
    rfl
  | copy | relu => simp [expectedLutConfig?, expectedPwlLut?] at hExp
  | relu6 | clip _ _ | abs | sign | threshold _ | thresholdedRelu _ | clampMax _ | clampMin _ =>
    exact lutTable_eval_eq_opPostConv_pwl hValid hExp u

instance : LawfulBEq Machine.LutTable where
  eq_of_beq {a b} h := by
    cases a with | mk lo1 hi1 outLo1 outHi1 ys1 ls1 li1 rs1 ri1 k1 mode1 =>
    cases b with | mk lo2 hi2 outLo2 outHi2 ys2 ls2 li2 rs2 ri2 k2 mode2 =>
    change (lo1 == lo2 && (hi1 == hi2 && (outLo1 == outLo2 && (outHi1 == outHi2 && (ys1 == ys2 &&
      (ls1 == ls2 && (li1 == li2 && (rs1 == rs2 && (ri1 == ri2 && (k1 == k2 && mode1 == mode2)))))))))) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl
  rfl {a} := by
    cases a with | mk lo1 hi1 outLo1 outHi1 ys1 ls1 li1 rs1 ri1 k1 mode1 =>
    change (lo1 == lo1 && (hi1 == hi1 && (outLo1 == outLo1 && (outHi1 == outHi1 && (ys1 == ys1 &&
      (ls1 == ls1 && (li1 == li1 && (rs1 == rs1 && (ri1 == ri1 && (k1 == k1 && mode1 == mode1)))))))))) = true
    simp only [beq_self_eq_true, Bool.and_self]

-- ============================================================================
-- 2. Soundness of `validateSingleNeActHwx`
-- ============================================================================

private theorem except_bind_ok' {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem guardOk_ok' {c : Bool} {msg : String} (h : guardOk c msg = .ok ()) : c = true := by
  unfold guardOk at h; cases c <;> first | rfl | cases h

private theorem requireSome_ok' {α : Type} {o : Option α} {msg : String} {a : α}
    (h : requireSome o msg = .ok a) : o = some a := by
  unfold requireSome at h; cases o with | none => cases h | some _ => cases h; rfl

private theorem validateSingleNeActHwx_sound_desc
    (aneIn : AneProgram) (hwx : ByteArray) (info : HwxInfo)
    (desc : SingleNeActAneDesc) (hValid : desc.Valid)
    (hDesc : extractSingleNeActAne? aneIn = some desc)
    (hVal : validateSingleNeActHwx aneIn hwx info = .ok ())
    (x : Tensor UInt16 desc.dims) :
    ∃ y, Machine.runNeAct hwx info #[surfaceOf desc.dims x] = .ok #[y] ∧
      ∀ (ch : Fin desc.dims.c) (r : Fin desc.dims.h) (col : Fin desc.dims.w),
        elem desc.dims y ch r col = some (desc.op.eval (x ch r col)) := by
  unfold validateSingleNeActHwx at hVal
  rw [hDesc] at hVal
  obtain ⟨text, hSlice, hVal⟩ := except_bind_ok' hVal
  obtain ⟨tasks, hDecode, hVal⟩ := except_bind_ok' hVal
  obtain ⟨task, hT0, hVal⟩ := except_bind_ok' hVal; have hT0 := requireSome_ok' hT0
  obtain ⟨_, hTsz, hVal⟩ := except_bind_ok' hVal; have hTsz := beq_iff_eq.mp (guardOk_ok' hTsz)
  dsimp only at hVal
  obtain ⟨_, hNodupB, hVal⟩ := except_bind_ok' hVal; have hNodupB := guardOk_ok' hNodupB
  obtain ⟨_, hCls, hVal⟩ := except_bind_ok' hVal
  have hCls : (classifyTask task != .neAct) = false := by simp [bne, guardOk_ok' hCls]
  obtain ⟨dwW, hDwReg, hVal⟩ := except_bind_ok' hVal
  obtain ⟨pgi, hDwDec, hVal⟩ := except_bind_ok' hVal
  obtain ⟨_, hPgi, hVal⟩ := except_bind_ok' hVal; have hPgi := beq_iff_eq.mp (guardOk_ok' hPgi)
  obtain ⟨ncW, hNcReg, hVal⟩ := except_bind_ok' hVal
  obtain ⟨kind, hKindDec, hVal⟩ := except_bind_ok' hVal
  obtain ⟨wide, hWideDec, hVal⟩ := except_bind_ok' hVal
  obtain ⟨_, hNcOk, hVal⟩ := except_bind_ok' hVal
  have hNcOk := guardOk_ok' hNcOk; simp only [Bool.and_eq_true, beq_iff_eq] at hNcOk
  obtain ⟨ntW, hNtReg, hVal⟩ := except_bind_ok' hVal
  obtain ⟨ocg, hOcgDec, hVal⟩ := except_bind_ok' hVal
  obtain ⟨_, hOcg, hVal⟩ := except_bind_ok' hVal; have hOcg := beq_iff_eq.mp (guardOk_ok' hOcg)
  obtain ⟨opW, hOpReg, hVal⟩ := except_bind_ok' hVal
  obtain ⟨noSh, hNoShDec, hVal⟩ := except_bind_ok' hVal
  obtain ⟨relu, hReluDec, hVal⟩ := except_bind_ok' hVal
  obtain ⟨lut, hLutDec, hVal⟩ := except_bind_ok' hVal
  obtain ⟨scW, hScReg, hVal⟩ := except_bind_ok' hVal
  obtain ⟨scV, hScDec, hVal⟩ := except_bind_ok' hVal
  cases hExp : expectedLutConfig? desc.op with
  | none =>
    simp only [hExp] at hVal
    obtain ⟨_, hBits, hVal⟩ := except_bind_ok' hVal
    have hBits := guardOk_ok' hBits; simp only [Bool.and_eq_true, beq_iff_eq] at hBits
    rcases hBits with ⟨⟨hNoSh, hLut0⟩, hReluEq⟩
    obtain ⟨_, hSc, hOne⟩ := except_bind_ok' hVal
    have hSc := beq_iff_eq.mp (guardOk_ok' hSc)
    cases hop : desc.op with
    | copy =>
      simp only [hop] at hReluEq
      obtain ⟨y, hyRun, hyElem⟩ := validateOneSrc_sound info task.writes Machine.neActRegs desc.dims
        hOne neNorm x
      refine ⟨y, ?_, fun ch r col => by simpa [hop, NeActOpDesc.eval] using hyElem ch r col⟩
      unfold Machine.runNeAct
      simp only [hSlice, hDecode, hT0, hTsz, hNodupB, hCls, hDwReg, hDwDec, hPgi, hNcReg, hKindDec,
        hWideDec, hNcOk.1, hNcOk.2, hNtReg, hOcgDec, hOcg, hOpReg, hNoShDec, hNoSh, hReluDec,
        hLutDec, hLut0, hReluEq, hScReg, hScDec, hSc, bne_self_eq_false, beq_self_eq_true,
        Bool.not_true, Bool.or_self, Bool.and_self, Bool.false_eq_true,
        show ((0 : UInt32) == 1) = false from rfl, ↓reduceIte, bind, Except.bind]
      exact hyRun
    | relu =>
      simp only [hop] at hReluEq
      obtain ⟨y, hyRun, hyElem⟩ := validateOneSrc_sound info task.writes Machine.neActRegs desc.dims
        hOne neRelu x
      refine ⟨y, ?_, fun ch r col => by simpa [hop, NeActOpDesc.eval] using hyElem ch r col⟩
      unfold Machine.runNeAct
      simp only [hSlice, hDecode, hT0, hTsz, hNodupB, hCls, hDwReg, hDwDec, hPgi, hNcReg, hKindDec,
        hWideDec, hNcOk.1, hNcOk.2, hNtReg, hOcgDec, hOcg, hOpReg, hNoShDec, hNoSh, hReluDec,
        hLutDec, hLut0, hReluEq, hScReg, hScDec, hSc, bne_self_eq_false, beq_self_eq_true,
        Bool.not_true, Bool.or_self, Bool.and_self, Bool.false_eq_true,
        show ((1 : UInt32) == 0) = false from rfl, show ((0 : UInt32) == 1) = false from rfl,
        Bool.and_false, ↓reduceIte, bind, Except.bind]
      exact hyRun
    | relu6 | clip _ _ | abs | sign | threshold _ | thresholdedRelu _ | clampMax _ | clampMin _
    | generalLut _ _ _ =>
      simp [hop, expectedLutConfig?, expectedPwlLut?] at hExp
  | some cfg =>
    rcases cfg with ⟨expTbl, expPreScale, expShift?⟩
    simp only [hExp] at hVal
    obtain ⟨_, hBits, hVal⟩ := except_bind_ok' hVal
    have hBits := guardOk_ok' hBits; simp only [Bool.and_eq_true, beq_iff_eq] at hBits
    rcases hBits with ⟨hLut1, hRelu0⟩
    obtain ⟨_, hSc, hVal⟩ := except_bind_ok' hVal
    have hSc := guardOk_ok' hSc; simp only [Bool.and_eq_true, beq_iff_eq] at hSc
    rcases hSc with ⟨hScEq, hScFin⟩
    obtain ⟨tbl, hLutDecTbl, hVal⟩ := except_bind_ok' hVal
    obtain ⟨_, hTblEq, hValAfterTbl⟩ := except_bind_ok' hVal
    have hTblEq := beq_iff_eq.mp (guardOk_ok' hTblEq)
    subst hTblEq
    cases hSh : expShift? with
    | none =>
      simp only [hSh] at hValAfterTbl
      obtain ⟨_, hNoSh, hOne⟩ := except_bind_ok' hValAfterTbl
      have hNoSh := beq_iff_eq.mp (guardOk_ok' hNoSh)
      obtain ⟨y, hyRun, hyElem⟩ := validateOneSrc_sound info task.writes Machine.neActLutRegs desc.dims
        hOne (fun u => tbl.eval expPreScale none u false) x
      refine ⟨y, ?_, fun ch r col => by
        rw [hyElem ch r col, lutTable_eval_eq_op hValid.2.2.2 (hSh ▸ hExp)]⟩
      unfold Machine.runNeAct
      simp only [hSlice, hDecode, hT0, hTsz, hNodupB, hCls, hDwReg, hDwDec, hPgi, hNcReg, hKindDec,
        hWideDec, hNcOk.1, hNcOk.2, hNtReg, hOcgDec, hOcg, hOpReg, hNoShDec, hNoSh, hReluDec,
        hLutDec, hLut1, hRelu0, hScReg, hScDec, hScEq, hScFin, hLutDecTbl, bne_self_eq_false,
        beq_self_eq_true, Bool.not_true, Bool.or_self, Bool.and_self, Bool.false_eq_true,
        show ((1 : UInt32) == 0) = false from rfl, show ((0 : UInt32) == 1) = false from rfl,
        Bool.false_and, ↓reduceIte, bind, Except.bind]
      exact hyRun
    | some expShift =>
      simp only [hSh] at hValAfterTbl
      obtain ⟨_, hNoSh, hValAfterTbl⟩ := except_bind_ok' hValAfterTbl
      have hNoSh := beq_iff_eq.mp (guardOk_ok' hNoSh)
      obtain ⟨seW, hSeReg, hValAfterTbl⟩ := except_bind_ok' hValAfterTbl
      obtain ⟨seV, hSeDec, hValAfterTbl⟩ := except_bind_ok' hValAfterTbl
      obtain ⟨_, hSe1, hValAfterTbl⟩ := except_bind_ok' hValAfterTbl
      have hSe1 := beq_iff_eq.mp (guardOk_ok' hSe1)
      obtain ⟨sbW, hSbReg, hValAfterTbl⟩ := except_bind_ok' hValAfterTbl
      obtain ⟨sbV, hSbDec, hValAfterTbl⟩ := except_bind_ok' hValAfterTbl
      obtain ⟨_, hSb, hOne⟩ := except_bind_ok' hValAfterTbl
      have hSb := guardOk_ok' hSb; simp only [Bool.and_eq_true, beq_iff_eq] at hSb
      rcases hSb with ⟨hSbEq, hSbFin⟩
      obtain ⟨y, hyRun, hyElem⟩ := validateOneSrc_sound info task.writes Machine.neActLutShiftRegs desc.dims
        hOne (fun u => tbl.eval expPreScale (some expShift) u false) x
      refine ⟨y, ?_, fun ch r col => by
        rw [hyElem ch r col, lutTable_eval_eq_op hValid.2.2.2 (hSh ▸ hExp)]⟩
      unfold Machine.runNeAct
      simp only [hSlice, hDecode, hT0, hTsz, hNodupB, hCls, hDwReg, hDwDec, hPgi, hNcReg, hKindDec,
        hWideDec, hNcOk.1, hNcOk.2, hNtReg, hOcgDec, hOcg, hOpReg, hNoShDec, hNoSh, hReluDec,
        hLutDec, hLut1, hRelu0, hScReg, hScDec, hScEq, hScFin, hLutDecTbl, hSeReg, hSeDec, hSe1,
        hSbReg, hSbDec, hSbEq, hSbFin, bne_self_eq_false, beq_self_eq_true, Bool.not_true,
        Bool.or_self, Bool.and_self, Bool.false_eq_true,
        show ((1 : UInt32) == 0) = false from rfl, show ((0 : UInt32) == 1) = false from rfl,
        Bool.false_and, ↓reduceIte, bind, Except.bind]
      exact hyRun

/-- Reusable Translation Validator soundness theorem: whenever `validateSingleNeActHwx` accepts
    `(aneIn, hwx, info)` and `aneIn` is a `SingleNeActAneProgram`, `Machine.runNeAct` succeeds
    and computes `neActAneSem` at every coordinate. -/
theorem validateSingleNeActHwx_sound
    (aneIn : AneProgram) (hwx : ByteArray) (info : HwxInfo)
    (hVal : validateSingleNeActHwx aneIn hwx info = .ok ())
    (h : SingleNeActAneProgram aneIn)
    (x : Tensor UInt16 (neActAneDims aneIn h)) :
    ∃ y, Machine.runNeAct hwx info #[surfaceOf (neActAneDims aneIn h) x] = .ok #[y] ∧
      ∀ (ch : Fin (neActAneDims aneIn h).c) (r : Fin (neActAneDims aneIn h).h)
        (col : Fin (neActAneDims aneIn h).w),
        elem (neActAneDims aneIn h) y ch r col = some (neActAneSem aneIn h x ch r col) :=
  validateSingleNeActHwx_sound_desc aneIn hwx info
    (singleNeActAneDesc aneIn h) (singleNeActAneDesc_valid aneIn h)
    (Option.some_get h).symm hVal x

-- ============================================================================
-- 3. `compileAneProgram` Validation Gate & End-to-End `S_c2_neAct`
-- ============================================================================

private theorem finalizeAneCompile_neact_sound
    {aneIn a aneOut : AneProgram} {c cm : CompiledMachineProgram}
    (h : finalizeAneCompile aneIn a c = .ok (aneOut, cm))
    (htot : cm.verifySummary.total = 1) :
    validateSingleNeActHwx aneIn cm.hwx cm.info = .ok () := by
  unfold finalizeAneCompile at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases h1 : (c.verifySummary.total == 1) = true
  · simp only [h1, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := except_bind_ok' h
    obtain ⟨_, hVal, h⟩ := except_bind_ok' h
    split at h
    · split at h <;> (obtain ⟨_, _, hPure⟩ := except_bind_ok' h; cases hPure; exact hVal)
    · split at h
      · split at h <;> (obtain ⟨_, _, hPure⟩ := except_bind_ok' h; cases hPure; exact hVal)
      · cases h; exact hVal
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · split at h <;> (obtain ⟨_, _, hPure⟩ := except_bind_ok' h; cases hPure; simp [htot] at h1)
    · split at h
      · split at h <;> (obtain ⟨_, _, hPure⟩ := except_bind_ok' h; cases hPure; simp [htot] at h1)
      · cases h; simp [htot] at h1

/-- Every single-task `.ok (aneOut, cm)` returned by `compileAneProgram aneIn` has passed
    `validateSingleNeActHwx` against the caller's input program `aneIn`. -/
theorem compileAneProgram_neact_validated
    (aneIn : AneProgram) (stripMode : StripMode) (allowW : Bool)
    (aneOut : AneProgram) (cm : CompiledMachineProgram)
    (h : compileAneProgram aneIn stripMode allowW = .ok (aneOut, cm))
    (htot : cm.verifySummary.total = 1) :
    validateSingleNeActHwx aneIn cm.hwx cm.info = .ok () := by
  unfold compileAneProgram at h
  obtain ⟨aneSplit, _, h⟩ := except_bind_ok' h
  cases stripMode with
  | off =>
    obtain ⟨_, _, h⟩ := except_bind_ok' h
    obtain ⟨_, _, h⟩ := except_bind_ok' h
    exact finalizeAneCompile_neact_sound h htot
  | fixed hOut =>
    obtain ⟨_, _, h⟩ := except_bind_ok' h
    obtain ⟨_, _, h⟩ := except_bind_ok' h
    obtain ⟨_, _, h⟩ := except_bind_ok' h
    exact finalizeAneCompile_neact_sound h htot
  | auto =>
    dsimp only at h
    repeat
      first
        | exact finalizeAneCompile_neact_sound h htot
        | (cases h; exact finalizeAneCompile_neact_sound ‹_› htot)
        | (obtain ⟨_, _, h⟩ := except_bind_ok' h)
        | split at h

/-- End-to-end soundness of C2's `compileAneProgram` for single-task standalone NE activations. -/
theorem backend_neact_sound : Vane.Spec.S_c2_neAct := by
  intro aneIn stripMode allowW aneOut cm hComp htot hSingle x
  exact validateSingleNeActHwx_sound aneIn cm.hwx cm.info
    (compileAneProgram_neact_validated aneIn stripMode allowW aneOut cm hComp htot) hSingle x

/-- Unfolded form of `backend_neact_sound` (registered in `Test/Audit.lean`). -/
theorem s_c2_neact_unfolded :
    ∀ (aneIn : AneProgram) (stripMode : StripMode) (allowW : Bool)
      (aneOut : AneProgram) (cm : CompiledMachineProgram),
      compileAneProgram aneIn stripMode allowW = .ok (aneOut, cm) →
      cm.verifySummary.total = 1 →
      (h : SingleNeActAneProgram aneIn) →
      ∀ (x : Tensor UInt16 (neActAneDims aneIn h)),
        ∃ y, Machine.runNeAct cm.hwx cm.info #[surfaceOf (neActAneDims aneIn h) x] = .ok #[y] ∧
          ∀ (ch : Fin (neActAneDims aneIn h).c) (r : Fin (neActAneDims aneIn h).h)
            (col : Fin (neActAneDims aneIn h).w),
            elem (neActAneDims aneIn h) y ch r col = some (neActAneSem aneIn h x ch r col) :=
  backend_neact_sound

end Vane.Proofs.V2
