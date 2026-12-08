module

public import Vane.Spec.FrozenBackendNeAct
import all Vane.Backend.SyncAndEmit
import Vane.Proofs.BackendPe
import Vane.Proofs.Fp16Helpers
import Vane.Proofs.ProofHelpers
public import Vane.Backend.ValidateNeAct

public section

/-!
# Verified Translation Validation soundness for C2 single-task standalone NE activation compilation

Proves `Vane.Proofs.backend_neact_sound : Vane.Spec.S_c2_neAct` (and its unfolded form
`Vane.Proofs.s_c2_neact_unfolded`) by composing:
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

namespace Vane.Proofs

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
open Vane.Proofs.Fp16Helpers
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 1. Pure `UInt16`/`Int` Lemmas for `neNorm`, `f16Ord`, and `PwlLut.eval`
-- ============================================================================

private theorem int_lt_of_le_of_ne {a b : Int} (h1 : a ≤ b) (h2 : a ≠ b) : a < b :=
  (Int.le_iff_lt_or_eq.mp h1).resolve_right h2

private theorem mod32k_lt (n : Nat) : n % 32768 < 32768 := Nat.mod_lt _ (Nat.zero_lt_succ _)
private theorem mod1024_lt (n : Nat) : n % 1024 < 1024 := Nat.mod_lt _ (Nat.zero_lt_succ _)
private theorem mod1024_eq_mod32k_mod1024 (n : Nat) : n % 1024 = (n % 32768) % 1024 :=
  (Nat.mod_mod_of_dvd n ⟨32, rfl⟩).symm
private theorem mod32k_eq_div_add_mod (n : Nat) : n % 32768 = 1024 * (n % 32768 / 1024) + n % 1024 := by
  rw [mod1024_eq_mod32k_mod1024, Nat.div_add_mod]

private theorem toNat_eq_add_mod32k {u : UInt16} (hs : 32768 ≤ u.toNat) :
    u.toNat = 32768 + u.toNat % 32768 := by
  rw [Nat.mod_eq_sub_mod hs, Nat.mod_eq_of_lt (Nat.sub_lt_left_of_lt_add hs u.toBitVec.isLt),
    Nat.add_sub_cancel' hs]

private theorem u16_toNat_eq_of_sign_mag {u : UInt16} {m : Nat} (hm : u.toNat % 32768 = m) :
    u.toNat = if 32768 ≤ u.toNat then 32768 + m else m := by
  by_cases hs : 32768 ≤ u.toNat
  · rw [ite_eq_left hs, ← hm]; exact toNat_eq_add_mod32k hs
  · rw [ite_eq_right hs, ← hm, Nat.mod_eq_of_lt (Nat.lt_of_not_ge hs)]

private theorem mod32k_eq_zero_of_neNorm {x : UInt16} (hx : neNorm x = x)
    (h : x.toNat % 32768 = 0) : x = 0x0000 := by
  have ⟨hne, _⟩ := (neNorm_iff_toNat x).mp hx
  apply u16_eq_of_toNat
  by_cases hs : 32768 ≤ x.toNat
  · exact absurd (by rw [toNat_eq_add_mod32k hs, h]) hne
  · rw [u16_toNat_eq_of_sign_mag h, ite_eq_right hs]; rfl

private theorem u16_and_8000_ne_zero (u : UInt16) :
    ((u &&& 0x8000) != 0) = decide (32768 ≤ u.toNat) := by
  by_cases hs : u.toNat < 32768
  · rw [u16_eq_of_toNat (a := u &&& 0x8000) (b := 0) (by rw [u16_and_8000_toNat, ite_eq_left hs]; rfl),
      decide_eq_false (Nat.not_le_of_gt hs)]; rfl
  · rw [u16_eq_of_toNat (a := u &&& 0x8000) (b := 0x8000) (by rw [u16_and_8000_toNat, ite_eq_right hs]; rfl),
      decide_eq_true (Nat.le_of_not_lt hs)]; rfl

private theorem f16Ord_eq_signed (u : UInt16) :
    f16Ord u = if 32768 ≤ u.toNat then -((u.toNat % 32768 : Nat) : Int) else ((u.toNat % 32768 : Nat) : Int) := by
  unfold f16Ord; rw [u16_and_7fff_toNat, u16_and_8000_ne_zero]
  by_cases hs : 32768 ≤ u.toNat <;> simp [hs]

private theorem signed_bounds {m b : Nat} (hle : m ≤ b) (s : Bool) :
    -(b : Int) ≤ (if s then -(m : Int) else (m : Int)) ∧
    (if s then -(m : Int) else (m : Int)) ≤ (b : Int) := by
  have hm := Int.ofNat_le.mpr hle
  cases s
  · exact ⟨Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg b)) (Int.natCast_nonneg m), hm⟩
  · exact ⟨Int.neg_le_neg hm, Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg m)) (Int.natCast_nonneg b)⟩

private theorem neNorm_f16Ord_bounds {x : UInt16} (hx : neNorm x = x) :
    -31744 ≤ f16Ord x ∧ f16Ord x ≤ 31744 := by
  rw [f16Ord_eq_signed]
  have h := signed_bounds ((neNorm_iff_toNat x).mp hx).2 (decide (32768 ≤ x.toNat))
  by_cases hs : 32768 ≤ x.toNat <;> simpa [hs] using h

private theorem neNorm_eq_zero_of_ord {x : UInt16} (hx : neNorm x = x) (h : f16Ord x = 0) :
    x = 0x0000 := by
  rw [f16Ord_eq_signed] at h; apply mod32k_eq_zero_of_neNorm hx
  split at h; · exact Int.ofNat.inj (Int.neg_eq_zero.mp h)
  · exact Int.ofNat.inj h

private theorem neNorm_eq_posInf_of_ord {x : UInt16} (h : f16Ord x = 31744) : x = 0x7c00 := by
  rw [f16Ord_eq_signed] at h
  by_cases hs : 32768 ≤ x.toNat
  · rw [ite_eq_left hs] at h
    exact absurd (h ▸ Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _))
      (Int.not_le.mpr (Int.ofNat_lt.mpr (Nat.zero_lt_succ _)))
  · rw [ite_eq_right hs] at h
    exact u16_eq_of_toNat (by rw [u16_toNat_eq_of_sign_mag (Int.ofNat.inj h), ite_eq_right hs]; rfl)

private theorem neNorm_eq_negInf_of_ord {x : UInt16} (h : f16Ord x = -31744) : x = 0xfc00 := by
  rw [f16Ord_eq_signed] at h
  by_cases hs : 32768 ≤ x.toNat
  · rw [ite_eq_left hs] at h
    exact u16_eq_of_toNat (by rw [u16_toNat_eq_of_sign_mag (Int.ofNat.inj (Int.neg_inj.mp h)), ite_eq_left hs]; rfl)
  · rw [ite_eq_right hs] at h
    exact absurd (h ▸ Int.natCast_nonneg _)
      (Int.not_le.mpr (Int.neg_lt_neg (Int.ofNat_lt.mpr (Nat.zero_lt_succ _))))

private theorem finiteNorm_ord_bounds {v : UInt16} (hv : isFiniteNormF16 v = true) :
    -31743 ≤ f16Ord v ∧ f16Ord v ≤ 31743 := by
  unfold isFiniteNormF16 f16IsFinite at hv
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hv
  have hle : v.toNat % 32768 ≤ 31743 := Nat.le_of_lt_succ (Nat.lt_of_not_ge fun hge => by
    have hEq := u16_and_7c00_eq_iff v; simp only [hge, decide_true] at hEq; exact hv.1 (beq_iff_eq.mp hEq))
  rw [f16Ord_eq_signed]
  have h := signed_bounds hle (decide (32768 ≤ v.toNat))
  by_cases hs : 32768 ≤ v.toNat <;> simpa [hs] using h

private theorem pwl_unit_eval {lo hi outLo outHi f0 u : UInt16} :
    ({ lo := lo, hi := hi, outLo := outLo, outHi := outHi, f0 := f0,
       ls := 0x3c00, rs := 0x3c00, mode := 0x0001 } : Machine.PwlLut).eval u =
    let x := neNorm u
    if f16Ord x ≤ f16Ord lo then outLo else if f16Ord hi ≤ f16Ord x then outHi else if x == 0x0000 then f0 else x := by
  unfold Machine.PwlLut.eval
  simp only [show ((0x0001 : UInt16) == 0x0021) = false from rfl, Bool.false_eq_true, ↓reduceIte, ge_iff_le]
  split; · rfl
  · split; · rfl
    · split; · rfl
      · split <;> simp [show ((0x3c00 : UInt16) == 0x0000) = false from rfl]

private theorem pwl_clamp_eval {lo hi f0 : UInt16}
    (hf0 : ¬(f16Ord 0x0000 ≤ f16Ord lo) → ¬(f16Ord hi ≤ f16Ord 0x0000) → f0 = 0x0000) (u : UInt16) :
    ({ lo := lo, hi := hi, outLo := lo, outHi := hi, f0 := f0,
       ls := 0x3c00, rs := 0x3c00, mode := 0x0001 } : Machine.PwlLut).eval u =
    f16Clamp (neNorm u) lo hi := by
  rw [pwl_unit_eval]; unfold f16Clamp; simp only [ge_iff_le]
  by_cases hle : f16Ord (neNorm u) ≤ f16Ord lo; · simp [hle]
  · by_cases hge : f16Ord hi ≤ f16Ord (neNorm u); · simp [hle, hge]
    · simp only [hle, hge, ↓reduceIte]; split
      · next hz => have hzEq := beq_iff_eq.mp hz; rw [hzEq] at hle hge ⊢; exact hf0 hle hge
      · rfl

private theorem pwl_upper_unbounded_eval {a outLo f0 : UInt16}
    (hf0 : ¬(f16Ord 0x0000 ≤ f16Ord a) → f0 = 0x0000) (u : UInt16) :
    ({ lo := a, hi := 0x7c00, outLo := outLo, outHi := 0x7c00, f0 := f0,
       ls := 0x3c00, rs := 0x3c00, mode := 0x0001 } : Machine.PwlLut).eval u =
    let x := neNorm u; if f16Ord x ≤ f16Ord a then outLo else x := by
  have ⟨_, hHi⟩ := neNorm_f16Ord_bounds (neNorm_idem u)
  rw [pwl_unit_eval]; dsimp only
  by_cases hle : f16Ord (neNorm u) ≤ f16Ord a; · simp [hle]
  · simp only [hle, ↓reduceIte, show f16Ord 0x7c00 = 31744 from rfl]
    by_cases hinf : 31744 ≤ f16Ord (neNorm u)
    · simp only [hinf, ↓reduceIte]; exact (neNorm_eq_posInf_of_ord (Int.le_antisymm hHi hinf)).symm
    · simp only [hinf, ↓reduceIte]; split
      · next hz => have hzEq := beq_iff_eq.mp hz; rw [hzEq] at hle ⊢; exact hf0 hle
      · rfl

/-- Equivalence between the decoded 128-byte hardware PWL LUT evaluation and the high-level
    mathematical op semantics for all 8 LUT ops and all 65,536 fp16 bit patterns. -/
theorem pwlLut_eval_eq_op {op : NeActOpDesc} {pwl : Machine.PwlLut}
    (hValid : op.Valid) (hExp : expectedPwlLut? op = some pwl) (u : UInt16) :
    pwl.eval u = op.eval u := by
  have hxN := neNorm_idem u; have ⟨hXLo, _⟩ := neNorm_f16Ord_bounds hxN
  cases op with
  | copy | relu | generalLut _ _ _ => simp [expectedPwlLut?] at hExp
  | relu6 =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp; exact pwl_clamp_eval (fun _ _ => rfl) u
  | clip lo hi =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp
    exact pwl_clamp_eval (fun h1 h2 => by unfold f16Clamp; simp [h1, h2]) u
  | abs =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp
    unfold Machine.PwlLut.eval NeActOpDesc.eval
    simp only [beq_self_eq_true, ↓reduceIte, ge_iff_le,
      show f16Ord 0xfc00 = -31744 from rfl, show f16Ord 0x7c00 = 31744 from rfl]
    have hNotGe : ¬(32768 ≤ (neNorm u &&& 0x7fff).toNat) := Nat.not_le_of_gt (u16_and_7fff_toNat _ ▸ mod32k_lt _)
    have hyOrd : f16Ord (neNorm u &&& 0x7fff) = (((neNorm u &&& 0x7fff).toNat % 32768 : Nat) : Int) := by
      rw [f16Ord_eq_signed, ite_eq_right hNotGe]
    have ⟨_, hyHi⟩ := neNorm_f16Ord_bounds (neNorm_and_7fff u)
    have hNotNegInf : ¬(f16Ord (neNorm u &&& 0x7fff) ≤ -31744) :=
      Int.not_le.mpr (Int.lt_of_lt_of_le (Int.neg_lt_neg (Int.ofNat_lt.mpr (Nat.zero_lt_succ _))) (hyOrd ▸ Int.natCast_nonneg _))
    simp only [hNotNegInf, ↓reduceIte]
    by_cases hinf : 31744 ≤ f16Ord (neNorm u &&& 0x7fff)
    · simp only [hinf, ↓reduceIte]; exact (neNorm_eq_posInf_of_ord (Int.le_antisymm hyHi hinf)).symm
    · simp only [hinf, ↓reduceIte]; split
      · next hz => exact (beq_iff_eq.mp hz).symm
      · simp only [u16_and_8000_ne_zero, decide_eq_false hNotGe, Bool.false_eq_true, ↓reduceIte,
          show ((0x3c00 : UInt16) == 0x0000) = false from rfl, beq_self_eq_true]
  | sign =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp
    unfold Machine.PwlLut.eval NeActOpDesc.eval
    simp only [show ((0x0001 : UInt16) == 0x0021) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      ge_iff_le, show f16Ord 0x8001 = -1 from rfl, show f16Ord 0x0001 = 1 from rfl]
    by_cases hneg : f16Ord (neNorm u) ≤ -1
    · simp only [hneg, Int.lt_of_le_of_lt hneg (Int.negSucc_lt_zero 0), ↓reduceIte]
    · by_cases hpos : 1 ≤ f16Ord (neNorm u)
      · have hgt0 : 0 < f16Ord (neNorm u) := Int.lt_of_lt_of_le Int.zero_lt_one hpos
        simp [hneg, hpos, Int.not_lt.mpr (Int.le_of_lt hgt0), hgt0]
      · have hz : f16Ord (neNorm u) = 0 :=
          Int.le_antisymm (Int.le_of_lt_add_one (Int.lt_of_not_ge hpos)) (Int.le_of_sub_one_lt (Int.lt_of_not_ge hneg))
        simp [neNorm_eq_zero_of_ord hxN hz, show f16Ord 0x0000 = 0 from rfl]
  | threshold _ | clampMax _ =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp
    exact pwl_upper_unbounded_eval (fun h => by simp [h]) u
  | thresholdedRelu _ =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp; exact pwl_upper_unbounded_eval (fun _ => rfl) u
  | clampMin v =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp
    have ⟨hVLo, _⟩ := finiteNorm_ord_bounds hValid
    rw [pwl_unit_eval]; unfold NeActOpDesc.eval; simp only [ge_iff_le, show f16Ord 0xfc00 = -31744 from rfl]
    by_cases hneg : f16Ord (neNorm u) ≤ -31744
    · have hnot : ¬(f16Ord v ≤ f16Ord (neNorm u)) :=
        Int.not_le.mpr (Int.lt_of_le_of_lt hneg (Int.lt_of_lt_of_le (Int.neg_lt_neg (Int.ofNat_lt.mpr (Nat.lt_succ_self 31743))) hVLo))
      simp only [hneg, hnot, ↓reduceIte]; exact (neNorm_eq_negInf_of_ord (Int.le_antisymm hneg hXLo)).symm
    · simp only [hneg, ↓reduceIte]
      by_cases hge : f16Ord v ≤ f16Ord (neNorm u); · simp [hge]
      · simp only [hge, ↓reduceIte]; split
        · next hz => have hzEq := beq_iff_eq.mp hz; rw [hzEq] at hge ⊢; simp [hge]
        · rfl

-- ============================================================================
-- 1b. General 128-byte NE LUT (`ExtF16`, `LutTable.eval`, and PWL Reduction)
-- ============================================================================

private theorem u16_xor_8000_toNat (u : UInt16) :
    (u ^^^ 0x8000).toNat = if u.toNat < 32768 then u.toNat + 32768 else u.toNat - 32768 := by
  let r := u.toNat % 32768; let s := u.toNat / 32768
  have hr : r < 2 ^ 15 := mod32k_lt u.toNat
  have hsLt : s < 2 := Nat.div_lt_of_lt_mul u.toBitVec.isLt
  have htgt : (if u.toNat < 32768 then u.toNat + 32768 else u.toNat - 32768) = r + 2 ^ 15 * (1 - s) := by
    by_cases hlt : u.toNat < 32768
    · rw [ite_eq_left hlt, show s = 0 from Nat.div_eq_of_lt hlt]; exact Nat.mod_eq_of_lt hlt |>.symm ▸ rfl
    · have hge := Nat.le_of_not_lt hlt
      have hs1 : s = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hsLt) (Nat.div_pos hge (Nat.zero_lt_succ _))
      rw [ite_eq_right hlt, hs1, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
      exact Nat.sub_eq_of_eq_add' (toNat_eq_add_mod32k hge)
  rw [UInt16.toNat_xor, show (0x8000 : UInt16).toNat = 0 + 2 ^ 15 * 1 from rfl, htgt,
    (Nat.mod_add_div u.toNat 32768).symm]
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_xor, nat_testBit_add_two_pow_mul hr,
    nat_testBit_add_two_pow_mul (Nat.two_pow_pos 15), nat_testBit_add_two_pow_mul hr]
  by_cases hk : k < 15
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hsLt with h0 | h1
    · simp [s, Nat.lt_one_iff.mp h0]
    · simp [s, h1]

private theorem u16_xor_8000_mod32k (u : UInt16) : (u ^^^ 0x8000).toNat % 32768 = u.toNat % 32768 := by
  rw [u16_xor_8000_toNat]
  by_cases hs : u.toNat < 32768
  · rw [ite_eq_left hs, Nat.add_mod_right]
  · rw [ite_eq_right hs, Nat.sub_eq_of_eq_add' (toNat_eq_add_mod32k (Nat.le_of_not_lt hs)), Nat.mod_eq_of_lt (mod32k_lt _)]

private theorem u16_xor_8000_sign (u : UInt16) :
    decide (32768 ≤ (u ^^^ 0x8000).toNat) = !decide (32768 ≤ u.toNat) := by
  rw [u16_xor_8000_toNat]
  by_cases hs : u.toNat < 32768
  · rw [ite_eq_left hs, decide_eq_true (Nat.le_add_left 32768 _), decide_eq_false (Nat.not_le_of_gt hs)]; rfl
  · have hge := Nat.le_of_not_lt hs
    rw [ite_eq_right hs, Nat.sub_eq_of_eq_add' (toNat_eq_add_mod32k hge),
      decide_eq_false (Nat.not_le_of_gt (mod32k_lt _)), decide_eq_true hge]; rfl

private theorem neNorm_xor_8000 {w : UInt16} (hw : neNorm w = w) (hne : w ≠ 0x0000) :
    neNorm (w ^^^ 0x8000) = w ^^^ 0x8000 := by
  have ⟨_, hwLe⟩ := (neNorm_iff_toNat w).mp hw
  have hwPos : 0 < w.toNat := Nat.pos_of_ne_zero fun h => hne (u16_eq_of_toNat h)
  rw [neNorm_iff_toNat, u16_xor_8000_mod32k]
  refine ⟨?_, hwLe⟩; rw [u16_xor_8000_toNat]
  by_cases hs : w.toNat < 32768
  · rw [ite_eq_left hs]; exact Nat.ne_of_gt (Nat.lt_add_of_pos_left hwPos)
  · rw [ite_eq_right hs, Nat.sub_eq_of_eq_add' (toNat_eq_add_mod32k (Nat.le_of_not_lt hs))]
    exact Nat.ne_of_lt (mod32k_lt _)

private theorem log2_le_nine {m : Nat} (hNe : m ≠ 0) (hLt : m < 1024) : Nat.log2 m ≤ 9 :=
  Nat.le_of_lt_succ ((Nat.log2_lt hNe).mpr hLt)

private theorem f16ToExt_wf (u : UInt16) : ExtF16Wf (f16ToExt u) := by
  unfold f16ToExt; dsimp only
  by_cases hz : neNorm u == 0
  · simp only [hz, ↓reduceIte]; exact extZero_wf
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    by_cases h31 : ((neNorm u >>> 10) &&& 0x1f).toNat == 31
    · simp only [h31, ↓reduceIte]; exact extInf_wf _
    · simp only [h31, Bool.false_eq_true, ↓reduceIte]
      have hfracLt : (neNorm u &&& 0x3ff).toNat < 1024 := u16_and_3ff_toNat _ ▸ mod1024_lt _
      by_cases h0 : ((neNorm u >>> 10) &&& 0x1f).toNat == 0
      · simp only [h0, ↓reduceIte]; intro _; right; dsimp only
        have hfNe : (neNorm u &&& 0x3ff).toNat ≠ 0 := fun h => by
          have hexp0 : (neNorm u).toNat % 32768 / 1024 = 0 := u16_expRaw_toNat _ ▸ beq_iff_eq.mp h0
          rw [u16_and_3ff_toNat] at h
          exact hz (beq_iff_eq.mpr (mod32k_eq_zero_of_neNorm (neNorm_idem u)
            (by rw [mod32k_eq_div_add_mod, hexp0, h])))
        exact shiftLeft_log2_bounds hfNe (Nat.le_succ_of_le (log2_le_nine hfNe hfracLt))
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]; intro _; right; dsimp only
        exact ⟨Nat.le_add_right 1024 _, Nat.add_lt_add_left hfracLt 1024⟩

private theorem ite_wf {c : Prop} [Decidable c] {a b : ExtF16}
    (ha : ExtF16Wf a) (hb : ExtF16Wf b) : ExtF16Wf (if c then a else b) := by split <;> assumption

private theorem ite_snd_wf {α : Type} {c : Prop} [Decidable c] {a b : α × ExtF16}
    (ha : ExtF16Wf a.2) (hb : ExtF16Wf b.2) : ExtF16Wf (if c then a else b).2 := by split <;> assumption

private theorem extAdd_wf {a b : ExtF16} (ha : ExtF16Wf a) (hb : ExtF16Wf b) :
    ExtF16Wf (extAdd a b) := by
  unfold extAdd
  have hBody : ∀ {x y : ExtF16}, ExtF16Wf x →
      ExtF16Wf (let diff := (x.exp - y.exp).toNat
        if diff > 40 then x
        else
          let ma := x.mant <<< diff; let mb := y.mant
          if x.sign == y.sign then normRtaz x.sign (ma + mb) y.exp
          else if ma == mb then extZero
          else if ma > mb then normRtaz x.sign (ma - mb) y.exp
          else normRtaz y.sign (mb - ma) y.exp) := fun hx =>
    ite_wf hx (ite_wf (normRtaz_wf _ _ _) (ite_wf extZero_wf (ite_wf (normRtaz_wf _ _ _) (normRtaz_wf _ _ _))))
  apply ite_wf (ite_wf extZero_wf (ite_wf ha hb))
  apply ite_wf hb; apply ite_wf ha; dsimp only
  by_cases h : a.exp ≥ b.exp <;> simp only [h, ↓reduceIte]
  · exact hBody ha
  · exact hBody hb

private theorem intToExt_wf (n : Int) : ExtF16Wf (intToExt n) := by
  unfold intToExt; split <;> first | exact extZero_wf | exact normRtaz_wf _ _ _

/-- Every quantized NE conv post-MAC scaled output `extToF16 (extMul (q15QuantToExtF16 acc) (scaleToExt s pexp))`
    is already `neNorm`-normalized. -/
theorem neNorm_extToF16_extMul_quant (acc : MacAcc) (s : UInt16) (pexp : Nat) :
    neNorm (extToF16 (extMul (q15QuantToExtF16 acc) (scaleToExt s pexp))) =
      extToF16 (extMul (q15QuantToExtF16 acc) (scaleToExt s pexp)) :=
  neNorm_extToF16 (extMul_wf _ _)

private theorem neNorm_lutPost (c0 negOut : Bool) (res : ExtF16) (hWf : ExtF16Wf res) :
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
    · simp only [h]; exact hOut

private theorem resSigned_wf (c1 c2 s : Bool) (r : ExtF16) (h : ExtF16Wf r) :
    ExtF16Wf (if c1 = true then if c2 = true then { r with sign := s } else r else r) :=
  ite_wf (ite_wf h h) h

/-- Every output of `LutTable.eval` is a fixed point of `neNorm`. -/
theorem neNorm_lutTable_eval (t : LutTable) (preScale : UInt16)
    (inputShift? : Option UInt16) (u : UInt16) (fromConv : Bool := false) :
    neNorm (t.eval preScale inputShift? u fromConv) = t.eval preScale inputShift? u fromConv := by
  unfold LutTable.eval; dsimp only
  apply neNorm_lutPost; apply resSigned_wf
  have hAff : ∀ (x y : ExtF16) (b : UInt16), ExtF16Wf (extAdd (extMul x y) (f16ToExt b)) :=
    fun _ _ _ => extAdd_wf (extMul_wf _ _) (f16ToExt_wf _)
  have hLerp : ∀ (i1 i2 : Nat) (fr : ExtF16),
      ExtF16Wf (if fr.mant == 0 then f16ToExt (t.ys.getD i1 0x0000)
        else extAdd (f16ToExt (t.ys.getD i1 0x0000))
          (extMul fr (extSub (f16ToExt (t.ys.getD i2 0x0000)) (f16ToExt (t.ys.getD i1 0x0000))))) :=
    fun _ _ _ => ite_wf (f16ToExt_wf _) (extAdd_wf (f16ToExt_wf _) (extMul_wf _ _))
  exact ite_wf (f16ToExt_wf _) <| ite_wf (f16ToExt_wf _) <|
    ite_wf (ite_wf (f16ToExt_wf _) (ite_wf (hAff _ _ _) (hAff _ _ _))) <|
    ite_wf (ite_wf (hAff _ _ _) (ite_wf (hAff _ _ _) (ite_wf (hAff _ _ _) (hLerp _ _ _)))) <|
    ite_wf (ite_wf (hAff _ _ _) (ite_wf (hAff _ _ _) (ite_wf (hAff _ _ _) (hLerp _ _ _)))) <|
    ite_wf (ite_wf (ite_wf (hAff _ _ _) (hAff _ _ _)) (ite_wf (ite_wf (hAff _ _ _) (hAff _ _ _))
      (ite_wf (f16ToExt_wf _) (ite_wf (hLerp _ _ _) (hLerp _ _ _))))) <|
    ite_wf (ite_wf (f16ToExt_wf _) (ite_wf (ite_wf (extInf_wf false) extZero_wf) (ite_wf (hLerp _ _ _) (hLerp _ _ _)))) <|
    ite_wf (ite_wf (extInf_wf false) (ite_wf extZero_wf (ite_wf (hLerp _ _ _) (hLerp _ _ _)))) <|
    ite_wf (ite_wf (f16ToExt_wf _) (ite_wf (extInf_wf false) (extAdd_wf (intToExt_wf _) (hLerp _ _ _)))) <|
    ite_wf (ite_wf (f16ToExt_wf _) (ite_wf (ite_wf extZero_wf (extInf_wf false))
      ((fun (p : Int × ExtF16) (hp : ExtF16Wf p.2) =>
          ite_wf (c := (p.2.isInf || p.2.mant == 0) = true) (b := { p.2 with exp := p.2.exp + p.1 }) hp hp) _
        (ite_snd_wf (hLerp _ _ _) (ite_snd_wf (f16ToExt_wf _) (hLerp _ _ _)))))) extZero_wf

/-- `LutTable.eval` is invariant under `neNorm` on any non-NaN input
    (`neNorm u = if u == 0x8000 then 0x0000 else u`). -/
theorem lutTable_eval_neNorm (t : LutTable) (preScale : UInt16)
    (inputShift? : Option UInt16) {u : UInt16}
    (h : neNorm u = if u == 0x8000 then 0x0000 else u)
    (fromConv : Bool := false) :
    t.eval preScale inputShift? (neNorm u) fromConv = t.eval preScale inputShift? u fromConv := by
  rw [h]
  by_cases h0 : (u == 0x8000) = true
  · have hu := beq_iff_eq.mp h0; subst hu
    simp only [beq_self_eq_true, ↓reduceIte]
    unfold LutTable.eval
    rw [show neNorm 0x8000 = neNorm 0x0000 from rfl,
      show f16ToExt 0x8000 = f16ToExt 0x0000 from rfl,
      show f16ToExtRaw 0x8000 = f16ToExtRaw 0x0000 from rfl]
  · simp [h0]

private theorem mod32k_eq_31744_of_div31 {x : UInt16} (hle : x.toNat % 32768 ≤ 31744)
    (h31 : x.toNat % 32768 / 1024 = 31) : x.toNat % 32768 = 31744 :=
  Nat.le_antisymm hle (by rw [mod32k_eq_div_add_mod, h31]; exact Nat.le_add_right _ _)

private theorem extToF16_f16ToExt (u : UInt16) : extToF16 (f16ToExt u) = neNorm u := by
  unfold f16ToExt; dsimp only
  have hxN := neNorm_idem u
  generalize neNorm u = x at hxN ⊢
  have ⟨_, hxLe⟩ := (neNorm_iff_toNat x).mp hxN
  by_cases hz : (x == 0) = true
  · simp only [hz, ↓reduceIte]; exact (beq_iff_eq.mp hz).symm
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    have hExpEq := u16_expRaw_toNat x
    have hFracEq := u16_and_3ff_toNat x
    have hSignEq := u16_and_8000_ne_zero x
    by_cases h31 : ((x >>> 10) &&& 0x1f).toNat == 31
    · simp only [h31, ↓reduceIte, extToF16, extInf, hSignEq]
      have hm31 := mod32k_eq_31744_of_div31 hxLe (hExpEq ▸ beq_iff_eq.mp h31)
      apply u16_eq_of_toNat
      by_cases hs : 32768 ≤ x.toNat
      · rw [decide_eq_true hs, ite_eq_left rfl, u16_toNat_eq_of_sign_mag hm31, ite_eq_left hs]; rfl
      · rw [decide_eq_false hs, ite_eq_right Bool.false_ne_true, u16_toNat_eq_of_sign_mag hm31, ite_eq_right hs]; rfl
    · simp only [h31, Bool.false_eq_true, ↓reduceIte]
      have heLt31 : (x.toNat % 32768) / 1024 < 31 :=
        Nat.lt_of_le_of_ne (Nat.div_le_div_right hxLe) (hExpEq ▸ (by simpa using h31))
      have hbodyRebuild : ((if ((x &&& 0x8000) != 0) then (0x8000 : UInt16) else 0x0000) |||
          (x.toNat % 32768).toUInt16) = x := by
        apply u16_eq_of_toNat; rw [u16_signBit_or_toNat _ (mod32k_lt _), hSignEq]
        by_cases hs : 32768 ≤ x.toNat
        · rw [decide_eq_true hs, ite_eq_left rfl, ← toNat_eq_add_mod32k hs]
        · rw [decide_eq_false hs, ite_eq_right Bool.false_ne_true, Nat.zero_add,
            Nat.mod_eq_of_lt (Nat.lt_of_not_ge hs)]
      by_cases h0 : ((x >>> 10) &&& 0x1f).toNat == 0
      · simp only [h0, ↓reduceIte]
        have hexp0 : (x.toNat % 32768) / 1024 = 0 := hExpEq ▸ beq_iff_eq.mp h0
        have hfEq : (x &&& 0x3ff).toNat = x.toNat % 32768 := by
          rw [hFracEq, mod32k_eq_div_add_mod, hexp0, Nat.mul_zero, Nat.zero_add]
        have hfLt : (x &&& 0x3ff).toNat < 1024 := hFracEq ▸ mod1024_lt _
        have hfNe : (x &&& 0x3ff).toNat ≠ 0 := fun h =>
          hz (beq_iff_eq.mpr (mod32k_eq_zero_of_neNorm hxN (hfEq ▸ h)))
        have hmsbLe := log2_le_nine hfNe hfLt
        generalize hfDef : (x &&& 0x3ff).toNat = f at hfEq hfLt hfNe hmsbLe ⊢
        generalize hshDef : 10 - Nat.log2 f = sh
        have hshPos : 1 ≤ sh := hshDef ▸ Nat.le_sub_of_add_le' (Nat.succ_le_succ hmsbLe)
        have hmNe : f <<< sh ≠ 0 := by
          rw [Nat.shiftLeft_eq]
          exact Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero hfNe) (Nat.two_pow_pos sh))
        have hqEq : ((f <<< sh) + 1 <<< (sh - 1)) >>> sh = f := by
          rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_eq_div_pow,
            Nat.mul_comm f (2 ^ sh), Nat.mul_add_div (Nat.two_pow_pos sh),
            Nat.div_eq_of_lt (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.sub_lt hshPos Nat.zero_lt_one)),
            Nat.add_zero]
        have hNotGe1 : ¬((-24 : Int) - (sh : Int) + 25 ≥ 1) := by
          rw [show (-24 : Int) - (sh : Int) + 25 = 1 - (sh : Int) by rw [Int.sub_eq_add_neg, Int.add_right_comm]; rfl]
          exact Int.not_le.mpr (Int.sub_lt_self 1 (Int.ofNat_lt.mpr hshPos))
        have hNotGe31 : ¬((-24 : Int) - (sh : Int) + 25 ≥ 31) := fun h =>
          hNotGe1 (Int.le_trans (Int.ofNat_le.mpr (Nat.le_of_ble_eq_true rfl)) h)
        have hSubSh : (-24 - (-24 - (sh : Int))).toNat = sh := by
          rw [Int.sub_eq_add_neg, Int.neg_sub, Int.sub_eq_add_neg, Int.add_comm (sh : Int),
            ← Int.add_assoc, Int.add_right_neg, Int.zero_add]; rfl
        have hNotGt12 : ¬(sh > 12) :=
          Nat.not_lt.mpr (Nat.le_trans (hshDef ▸ Nat.sub_le 10 _) (Nat.le_of_ble_eq_true rfl))
        unfold extToF16; dsimp only
        simp only [Bool.false_eq_true, beq_eq_false_iff_ne.mpr hmNe, hNotGe31, hNotGe1,
          hSubSh, hNotGt12, hqEq, beq_eq_false_iff_ne.mpr hfNe, Nat.not_le.mpr hfLt, ↓reduceIte]
        rw [hfEq]; exact hbodyRebuild
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        have heGe1 : 1 ≤ ((x >>> 10) &&& 0x1f).toNat := Nat.pos_of_ne_zero (by simpa using h0)
        have heLt31' : ((x >>> 10) &&& 0x1f).toNat < 31 := hExpEq.symm ▸ heLt31
        unfold extToF16; dsimp only; rw [Int.sub_add_cancel]
        simp only [Bool.false_eq_true, ↓reduceIte, ge_iff_le,
          show (1024 + (x &&& 0x3ff).toNat == 0) = false by simp,
          show ¬((31 : Int) ≤ ((x >>> 10) &&& 0x1f).toNat) from Int.not_le.mpr (Int.ofNat_lt.mpr heLt31'),
          show (1 : Int) ≤ ((x >>> 10) &&& 0x1f).toNat from Int.ofNat_le.mpr heGe1,
          Int.toNat_natCast, Nat.add_sub_cancel_left]
        rw [UInt16.or_assoc, u16_shl10_or (Nat.lt_succ_of_lt heLt31') (hFracEq ▸ mod1024_lt _),
          show 2 ^ 10 * ((x >>> 10) &&& 0x1f).toNat + (x &&& 0x3ff).toNat = x.toNat % 32768 by
            rw [hExpEq, hFracEq]; exact (mod32k_eq_div_add_mod x.toNat).symm]
        exact hbodyRebuild

private theorem f16ToExt_sign_eq {x y : UInt16}
    (hxN : neNorm x = x) (hyN : neNorm y = y) (hx0 : x ≠ 0x0000) (hy0 : y ≠ 0x0000)
    (hMag : x.toNat % 32768 = y.toNat % 32768) :
    f16ToExt y = { f16ToExt x with sign := decide (32768 ≤ y.toNat) } := by
  have hExp : ((y >>> 10) &&& 0x1f).toNat = ((x >>> 10) &&& 0x1f).toNat := by
    rw [u16_expRaw_toNat, u16_expRaw_toNat, hMag]
  have hFrac : (y &&& 0x3ff).toNat = (x &&& 0x3ff).toNat := by
    rw [u16_and_3ff_toNat, u16_and_3ff_toNat, mod1024_eq_mod32k_mod1024 y.toNat,
      mod1024_eq_mod32k_mod1024 x.toNat, hMag]
  unfold f16ToExt; rw [hxN, hyN]
  simp only [beq_eq_false_iff_ne.mpr hx0, beq_eq_false_iff_ne.mpr hy0, hExp, hFrac,
    u16_and_8000_ne_zero, Bool.false_eq_true, ↓reduceIte]
  split; · rfl
  · split <;> rfl

private theorem extAbs_f16ToExt (u : UInt16) :
    extAbs (f16ToExt u) = f16ToExt (neNorm u &&& 0x7fff) := by
  have hxN := neNorm_idem u
  have hyN := neNorm_and_7fff u
  have hlt : (neNorm u &&& 0x7fff).toNat < 32768 := u16_and_7fff_toNat _ ▸ mod32k_lt _
  by_cases hz : neNorm u = 0x0000
  · unfold f16ToExt; rw [hz]; rfl
  · have hne0 : (neNorm u &&& 0x7fff) ≠ 0x0000 := fun heq =>
      hz (mod32k_eq_zero_of_neNorm hxN (u16_and_7fff_toNat _ ▸ congrArg UInt16.toNat heq))
    have hMag : (neNorm u).toNat % 32768 = (neNorm u &&& 0x7fff).toNat % 32768 := by
      rw [u16_and_7fff_toNat, Nat.mod_mod]
    have hF : f16ToExt u = f16ToExt (neNorm u) := by simp only [f16ToExt, hxN]
    rw [hF, f16ToExt_sign_eq hxN hyN hz hne0 hMag, decide_eq_false (Nat.not_le_of_gt hlt)]; rfl

private theorem f16ToExt_fields {x : UInt16} (hxN : neNorm x = x) :
    extIsZero (f16ToExt x) = decide (x.toNat % 32768 = 0) ∧
    (f16ToExt x).isInf = decide (x.toNat % 32768 = 31744) ∧
    (f16ToExt x).sign = decide (32768 ≤ x.toNat) := by
  have ⟨_, hle⟩ := (neNorm_iff_toNat x).mp hxN
  unfold f16ToExt extIsZero; rw [hxN]
  by_cases hz : x == 0
  · have hx0 := beq_iff_eq.mp hz; subst hx0; exact ⟨rfl, rfl, rfl⟩
  · simp only [hz, Bool.false_eq_true, ↓reduceIte, u16_expRaw_toNat, u16_and_8000_ne_zero]
    have hmNe0 : x.toNat % 32768 ≠ 0 := fun h => hz (beq_iff_eq.mpr (mod32k_eq_zero_of_neNorm hxN h))
    by_cases h31 : x.toNat % 32768 / 1024 == 31
    · have hm31 := mod32k_eq_31744_of_div31 hle (beq_iff_eq.mp h31)
      simp only [h31, ↓reduceIte, extInf, decide_eq_false hmNe0, decide_eq_true hm31]
      exact ⟨rfl, trivial, trivial⟩
    · simp only [h31, Bool.false_eq_true, ↓reduceIte]
      have hmNe31 : x.toNat % 32768 ≠ 31744 := fun heq => h31 (by simp [heq])
      by_cases h0 : x.toNat % 32768 / 1024 == 0
      · simp only [h0, ↓reduceIte]
        have hfPos : 0 < (x &&& 0x3ff).toNat := Nat.pos_of_ne_zero fun h => by
          rw [u16_and_3ff_toNat] at h
          exact hmNe0 (by rw [mod32k_eq_div_add_mod, beq_iff_eq.mp h0, h])
        have hmNe : (x &&& 0x3ff).toNat <<< (10 - Nat.log2 (x &&& 0x3ff).toNat) ≠ 0 := by
          rw [Nat.shiftLeft_eq]; exact Nat.ne_of_gt (Nat.mul_pos hfPos (Nat.two_pow_pos _))
        exact ⟨by simp only [Bool.not_false, Bool.true_and, beq_eq_false_iff_ne.mpr hmNe,
            decide_eq_false hmNe0], by simp [hmNe31], trivial⟩
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by simp [hmNe0], by simp [hmNe31], trivial⟩

private theorem f16ToExt_mag_parts {x : UInt16} (hxN : neNorm x = x)
    (h1 : 1 ≤ x.toNat % 32768) (h2 : x.toNat % 32768 < 31744) :
    let m := x.toNat % 32768
    (m < 1024 ∧ (f16ToExt x).exp = (Nat.log2 m : Int) - 34 ∧
      (f16ToExt x).mant = m * 2 ^ (10 - Nat.log2 m)) ∨
    (1024 ≤ m ∧ (f16ToExt x).exp = ((m / 1024 : Nat) : Int) - 25 ∧
      (f16ToExt x).mant = 1024 + m % 1024) := by
  have hne : (x == 0) = false :=
    beq_eq_false_iff_ne.mpr fun h => Nat.not_lt_zero 0 (by rw [h] at h1; exact h1)
  have h31 : (x.toNat % 32768 / 1024 == 31) = false :=
    beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (div_lt_div_of_lt_dvd h2 rfl))
  unfold f16ToExt; rw [hxN]
  simp only [hne, u16_expRaw_toNat, u16_and_3ff_toNat, h31, Bool.false_eq_true, ↓reduceIte]
  by_cases h0 : x.toNat % 32768 / 1024 == 0
  · simp only [h0, ↓reduceIte]
    have hmodEq : x.toNat % 1024 = x.toNat % 32768 := by
      rw [mod32k_eq_div_add_mod, beq_iff_eq.mp h0, Nat.mul_zero, Nat.zero_add]
    have hmLt : x.toNat % 32768 < 1024 := hmodEq ▸ mod1024_lt _
    left; refine ⟨hmLt, ?_, by rw [hmodEq, Nat.shiftLeft_eq]⟩
    rw [hmodEq, Int.ofNat_sub (Nat.le_succ_of_le (log2_le_nine (Nat.ne_of_gt h1) hmLt))]
    change (-24 : Int) - ((10 : Int) - (Nat.log2 (x.toNat % 32768) : Int)) = _
    rw [Int.sub_eq_add_neg, Int.neg_sub, Int.sub_eq_add_neg, Int.add_comm _ (-10 : Int),
      ← Int.add_assoc, Int.add_comm (-24 + -10 : Int)]; rfl
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hmGe : 1024 ≤ x.toNat % 32768 := by
      rw [mod32k_eq_div_add_mod]
      exact Nat.le_trans (Nat.le_mul_of_pos_right 1024 (Nat.pos_of_ne_zero (by simpa using h0))) (Nat.le_add_right _ _)
    right; exact ⟨hmGe, trivial, by rw [mod1024_eq_mod32k_mod1024]⟩

/-- Compare magnitudes of two finite non-zero normalized fp16 words via `f16ToExt`. -/
private theorem extMag_cmp_eq {a b : UInt16}
    (haN : neNorm a = a) (hbN : neNorm b = b)
    (ha1 : 1 ≤ a.toNat % 32768) (ha2 : a.toNat % 32768 < 31744)
    (hb1 : 1 ≤ b.toNat % 32768) (hb2 : b.toNat % 32768 < 31744) :
    (match compare (f16ToExt a).exp (f16ToExt b).exp with
     | .eq => compare (f16ToExt a).mant (f16ToExt b).mant
     | o => o) = compare (a.toNat % 32768) (b.toNat % 32768) := by
  have subLtNorm : ∀ {ms mn : Nat}, 1 ≤ ms → ms < 1024 → 1024 ≤ mn →
      (Nat.log2 ms : Int) - 34 < ((mn / 1024 : Nat) : Int) - 25 := fun h1 hlt hge =>
    Int.lt_of_le_of_lt (Int.sub_le_sub_right (Int.ofNat_le.mpr (log2_le_nine (Nat.ne_of_gt h1) hlt)) 34)
      (Int.lt_of_lt_of_le (Int.neg_lt_neg (Int.ofNat_lt.mpr (Nat.lt_succ_self 24)))
        (Int.sub_le_sub_right (Int.ofNat_le.mpr (Nat.div_pos hge (Nat.zero_lt_succ 1023))) 25))
  have hSubCmp : ∀ (p q : Nat) (c : Int), compare ((p : Int) - c) ((q : Int) - c) = compare p q :=
    fun p q c => compare_map_of_mono (f := fun n : Nat => (n : Int) - c) fun h =>
      Int.compare_eq_lt.mpr (Int.sub_lt_sub_right (Int.ofNat_lt.mpr (Nat.compare_eq_lt.mp h)) c)
  rcases f16ToExt_mag_parts haN ha1 ha2 with ⟨haLt, haE, haM⟩ | ⟨haGe, haE, haM⟩ <;>
  rcases f16ToExt_mag_parts hbN hb1 hb2 with ⟨hbLt, hbE, hbM⟩ | ⟨hbGe, hbE, hbM⟩
  · rw [haE, hbE, haM, hbM, hSubCmp]
    generalize a.toNat % 32768 = ma at ha1 haLt ⊢; generalize b.toNat % 32768 = mb at hb1 hbLt ⊢
    have hLogLt : ∀ {p q : Nat}, 1 ≤ p → 1 ≤ q → Nat.log2 p < Nat.log2 q → p < q := fun hp hq h =>
      Nat.lt_of_lt_of_le ((Nat.log2_lt (Nat.ne_of_gt hp)).mp (Nat.lt_succ_self _))
        (Nat.le_trans (Nat.pow_le_pow_right Nat.zero_lt_two h) (Nat.log2_self_le (Nat.ne_of_gt hq)))
    by_cases hlt : Nat.log2 ma < Nat.log2 mb
    · rw [Nat.compare_eq_lt.mpr hlt, Nat.compare_eq_lt.mpr (hLogLt ha1 hb1 hlt)]
    · by_cases hgt : Nat.log2 mb < Nat.log2 ma
      · rw [Nat.compare_eq_gt.mpr hgt, Nat.compare_eq_gt.mpr (hLogLt hb1 ha1 hgt)]
      · have hEq := Nat.le_antisymm (Nat.le_of_not_lt hgt) (Nat.le_of_not_lt hlt)
        rw [hEq, Nat.compare_eq_eq.mpr rfl]; dsimp only
        exact compare_map_of_mono fun h =>
          Nat.compare_eq_lt.mpr (Nat.mul_lt_mul_of_pos_right (Nat.compare_eq_lt.mp h) (Nat.two_pow_pos _))
  · rw [haE, hbE, Int.compare_eq_lt.mpr (subLtNorm ha1 haLt hbGe), Nat.compare_eq_lt.mpr (Nat.lt_of_lt_of_le haLt hbGe)]
  · rw [haE, hbE, Int.compare_eq_gt.mpr (subLtNorm hb1 hbLt haGe), Nat.compare_eq_gt.mpr (Nat.lt_of_lt_of_le hbLt haGe)]
  · rw [haE, hbE, haM, hbM, hSubCmp]
    generalize a.toNat % 32768 = ma at *; generalize b.toNat % 32768 = mb at *
    have hDivLt : ∀ {p q : Nat}, p / 1024 < q / 1024 → p < q := fun {p q} h =>
      Nat.lt_of_lt_of_le
        ((Nat.mul_comm 1024 _ ▸ Nat.div_add_mod p 1024) ▸ mul_add_lt_mul h (mod1024_lt p))
        (Nat.mul_comm 1024 _ ▸ Nat.mul_div_le q 1024)
    by_cases h1 : ma / 1024 < mb / 1024
    · rw [Nat.compare_eq_lt.mpr h1, Nat.compare_eq_lt.mpr (hDivLt h1)]
    · by_cases h2 : ma / 1024 = mb / 1024
      · rw [Nat.compare_eq_eq.mpr h2]; dsimp only
        rw [compare_map_of_mono (f := (1024 + ·)) fun h => Nat.compare_eq_lt.mpr (Nat.add_lt_add_left (Nat.compare_eq_lt.mp h) 1024)]
        have hEq := compare_map_of_mono (f := (1024 * (mb / 1024) + ·)) (a := ma % 1024) (b := mb % 1024)
          fun h => Nat.compare_eq_lt.mpr (Nat.add_lt_add_left (Nat.compare_eq_lt.mp h) _)
        rw [← h2, Nat.div_add_mod, h2, Nat.div_add_mod] at hEq; exact hEq.symm
      · have hgt := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (Ne.symm h2)
        rw [Nat.compare_eq_gt.mpr hgt, Nat.compare_eq_gt.mpr (hDivLt hgt)]

private theorem signed_compare_eq (s : Bool) (p q : Nat) :
    (if s then (compare p q).swap else compare p q) =
      compare (if s then -(p : Int) else (p : Int)) (if s then -(q : Int) else (q : Int)) := by
  have hOf : compare (p : Int) (q : Int) = compare p q :=
    compare_map_of_mono (f := Int.ofNat) fun h => Int.compare_eq_lt.mpr (Int.ofNat_lt.mpr (Nat.compare_eq_lt.mp h))
  cases s
  · simpa using hOf.symm
  · simp only [↓reduceIte]
    by_cases h1 : p < q
    · rw [Nat.compare_eq_lt.mpr h1, Int.compare_eq_gt.mpr (Int.neg_lt_neg (Int.ofNat_lt.mpr h1))]; rfl
    · by_cases h2 : p = q
      · rw [h2, Nat.compare_eq_eq.mpr rfl, Int.compare_eq_eq.mpr rfl]; rfl
      · have hgt := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (Ne.symm h2)
        rw [Nat.compare_eq_gt.mpr hgt, Int.compare_eq_lt.mpr (Int.neg_lt_neg (Int.ofNat_lt.mpr hgt))]; rfl

private theorem extCmp_f16ToExt (a b : UInt16) :
    extCmp (f16ToExt a) (f16ToExt b) = compare (f16Ord (neNorm a)) (f16Ord (neNorm b)) := by
  have hFa : f16ToExt a = f16ToExt (neNorm a) := by simp only [f16ToExt, neNorm_idem]
  have hFb : f16ToExt b = f16ToExt (neNorm b) := by simp only [f16ToExt, neNorm_idem]
  rw [hFa, hFb]
  have haN := neNorm_idem a; have hbN := neNorm_idem b
  generalize neNorm a = x at haN ⊢; generalize neNorm b = y at hbN ⊢
  have ⟨_, hxLe⟩ := (neNorm_iff_toNat x).mp haN; have ⟨_, hyLe⟩ := (neNorm_iff_toNat y).mp hbN
  have ⟨hAz, hAi, hAs⟩ := f16ToExt_fields haN; have ⟨hBz, hBi, hBs⟩ := f16ToExt_fields hbN
  rw [f16Ord_eq_signed, f16Ord_eq_signed]; unfold extCmp; simp only [hAz, hBz, hAi, hBi, hAs, hBs]
  by_cases hmx0 : x.toNat % 32768 = 0
  · have hsx : ¬(32768 ≤ x.toNat) := by rw [mod32k_eq_zero_of_neNorm haN hmx0]; exact Nat.not_le_of_gt (Nat.zero_lt_succ _)
    by_cases hmy0 : y.toNat % 32768 = 0
    · simp only [hmx0, hmy0, hsx, decide_true, Bool.and_self, ↓reduceIte]; exact (Int.compare_eq_eq.mpr (by split <;> rfl)).symm
    · have hmyPos : (0 : Int) < (y.toNat % 32768 : Nat) := Int.ofNat_lt.mpr (Nat.pos_of_ne_zero hmy0)
      by_cases hsy : 32768 ≤ y.toNat <;>
        simp only [hmx0, hmy0, hsx, hsy, decide_true, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      · exact (Int.compare_eq_gt.mpr (Int.neg_lt_neg hmyPos)).symm
      · exact (Int.compare_eq_lt.mpr hmyPos).symm
  · have hmxPos : (0 : Int) < (x.toNat % 32768 : Nat) := Int.ofNat_lt.mpr (Nat.pos_of_ne_zero hmx0)
    by_cases hmy0 : y.toNat % 32768 = 0
    · have hsy : ¬(32768 ≤ y.toNat) := by rw [mod32k_eq_zero_of_neNorm hbN hmy0]; exact Nat.not_le_of_gt (Nat.zero_lt_succ _)
      by_cases hsx : 32768 ≤ x.toNat <;>
        simp only [hmx0, hmy0, hsx, hsy, decide_true, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      · exact (Int.compare_eq_lt.mpr (Int.neg_lt_neg hmxPos)).symm
      · exact (Int.compare_eq_gt.mpr hmxPos).symm
    · have hmyPos : (0 : Int) < (y.toNat % 32768 : Nat) := Int.ofNat_lt.mpr (Nat.pos_of_ne_zero hmy0)
      by_cases hsd : decide (32768 ≤ x.toNat) != decide (32768 ≤ y.toNat)
      · by_cases hsx : 32768 ≤ x.toNat
        · have hsy : ¬(32768 ≤ y.toNat) := by simpa [hsx] using hsd
          simp only [hmx0, hmy0, hsx, hsy, decide_true, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact (Int.compare_eq_lt.mpr (Int.lt_trans (Int.neg_lt_neg hmxPos) hmyPos)).symm
        · have hsy : 32768 ≤ y.toNat := by simpa [hsx] using hsd
          simp only [hmx0, hmy0, hsx, hsy, decide_true, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact (Int.compare_eq_gt.mpr (Int.lt_trans (Int.neg_lt_neg hmyPos) hmxPos)).symm
      · have hsIff : (32768 ≤ x.toNat) ↔ (32768 ≤ y.toNat) := by
          have := congrArg (· = true) (bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hsd)); simpa using this
        simp only [hmx0, hmy0, hsd, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        have hOrd : compare (if 32768 ≤ x.toNat then -((x.toNat % 32768 : Nat) : Int) else ((x.toNat % 32768 : Nat) : Int))
              (if 32768 ≤ y.toNat then -((y.toNat % 32768 : Nat) : Int) else ((y.toNat % 32768 : Nat) : Int)) =
            (if decide (32768 ≤ x.toNat) then (compare (x.toNat % 32768) (y.toNat % 32768)).swap
             else compare (x.toNat % 32768) (y.toNat % 32768)) := by
          rw [signed_compare_eq]
          by_cases hs : 32768 ≤ x.toNat
          · simp only [hs, hsIff.mp hs, decide_true, ↓reduceIte]
          · simp only [hs, show ¬(32768 ≤ y.toNat) from fun h => hs (hsIff.mpr h), decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [hOrd]
        by_cases hxi : x.toNat % 32768 = 31744
        · by_cases hyi : y.toNat % 32768 = 31744
          · simp only [hxi, hyi, decide_true, Bool.and_self, ↓reduceIte, Nat.compare_eq_eq.mpr rfl]
          · simp only [hxi, hyi, decide_true, decide_false, Bool.and_false, Bool.false_eq_true,
              ↓reduceIte, Nat.compare_eq_gt.mpr (Nat.lt_of_le_of_ne hyLe hyi)]
        · by_cases hyi : y.toNat % 32768 = 31744
          · simp only [hxi, hyi, decide_true, decide_false, Bool.false_and, Bool.false_eq_true,
              ↓reduceIte, Nat.compare_eq_lt.mpr (Nat.lt_of_le_of_ne hxLe hxi)]
          · simp only [hxi, hyi, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            have hMag := extMag_cmp_eq haN hbN (Nat.pos_of_ne_zero hmx0)
              (Nat.lt_of_le_of_ne hxLe hxi) (Nat.pos_of_ne_zero hmy0) (Nat.lt_of_le_of_ne hyLe hyi)
            cases hc : compare (f16ToExt x).exp (f16ToExt y).exp <;> (rw [hc] at hMag; dsimp only at hMag ⊢; rw [hMag])

private theorem extAdd_zero_right {a : ExtF16} (ha : a = extZero ∨ (a.isInf = false ∧ a.mant ≠ 0)) :
    extAdd a extZero = a := by
  rcases ha with rfl | ⟨hinf, hm⟩
  · rfl
  · unfold extAdd extZero
    simp only [hinf, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      show (a.mant == 0) = false by simp [hm], beq_self_eq_true]

private theorem extMul_unit_left (s : Bool) {y : ExtF16} (hwf : ExtF16Wf y)
    (hNotInf : y.isInf = false) (hmNe : y.mant ≠ 0) :
    extMul { sign := s, isInf := false, mant := 1024, exp := -10 } y =
      { y with sign := s != y.sign } := by
  cases y with | mk sy i m e =>
  simp only at hNotInf hmNe; subst hNotInf
  have hmB : 1024 ≤ m ∧ m < 2048 := (hwf rfl).resolve_left hmNe
  unfold extMul normRtaz
  have hmMulNe : 1024 * m ≠ 0 :=
    Nat.ne_of_gt (Nat.mul_pos (Nat.zero_lt_succ _) (Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) hmB.1))
  have hmsb : Nat.log2 (1024 * m) = 20 :=
    Nat.le_antisymm
      (Nat.le_of_lt_succ ((Nat.log2_lt hmMulNe).mpr (Nat.mul_lt_mul_of_pos_left hmB.2 (Nat.zero_lt_succ _))))
      ((Nat.le_log2 hmMulNe).mpr (Nat.mul_le_mul_left 1024 hmB.1))
  have hq : (1024 * m + 1 <<< (20 - 10 - 1)) >>> (20 - 10) = m := by
    rw [show 20 - 10 - 1 = 9 from rfl, show 20 - 10 = 10 from rfl,
      Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_eq_div_pow,
      show (2 ^ 10 : Nat) = 1024 from rfl, show (2 ^ 9 : Nat) = 512 from rfl,
      Nat.mul_add_div (Nat.zero_lt_succ _), show 512 / 1024 = 0 from rfl, Nat.add_zero]
  simp only [Bool.false_eq_true, ↓reduceIte,
    show (1024 == 0) = false from rfl, show (m == 0) = false by simp [hmNe], Bool.or_self,
    show (1024 * m == 0) = false by simp [hmMulNe], hmsb,
    show ¬(20 ≤ 10) from Nat.not_le.mpr (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)),
    hq, Nat.not_le.mpr hmB.2, ExtF16.mk.injEq, true_and]
  rw [show ((20 - 10 : Nat) : Int) = 10 from rfl, Int.add_right_comm (-10 : Int) e 10]; exact Int.zero_add e

private theorem extToF16_neg_f16ToExt {x : UInt16} (hxN : neNorm x = x) (hx0 : x ≠ 0x0000) :
    extToF16 { f16ToExt x with sign := !(f16ToExt x).sign } = x ^^^ 0x8000 := by
  have hXorN := neNorm_xor_8000 hxN hx0
  have hXor0 : x ^^^ 0x8000 ≠ 0x0000 := fun heq =>
    hx0 (mod32k_eq_zero_of_neNorm hxN ((u16_xor_8000_mod32k x).symm.trans (by rw [heq]; rfl)))
  have hSign : decide (32768 ≤ (x ^^^ 0x8000).toNat) = !(f16ToExt x).sign := by
    rw [(f16ToExt_fields hxN).2.2, u16_xor_8000_sign]
  rw [← hSign, ← f16ToExt_sign_eq hxN hXorN hx0 hXor0 (u16_xor_8000_mod32k x).symm, extToF16_f16ToExt, hXorN]

private theorem lutTable_eval_preScale_one_none (t : LutTable) (u : UInt16) (fromConv : Bool) :
    t.eval 0x3c00 none u fromConv = t.eval 0x3c00 none u true := by
  cases fromConv
  · unfold LutTable.eval
    congr 1
    simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, f16ToExt, neNorm_idem]
  · rfl

private theorem eval_pwl_slope {x slope : UInt16}
    (hxN : neNorm x = x) (h1 : 1 ≤ x.toNat % 32768) (h2 : x.toNat % 32768 < 31744)
    (hSlope : slope = 0x0000 ∨ slope = 0x3c00 ∨ slope = 0xbc00) :
    extToF16 (extAdd (extMul (f16ToExt slope) (f16ToExt x)) (f16ToExt 0)) =
      if slope == 0x0000 then 0x0000 else if slope == 0x3c00 then x else x ^^^ 0x8000 := by
  have ⟨hZ, hI, _⟩ := f16ToExt_fields hxN
  have hI' : (f16ToExt x).isInf = false := by rw [hI, decide_eq_false (Nat.ne_of_lt h2)]
  have hM : (f16ToExt x).mant ≠ 0 := by
    have : extIsZero (f16ToExt x) = false := by rw [hZ, decide_eq_false (Nat.ne_of_gt h1)]
    unfold extIsZero at this; simp [hI'] at this; exact this
  have hx0 : x ≠ 0x0000 := fun h => Nat.not_lt_zero 0 (by rw [h] at h1; exact h1)
  rw [show f16ToExt 0 = extZero from rfl]
  rcases hSlope with rfl | rfl | rfl
  · simp [show f16ToExt 0x0000 = extZero from rfl, extMul, extAdd, extZero, extToF16]
  · have hmul : extMul (f16ToExt 0x3c00) (f16ToExt x) = f16ToExt x := by
      simpa [show f16ToExt 0x3c00 = { sign := false, isInf := false, mant := 1024, exp := -10 } from rfl] using
        extMul_unit_left false (f16ToExt_wf x) hI' hM
    rw [hmul, extAdd_zero_right (Or.inr ⟨hI', hM⟩), extToF16_f16ToExt, hxN]
    simp [show ((0x3c00 : UInt16) == 0x0000) = false from rfl]
  · have hmul : extMul (f16ToExt 0xbc00) (f16ToExt x) = { f16ToExt x with sign := !(f16ToExt x).sign } := by
      simpa [show f16ToExt 0xbc00 = { sign := true, isInf := false, mant := 1024, exp := -10 } from rfl] using
        extMul_unit_left true (f16ToExt_wf x) hI' hM
    rw [hmul, extAdd_zero_right (a := { f16ToExt x with sign := !(f16ToExt x).sign }) (Or.inr ⟨hI', hM⟩),
      extToF16_neg_f16ToExt hxN hx0]
    simp [show ((0xbc00 : UInt16) == 0x0000) = false from rfl, show ((0xbc00 : UInt16) == 0x3c00) = false from rfl]

private theorem int_compare_ne_gt (a b : Int) : (compare a b != .gt) = decide (a ≤ b) := by
  by_cases h1 : a < b
  · rw [Int.compare_eq_lt.mpr h1, decide_eq_true (Int.le_of_lt h1)]; rfl
  · by_cases h2 : a = b
    · rw [Int.compare_eq_eq.mpr h2, decide_eq_true (Int.le_of_eq h2)]; rfl
    · have hgt := int_lt_of_le_of_ne (Int.not_lt.mp h1) (Ne.symm h2)
      rw [Int.compare_eq_gt.mpr hgt, decide_eq_false (Int.not_le.mpr hgt)]; rfl

private theorem int_compare_ne_lt (a b : Int) : (compare a b != .lt) = decide (b ≤ a) := by
  by_cases h1 : a < b
  · rw [Int.compare_eq_lt.mpr h1, decide_eq_false (Int.not_le.mpr h1)]; rfl
  · by_cases h2 : a = b
    · rw [Int.compare_eq_eq.mpr h2, decide_eq_true (Int.le_of_eq h2.symm)]; rfl
    · have hgt := int_lt_of_le_of_ne (Int.not_lt.mp h1) (Ne.symm h2)
      rw [Int.compare_eq_gt.mpr hgt, decide_eq_true (Int.le_of_lt hgt)]; rfl

private theorem lutTable_eval_pwl_core {p : PwlLut} {x : UInt16}
    (hxNorm : neNorm x = x)
    (hOutLo : neNorm p.outLo = p.outLo) (hOutHi : neNorm p.outHi = p.outHi)
    (hLo : neNorm p.lo = p.lo) (hHi : neNorm p.hi = p.hi) (hF0 : neNorm p.f0 = p.f0)
    (hLs : p.ls = 0x0000 ∨ p.ls = 0x3c00 ∨ p.ls = 0xbc00)
    (hRs : p.rs = 0x0000 ∨ p.rs = 0x3c00) :
    extToF16 (if (extCmp (f16ToExt x) (f16ToExt p.lo) != Ordering.gt) = true then f16ToExt p.outLo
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
        else x ^^^ 0x8000 := by
  rw [extCmp_f16ToExt, extCmp_f16ToExt, hxNorm, hLo, hHi, int_compare_ne_gt, int_compare_ne_lt]
  by_cases hle : f16Ord x ≤ f16Ord p.lo
  · simp only [hle, decide_true, ↓reduceIte, extToF16_f16ToExt, hOutLo]
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, ge_iff_le]
    by_cases hge : f16Ord p.hi ≤ f16Ord x
    · simp only [hge, decide_true, ↓reduceIte, extToF16_f16ToExt, hOutHi]
    · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
      have ⟨hLoB, _⟩ := neNorm_f16Ord_bounds hLo
      have ⟨_, hHiB⟩ := neNorm_f16Ord_bounds hHi
      have ⟨_, hxLe⟩ := (neNorm_iff_toNat x).mp hxNorm
      have ⟨hZ, hI, hS⟩ := f16ToExt_fields hxNorm
      by_cases hx0 : x = 0x0000
      · rw [hx0]
        have hf0Get : (Array.replicate 33 p.f0).getD 0 0 = p.f0 := by
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; simp
        simp only [show f16ToExt 0x0000 = extZero from rfl, extZero, Bool.not_false,
          beq_self_eq_true, Bool.and_self, ↓reduceIte, hf0Get, extToF16_f16ToExt, hF0]
      · have hxPos : x.toNat % 32768 ≠ 0 := fun h => hx0 (mod32k_eq_zero_of_neNorm hxNorm h)
        have hxNotInf : x.toNat % 32768 ≠ 31744 := fun h => by
          have hxOrd := f16Ord_eq_signed x; rw [h] at hxOrd
          by_cases hs : 32768 ≤ x.toNat
          · rw [ite_eq_left hs] at hxOrd; exact hle (hxOrd.symm ▸ hLoB)
          · rw [ite_eq_right hs] at hxOrd; exact hge (hxOrd.symm ▸ hHiB)
        have hI' : (f16ToExt x).isInf = false := by rw [hI, decide_eq_false hxNotInf]
        have hM : (f16ToExt x).mant ≠ 0 := by
          have : extIsZero (f16ToExt x) = false := by rw [hZ, decide_eq_false hxPos]
          unfold extIsZero at this; simp [hI'] at this; exact this
        simp only [hI', hS, beq_eq_false_iff_ne.mpr hx0, u16_and_8000_ne_zero,
          show ((f16ToExt x).mant == 0) = false by simp [hM],
          show ((f16ToExt x).mant != 0) = true by simp [hM],
          Bool.and_false, Bool.false_or, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        have hm1 : 1 ≤ x.toNat % 32768 := Nat.pos_of_ne_zero hxPos
        have hm2 : x.toNat % 32768 < 31744 := Nat.lt_of_le_of_ne hxLe hxNotInf
        by_cases hneg : 32768 ≤ x.toNat
        · simp only [hneg, decide_true, ↓reduceIte]; exact eval_pwl_slope hxNorm hm1 hm2 hLs
        · simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact eval_pwl_slope hxNorm hm1 hm2 (hRs.imp id Or.inl)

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
  rcases hMode with hm | hm
  · simp only [hm, show ((0x0001 : UInt16) &&& 0xe0) = 0x00 from rfl,
      show ((0x0001 : UInt16) &&& 0x1f) = 0x01 from rfl,
      show ((0x0001 : UInt16) == 0x0021) = false from rfl,
      show ((0x00 : UInt16) == 0xc0) = false from rfl, show ((0x00 : UInt16) == 0x80) = false from rfl,
      beq_self_eq_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact lutTable_eval_pwl_core (neNorm_idem u) hOutLo hOutHi hLo hHi hF0 hLs hRs
  · simp only [hm, show ((0x0021 : UInt16) &&& 0xe0) = 0x20 from rfl,
      show ((0x0021 : UInt16) &&& 0x1f) = 0x01 from rfl,
      show ((0x20 : UInt16) == 0x00) = false from rfl,
      show ((0x20 : UInt16) == 0xc0) = false from rfl, show ((0x20 : UInt16) == 0x80) = false from rfl,
      beq_self_eq_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      extAbs_f16ToExt, neNorm_idem]
    exact lutTable_eval_pwl_core (neNorm_and_7fff u) hOutLo hOutHi hLo hHi hF0 hLs hRs

private theorem neNorm_ite {p : Prop} [Decidable p] {a b : UInt16}
    (ha : neNorm a = a) (hb : neNorm b = b) : neNorm (if p then a else b) = if p then a else b := by
  by_cases h : p <;> simp only [h, ↓reduceIte, ha, hb]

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
    exact ⟨Or.inl rfl, rfl, rfl, rfl, rfl, rfl, Or.inr (Or.inl rfl), Or.inr rfl⟩
  | clip lo hi =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp
    have hlo := neNorm_of_isFiniteNormF16 hValid.1; have hhi := neNorm_of_isFiniteNormF16 hValid.2.1
    exact ⟨Or.inl rfl, hlo, hhi, hlo, hhi, neNorm_ite hlo (neNorm_ite hhi rfl),
      Or.inr (Or.inl rfl), Or.inr rfl⟩
  | abs =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp
    exact ⟨Or.inr rfl, rfl, rfl, rfl, rfl, rfl, Or.inr (Or.inr rfl), Or.inr rfl⟩
  | sign =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp
    exact ⟨Or.inl rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inl rfl⟩
  | threshold a | clampMax a =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp; dsimp only
    have ha := neNorm_of_isFiniteNormF16 hValid
    exact ⟨Or.inl rfl, ha, rfl, ha, rfl, neNorm_ite ha rfl, Or.inr (Or.inl rfl), Or.inr rfl⟩
  | thresholdedRelu a =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp; dsimp only
    exact ⟨Or.inl rfl, rfl, rfl, neNorm_of_isFiniteNormF16 hValid, rfl, rfl, Or.inr (Or.inl rfl), Or.inr rfl⟩
  | clampMin v =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp; dsimp only
    have hv := neNorm_of_isFiniteNormF16 hValid
    exact ⟨Or.inl rfl, rfl, hv, rfl, hv, neNorm_ite hv rfl, Or.inr (Or.inl rfl), Or.inr rfl⟩

private theorem lutTable_eval_eq_op_pwl {op : NeActOpDesc} {tbl : Machine.LutTable}
    {preScale : UInt16} {shift? : Option UInt16} (hValid : op.Valid)
    (hMap : (expectedPwlLut? op).map (fun pwl => (pwlToLutTable pwl, (0x3c00 : UInt16), (none : Option UInt16))) =
      some (tbl, preScale, shift?)) (u : UInt16) (fromConv : Bool) :
    tbl.eval preScale (if fromConv then none else shift?) u fromConv = op.eval u := by
  cases hp : expectedPwlLut? op with
  | none => simp [hp] at hMap
  | some pwl =>
    simp only [hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hMap
    rcases hMap with ⟨rfl, rfl, rfl⟩
    have ⟨hM, hOL, hOH, hL, hH, hF0, hLs, hRs⟩ := expectedPwlLut_props hValid hp
    cases fromConv <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      rw [lutTable_eval_pwl_eq hM hOL hOH hL hH hF0 hLs hRs u] <;> exact pwlLut_eval_eq_op hValid hp u

/-- General LUT evaluation soundness for standalone `neAct` (`fromConv := false`): for every
    LUT-backed `NeActOpDesc` (all 8 exact PWL ops + all 15 smooth/transcendental ops),
    `LutTable.eval` on the validated `(tbl, preScale, shift?)` agrees bit-for-bit with
    `NeActOpDesc.eval` for every `u : UInt16`. -/
theorem lutTable_eval_eq_op {op : NeActOpDesc} {tbl : Machine.LutTable}
    {preScale : UInt16} {shift? : Option UInt16}
    (hValid : op.Valid) (hExp : expectedLutConfig? op = some (tbl, preScale, shift?)) (u : UInt16) :
    tbl.eval preScale shift? u false = op.eval u := by
  cases op with
  | generalLut _ _ _ =>
    simp only [expectedLutConfig?, Option.some.injEq, Prod.mk.injEq] at hExp; rcases hExp with ⟨rfl, rfl, rfl⟩; rfl
  | copy | relu => simp [expectedLutConfig?, expectedPwlLut?] at hExp
  | relu6 | clip _ _ | abs | sign | threshold _ | thresholdedRelu _ | clampMax _ | clampMin _ =>
    exact lutTable_eval_eq_op_pwl hValid hExp u false

/-- General LUT evaluation soundness for fused `neConv + LUT` (`inputShift? = none`,
    `fromConv := true`): agrees bit-for-bit with `NeActOpDesc.evalPostConv` for every `u : UInt16`. -/
theorem lutTable_eval_eq_opPostConv {op : NeActOpDesc} {tbl : Machine.LutTable}
    {preScale : UInt16} {shift? : Option UInt16}
    (hValid : op.Valid) (hExp : expectedLutConfig? op = some (tbl, preScale, shift?)) (u : UInt16) :
    tbl.eval preScale none u true = op.evalPostConv u := by
  cases op with
  | generalLut _ _ _ =>
    simp only [expectedLutConfig?, Option.some.injEq, Prod.mk.injEq] at hExp; rcases hExp with ⟨rfl, rfl, rfl⟩; rfl
  | copy | relu => simp [expectedLutConfig?, expectedPwlLut?] at hExp
  | relu6 | clip _ _ | abs | sign | threshold _ | thresholdedRelu _ | clampMax _ | clampMin _ =>
    exact lutTable_eval_eq_op_pwl hValid hExp u true

instance : LawfulBEq Machine.LutTable where
  eq_of_beq {a b} h := by
    cases a; cases b
    change (_ && (_ && (_ && (_ && (_ && (_ && (_ && (_ && (_ && (_ && _)))))))))) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
  rfl {a} := by
    cases a
    change (_ && (_ && (_ && (_ && (_ && (_ && (_ && (_ && (_ && (_ && _)))))))))) = true
    simp only [beq_self_eq_true, Bool.and_self]

-- ============================================================================
-- 2. Soundness of `validateSingleNeActHwx`
-- ============================================================================

private theorem guardEq_bind_ok {α β : Type} [BEq α] [LawfulBEq α] {a b : α} {msg : String}
    {f : Unit → Except String β} {r : β} (h : (guardOk (a == b) msg >>= f) = .ok r) :
    a = b ∧ f () = .ok r :=
  except_bind_unit_elim_with h fun hg => beq_iff_eq.mp (guardOk_ok hg)

private theorem validateSingleNeActHwx_sound_desc
    (aneIn : AneProgram) (hwx : ByteArray) (info : HwxInfo)
    (desc : SingleNeActAneDesc) (hValid : desc.Valid)
    (hDesc : extractSingleNeActAne? aneIn = some desc)
    (hVal : validateSingleNeActHwx aneIn hwx info = .ok ())
    (x : Tensor UInt16 desc.dims) :
    ∃ y, Machine.runNeAct hwx info #[surfaceOf desc.dims x] = .ok #[y] ∧
      ∀ (ch : Fin desc.dims.c) (r : Fin desc.dims.h) (col : Fin desc.dims.w),
        elem desc.dims y ch r col = some (desc.op.eval (x ch r col)) := by
  unfold validateSingleNeActHwx at hVal; rw [hDesc] at hVal
  obtain ⟨text, tasks, hSlice, hDecode, hVal⟩ := except_bind_2 hVal
  obtain ⟨task, hT0, hVal⟩ := except_bind_elim_with hVal fun _ => requireSome_ok
  obtain ⟨hTsz, hVal⟩ := guardEq_bind_ok hVal; dsimp only at hVal
  obtain ⟨hNodupB, hVal⟩ := except_bind_unit_elim_with hVal guardOk_ok
  obtain ⟨hCls', hVal⟩ := except_bind_unit_elim_with hVal guardOk_ok
  have hCls : (classifyTask task != .neAct) = false := by simp [bne, hCls']
  obtain ⟨dwW, pgi, hDwReg, hDwDec, hVal⟩ := except_bind_2 hVal
  obtain ⟨hPgi, hVal⟩ := guardEq_bind_ok hVal
  obtain ⟨ncW, kind, wide, hNcReg, hKindDec, hWideDec, hVal⟩ := except_bind_3 hVal
  obtain ⟨hNcOk, hVal⟩ := except_bind_unit_elim_with hVal guardOk_ok; simp only [Bool.and_eq_true, beq_iff_eq] at hNcOk
  obtain ⟨ntW, ocg, hNtReg, hOcgDec, hVal⟩ := except_bind_2 hVal
  obtain ⟨hOcg, hVal⟩ := guardEq_bind_ok hVal
  obtain ⟨opW, noSh, relu, lut, scW, scV, hOpReg, hNoShDec, hReluDec, hLutDec, hScReg, hScDec, hVal⟩ := except_bind_6 hVal
  unfold Machine.runNeAct
  simp only [hSlice, hDecode, hT0, hTsz, hNodupB, hCls, hDwReg, hDwDec, hPgi, hNcReg, hKindDec,
    hWideDec, hNcOk.1, hNcOk.2, hNtReg, hOcgDec, hOcg, hOpReg, hNoShDec, hReluDec, hLutDec,
    hScReg, hScDec, bne_self_eq_false, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]
  cases hExp : expectedLutConfig? desc.op with
  | none =>
    simp only [hExp] at hVal
    obtain ⟨hBits, hVal⟩ := except_bind_unit_elim_with hVal guardOk_ok; simp only [Bool.and_eq_true, beq_iff_eq] at hBits
    rcases hBits with ⟨⟨hNoSh, hLut0⟩, hReluEq⟩; obtain ⟨hSc, hOne⟩ := guardEq_bind_ok hVal
    cases hop : desc.op with
    | copy | relu =>
      simp only [hop] at hReluEq
      obtain ⟨y, hyRun, hyElem⟩ := validateOneSrc_sound info task.writes Machine.neActRegs desc.dims hOne _ x
      exact ⟨y, by simpa [hNoSh, hLut0, hReluEq, hSc] using hyRun,
        fun ch r col => by simpa [hop, NeActOpDesc.eval] using hyElem ch r col⟩
    | relu6 | clip _ _ | abs | sign | threshold _ | thresholdedRelu _ | clampMax _ | clampMin _
    | generalLut _ _ _ => simp [hop, expectedLutConfig?, expectedPwlLut?] at hExp
  | some cfg =>
    rcases cfg with ⟨expTbl, expPreScale, expShift?⟩; simp only [hExp] at hVal
    obtain ⟨hBits, hVal⟩ := except_bind_unit_elim_with hVal guardOk_ok; simp only [Bool.and_eq_true, beq_iff_eq] at hBits
    obtain ⟨hSc, hVal⟩ := except_bind_unit_elim_with hVal guardOk_ok; simp only [Bool.and_eq_true, beq_iff_eq] at hSc
    obtain ⟨tbl, hLutDecTbl, hVal⟩ := except_bind_ok hVal
    obtain ⟨hTblEq, hVal1⟩ := guardEq_bind_ok hVal; subst hTblEq
    cases hSh : expShift? with
    | none =>
      simp only [hSh] at hVal1; obtain ⟨hNoSh, hOne⟩ := guardEq_bind_ok hVal1
      obtain ⟨y, hyRun, hyElem⟩ := validateOneSrc_sound info task.writes Machine.neActLutRegs desc.dims
        hOne (fun u => tbl.eval expPreScale none u false) x
      exact ⟨y, by simpa [hBits.1, hBits.2, hSc.1, hSc.2, hLutDecTbl, hNoSh] using hyRun,
        fun ch r col => by rw [hyElem ch r col, lutTable_eval_eq_op hValid.2.2.2 (hSh ▸ hExp)]⟩
    | some expShift =>
      simp only [hSh] at hVal1
      obtain ⟨hNoSh, hVal1⟩ := guardEq_bind_ok hVal1
      obtain ⟨seW, seV, hSeReg, hSeDec, hVal1⟩ := except_bind_2 hVal1
      obtain ⟨hSe1, hVal1⟩ := guardEq_bind_ok hVal1
      obtain ⟨sbW, sbV, hSbReg, hSbDec, hVal1⟩ := except_bind_2 hVal1
      obtain ⟨hSb, hOne⟩ := except_bind_unit_elim_with hVal1 guardOk_ok; simp only [Bool.and_eq_true, beq_iff_eq] at hSb
      obtain ⟨y, hyRun, hyElem⟩ := validateOneSrc_sound info task.writes Machine.neActLutShiftRegs desc.dims
        hOne (fun u => tbl.eval expPreScale (some expShift) u false) x
      exact ⟨y, by simpa [hBits.1, hBits.2, hSc.1, hSc.2, hLutDecTbl, hNoSh, hSeReg, hSeDec, hSe1,
        hSbReg, hSbDec, hSb.1, hSb.2] using hyRun,
        fun ch r col => by rw [hyElem ch r col, lutTable_eval_eq_op hValid.2.2.2 (hSh ▸ hExp)]⟩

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

private theorem finalizeAneCompile_tail_eq
    {aneIn a aneOut : AneProgram} {c cm : CompiledMachineProgram}
    (h : (do
      validateDonationsHwx aneIn c
      Vane.Backend.ValidateDag.validateScratchDepDistFresh c.hwx c.info
      Vane.Backend.ValidateDag.validateNeMatmulKeepLive c.hwx c.info
      if a.stripCount == 1 then Vane.Backend.ValidateDag.validateMultiDagHwx aneIn c.hwx c.info true
      else if a.stripAxis == 2 && a.stripCount > 1 && c.verifySummary.total > aneIn.graph.nodes.size then
        Vane.Backend.ValidateStripDag.validateMultiStripDagHwx aneIn a c.hwx c.info true
      else if a.stripAxis == 3 && a.stripCount > 1 && c.verifySummary.total > aneIn.graph.nodes.size then
        Vane.Backend.ValidateWStripDag.validateWStripDagHwx aneIn a c.hwx c.info true
      else
        throw s!"verified compile: unsupported strip/task configuration (stripAxis={a.stripAxis}, stripCount={a.stripCount}, total={c.verifySummary.total}, nodes={aneIn.graph.nodes.size})"
      pure (a, c)) = .ok (aneOut, cm)) : cm = c := by
  obtain ⟨_, _, _, _, _, _, h⟩ := except_bind_3 h
  split at h <;> first
    | (obtain ⟨_, _, hp⟩ := except_bind_ok h; exact (Prod.mk.inj (except_pure_ok hp)).2.symm)
    | (split at h <;> first
      | (obtain ⟨_, _, hp⟩ := except_bind_ok h; exact (Prod.mk.inj (except_pure_ok hp)).2.symm)
      | (split at h <;> first
        | (obtain ⟨_, _, hp⟩ := except_bind_ok h; exact (Prod.mk.inj (except_pure_ok hp)).2.symm)
        | cases h))

private theorem finalizeAneCompile_neact_sound
    {aneIn a aneOut : AneProgram} {c cm : CompiledMachineProgram}
    (h : finalizeAneCompile aneIn a c = .ok (aneOut, cm))
    (htot : cm.verifySummary.total = 1) :
    validateSingleNeActHwx aneIn cm.hwx cm.info = .ok () := by
  unfold finalizeAneCompile at h
  by_cases h1 : (c.verifySummary.total == 1) = true
  · simp only [h1, ↓reduceIte] at h
    obtain ⟨_, _, _, hVal, hTail⟩ := except_bind_2 h
    rw [finalizeAneCompile_tail_eq hTail]; exact hVal
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    have hCm := finalizeAneCompile_tail_eq h; rw [hCm] at htot; simp [htot] at h1

private theorem finalize_branch_neact
    {aneIn a aneOut : AneProgram} {c cm : CompiledMachineProgram}
    {k : Except String (AneProgram × CompiledMachineProgram)}
    (h : (match finalizeAneCompile aneIn a c with | .ok final => pure final | _ => k) = .ok (aneOut, cm))
    (htot : cm.verifySummary.total = 1)
    (hk : k = .ok (aneOut, cm) → validateSingleNeActHwx aneIn cm.hwx cm.info = .ok ()) :
    validateSingleNeActHwx aneIn cm.hwx cm.info = .ok () := by
  cases hf : finalizeAneCompile aneIn a c with
  | ok final => rw [hf] at h; cases except_pure_ok h; exact finalizeAneCompile_neact_sound hf htot
  | error _ => rw [hf] at h; exact hk h

/-- Every single-task `.ok (aneOut, cm)` returned by `compileAneProgram aneIn` has passed
    `validateSingleNeActHwx` against the caller's input program `aneIn`. -/
theorem compileAneProgram_neact_validated
    (aneIn : AneProgram) (stripMode : StripMode) (allowW : Bool)
    (aneOut : AneProgram) (cm : CompiledMachineProgram)
    (h : compileAneProgram aneIn stripMode allowW = .ok (aneOut, cm))
    (htot : cm.verifySummary.total = 1) :
    validateSingleNeActHwx aneIn cm.hwx cm.info = .ok () := by
  unfold compileAneProgram at h
  obtain ⟨aneSplit, _, h⟩ := except_bind_ok h
  cases stripMode with
  | off => obtain ⟨_, _, _, _, h⟩ := except_bind_2 h; exact finalizeAneCompile_neact_sound h htot
  | fixed _ => obtain ⟨_, _, _, _, _, _, h⟩ := except_bind_3 h; exact finalizeAneCompile_neact_sound h htot
  | auto =>
    dsimp only at h
    have hFb : (do
        let mp ← Vane.Backend.MemoryPlan.planMemory aneSplit
        let cm0 ← syncAndEmit mp
        finalizeAneCompile aneIn aneSplit cm0) = .ok (aneOut, cm) →
        validateSingleNeActHwx aneIn cm.hwx cm.info = .ok () := fun h1 => by
      obtain ⟨_, _, _, _, hFin⟩ := except_bind_2 h1; exact finalizeAneCompile_neact_sound hFin htot
    split at h
    · split at h
      · obtain ⟨_, _, hFin⟩ := except_bind_ok h; exact finalizeAneCompile_neact_sound hFin htot
      · split at h
        · split at h <;> first | exact hFb h | (split at h <;> first | exact hFb h |
            (obtain ⟨_, _, h⟩ := except_bind_ok h; split at h <;> first | exact finalize_branch_neact h htot hFb | exact hFb h))
        · split at h <;> first | exact hFb h | (split at h <;> first | exact hFb h | (split at h <;> first | exact hFb h |
            (split at h <;> first | exact hFb h | (split at h <;> first | exact finalize_branch_neact h htot hFb | exact hFb h))))
    · split at h
      · split at h <;> first | exact hFb h | (split at h <;> first | exact hFb h |
          (obtain ⟨_, _, h⟩ := except_bind_ok h; split at h <;> first | exact finalize_branch_neact h htot hFb | exact hFb h))
      · split at h <;> first | exact hFb h | (split at h <;> first | exact hFb h | (split at h <;> first | exact hFb h |
          (split at h <;> first | exact hFb h | (split at h <;> first | exact finalize_branch_neact h htot hFb | exact hFb h))))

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

end Vane.Proofs
