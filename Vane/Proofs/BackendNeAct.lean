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

open Vane.Binary Vane.Float16 Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify
open Vane.Lut Vane.Ane Vane.Backend.ValidatePe Vane.Backend.ValidateNeAct Vane.Backend.SyncAndEmit
open Vane.Spec Vane.Spec.Machine Vane.Proofs.Fp16Helpers Vane.Proofs.ProofHelpers

-- ============================================================================
-- 0. Compact CPS Monadic & Bool Helpers
-- ============================================================================

private theorem ebind {α β : Type} {P : Prop} {m : Except String α} {f : α → Except String β} {r : β}
    (h : (m >>= f) = .ok r) (k : ∀ a, m = .ok a → f a = .ok r → P) : P := by
  cases hm : m with | error _ => rw [hm] at h; cases h | ok a => rw [hm] at h; exact k a hm h
private theorem ebind2 {α β γ : Type} {P : Prop} {m1 : Except String α} {m2 : α → Except String β}
    {f : α → β → Except String γ} {r : γ} (h : (m1 >>= fun a => m2 a >>= fun b => f a b) = .ok r)
    (k : ∀ a b, m1 = .ok a → m2 a = .ok b → f a b = .ok r → P) : P := ebind h fun a ha h => ebind h fun b hb h => k a b ha hb h
private theorem ebind3 {α β γ δ : Type} {P : Prop} {m1 : Except String α} {m2 : α → Except String β}
    {m3 : α → β → Except String γ} {f : α → β → γ → Except String δ} {r : δ}
    (h : (m1 >>= fun a => m2 a >>= fun b => m3 a b >>= fun c => f a b c) = .ok r)
    (k : ∀ a b c, m1 = .ok a → m2 a = .ok b → m3 a b = .ok c → f a b c = .ok r → P) : P := ebind2 h fun a b ha hb h => ebind h fun c hc h => k a b c ha hb hc h
private theorem ebind_d {α β : Type} {P : Prop} {m : Except String α} {f : α → Except String β} {r : β}
    (h : (m >>= f) = .ok r) (k : ∀ a, f a = .ok r → P) : P := ebind h fun a _ hf => k a hf
private theorem ebind_g {β : Type} {P : Prop} {c : Bool} {msg : String} {f : Unit → Except String β} {r : β}
    (h : (guardOk c msg >>= f) = .ok r) (k : c = true → f () = .ok r → P) : P := by cases c with | true => exact k rfl h | false => cases h
private theorem ebind_eq {α β : Type} [BEq α] [LawfulBEq α] {P : Prop} {a b : α} {msg : String}
    {f : Unit → Except String β} {r : β} (h : (guardOk (a == b) msg >>= f) = .ok r)
    (k : a = b → f () = .ok r → P) : P := ebind_g h fun hc hf => k (beq_iff_eq.mp hc) hf
private theorem ebind_and {β : Type} {P : Prop} {c1 c2 : Bool} {msg : String} {f : Unit → Except String β} {r : β}
    (h : (guardOk (c1 && c2) msg >>= f) = .ok r) (k : c1 = true → c2 = true → f () = .ok r → P) : P :=
  ebind_g h fun hc hf => by cases c1 with | false => cases hc | true => exact k rfl hc hf
private theorem ebind_some {α β : Type} {P : Prop} {o : Option α} {msg : String} {f : α → Except String β} {r : β}
    (h : (requireSome o msg >>= f) = .ok r) (k : ∀ a, o = some a → f a = .ok r → P) : P := by cases o with | none => cases h | some a => exact k a rfl h

-- ============================================================================
-- 1. Pure `UInt16`/`Int` Lemmas for `neNorm`, `f16Ord`, and `PwlLut.eval`
-- ============================================================================

private theorem mod32k_lt (n : Nat) : n % 32768 < 32768 := Nat.mod_lt _ (Nat.zero_lt_succ _)
private theorem mod1024_lt (n : Nat) : n % 1024 < 1024 := Nat.mod_lt _ (Nat.zero_lt_succ _)
private theorem mod1024_eq_mod32k_mod1024 (n : Nat) : n % 1024 = (n % 32768) % 1024 := (Nat.mod_mod_of_dvd n ⟨32, rfl⟩).symm
private theorem mod32k_eq_div_add_mod (n : Nat) : n % 32768 = 1024 * (n % 32768 / 1024) + n % 1024 := by
  rw [mod1024_eq_mod32k_mod1024, Nat.div_add_mod]
private theorem toNat_eq_add_mod32k {u : UInt16} (hs : 32768 ≤ u.toNat) : u.toNat = 32768 + u.toNat % 32768 := by
  rw [Nat.mod_eq_sub_mod hs, Nat.mod_eq_of_lt (Nat.sub_lt_left_of_lt_add hs u.toBitVec.isLt), Nat.add_sub_cancel' hs]
private theorem u16_toNat_eq_of_sign_mag {u : UInt16} {m : Nat} (hm : u.toNat % 32768 = m) :
    u.toNat = if 32768 ≤ u.toNat then 32768 + m else m := by
  by_cases hs : 32768 ≤ u.toNat
  · rw [ite_eq_left hs, ← hm]; exact toNat_eq_add_mod32k hs
  · rw [ite_eq_right hs, ← hm, Nat.mod_eq_of_lt (Nat.lt_of_not_ge hs)]
private theorem mod32k_eq_zero_of_neNorm {x : UInt16} (hx : neNorm x = x) (h : x.toNat % 32768 = 0) : x = 0x0000 := by
  rcases (neNorm_iff_toNat x).mp hx with ⟨hne, _⟩; apply u16_eq_of_toNat
  by_cases hs : 32768 ≤ x.toNat
  · exact absurd (by rw [toNat_eq_add_mod32k hs, h]) hne
  · rw [u16_toNat_eq_of_sign_mag h, ite_eq_right hs]; rfl
private theorem u16_signBit_true {u : UInt16} (hs : 32768 ≤ u.toNat) : ((u &&& 0x8000) != 0) = true := by
  rw [u16_eq_of_toNat (a := u &&& 0x8000) (b := 0x8000) (by rw [u16_and_8000_toNat, ite_eq_right (Nat.not_lt_of_ge hs)]; rfl)]; rfl
private theorem u16_signBit_false {u : UInt16} (hs : ¬(32768 ≤ u.toNat)) : ((u &&& 0x8000) != 0) = false := by
  rw [u16_eq_of_toNat (a := u &&& 0x8000) (b := 0) (by rw [u16_and_8000_toNat, ite_eq_left (Nat.lt_of_not_ge hs)]; rfl)]; rfl
private theorem f16Ord_eq_signed (u : UInt16) :
    f16Ord u = if 32768 ≤ u.toNat then -((u.toNat % 32768 : Nat) : Int) else ((u.toNat % 32768 : Nat) : Int) := by
  unfold f16Ord; rw [u16_and_7fff_toNat]
  by_cases hs : 32768 ≤ u.toNat
  · rw [u16_signBit_true hs, ite_eq_left hs]; rfl
  · rw [u16_signBit_false hs, ite_eq_right hs]; rfl
private theorem signed_bounds {m b : Nat} (hle : m ≤ b) {p : Prop} [Decidable p] :
    -(b : Int) ≤ (if p then -(m : Int) else (m : Int)) ∧ (if p then -(m : Int) else (m : Int)) ≤ (b : Int) := by
  have hm := Int.ofNat_le.mpr hle
  by_cases hp : p
  · rw [ite_eq_left hp]; exact ⟨Int.neg_le_neg hm, Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg m)) (Int.natCast_nonneg b)⟩
  · rw [ite_eq_right hp]; exact ⟨Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg b)) (Int.natCast_nonneg m), hm⟩
private theorem neNorm_f16Ord_bounds {x : UInt16} (hx : neNorm x = x) : -31744 ≤ f16Ord x ∧ f16Ord x ≤ 31744 := by
  rw [f16Ord_eq_signed]; exact signed_bounds ((neNorm_iff_toNat x).mp hx).2
private theorem neNorm_eq_zero_of_ord {x : UInt16} (hx : neNorm x = x) (h : f16Ord x = 0) : x = 0x0000 := by
  rw [f16Ord_eq_signed] at h; apply mod32k_eq_zero_of_neNorm hx
  by_cases hs : 32768 ≤ x.toNat
  · rw [ite_eq_left hs] at h; exact Int.ofNat.inj (Int.neg_eq_zero.mp h)
  · rw [ite_eq_right hs] at h; exact Int.ofNat.inj h
private theorem neNorm_eq_posInf_of_ord {x : UInt16} (h : f16Ord x = 31744) : x = 0x7c00 := by
  rw [f16Ord_eq_signed] at h
  by_cases hs : 32768 ≤ x.toNat
  · rw [ite_eq_left hs] at h; exact absurd (h ▸ Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)) (Int.not_le.mpr (Int.ofNat_lt.mpr (Nat.zero_lt_succ _)))
  · rw [ite_eq_right hs] at h; exact u16_eq_of_toNat (by rw [u16_toNat_eq_of_sign_mag (Int.ofNat.inj h), ite_eq_right hs]; rfl)
private theorem neNorm_eq_negInf_of_ord {x : UInt16} (h : f16Ord x = -31744) : x = 0xfc00 := by
  rw [f16Ord_eq_signed] at h
  by_cases hs : 32768 ≤ x.toNat
  · rw [ite_eq_left hs] at h; exact u16_eq_of_toNat (by rw [u16_toNat_eq_of_sign_mag (Int.ofNat.inj (Int.neg_inj.mp h)), ite_eq_left hs]; rfl)
  · rw [ite_eq_right hs] at h; exact absurd (h ▸ Int.natCast_nonneg _) (Int.not_le.mpr (Int.neg_lt_neg (Int.ofNat_lt.mpr (Nat.zero_lt_succ _))))
private theorem finiteNorm_ord_bounds {v : UInt16} (hv : isFiniteNormF16 v = true) : -31743 ≤ f16Ord v ∧ f16Ord v ≤ 31743 := by
  unfold isFiniteNormF16 f16IsFinite at hv; simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hv
  have hle : v.toNat % 32768 ≤ 31743 := Nat.le_of_lt_succ (Nat.lt_of_not_ge fun hge => by
    have hEq := u16_and_7c00_eq_iff v; simp only [hge, decide_true] at hEq; exact hv.1 (beq_iff_eq.mp hEq))
  rw [f16Ord_eq_signed]; exact signed_bounds hle

private theorem pwl_unit_eval {lo hi outLo outHi f0 u : UInt16} :
    ({ lo := lo, hi := hi, outLo := outLo, outHi := outHi, f0 := f0,
       ls := 0x3c00, rs := 0x3c00, mode := 0x0001 } : Machine.PwlLut).eval u =
    let x := neNorm u
    if f16Ord x ≤ f16Ord lo then outLo else if f16Ord hi ≤ f16Ord x then outHi else if x == 0x0000 then f0 else x := by
  unfold Machine.PwlLut.eval
  simp only [show ((0x0001 : UInt16) == 0x0021) = false from rfl, Bool.false_eq_true, ↓reduceIte, ge_iff_le]
  by_cases h1 : f16Ord (neNorm u) ≤ f16Ord lo
  · simp only [h1, ↓reduceIte]
  · by_cases h2 : f16Ord hi ≤ f16Ord (neNorm u)
    · simp only [h1, h2, ↓reduceIte]
    · simp only [h1, h2, ↓reduceIte]
      cases (neNorm u == 0x0000) with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte,
          show (if ((neNorm u &&& 0x8000) != 0) = true then (0x3c00 : UInt16) else 0x3c00) = 0x3c00 by
            cases ((neNorm u &&& 0x8000) != 0) <;> rfl,
          show ((0x3c00 : UInt16) == 0x0000) = false from rfl, beq_self_eq_true]

private theorem pwl_clamp_eval {lo hi f0 : UInt16}
    (hf0 : ¬(f16Ord 0x0000 ≤ f16Ord lo) → ¬(f16Ord hi ≤ f16Ord 0x0000) → f0 = 0x0000) (u : UInt16) :
    ({ lo := lo, hi := hi, outLo := lo, outHi := hi, f0 := f0,
       ls := 0x3c00, rs := 0x3c00, mode := 0x0001 } : Machine.PwlLut).eval u = f16Clamp (neNorm u) lo hi := by
  rw [pwl_unit_eval]; unfold f16Clamp; simp only [ge_iff_le]
  by_cases hle : f16Ord (neNorm u) ≤ f16Ord lo
  · simp only [hle, ↓reduceIte]
  · by_cases hge : f16Ord hi ≤ f16Ord (neNorm u)
    · simp only [hle, hge, ↓reduceIte]
    · simp only [hle, hge, ↓reduceIte]
      cases hz : (neNorm u == 0x0000) with
      | true => rw [beq_iff_eq.mp hz] at hle hge ⊢; exact hf0 hle hge
      | false => rfl

private theorem pwl_upper_unbounded_eval {a outLo f0 : UInt16}
    (hf0 : ¬(f16Ord 0x0000 ≤ f16Ord a) → f0 = 0x0000) (u : UInt16) :
    ({ lo := a, hi := 0x7c00, outLo := outLo, outHi := 0x7c00, f0 := f0,
       ls := 0x3c00, rs := 0x3c00, mode := 0x0001 } : Machine.PwlLut).eval u =
    let x := neNorm u; if f16Ord x ≤ f16Ord a then outLo else x := by
  rcases neNorm_f16Ord_bounds (neNorm_idem u) with ⟨_, hHi⟩
  rw [pwl_unit_eval]; dsimp only
  by_cases hle : f16Ord (neNorm u) ≤ f16Ord a
  · simp only [hle, ↓reduceIte]
  · simp only [hle, ↓reduceIte, show f16Ord 0x7c00 = 31744 from rfl]
    by_cases hinf : 31744 ≤ f16Ord (neNorm u)
    · simp only [hinf, ↓reduceIte]; exact (neNorm_eq_posInf_of_ord (Int.le_antisymm hHi hinf)).symm
    · simp only [hinf, ↓reduceIte]
      cases hz : (neNorm u == 0x0000) with
      | true => rw [beq_iff_eq.mp hz] at hle ⊢; exact hf0 hle
      | false => rfl

/-- Equivalence between the decoded 128-byte hardware PWL LUT evaluation and the high-level
    mathematical op semantics for all 8 LUT ops and all 65,536 fp16 bit patterns. -/
theorem pwlLut_eval_eq_op {op : NeActOpDesc} {pwl : Machine.PwlLut}
    (hValid : op.Valid) (hExp : expectedPwlLut? op = some pwl) (u : UInt16) :
    pwl.eval u = op.eval u := by
  have hxN := neNorm_idem u; rcases neNorm_f16Ord_bounds hxN with ⟨hXLo, _⟩
  cases op with
  | copy | relu | generalLut _ _ _ => cases hExp
  | relu6 => cases hExp; exact pwl_clamp_eval (fun _ _ => rfl) u
  | clip lo hi => cases hExp; exact pwl_clamp_eval (fun h1 h2 => by unfold f16Clamp; simp only [ge_iff_le, h1, h2, ↓reduceIte]) u
  | abs =>
    cases hExp; unfold Machine.PwlLut.eval NeActOpDesc.eval
    simp only [beq_self_eq_true, ↓reduceIte, ge_iff_le, show f16Ord 0xfc00 = -31744 from rfl, show f16Ord 0x7c00 = 31744 from rfl]
    have hNotGe : ¬(32768 ≤ (neNorm u &&& 0x7fff).toNat) := Nat.not_le_of_gt (u16_and_7fff_toNat _ ▸ mod32k_lt _)
    have hyOrd : f16Ord (neNorm u &&& 0x7fff) = (((neNorm u &&& 0x7fff).toNat % 32768 : Nat) : Int) := by rw [f16Ord_eq_signed, ite_eq_right hNotGe]
    rcases neNorm_f16Ord_bounds (neNorm_and_7fff u) with ⟨_, hyHi⟩
    have hNotNegInf : ¬(f16Ord (neNorm u &&& 0x7fff) ≤ -31744) :=
      Int.not_le.mpr (Int.lt_of_lt_of_le (Int.neg_lt_neg (Int.ofNat_lt.mpr (Nat.zero_lt_succ _))) (hyOrd ▸ Int.natCast_nonneg _))
    simp only [hNotNegInf, ↓reduceIte]
    by_cases hinf : 31744 ≤ f16Ord (neNorm u &&& 0x7fff)
    · simp only [hinf, ↓reduceIte]; exact (neNorm_eq_posInf_of_ord (Int.le_antisymm hyHi hinf)).symm
    · simp only [hinf, ↓reduceIte]
      cases hz : (neNorm u &&& 0x7fff == 0x0000) with
      | true => exact (beq_iff_eq.mp hz).symm
      | false => simp only [Bool.false_eq_true, ↓reduceIte, u16_signBit_false hNotGe, show ((0x3c00 : UInt16) == 0x0000) = false from rfl, beq_self_eq_true]
  | sign =>
    cases hExp; unfold Machine.PwlLut.eval NeActOpDesc.eval
    simp only [show ((0x0001 : UInt16) == 0x0021) = false from rfl, Bool.false_eq_true, ↓reduceIte, ge_iff_le,
      show f16Ord 0x8001 = -1 from rfl, show f16Ord 0x0001 = 1 from rfl]
    by_cases hneg : f16Ord (neNorm u) ≤ -1
    · simp only [hneg, Int.lt_of_le_of_lt hneg (Int.negSucc_lt_zero 0), ↓reduceIte]
    · by_cases hpos : 1 ≤ f16Ord (neNorm u)
      · have hgt0 : 0 < f16Ord (neNorm u) := Int.lt_of_lt_of_le Int.zero_lt_one hpos
        simp only [hneg, hpos, Int.not_lt.mpr (Int.le_of_lt hgt0), hgt0, ↓reduceIte]
      · rw [neNorm_eq_zero_of_ord hxN (Int.le_antisymm (Int.le_of_lt_add_one (Int.lt_of_not_ge hpos)) (Int.le_of_sub_one_lt (Int.lt_of_not_ge hneg)))]; rfl
  | threshold _ | clampMax _ => cases hExp; exact pwl_upper_unbounded_eval (fun h => by simp only [h, ↓reduceIte]) u
  | thresholdedRelu _ => cases hExp; exact pwl_upper_unbounded_eval (fun _ => rfl) u
  | clampMin v =>
    cases hExp; rcases finiteNorm_ord_bounds hValid with ⟨hVLo, _⟩
    rw [pwl_unit_eval]; unfold NeActOpDesc.eval; simp only [ge_iff_le, show f16Ord 0xfc00 = -31744 from rfl]
    by_cases hneg : f16Ord (neNorm u) ≤ -31744
    · have hnot : ¬(f16Ord v ≤ f16Ord (neNorm u)) :=
        Int.not_le.mpr (Int.lt_of_le_of_lt hneg (Int.lt_of_lt_of_le (Int.neg_lt_neg (Int.ofNat_lt.mpr (Nat.lt_succ_self 31743))) hVLo))
      simp only [hneg, hnot, ↓reduceIte]; exact (neNorm_eq_negInf_of_ord (Int.le_antisymm hneg hXLo)).symm
    · by_cases hge : f16Ord v ≤ f16Ord (neNorm u)
      · simp only [hneg, hge, ↓reduceIte]
      · simp only [hneg, hge, ↓reduceIte]
        cases hz : (neNorm u == 0x0000) with
        | true => rw [beq_iff_eq.mp hz] at hge ⊢; simp only [hge, ↓reduceIte]
        | false => rfl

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
  · simp only [hk, ↓reduceIte, Nat.zero_testBit, Bool.xor_false]
  · simp only [hk, ↓reduceIte]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hsLt with h0 | h1
    · have hs0 : s = 0 := Nat.lt_one_iff.mp h0
      rw [show u.toNat / 32768 = 0 from hs0, hs0, Nat.sub_zero, Nat.zero_testBit, Bool.false_xor]
    · rw [show u.toNat / 32768 = 1 from h1, h1, Nat.sub_self, Nat.zero_testBit, Bool.xor_self]

private theorem u16_xor_8000_mod32k (u : UInt16) : (u ^^^ 0x8000).toNat % 32768 = u.toNat % 32768 := by
  rw [u16_xor_8000_toNat]
  by_cases hs : u.toNat < 32768
  · rw [ite_eq_left hs, Nat.add_mod_right]
  · rw [ite_eq_right hs, Nat.sub_eq_of_eq_add' (toNat_eq_add_mod32k (Nat.le_of_not_lt hs)), Nat.mod_eq_of_lt (mod32k_lt _)]

private theorem u16_xor_8000_signBit (u : UInt16) : (((u ^^^ 0x8000) &&& 0x8000) != 0) = !((u &&& 0x8000) != 0) := by
  by_cases hs : u.toNat < 32768
  · rw [u16_signBit_true (by rw [u16_xor_8000_toNat, ite_eq_left hs]; exact Nat.le_add_left 32768 _),
      u16_signBit_false (Nat.not_le_of_gt hs)]; rfl
  · have hge := Nat.le_of_not_lt hs
    rw [u16_signBit_false (by rw [u16_xor_8000_toNat, ite_eq_right hs, Nat.sub_eq_of_eq_add' (toNat_eq_add_mod32k hge)]; exact Nat.not_le_of_gt (mod32k_lt _)),
      u16_signBit_true hge]; rfl

private theorem neNorm_xor_8000 {w : UInt16} (hw : neNorm w = w) (hne : w ≠ 0x0000) : neNorm (w ^^^ 0x8000) = w ^^^ 0x8000 := by
  rcases (neNorm_iff_toNat w).mp hw with ⟨_, hwLe⟩
  have hwPos : 0 < w.toNat := Nat.pos_of_ne_zero fun h => hne (u16_eq_of_toNat h)
  rw [neNorm_iff_toNat, u16_xor_8000_mod32k]; refine ⟨?_, hwLe⟩; rw [u16_xor_8000_toNat]
  by_cases hs : w.toNat < 32768
  · rw [ite_eq_left hs]; exact Nat.ne_of_gt (Nat.lt_add_of_pos_left hwPos)
  · rw [ite_eq_right hs, Nat.sub_eq_of_eq_add' (toNat_eq_add_mod32k (Nat.le_of_not_lt hs))]; exact Nat.ne_of_lt (mod32k_lt _)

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
          exact hz (beq_iff_eq.mpr (mod32k_eq_zero_of_neNorm (neNorm_idem u) (by rw [mod32k_eq_div_add_mod, hexp0, h])))
        exact shiftLeft_log2_bounds hfNe (Nat.le_succ_of_le (log2_le_nine hfNe hfracLt))
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]; intro _; right; dsimp only
        exact ⟨Nat.le_add_right 1024 _, Nat.add_lt_add_left hfracLt 1024⟩

private theorem ite_wf {c : Prop} [Decidable c] {a b : ExtF16} (ha : ExtF16Wf a) (hb : ExtF16Wf b) :
    ExtF16Wf (if c then a else b) := by by_cases hc : c <;> simp only [hc, ↓reduceIte, ha, hb]

private theorem ite_snd_wf {α : Type} {c : Prop} [Decidable c] {a b : α × ExtF16}
    (ha : ExtF16Wf a.2) (hb : ExtF16Wf b.2) : ExtF16Wf (if c then a else b).2 := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte, ha, hb]

private theorem extAdd_wf {a b : ExtF16} (ha : ExtF16Wf a) (hb : ExtF16Wf b) : ExtF16Wf (extAdd a b) := by
  unfold extAdd
  have hBody : ∀ {x y : ExtF16}, ExtF16Wf x →
      ExtF16Wf (let diff := (x.exp - y.exp).toNat; if diff > 40 then x else
        let ma := x.mant <<< diff; let mb := y.mant
        if x.sign == y.sign then normRtaz x.sign (ma + mb) y.exp else if ma == mb then extZero
        else if ma > mb then normRtaz x.sign (ma - mb) y.exp else normRtaz y.sign (mb - ma) y.exp) := fun hx =>
    ite_wf hx (ite_wf (normRtaz_wf _ _ _) (ite_wf extZero_wf (ite_wf (normRtaz_wf _ _ _) (normRtaz_wf _ _ _))))
  apply ite_wf (ite_wf extZero_wf (ite_wf ha hb)); apply ite_wf hb; apply ite_wf ha; dsimp only
  by_cases h : a.exp ≥ b.exp
  · rw [ite_eq_left h]; exact hBody ha
  · rw [ite_eq_right h]; exact hBody hb

private theorem intToExt_wf (n : Int) : ExtF16Wf (intToExt n) := by
  unfold intToExt; by_cases h : n == 0 <;> simp only [h, Bool.false_eq_true, ↓reduceIte]
  · exact extZero_wf
  · exact normRtaz_wf _ _ _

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
  | true => simp only [↓reduceIte]; rfl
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
  unfold LutTable.eval
  extract_lets x sym base isNeg
  apply neNorm_lutPost
  extract_lets xp_neg lo hi outLo
  apply resSigned_wf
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
  cases h0 : (u == 0x8000) with
  | true =>
    have hu := beq_iff_eq.mp h0; subst hu
    simp only [↓reduceIte]; unfold LutTable.eval
    rw [show neNorm 0x8000 = neNorm 0x0000 from rfl,
      show f16ToExt 0x8000 = f16ToExt 0x0000 from rfl,
      show f16ToExtRaw 0x8000 = f16ToExtRaw 0x0000 from rfl]
  | false => rfl

private theorem mod32k_eq_31744_of_div31 {x : UInt16} (hle : x.toNat % 32768 ≤ 31744)
    (h31 : x.toNat % 32768 / 1024 = 31) : x.toNat % 32768 = 31744 :=
  Nat.le_antisymm hle (by rw [mod32k_eq_div_add_mod, h31]; exact Nat.le_add_right _ _)

private theorem extToF16_f16ToExt (u : UInt16) : extToF16 (f16ToExt u) = neNorm u := by
  unfold f16ToExt; dsimp only; have hxN := neNorm_idem u; generalize neNorm u = x at hxN ⊢
  rcases (neNorm_iff_toNat x).mp hxN with ⟨_, hxLe⟩
  by_cases hz : (x == 0) = true
  · simp only [hz, ↓reduceIte]; exact (beq_iff_eq.mp hz).symm
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    have hExpEq := u16_expRaw_toNat x; have hFracEq := u16_and_3ff_toNat x
    by_cases h31 : ((x >>> 10) &&& 0x1f).toNat == 31
    · simp only [h31, ↓reduceIte, extToF16, extInf]
      have hm31 := mod32k_eq_31744_of_div31 hxLe (hExpEq ▸ beq_iff_eq.mp h31)
      apply u16_eq_of_toNat
      by_cases hs : 32768 ≤ x.toNat
      · rw [u16_signBit_true hs, ite_eq_left rfl, u16_toNat_eq_of_sign_mag hm31, ite_eq_left hs]; rfl
      · rw [u16_signBit_false hs, ite_eq_right Bool.false_ne_true, u16_toNat_eq_of_sign_mag hm31, ite_eq_right hs]; rfl
    · simp only [h31, Bool.false_eq_true, ↓reduceIte]
      have heLt31 : (x.toNat % 32768) / 1024 < 31 :=
        Nat.lt_of_le_of_ne (Nat.div_le_div_right hxLe) (hExpEq ▸ fun hEq => h31 (beq_iff_eq.mpr hEq))
      have hbodyRebuild : ((if ((x &&& 0x8000) != 0) then (0x8000 : UInt16) else 0x0000) ||| (x.toNat % 32768).toUInt16) = x := by
        apply u16_eq_of_toNat; rw [u16_signBit_or_toNat _ (mod32k_lt _)]
        by_cases hs : 32768 ≤ x.toNat
        · rw [u16_signBit_true hs, ite_eq_left rfl, ← toNat_eq_add_mod32k hs]
        · rw [u16_signBit_false hs, ite_eq_right Bool.false_ne_true, Nat.zero_add, Nat.mod_eq_of_lt (Nat.lt_of_not_ge hs)]
      by_cases h0 : ((x >>> 10) &&& 0x1f).toNat == 0
      · simp only [h0, ↓reduceIte]
        have hfEq : (x &&& 0x3ff).toNat = x.toNat % 32768 := by
          have hexp0 : (x.toNat % 32768) / 1024 = 0 := hExpEq ▸ beq_iff_eq.mp h0
          rw [hFracEq, mod32k_eq_div_add_mod, hexp0, Nat.mul_zero, Nat.zero_add]
        have hfLt : (x &&& 0x3ff).toNat < 1024 := hFracEq ▸ mod1024_lt _
        have hfNe : (x &&& 0x3ff).toNat ≠ 0 := fun h => hz (beq_iff_eq.mpr (mod32k_eq_zero_of_neNorm hxN (hfEq ▸ h)))
        have hmsbLe := log2_le_nine hfNe hfLt
        generalize hfDef : (x &&& 0x3ff).toNat = f at hfEq hfLt hfNe hmsbLe ⊢
        generalize hshDef : 10 - Nat.log2 f = sh
        have hshPos : 1 ≤ sh := hshDef ▸ Nat.le_sub_of_add_le' (Nat.succ_le_succ hmsbLe)
        have hmNe : f <<< sh ≠ 0 := by rw [Nat.shiftLeft_eq]; exact Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero hfNe) (Nat.two_pow_pos sh))
        have hqEq : ((f <<< sh) + 1 <<< (sh - 1)) >>> sh = f := by
          rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_eq_div_pow, Nat.mul_comm f (2 ^ sh),
            Nat.mul_add_div (Nat.two_pow_pos sh), Nat.div_eq_of_lt (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.sub_lt hshPos Nat.zero_lt_one)), Nat.add_zero]
        have hNotGe1 : ¬((-24 : Int) - (sh : Int) + 25 ≥ 1) := by
          rw [show (-24 : Int) - (sh : Int) + 25 = 1 - (sh : Int) by rw [Int.sub_eq_add_neg, Int.add_right_comm]; rfl]
          exact Int.not_le.mpr (Int.sub_lt_self 1 (Int.ofNat_lt.mpr hshPos))
        have hNotGe31 : ¬((-24 : Int) - (sh : Int) + 25 ≥ 31) := fun h => hNotGe1 (Int.le_trans (Int.ofNat_le.mpr (Nat.le_of_ble_eq_true rfl)) h)
        have hSubSh : (-24 - (-24 - (sh : Int))).toNat = sh := by
          rw [Int.sub_eq_add_neg, Int.neg_sub, Int.sub_eq_add_neg, Int.add_comm (sh : Int), ← Int.add_assoc, Int.add_right_neg, Int.zero_add]; rfl
        have hNotGt12 : ¬(sh > 12) := Nat.not_lt.mpr (Nat.le_trans (hshDef ▸ Nat.sub_le 10 _) (Nat.le_of_ble_eq_true rfl))
        unfold extToF16; dsimp only
        simp only [Bool.false_eq_true, beq_eq_false_iff_ne.mpr hmNe, hNotGe31, hNotGe1, hSubSh, hNotGt12, hqEq,
          beq_eq_false_iff_ne.mpr hfNe, Nat.not_le.mpr hfLt, ↓reduceIte]
        rw [hfEq]; exact hbodyRebuild
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        have heGe1 : 1 ≤ ((x >>> 10) &&& 0x1f).toNat := Nat.pos_of_ne_zero fun hEq => h0 (beq_iff_eq.mpr hEq)
        have heLt31' : ((x >>> 10) &&& 0x1f).toNat < 31 := hExpEq.symm ▸ heLt31
        unfold extToF16; dsimp only; rw [Int.sub_add_cancel]
        have h1024Ne0 : (1024 + (x &&& 0x3ff).toNat == 0) = false :=
          beq_eq_false_iff_ne.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1023) (Nat.le_add_right _ _)))
        simp only [Bool.false_eq_true, ↓reduceIte, ge_iff_le, h1024Ne0,
          show ¬((31 : Int) ≤ ((x >>> 10) &&& 0x1f).toNat) from Int.not_le.mpr (Int.ofNat_lt.mpr heLt31'),
          show (1 : Int) ≤ ((x >>> 10) &&& 0x1f).toNat from Int.ofNat_le.mpr heGe1, Int.toNat_natCast, Nat.add_sub_cancel_left]
        rw [UInt16.or_assoc, u16_shl10_or (Nat.lt_succ_of_lt heLt31') (hFracEq ▸ mod1024_lt _),
          show 2 ^ 10 * ((x >>> 10) &&& 0x1f).toNat + (x &&& 0x3ff).toNat = x.toNat % 32768 by
            rw [hExpEq, hFracEq]; exact (mod32k_eq_div_add_mod x.toNat).symm]
        exact hbodyRebuild

private theorem f16ToExt_sign_eq {x y : UInt16}
    (hxN : neNorm x = x) (hyN : neNorm y = y) (hx0 : x ≠ 0x0000) (hy0 : y ≠ 0x0000)
    (hMag : x.toNat % 32768 = y.toNat % 32768) :
    f16ToExt y = { f16ToExt x with sign := ((y &&& 0x8000) != 0) } := by
  have hExp : ((y >>> 10) &&& 0x1f).toNat = ((x >>> 10) &&& 0x1f).toNat := by
    rw [u16_expRaw_toNat, u16_expRaw_toNat, hMag]
  have hFrac : (y &&& 0x3ff).toNat = (x &&& 0x3ff).toNat := by
    rw [u16_and_3ff_toNat, u16_and_3ff_toNat, mod1024_eq_mod32k_mod1024 y.toNat,
      mod1024_eq_mod32k_mod1024 x.toNat, hMag]
  unfold f16ToExt; rw [hxN, hyN]
  simp only [beq_eq_false_iff_ne.mpr hx0, beq_eq_false_iff_ne.mpr hy0, hExp, hFrac,
    Bool.false_eq_true, ↓reduceIte]
  cases (((x >>> 10) &&& 0x1f).toNat == 31) with
  | true => rfl
  | false => cases (((x >>> 10) &&& 0x1f).toNat == 0) <;> rfl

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
    have hF : f16ToExt u = f16ToExt (neNorm u) := by unfold f16ToExt; rw [hxN]
    rw [hF, f16ToExt_sign_eq hxN hyN hz hne0 hMag, u16_signBit_false (Nat.not_le_of_gt hlt)]; rfl

private theorem f16ToExt_fields {x : UInt16} (hxN : neNorm x = x) :
    extIsZero (f16ToExt x) = (x.toNat % 32768 == 0) ∧
    (f16ToExt x).isInf = (x.toNat % 32768 == 31744) ∧
    (f16ToExt x).sign = ((x &&& 0x8000) != 0) := by
  rcases (neNorm_iff_toNat x).mp hxN with ⟨_, hle⟩
  unfold f16ToExt extIsZero; rw [hxN]
  by_cases hz : x == 0
  · have hx0 := beq_iff_eq.mp hz; subst hx0; exact ⟨rfl, rfl, rfl⟩
  · simp only [hz, Bool.false_eq_true, ↓reduceIte, u16_expRaw_toNat]
    have hmNe0 : x.toNat % 32768 ≠ 0 := fun h => hz (beq_iff_eq.mpr (mod32k_eq_zero_of_neNorm hxN h))
    by_cases h31 : x.toNat % 32768 / 1024 == 31
    · have hm31 := mod32k_eq_31744_of_div31 hle (beq_iff_eq.mp h31)
      simp only [h31, ↓reduceIte, extInf, beq_eq_false_iff_ne.mpr hmNe0, beq_iff_eq.mpr hm31]
      exact ⟨rfl, trivial, trivial⟩
    · simp only [h31, Bool.false_eq_true, ↓reduceIte]
      have hmNe31 : x.toNat % 32768 ≠ 31744 := fun heq => h31 (by rw [heq]; rfl)
      by_cases h0 : x.toNat % 32768 / 1024 == 0
      · simp only [h0, ↓reduceIte]
        have hfPos : 0 < (x &&& 0x3ff).toNat := Nat.pos_of_ne_zero fun h => by
          rw [u16_and_3ff_toNat] at h
          exact hmNe0 (by rw [mod32k_eq_div_add_mod, beq_iff_eq.mp h0, h])
        have hmNe : (x &&& 0x3ff).toNat <<< (10 - Nat.log2 (x &&& 0x3ff).toNat) ≠ 0 := by
          rw [Nat.shiftLeft_eq]; exact Nat.ne_of_gt (Nat.mul_pos hfPos (Nat.two_pow_pos _))
        exact ⟨by simp only [Bool.not_false, Bool.true_and, beq_eq_false_iff_ne.mpr hmNe,
            beq_eq_false_iff_ne.mpr hmNe0], (beq_eq_false_iff_ne.mpr hmNe31).symm, trivial⟩
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        have h1024Ne0 : (1024 + (x &&& 0x3ff).toNat == 0) = false :=
          beq_eq_false_iff_ne.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1023) (Nat.le_add_right _ _)))
        exact ⟨by simp only [Bool.not_false, Bool.true_and, h1024Ne0, beq_eq_false_iff_ne.mpr hmNe0],
          (beq_eq_false_iff_ne.mpr hmNe31).symm, trivial⟩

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
      exact Nat.le_trans (Nat.le_mul_of_pos_right 1024 (Nat.pos_of_ne_zero fun hEq => h0 (beq_iff_eq.mpr hEq))) (Nat.le_add_right _ _)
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
  · exact hOf.symm
  · simp only [↓reduceIte]
    by_cases h1 : p < q
    · rw [Nat.compare_eq_lt.mpr h1, Int.compare_eq_gt.mpr (Int.neg_lt_neg (Int.ofNat_lt.mpr h1))]; rfl
    · by_cases h2 : p = q
      · rw [h2, Nat.compare_eq_eq.mpr rfl, Int.compare_eq_eq.mpr rfl]; rfl
      · have hgt := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (Ne.symm h2)
        rw [Nat.compare_eq_gt.mpr hgt, Int.compare_eq_lt.mpr (Int.neg_lt_neg (Int.ofNat_lt.mpr hgt))]; rfl

private theorem extCmp_f16ToExt (a b : UInt16) :
    extCmp (f16ToExt a) (f16ToExt b) = compare (f16Ord (neNorm a)) (f16Ord (neNorm b)) := by
  have hFa : f16ToExt a = f16ToExt (neNorm a) := by unfold f16ToExt; rw [neNorm_idem]
  have hFb : f16ToExt b = f16ToExt (neNorm b) := by unfold f16ToExt; rw [neNorm_idem]
  rw [hFa, hFb]
  have haN := neNorm_idem a; have hbN := neNorm_idem b
  generalize neNorm a = x at haN ⊢; generalize neNorm b = y at hbN ⊢
  rcases (neNorm_iff_toNat x).mp haN with ⟨_, hxLe⟩; rcases (neNorm_iff_toNat y).mp hbN with ⟨_, hyLe⟩
  rcases f16ToExt_fields haN with ⟨hAz, hAi, hAs⟩; rcases f16ToExt_fields hbN with ⟨hBz, hBi, hBs⟩
  rw [f16Ord_eq_signed, f16Ord_eq_signed]; unfold extCmp; simp only [hAz, hBz, hAi, hBi, hAs, hBs]
  by_cases hmx0 : x.toNat % 32768 = 0
  · have hsx : ¬(32768 ≤ x.toNat) := by rw [mod32k_eq_zero_of_neNorm haN hmx0]; exact Nat.not_le_of_gt (Nat.zero_lt_succ _)
    by_cases hmy0 : y.toNat % 32768 = 0
    · simp only [hmx0, hmy0, hsx, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      by_cases hsy : 32768 ≤ y.toNat <;> simp only [hsy, ↓reduceIte] <;> rfl
    · have hmyPos : (0 : Int) < (y.toNat % 32768 : Nat) := Int.ofNat_lt.mpr (Nat.pos_of_ne_zero hmy0)
      by_cases hsy : 32768 ≤ y.toNat
      · simp only [hmx0, beq_self_eq_true, beq_eq_false_iff_ne.mpr hmy0, u16_signBit_true hsy, hsy, hsx, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact (Int.compare_eq_gt.mpr (Int.neg_lt_neg hmyPos)).symm
      · simp only [hmx0, beq_self_eq_true, beq_eq_false_iff_ne.mpr hmy0, u16_signBit_false hsy, hsy, hsx, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact (Int.compare_eq_lt.mpr hmyPos).symm
  · have hmxPos : (0 : Int) < (x.toNat % 32768 : Nat) := Int.ofNat_lt.mpr (Nat.pos_of_ne_zero hmx0)
    by_cases hmy0 : y.toNat % 32768 = 0
    · have hsy : ¬(32768 ≤ y.toNat) := by rw [mod32k_eq_zero_of_neNorm hbN hmy0]; exact Nat.not_le_of_gt (Nat.zero_lt_succ _)
      by_cases hsx : 32768 ≤ x.toNat
      · simp only [hmy0, beq_self_eq_true, beq_eq_false_iff_ne.mpr hmx0, u16_signBit_true hsx, hsx, hsy, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact (Int.compare_eq_lt.mpr (Int.neg_lt_neg hmxPos)).symm
      · simp only [hmy0, beq_self_eq_true, beq_eq_false_iff_ne.mpr hmx0, u16_signBit_false hsx, hsx, hsy, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact (Int.compare_eq_gt.mpr hmxPos).symm
    · have hmyPos : (0 : Int) < (y.toNat % 32768 : Nat) := Int.ofNat_lt.mpr (Nat.pos_of_ne_zero hmy0)
      have hMagCmp :
          (if (x.toNat % 32768 == 31744 && y.toNat % 32768 == 31744) = true then Ordering.eq
           else if (x.toNat % 32768 == 31744) = true then Ordering.gt
           else if (y.toNat % 32768 == 31744) = true then Ordering.lt
           else match compare (f16ToExt x).exp (f16ToExt y).exp with | .eq => compare (f16ToExt x).mant (f16ToExt y).mant | o => o) =
          compare (x.toNat % 32768) (y.toNat % 32768) := by
        by_cases hxi : x.toNat % 32768 = 31744
        · by_cases hyi : y.toNat % 32768 = 31744
          · simp only [hxi, hyi, beq_self_eq_true, Bool.and_self, ↓reduceIte, Nat.compare_eq_eq.mpr rfl]
          · simp only [hxi, beq_self_eq_true, beq_eq_false_iff_ne.mpr hyi, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.compare_eq_gt.mpr (Nat.lt_of_le_of_ne hyLe hyi)]
        · by_cases hyi : y.toNat % 32768 = 31744
          · simp only [hyi, beq_self_eq_true, beq_eq_false_iff_ne.mpr hxi, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.compare_eq_lt.mpr (Nat.lt_of_le_of_ne hxLe hxi)]
          · simp only [beq_eq_false_iff_ne.mpr hxi, beq_eq_false_iff_ne.mpr hyi, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            exact extMag_cmp_eq haN hbN (Nat.pos_of_ne_zero hmx0) (Nat.lt_of_le_of_ne hxLe hxi) (Nat.pos_of_ne_zero hmy0) (Nat.lt_of_le_of_ne hyLe hyi)
      by_cases hsx : 32768 ≤ x.toNat
      · by_cases hsy : 32768 ≤ y.toNat
        · have hOrd : compare (-((x.toNat % 32768 : Nat) : Int)) (-((y.toNat % 32768 : Nat) : Int)) = (compare (x.toNat % 32768) (y.toNat % 32768)).swap := (signed_compare_eq true _ _).symm
          simp only [beq_eq_false_iff_ne.mpr hmx0, beq_eq_false_iff_ne.mpr hmy0, u16_signBit_true hsx, u16_signBit_true hsy, hsx, hsy, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hOrd]
          exact congrArg Ordering.swap hMagCmp
        · simp only [beq_eq_false_iff_ne.mpr hmx0, beq_eq_false_iff_ne.mpr hmy0, u16_signBit_true hsx, u16_signBit_false hsy, hsx, hsy, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact (Int.compare_eq_lt.mpr (Int.lt_trans (Int.neg_lt_neg hmxPos) hmyPos)).symm
      · by_cases hsy : 32768 ≤ y.toNat
        · simp only [beq_eq_false_iff_ne.mpr hmx0, beq_eq_false_iff_ne.mpr hmy0, u16_signBit_false hsx, u16_signBit_true hsy, hsx, hsy, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact (Int.compare_eq_gt.mpr (Int.lt_trans (Int.neg_lt_neg hmyPos) hmxPos)).symm
        · have hOrd : compare ((x.toNat % 32768 : Nat) : Int) ((y.toNat % 32768 : Nat) : Int) = compare (x.toNat % 32768) (y.toNat % 32768) := (signed_compare_eq false _ _).symm
          simp only [beq_eq_false_iff_ne.mpr hmx0, beq_eq_false_iff_ne.mpr hmy0, u16_signBit_false hsx, u16_signBit_false hsy, hsx, hsy, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hOrd]
          exact hMagCmp

private theorem extAdd_zero_right {a : ExtF16} (ha : a = extZero ∨ (a.isInf = false ∧ a.mant ≠ 0)) :
    extAdd a extZero = a := by
  rcases ha with rfl | ⟨hinf, hm⟩
  · rfl
  · unfold extAdd extZero
    simp only [hinf, Bool.or_self, Bool.false_eq_true, ↓reduceIte, beq_eq_false_iff_ne.mpr hm, beq_self_eq_true]

private theorem extMul_unit_left (s : Bool) {y : ExtF16} (hwf : ExtF16Wf y)
    (hNotInf : y.isInf = false) (hmNe : y.mant ≠ 0) :
    extMul { sign := s, isInf := false, mant := 1024, exp := -10 } y =
      { y with sign := s != y.sign } := by
  cases y with | mk sy i m e =>
  dsimp only at hNotInf hmNe; subst hNotInf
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
    show (1024 == 0) = false from rfl, beq_eq_false_iff_ne.mpr hmNe, Bool.or_self,
    beq_eq_false_iff_ne.mpr hmMulNe, hmsb,
    show ¬(20 ≤ 10) from Nat.not_le.mpr (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)),
    hq, Nat.not_le.mpr hmB.2, ExtF16.mk.injEq, true_and]
  rw [show ((20 - 10 : Nat) : Int) = 10 from rfl, Int.add_right_comm (-10 : Int) e 10]; exact Int.zero_add e

private theorem extToF16_neg_f16ToExt {x : UInt16} (hxN : neNorm x = x) (hx0 : x ≠ 0x0000) :
    extToF16 { f16ToExt x with sign := !(f16ToExt x).sign } = x ^^^ 0x8000 := by
  have hXorN := neNorm_xor_8000 hxN hx0
  have hXor0 : x ^^^ 0x8000 ≠ 0x0000 := fun heq =>
    hx0 (mod32k_eq_zero_of_neNorm hxN ((u16_xor_8000_mod32k x).symm.trans (by rw [heq]; rfl)))
  have hSign : (((x ^^^ 0x8000) &&& 0x8000) != 0) = !(f16ToExt x).sign := by
    rw [(f16ToExt_fields hxN).2.2, u16_xor_8000_signBit]
  rw [← hSign, ← f16ToExt_sign_eq hxN hXorN hx0 hXor0 (u16_xor_8000_mod32k x).symm, extToF16_f16ToExt, hXorN]

private theorem lutTable_eval_preScale_one_none (t : LutTable) (u : UInt16) (fromConv : Bool) :
    t.eval 0x3c00 none u fromConv = t.eval 0x3c00 none u true := by
  cases fromConv
  · unfold LutTable.eval
    have hL : (if false = true then
        have x0 := f16ToExt (neNorm u); if (0x3c00 : UInt16) == 0x3c00 then x0 else clampExt (extMul x0 (f16ToExt 0x3c00))
      else if (0x3c00 : UInt16) == 0x3c00 then f16ToExt u else clampExt (extMul (f16ToExtRaw u) (f16ToExtRaw 0x3c00))) =
      (if true = true then
        have x0 := f16ToExt (neNorm u); if (0x3c00 : UInt16) == 0x3c00 then x0 else clampExt (extMul x0 (f16ToExt 0x3c00))
      else if (0x3c00 : UInt16) == 0x3c00 then f16ToExt u else clampExt (extMul (f16ToExtRaw u) (f16ToExtRaw 0x3c00))) := by
      simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]; unfold f16ToExt; rw [neNorm_idem]
    rw [hL]
  · rfl

private theorem eval_pwl_slope {x slope : UInt16}
    (hxN : neNorm x = x) (h1 : 1 ≤ x.toNat % 32768) (h2 : x.toNat % 32768 < 31744)
    (hSlope : slope = 0x0000 ∨ slope = 0x3c00 ∨ slope = 0xbc00) :
    extToF16 (extAdd (extMul (f16ToExt slope) (f16ToExt x)) (f16ToExt 0)) =
      if slope == 0x0000 then 0x0000 else if slope == 0x3c00 then x else x ^^^ 0x8000 := by
  rcases f16ToExt_fields hxN with ⟨hZ, hI, _⟩
  have hI' : (f16ToExt x).isInf = false := by rw [hI, beq_eq_false_iff_ne.mpr (Nat.ne_of_lt h2)]
  have hM : (f16ToExt x).mant ≠ 0 := by
    have hZ' : extIsZero (f16ToExt x) = false := by rw [hZ, beq_eq_false_iff_ne.mpr (Nat.ne_of_gt h1)]
    unfold extIsZero at hZ'; rw [hI'] at hZ'; exact beq_eq_false_iff_ne.mp hZ'
  have hx0 : x ≠ 0x0000 := fun h => Nat.not_lt_zero 0 (by rw [h] at h1; exact h1)
  rw [show f16ToExt 0 = extZero from rfl]
  rcases hSlope with rfl | rfl | rfl
  · rw [show f16ToExt 0x0000 = extZero from rfl]
    have hMul0 : extMul extZero (f16ToExt x) = extZero := by
      unfold extMul extZero; simp only [hI', Bool.false_or, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_or]
    rw [hMul0]; rfl
  · have hmul : extMul (f16ToExt 0x3c00) (f16ToExt x) = f16ToExt x := by
      have h := extMul_unit_left false (f16ToExt_wf x) hI' hM
      rw [Bool.false_bne] at h; exact h
    rw [hmul, extAdd_zero_right (Or.inr ⟨hI', hM⟩), extToF16_f16ToExt, hxN]; rfl
  · have hmul : extMul (f16ToExt 0xbc00) (f16ToExt x) = { f16ToExt x with sign := !(f16ToExt x).sign } := by
      have h := extMul_unit_left true (f16ToExt_wf x) hI' hM
      rw [Bool.true_bne] at h; exact h
    rw [hmul, extAdd_zero_right (a := { f16ToExt x with sign := !(f16ToExt x).sign }) (Or.inr ⟨hI', hM⟩),
      extToF16_neg_f16ToExt hxN hx0]; rfl

private theorem int_compare_ne_gt_true {a b : Int} (h : a ≤ b) : (compare a b != .gt) = true := by
  rcases Int.le_iff_lt_or_eq.mp h with hlt | heq
  · rw [Int.compare_eq_lt.mpr hlt]; rfl
  · rw [Int.compare_eq_eq.mpr heq]; rfl
private theorem int_compare_ne_gt_false {a b : Int} (h : ¬(a ≤ b)) : (compare a b != .gt) = false := by
  rw [Int.compare_eq_gt.mpr (Int.lt_of_not_ge h)]; rfl
private theorem int_compare_ne_lt_true {a b : Int} (h : b ≤ a) : (compare a b != .lt) = true := by
  rcases Int.le_iff_lt_or_eq.mp h with hlt | heq
  · rw [Int.compare_eq_gt.mpr hlt]; rfl
  · rw [Int.compare_eq_eq.mpr heq.symm]; rfl
private theorem int_compare_ne_lt_false {a b : Int} (h : ¬(b ≤ a)) : (compare a b != .lt) = false := by
  rw [Int.compare_eq_lt.mpr (Int.lt_of_not_ge h)]; rfl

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
  rw [extCmp_f16ToExt, extCmp_f16ToExt, hxNorm, hLo, hHi]
  by_cases hle : f16Ord x ≤ f16Ord p.lo
  · simp only [int_compare_ne_gt_true hle, hle, ↓reduceIte, extToF16_f16ToExt, hOutLo]
  · simp only [int_compare_ne_gt_false hle, hle, Bool.false_eq_true, ↓reduceIte, ge_iff_le]
    by_cases hge : f16Ord p.hi ≤ f16Ord x
    · simp only [int_compare_ne_lt_true hge, hge, ↓reduceIte, extToF16_f16ToExt, hOutHi]
    · simp only [int_compare_ne_lt_false hge, hge, Bool.false_eq_true, ↓reduceIte]
      rcases neNorm_f16Ord_bounds hLo with ⟨hLoB, _⟩
      rcases neNorm_f16Ord_bounds hHi with ⟨_, hHiB⟩
      rcases (neNorm_iff_toNat x).mp hxNorm with ⟨_, hxLe⟩
      rcases f16ToExt_fields hxNorm with ⟨hZ, hI, hS⟩
      by_cases hx0 : x = 0x0000
      · rw [hx0]
        have hf0Get : (Array.replicate 33 p.f0).getD 0 0 = p.f0 := array_replicate_getD 33 p.f0 0
        simp only [show f16ToExt 0x0000 = extZero from rfl, extZero, Bool.not_false,
          beq_self_eq_true, Bool.and_self, ↓reduceIte, hf0Get, extToF16_f16ToExt, hF0]
      · have hxPos : x.toNat % 32768 ≠ 0 := fun h => hx0 (mod32k_eq_zero_of_neNorm hxNorm h)
        have hxNotInf : x.toNat % 32768 ≠ 31744 := fun h => by
          have hxOrd := f16Ord_eq_signed x; rw [h] at hxOrd
          by_cases hs : 32768 ≤ x.toNat
          · rw [ite_eq_left hs] at hxOrd; exact hle (hxOrd.symm ▸ hLoB)
          · rw [ite_eq_right hs] at hxOrd; exact hge (hxOrd.symm ▸ hHiB)
        have hI' : (f16ToExt x).isInf = false := by rw [hI, beq_eq_false_iff_ne.mpr hxNotInf]
        have hM : (f16ToExt x).mant ≠ 0 := by
          have hZ' : extIsZero (f16ToExt x) = false := by rw [hZ, beq_eq_false_iff_ne.mpr hxPos]
          unfold extIsZero at hZ'; rw [hI'] at hZ'; exact beq_eq_false_iff_ne.mp hZ'
        simp only [hI', hS, beq_eq_false_iff_ne.mpr hx0, beq_eq_false_iff_ne.mpr hM, bne_iff_ne.mpr hM,
          Bool.and_false, Bool.false_or, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        have hm1 : 1 ≤ x.toNat % 32768 := Nat.pos_of_ne_zero hxPos
        have hm2 : x.toNat % 32768 < 31744 := Nat.lt_of_le_of_ne hxLe hxNotInf
        cases ((x &&& 0x8000) != 0) with
        | true => exact eval_pwl_slope hxNorm hm1 hm2 hLs
        | false => exact eval_pwl_slope hxNorm hm1 hm2 (hRs.imp id Or.inl)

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
  | copy | relu | generalLut _ _ _ => cases hExp
  | relu6 => cases hExp; exact ⟨Or.inl rfl, rfl, rfl, rfl, rfl, rfl, Or.inr (Or.inl rfl), Or.inr rfl⟩
  | clip lo hi =>
    cases hExp
    have hlo := neNorm_of_isFiniteNormF16 hValid.1; have hhi := neNorm_of_isFiniteNormF16 hValid.2.1
    exact ⟨Or.inl rfl, hlo, hhi, hlo, hhi, neNorm_ite hlo (neNorm_ite hhi rfl), Or.inr (Or.inl rfl), Or.inr rfl⟩
  | abs => cases hExp; exact ⟨Or.inr rfl, rfl, rfl, rfl, rfl, rfl, Or.inr (Or.inr rfl), Or.inr rfl⟩
  | sign => cases hExp; exact ⟨Or.inl rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inl rfl⟩
  | threshold a | clampMax a =>
    cases hExp; dsimp only; have ha := neNorm_of_isFiniteNormF16 hValid
    exact ⟨Or.inl rfl, ha, rfl, ha, rfl, neNorm_ite ha rfl, Or.inr (Or.inl rfl), Or.inr rfl⟩
  | thresholdedRelu a =>
    cases hExp; dsimp only; exact ⟨Or.inl rfl, rfl, rfl, neNorm_of_isFiniteNormF16 hValid, rfl, rfl, Or.inr (Or.inl rfl), Or.inr rfl⟩
  | clampMin v =>
    cases hExp; dsimp only; have hv := neNorm_of_isFiniteNormF16 hValid
    exact ⟨Or.inl rfl, rfl, hv, rfl, hv, neNorm_ite hv rfl, Or.inr (Or.inl rfl), Or.inr rfl⟩

private theorem lutTable_eval_eq_op_pwl {op : NeActOpDesc} {tbl : Machine.LutTable}
    {preScale : UInt16} {shift? : Option UInt16} (hValid : op.Valid)
    (hMap : (expectedPwlLut? op).map (fun pwl => (pwlToLutTable pwl, (0x3c00 : UInt16), (none : Option UInt16))) =
      some (tbl, preScale, shift?)) (u : UInt16) (fromConv : Bool) :
    tbl.eval preScale (if fromConv then none else shift?) u fromConv = op.eval u := by
  cases hp : expectedPwlLut? op with
  | none => rw [hp] at hMap; cases hMap
  | some pwl =>
    rw [hp] at hMap; cases hMap
    rcases expectedPwlLut_props hValid hp with ⟨hM, hOL, hOH, hL, hH, hF0, hLs, hRs⟩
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
  | generalLut _ _ _ => simp only [expectedLutConfig?] at hExp; cases hExp; rfl
  | copy | relu => simp only [expectedLutConfig?, expectedPwlLut?] at hExp; cases hExp
  | relu6 | clip _ _ | abs | sign | threshold _ | thresholdedRelu _ | clampMax _ | clampMin _ =>
    exact lutTable_eval_eq_op_pwl hValid hExp u false

/-- General LUT evaluation soundness for fused `neConv + LUT` (`inputShift? = none`,
    `fromConv := true`): agrees bit-for-bit with `NeActOpDesc.evalPostConv` for every `u : UInt16`. -/
theorem lutTable_eval_eq_opPostConv {op : NeActOpDesc} {tbl : Machine.LutTable}
    {preScale : UInt16} {shift? : Option UInt16}
    (hValid : op.Valid) (hExp : expectedLutConfig? op = some (tbl, preScale, shift?)) (u : UInt16) :
    tbl.eval preScale none u true = op.evalPostConv u := by
  cases op with
  | generalLut _ _ _ => cases hExp; rfl
  | copy | relu => cases hExp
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

private theorem validateSingleNeActHwx_sound_desc
    (aneIn : AneProgram) (hwx : ByteArray) (info : HwxInfo)
    (desc : SingleNeActAneDesc) (hValid : desc.Valid)
    (hDesc : extractSingleNeActAne? aneIn = some desc)
    (hVal : validateSingleNeActHwx aneIn hwx info = .ok ())
    (x : Tensor UInt16 desc.dims) :
    ∃ y, Machine.runNeAct hwx info #[surfaceOf desc.dims x] = .ok #[y] ∧
      ∀ (ch : Fin desc.dims.c) (r : Fin desc.dims.h) (col : Fin desc.dims.w),
        elem desc.dims y ch r col = some (desc.op.eval (x ch r col)) := by
  unfold validateSingleNeActHwx at hVal; rw [hDesc] at hVal; dsimp only at hVal
  apply ebind2 hVal; clear hVal; intro text tasks hSlice hDecode hVal
  apply ebind_some hVal; clear hVal; intro task hT0 hVal
  apply ebind_eq hVal; clear hVal; intro hTsz hVal
  apply ebind_g hVal; clear hVal; intro hNodupB hVal
  apply ebind_g hVal; clear hVal; intro hCls' hVal
  have hCls : (classifyTask task != .neAct) = false := by dsimp only [bne]; rw [hCls']; rfl
  apply ebind2 hVal; clear hVal; intro dwW pgi hDwReg hDwDec hVal
  apply ebind_eq hVal; clear hVal; intro hPgi hVal
  apply ebind3 hVal; clear hVal; intro ncW kind wide hNcReg hKindDec hWideDec hVal
  apply ebind_and hVal; clear hVal; intro hKindB hWideB hVal
  have hKind := beq_iff_eq.mp hKindB; have hWide := beq_iff_eq.mp hWideB
  apply ebind2 hVal; clear hVal; intro ntW ocg hNtReg hOcgDec hVal
  apply ebind_eq hVal; clear hVal; intro hOcg hVal
  apply ebind2 hVal; clear hVal; intro opW noSh hOpReg hNoShDec hVal
  apply ebind2 hVal; clear hVal; intro relu lut hReluDec hLutDec hVal
  apply ebind2 hVal; clear hVal; intro scW scV hScReg hScDec hVal
  unfold Machine.runNeAct
  simp only [hSlice, hDecode, hT0, hTsz, hNodupB, hCls, hDwReg, hDwDec, hPgi, hNcReg, hKindDec,
    hWideDec, hKind, hWide, hNtReg, hOcgDec, hOcg, hOpReg, hNoShDec, hReluDec, hLutDec,
    hScReg, hScDec, bne_self_eq_false, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]
  clear hDesc hSlice hDecode hT0 hTsz hNodupB hCls hCls' hDwReg hDwDec hPgi hNcReg hKindDec hWideDec
    hKind hKindB hWide hWideB hNtReg hOcgDec hOcg hOpReg hNoShDec hReluDec hLutDec hScReg hScDec
    text tasks dwW pgi ncW kind wide ntW ocg opW scW
  cases hExp : expectedLutConfig? desc.op with
  | none =>
    rw [hExp] at hVal; dsimp only at hVal
    apply ebind_and hVal; clear hVal; intro h12 hReluEq hVal
    have hNoSh : noSh = 1 := by cases h1 : (noSh == 1) with | false => rw [h1] at h12; cases h12 | true => exact beq_iff_eq.mp h1
    have hLut0 : lut = 0 := by rw [beq_iff_eq.mpr hNoSh] at h12; exact beq_iff_eq.mp h12
    have hReluEq := beq_iff_eq.mp hReluEq
    apply ebind_eq hVal; clear hVal; intro hSc hOne
    cases hop : desc.op with
    | copy | relu =>
      rw [hop] at hReluEq; dsimp only at hReluEq
      rcases validateOneSrc_sound info task.writes Machine.neActRegs desc.dims hOne _ x with ⟨y, hyRun, hyElem⟩
      refine ⟨y, ?_, hyElem⟩
      simp only [hNoSh, hLut0, hReluEq, hSc, beq_self_eq_true, bne_self_eq_false,
        show ((0 : UInt32) == 1) = false from rfl, show ((1 : UInt32) == 0) = false from rfl,
        Bool.false_eq_true, ↓reduceIte]
      exact hyRun
    | relu6 | clip _ _ | abs | sign | threshold _ | thresholdedRelu _ | clampMax _ | clampMin _
    | generalLut _ _ _ => rw [hop] at hExp; cases hExp
  | some cfg =>
    rcases cfg with ⟨expTbl, expPreScale, expShift?⟩
    rw [hExp] at hVal; dsimp only at hVal
    apply ebind_and hVal; clear hVal; intro hLut1 hRelu0 hVal
    have hLut1 := beq_iff_eq.mp hLut1; have hRelu0 := beq_iff_eq.mp hRelu0
    apply ebind_and hVal; clear hVal; intro hSc1 hSc2 hVal; have hSc1 := beq_iff_eq.mp hSc1
    apply ebind hVal; clear hVal; intro tbl hLutDecTbl hVal
    apply ebind_eq hVal; clear hVal; intro hTblEq hVal; subst hTblEq
    cases hSh : expShift? with
    | none =>
      rw [hSh] at hVal; dsimp only at hVal
      apply ebind_eq hVal; clear hVal; intro hNoSh hOne
      rcases validateOneSrc_sound info task.writes Machine.neActLutRegs desc.dims
        hOne (fun u => tbl.eval expPreScale none u false) x with ⟨y, hyRun, hyElem⟩
      refine ⟨y, ?_, fun ch r col => by rw [hyElem ch r col, lutTable_eval_eq_op hValid.2.2.2 (hSh ▸ hExp)]⟩
      simp only [hLut1, hRelu0, hSc1, hSc2, hLutDecTbl, hNoSh, beq_self_eq_true, bne_self_eq_false,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact hyRun
    | some expShift =>
      rw [hSh] at hVal; dsimp only at hVal
      apply ebind_eq hVal; clear hVal; intro hNoSh hVal
      apply ebind2 hVal; clear hVal; intro seW seV hSeReg hSeDec hVal
      apply ebind_eq hVal; clear hVal; intro hSe1 hVal
      apply ebind2 hVal; clear hVal; intro sbW sbV hSbReg hSbDec hVal
      apply ebind_and hVal; clear hVal; intro hSb1 hSb2 hOne; have hSb1 := beq_iff_eq.mp hSb1
      rcases validateOneSrc_sound info task.writes Machine.neActLutShiftRegs desc.dims
        hOne (fun u => tbl.eval expPreScale (some expShift) u false) x with ⟨y, hyRun, hyElem⟩
      refine ⟨y, ?_, fun ch r col => by rw [hyElem ch r col, lutTable_eval_eq_op hValid.2.2.2 (hSh ▸ hExp)]⟩
      simp only [hLut1, hRelu0, hSc1, hSc2, hLutDecTbl, hNoSh, hSeReg, hSeDec, hSe1,
        hSbReg, hSbDec, hSb1, hSb2, beq_self_eq_true, bne_self_eq_false,
        show ((0 : UInt32) == 1) = false from rfl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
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

private theorem ite_bind_pure_eq_ne {α β : Type} {c : Bool} {m : Except String α} {k : Except String β} {r x : β}
    (h : (if c = true then m >>= fun _ => pure x else k) = .ok r) (hk : k = .ok r → x = r) : x = r := by
  cases c with | true => exact ebind_d h fun _ hp => Except.ok.inj hp | false => exact hk h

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
      pure (a, c)) = .ok (aneOut, cm)) : cm = c :=
  ebind_d h fun _ h => ebind_d h fun _ h => ebind_d h fun _ h =>
  (Prod.mk.inj <| ite_bind_pure_eq_ne h fun h => ite_bind_pure_eq_ne h fun h =>
    ite_bind_pure_eq_ne h fun h => ebind h fun _ hErr _ => by cases hErr).2.symm

private theorem finalizeAneCompile_neact_sound
    {aneIn a aneOut : AneProgram} {c cm : CompiledMachineProgram}
    (h : finalizeAneCompile aneIn a c = .ok (aneOut, cm))
    (htot : cm.verifySummary.total = 1) :
    validateSingleNeActHwx aneIn cm.hwx cm.info = .ok () := by
  unfold finalizeAneCompile at h
  cases h1 : (c.verifySummary.total == 1) with
  | true =>
    rw [h1] at h; simp only [↓reduceIte] at h
    exact ebind_d h fun _ h => ebind h fun ⟨⟩ hVal h => finalizeAneCompile_tail_eq h ▸ hVal
  | false =>
    rw [h1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hCm := finalizeAneCompile_tail_eq h; rw [hCm] at htot; rw [htot] at h1; cases h1

/-- Every single-task `.ok (aneOut, cm)` returned by `compileAneProgram aneIn` has passed
    `validateSingleNeActHwx` against the caller's input program `aneIn`. -/
theorem compileAneProgram_neact_validated
    (aneIn : AneProgram) (stripMode : StripMode) (allowW : Bool)
    (aneOut : AneProgram) (cm : CompiledMachineProgram)
    (h : compileAneProgram aneIn stripMode allowW = .ok (aneOut, cm))
    (htot : cm.verifySummary.total = 1) :
    validateSingleNeActHwx aneIn cm.hwx cm.info = .ok () := by
  unfold compileAneProgram at h
  apply ebind_d h; clear h; intro aneSplit h
  cases stripMode with
  | off => exact ebind_d h fun _ h => ebind_d h fun _ h => finalizeAneCompile_neact_sound h htot
  | fixed _ => exact ebind_d h fun _ h => ebind_d h fun _ h => ebind_d h fun _ h => finalizeAneCompile_neact_sound h htot
  | auto =>
    dsimp only at h
    have hFb : ∀ {r : Except String Vane.Machine.MachineProgram},
        (do let mp ← r; let cm0 ← syncAndEmit mp; finalizeAneCompile aneIn aneSplit cm0) = .ok (aneOut, cm) →
        validateSingleNeActHwx aneIn cm.hwx cm.info = .ok () := fun h1 =>
      ebind_d h1 fun _ h1 => ebind_d h1 fun _ h1 => finalizeAneCompile_neact_sound h1 htot
    cases hmp : Vane.Backend.MemoryPlan.planMemory aneSplit <;> (rw [hmp] at h; dsimp only at h; clear hmp)
    rotate_left
    rename_i mp
    cases hsc : (mp.scratchBytes == 0) <;> (rw [hsc] at h; clear hsc)
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rotate_left
    · simp only [↓reduceIte] at h; exact ebind_d h fun _ h => finalizeAneCompile_neact_sound h htot
    all_goals
      cases hElig : Vane.Backend.Cascade.checkHStripEligible aneSplit with
      | ok tup =>
        rcases tup with ⟨hFull, wFull, radii, maxTasks⟩; rw [hElig] at h; dsimp only at h
        by_cases hMax : maxTasks / aneSplit.graph.nodes.size > 1
        · rw [ite_eq_left hMax] at h
          cases hStart : chooseAutoStripHeightExact aneSplit hFull radii (Vane.Tiling.ceilDiv hFull (maxTasks / aneSplit.graph.nodes.size)) with
          | none => rw [hStart] at h; exact hFb h
          | some startH =>
            rw [hStart] at h; dsimp only at h; apply ebind_d h; clear h; intro r h
            cases hr : r.2 with
            | none => rw [hr] at h; exact hFb h
            | some res =>
              rw [hr] at h; dsimp only at h
              cases hFin : finalizeAneCompile aneIn res.1 res.2 with
              | ok _ => rw [hFin] at h; cases Except.ok.inj h; exact finalizeAneCompile_neact_sound hFin htot
              | error _ => rw [hFin] at h; exact hFb h
        · rw [ite_eq_right hMax] at h; exact hFb h
      | error _ =>
        rw [hElig] at h; dsimp only at h
        cases allowW with
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; exact hFb h
        | true =>
          simp only [↓reduceIte] at h
          cases hCasc : Vane.Backend.Cascade.cascadePass aneSplit { stripMode := .auto, allowSequenceWStrip := true } with
          | error _ => rw [hCasc] at h; exact hFb h
          | ok wCasc =>
            rw [hCasc] at h; dsimp only at h
            by_cases hSc : wCasc.stripCount > 1
            · rw [ite_eq_left hSc] at h
              cases hMpW : Vane.Backend.MemoryPlan.planMemory wCasc with
              | error _ => rw [hMpW] at h; exact hFb h
              | ok mpW =>
                rw [hMpW] at h; dsimp only at h
                cases hCmW : syncAndEmit mpW with
                | error _ => rw [hCmW] at h; exact hFb h
                | ok cmW =>
                  rw [hCmW] at h; dsimp only at h
                  cases hFin : finalizeAneCompile aneIn wCasc cmW with
                  | ok _ => rw [hFin] at h; cases Except.ok.inj h; exact finalizeAneCompile_neact_sound hFin htot
                  | error _ => rw [hFin] at h; exact hFb h
            · rw [ite_eq_right hSc] at h; exact hFb h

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
