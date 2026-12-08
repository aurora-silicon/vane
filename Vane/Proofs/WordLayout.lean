module

public import Vane.Register
import Vane.Proofs.ProofHelpers

public section

namespace Vane.Proofs

open Vane.Binary
open Vane.Register

-- ============================================================================
-- 1. Alignment soundness (alignUp_ge, alignUp_dvd, alignUp_of_dvd, ...)
-- ============================================================================

private theorem alignUp_pos_eq (n m : Nat) (hm : m > 0) :
    alignUp n m = if n % m == 0 then n else n + (m - n % m) := by
  unfold alignUp; dsimp only; rw [beq_false_of_ne (Nat.ne_of_gt hm), ite_eq_right Bool.false_ne_true]

/-- `alignUp n m` never shrinks `n`. -/
theorem alignUp_ge (n m : Nat) : n ≤ alignUp n m := by
  cases m with
  | zero => exact Nat.le_refl n
  | succ m' =>
    rw [alignUp_pos_eq n _ (Nat.zero_lt_succ m')]
    cases (n % (m' + 1) == 0)
    · exact Nat.le_add_right n _
    · exact Nat.le_refl n

/-- For any positive alignment `m > 0`, `alignUp n m` is an exact multiple of `m`. -/
theorem alignUp_dvd (n m : Nat) (hm : m > 0) : alignUp n m % m = 0 := by
  rw [alignUp_pos_eq n m hm]
  cases h : (n % m == 0)
  · rw [ite_eq_right Bool.false_ne_true, ← Nat.mod_add_mod,
      Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt n hm)), Nat.mod_self]
  · rw [ite_eq_left rfl]; exact beq_iff_eq.mp h

/-- `alignUp n 64` is always 64-byte aligned. -/
theorem alignUp_dvd_64 (n : Nat) : alignUp n 64 % 64 = 0 :=
  alignUp_dvd n 64 (Nat.zero_lt_succ 63)

/-- If `n` is already a multiple of `m`, `alignUp n m = n`. -/
theorem alignUp_of_dvd {n m : Nat} (hd : n % m = 0) : alignUp n m = n := by
  cases m with
  | zero => rfl
  | succ m' => rw [alignUp_pos_eq n _ (Nat.zero_lt_succ m'), hd, beq_self_eq_true, ite_eq_left rfl]

/-- Adding an exact multiple of `m` commutes with `alignUp · m`. -/
theorem alignUp_add_dvd (n k m : Nat) (hk : k % m = 0) :
    alignUp (n + k) m = alignUp n m + k := by
  cases m with
  | zero => rfl
  | succ m' =>
    have hmod : (n + k) % (m' + 1) = n % (m' + 1) := by rw [Nat.add_mod, hk, Nat.add_zero, Nat.mod_mod]
    rw [alignUp_pos_eq _ _ (Nat.zero_lt_succ m'), alignUp_pos_eq _ _ (Nat.zero_lt_succ m'), hmod]
    cases (n % (m' + 1) == 0)
    · exact Nat.add_right_comm n k _
    · rfl

/-- If `a ≤ b` and `b` is a multiple of `m`, then `alignUp a m ≤ b`. -/
theorem alignUp_le_of_le_dvd {a b m : Nat} (hle : a ≤ b) (hdvd : b % m = 0) :
    alignUp a m ≤ b := by
  cases m with
  | zero => exact hle
  | succ m' =>
    have hm : 0 < m' + 1 := Nat.zero_lt_succ m'
    rw [alignUp_pos_eq a _ hm]
    cases hrem : (a % (m' + 1) == 0)
    · rw [ite_eq_right Bool.false_ne_true]
      have hlt : a < b := Nat.lt_of_le_of_ne hle fun heq => beq_eq_false_iff_ne.mp hrem (heq ▸ hdvd)
      have hdivB : (m' + 1) * (b / (m' + 1)) = b := by have := Nat.div_add_mod b (m' + 1); rwa [hdvd, Nat.add_zero] at this
      have hEq : a + (m' + 1 - a % (m' + 1)) = (m' + 1) * (a / (m' + 1) + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; conv => lhs; arg 1; rw [← Nat.div_add_mod a (m' + 1)]
        rw [Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt a hm))]
      rw [hEq, ← hdivB]
      exact Nat.mul_le_mul_left (m' + 1) (ProofHelpers.div_lt_div_of_lt_dvd hlt hdvd)
    · rw [ite_eq_left rfl]; exact hle

/-- `alignUp · m` is monotone. -/
theorem alignUp_mono {a b m : Nat} (hle : a ≤ b) : alignUp a m ≤ alignUp b m := by
  cases m with
  | zero => exact hle
  | succ m' =>
    exact alignUp_le_of_le_dvd (Nat.le_trans hle (alignUp_ge b (m' + 1)))
      (alignUp_dvd b (m' + 1) (Nat.zero_lt_succ m'))

-- ============================================================================
-- 2. WordLayout well-formedness & kernel-clean encodeWord/decodeFieldChecked proofs
-- ============================================================================

theorem except_bind_ok {α β : Type} {x : Except String α} {f : α → Except String β} {v : β}
    (h : (x >>= f) = .ok v) : ∃ a, x = .ok a ∧ f a = .ok v :=
  ProofHelpers.except_bind_ok h

theorem except_if_err_ok {α : Type} {c : Prop} [Decidable c] {e : String}
    {k : Except String α} {v : α}
    (h : (if c then Except.error e else k) = .ok v) : ¬ c ∧ k = .ok v :=
  ProofHelpers.except_ite_prop_error_ok h

theorem except_if_do_throw_ok {α β : Type} {c : Prop} [Decidable c] {e : String}
    {t : β → Except String α} {k : Except String α} {v : α}
    (h : (if c then (throw e >>= t) else k) = .ok v) : ¬ c ∧ k = .ok v := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h; exact ⟨hc, h⟩

private theorem validateWordLayoutFields_cons_ok {n : String} {fixedMask : UInt32} {f : BitField} {rest : List BitField}
    {usedMask finalMask : UInt32} {seen : List String}
    (h : validateWordLayoutFields n fixedMask (f :: rest) usedMask seen = .ok finalMask) :
    ¬ (f.width == 0) = true ∧ ¬ f.lo + f.width > 32 ∧ ¬ seen.any (fun nm => decide (nm = f.name)) = true ∧
    ¬ (f.mask &&& fixedMask != 0) = true ∧ ¬ (f.mask &&& usedMask != 0) = true ∧
    validateWordLayoutFields n fixedMask rest (usedMask ||| f.mask) (f.name :: seen) = .ok finalMask := by
  unfold validateWordLayoutFields at h
  obtain ⟨h1, h⟩ := except_if_err_ok h; obtain ⟨h2, h⟩ := except_if_err_ok h; obtain ⟨h3, h⟩ := except_if_err_ok h
  dsimp only at h; obtain ⟨h4, h⟩ := except_if_err_ok h; obtain ⟨h5, hrest⟩ := except_if_err_ok h
  exact ⟨h1, h2, h3, h4, h5, hrest⟩

private theorem u32_eq_zero_of_not_bne {x : UInt32} (h : ¬ (x != 0) = true) : x = 0 :=
  bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr h)

private theorem validateWordLayout_ok_of_isOk {layout : WordLayout}
    (h : (validateWordLayout layout).isOk = true) :
    ∃ finalMask, validateWordLayout layout = .ok finalMask := by
  cases hvl : validateWordLayout layout with
  | error _ => rw [hvl] at h; cases h
  | ok m => exact ⟨m, rfl⟩

private theorem validateWordLayoutFields_name_irrel
    (n1 n2 : String) (fixedMask : UInt32)
    (fs : List BitField) (usedMask finalMask : UInt32) (seen : List String)
    (h : validateWordLayoutFields n1 fixedMask fs usedMask seen = .ok finalMask) :
    validateWordLayoutFields n2 fixedMask fs usedMask seen = .ok finalMask := by
  induction fs generalizing usedMask seen with
  | nil => exact h
  | cons f rest ih =>
    obtain ⟨h1, h2, h3, h4, h5, hrest⟩ := validateWordLayoutFields_cons_ok h
    unfold validateWordLayoutFields; dsimp only
    simp only [h1, h2, h3, h4, h5, ↓reduceIte]
    exact ih _ _ hrest

/-- `validateWordLayout` validity depends only on `fixedMask`, `fixedValue`, and `fields`,
    not on the diagnostic `layout.name`. -/
theorem validateWordLayout_isOk_of_name_irrel {l1 l2 : WordLayout}
    (hfm : l1.fixedMask = l2.fixedMask)
    (hfv : l1.fixedValue = l2.fixedValue)
    (hfs : l1.fields = l2.fields)
    (h : (validateWordLayout l1).isOk = true) :
    (validateWordLayout l2).isOk = true := by
  obtain ⟨m, hok⟩ := validateWordLayout_ok_of_isOk h
  unfold validateWordLayout at hok ⊢
  obtain ⟨hfix, hfields⟩ := except_if_err_ok hok
  rw [← hfm, ← hfv, ← hfs, ite_eq_right hfix,
      validateWordLayoutFields_name_irrel l1.name l2.name l1.fixedMask l1.fields.toList
        l1.fixedMask m [] hfields]
  rfl

theorem taskHeader0Layout_valid : (validateWordLayout taskHeader0Layout).isOk = true := rfl
theorem taskHeader8Layout_valid : (validateWordLayout taskHeader8Layout).isOk = true := rfl
theorem convCfgLayout_valid : (validateWordLayout convCfgLayout).isOk = true := rfl
theorem dwGroupsLayout_valid : (validateWordLayout dwGroupsLayout).isOk = true := rfl
theorem neCommonLayout_valid : (validateWordLayout neCommonLayout).isOk = true := rfl
theorem neTileLayout_valid : (validateWordLayout neTileLayout).isOk = true := rfl
theorem src1CfgLayout_valid : (validateWordLayout src1CfgLayout).isOk = true := rfl
theorem resCfgLayout_valid : (validateWordLayout resCfgLayout).isOk = true := rfl
theorem neCfgLayout_h16_valid : (validateWordLayout (neCfgLayout .h16)).isOk = true := rfl
theorem neCfgLayout_h17_valid : (validateWordLayout (neCfgLayout .h17)).isOk = true := rfl
theorem neOpLayout_valid : (validateWordLayout neOpLayout).isOk = true := rfl
theorem neActOpLayout_valid : (validateWordLayout neActOpLayout).isOk = true := rfl
theorem neActShiftEnLayout_valid : (validateWordLayout neActShiftEnLayout).isOk = true := rfl
theorem peCommonLayout_valid : (validateWordLayout peCommonLayout).isOk = true := rfl
theorem peTileLayout_valid : (validateWordLayout peTileLayout).isOk = true := rfl
theorem peBcastLayout_valid : (validateWordLayout peBcastLayout).isOk = true := rfl
theorem kernelStageLayout_valid : (validateWordLayout kernelStageLayout).isOk = true := rfl
theorem dim16Layout_valid (name : String) : (validateWordLayout (dim16Layout name)).isOk = true :=
  validateWordLayout_isOk_of_name_irrel (l1 := dim16Layout "") rfl rfl rfl rfl
theorem u32Layout_valid (name : String) : (validateWordLayout (u32Layout name)).isOk = true :=
  validateWordLayout_isOk_of_name_irrel (l1 := u32Layout "") rfl rfl rfl rfl
theorem scalarBiasLayout_valid : (validateWordLayout scalarBiasLayout).isOk = true := rfl
theorem neScaleLayout_valid : (validateWordLayout neScaleLayout).isOk = true := rfl
theorem src1DepLayout_valid : (validateWordLayout src1DepLayout).isOk = true := rfl
theorem dmaFmtLayout_valid (name : String) : (validateWordLayout (dmaFmtLayout name)).isOk = true :=
  validateWordLayout_isOk_of_name_irrel (l1 := dmaFmtLayout "") rfl rfl rfl rfl
theorem resDepLayout_valid : (validateWordLayout resDepLayout).isOk = true := rfl
theorem chunkSlotLayout_valid : (validateWordLayout chunkSlotLayout).isOk = true := rfl
theorem out2Layout_valid : (validateWordLayout out2Layout).isOk = true := rfl
theorem taskHeader2Layout_valid : (validateWordLayout taskHeader2Layout).isOk = true := rfl
theorem taskHeader8MultiLayout_valid : (validateWordLayout taskHeader8MultiLayout).isOk = true := rfl
theorem resCfgMultiLayout_valid : (validateWordLayout resCfgMultiLayout).isOk = true := rfl
theorem kernelStageMultiLayout_valid : (validateWordLayout kernelStageMultiLayout).isOk = true := rfl
theorem portCfgMultiLayout_valid (name : String) : (validateWordLayout (portCfgMultiLayout name)).isOk = true :=
  validateWordLayout_isOk_of_name_irrel (l1 := portCfgMultiLayout "") rfl rfl rfl rfl
theorem srcDepMultiLayout_valid (name : String) : (validateWordLayout (srcDepMultiLayout name)).isOk = true :=
  validateWordLayout_isOk_of_name_irrel (l1 := srcDepMultiLayout "") rfl rfl rfl rfl

-- Kernel-clean BitVec / UInt32 bitwise algebra helpers (zero bv_decide, zero custom axioms)

theorem u32_eq_of_bit_iff {a b : UInt32} :
    a = b ↔ ∀ (i : Nat) (hi : i < 32), a.toBitVec[i] = b.toBitVec[i] :=
  ⟨fun h _ _ => h ▸ rfl, fun h => UInt32.eq_of_toBitVec_eq (BitVec.eq_of_getElem_eq h)⟩

theorem u32_eq_of_bit_eq {a b : UInt32}
    (h : ∀ (i : Nat) (hi : i < 32), a.toBitVec[i] = b.toBitVec[i]) : a = b :=
  u32_eq_of_bit_iff.mpr h

theorem u32_bit_and (a b : UInt32) (i : Nat) (hi : i < 32) :
    (a &&& b).toBitVec[i] = (a.toBitVec[i] && b.toBitVec[i]) := by
  rw [UInt32.toBitVec_and, BitVec.getElem_and]

theorem u32_bit_or (a b : UInt32) (i : Nat) (hi : i < 32) :
    (a ||| b).toBitVec[i] = (a.toBitVec[i] || b.toBitVec[i]) := by
  rw [UInt32.toBitVec_or, BitVec.getElem_or]

theorem u32_bit_shiftLeft_of_lt (x : UInt32) (s i : Nat) (hs : s < 32) (hi : i < 32) (hlt : i < s) :
    (x <<< s.toUInt32).toBitVec[i] = false := by
  rw [BitVec.getElem_eq_testBit_toNat]
  change (x <<< s.toUInt32).toNat.testBit i = false
  have htoNatS : s.toUInt32.toNat = s := Nat.mod_eq_of_lt (Nat.lt_trans hs Nat.lt_two_pow_self)
  rw [UInt32.toNat_shiftLeft, htoNatS, Nat.mod_eq_of_lt hs]
  change ((x.toNat <<< s) % 2 ^ 32).testBit i = false
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
    decide_eq_true hi, decide_eq_false (Nat.not_le.mpr hlt)]
  rfl

private theorem u32_bit_not (a : UInt32) (i : Nat) (hi : i < 32) :
    (~~~a).toBitVec[i] = !a.toBitVec[i] := by
  rw [UInt32.toBitVec_not, BitVec.getElem_not]

private theorem u32_bit_zero (i : Nat) (hi : i < 32) :
    (0 : UInt32).toBitVec[i] = false := by
  rw [BitVec.getElem_eq_testBit_toNat]
  exact Nat.zero_testBit i

private theorem u32_disj_iff {a b : UInt32} :
    a &&& b = 0 ↔ ∀ (i : Nat) (hi : i < 32), a.toBitVec[i] = true → b.toBitVec[i] = false := by
  rw [u32_eq_of_bit_iff]
  refine ⟨fun h i hi ha => ?_, fun h i hi => ?_⟩
  · have h0 := h i hi; rw [u32_bit_and _ _ i hi, u32_bit_zero i hi, ha, Bool.true_and] at h0; exact h0
  · rw [u32_bit_and _ _ i hi, u32_bit_zero i hi]
    cases ha : a.toBitVec[i] with | false => rfl | true => exact h i hi ha

private theorem u32_subset_iff {a b : UInt32} :
    a &&& ~~~b = 0 ↔ ∀ (i : Nat) (hi : i < 32), a.toBitVec[i] = true → b.toBitVec[i] = true := by
  simp only [u32_disj_iff, u32_bit_not, Bool.not_eq_false']

private theorem u32_and_eq_zero_of_subset {x m k : UInt32}
    (hsub : x &&& ~~~m = 0) (hdisj : m &&& k = 0) : x &&& k = 0 :=
  u32_disj_iff.mpr fun i hi hx => u32_disj_iff.mp hdisj i hi (u32_subset_iff.mp hsub i hi hx)

private theorem u32_or_subset {x y m1 m2 : UInt32}
    (hx : x &&& ~~~m1 = 0) (hy : y &&& ~~~m2 = 0) :
    (x ||| y) &&& ~~~(m1 ||| m2) = 0 :=
  u32_subset_iff.mpr fun i hi h => by
    rw [u32_bit_or _ _ i hi] at h ⊢
    exact ((Bool.or_eq_true _ _).mp h).elim
      (fun h1 => by rw [u32_subset_iff.mp hx i hi h1]; rfl)
      (fun h2 => by rw [u32_subset_iff.mp hy i hi h2, Bool.or_true])

private theorem u32_subset_trans {a b c : UInt32}
    (hab : a &&& ~~~b = 0) (hbc : b &&& ~~~c = 0) : a &&& ~~~c = 0 :=
  u32_subset_iff.mpr fun i hi ha => u32_subset_iff.mp hbc i hi (u32_subset_iff.mp hab i hi ha)

private theorem u32_subset_or_left (a b : UInt32) : a &&& ~~~(a ||| b) = 0 :=
  u32_subset_iff.mpr fun i hi ha => by rw [u32_bit_or _ _ i hi, ha]; rfl

private theorem u32_subset_or_right (a b : UInt32) : b &&& ~~~(a ||| b) = 0 :=
  UInt32.or_comm a b ▸ u32_subset_or_left b a

private theorem u32_and_comm_zero {a b : UInt32} (h : a &&& b = 0) : b &&& a = 0 :=
  UInt32.and_comm b a ▸ h

private theorem u32_and_or_eq_of_disj {w x k v : UInt32}
    (hw : w &&& k = v) (hx : x &&& k = 0) : (w ||| x) &&& k = v := by
  have hdist : (w ||| x) &&& k = (w &&& k) ||| (x &&& k) :=
    UInt32.eq_of_toBitVec_eq (by
      rw [UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_or,
        UInt32.toBitVec_and, UInt32.toBitVec_and, BitVec.and_or_distrib_right])
  rw [hdist, hw, hx, UInt32.or_zero]

private theorem u32_and_self_of_subset {a m : UInt32} (h : a &&& ~~~m = 0) : a &&& m = a :=
  u32_eq_of_bit_iff.mpr fun i hi => by
    rw [u32_bit_and _ _ i hi]
    cases ha : a.toBitVec[i] with | false => rfl | true => rw [u32_subset_iff.mp h i hi ha]; rfl

/-- Helper: `testBit` of `(1 <<< w) - 1` is `decide (i < w)`. -/
theorem testBit_one_shift_sub_one (w i : Nat) :
    (((1 : Nat) <<< w) - 1).testBit i = decide (i < w) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]

/-- Helper: any `val < 2 ^ w` has zero bits at positions `i ≥ w`. -/
theorem testBit_eq_false_of_lt_two_pow {x w i : Nat} (hx : x < 2 ^ w) (hi : w ≤ i) :
    x.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right Nat.zero_lt_two hi))

private theorem bitfield_maskNat_lt (f : BitField) (hhi : f.lo + f.width ≤ 32) :
    f.maskNat < 2 ^ 32 := by
  unfold BitField.maskNat
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul]
  have h1 : (2 ^ f.width - 1) * 2 ^ f.lo < 2 ^ f.width * 2 ^ f.lo :=
    Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one) (Nat.two_pow_pos _)
  rw [← Nat.pow_add] at h1
  exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.add_comm f.width f.lo ▸ hhi))

private theorem bitfield_mask_toNat (f : BitField) (hhi : f.lo + f.width ≤ 32) :
    f.mask.toNat = f.maskNat :=
  Nat.mod_eq_of_lt (bitfield_maskNat_lt f hhi)

private theorem bitfield_rawMask_toNat (f : BitField) (hhi : f.lo + f.width ≤ 32) :
    ((((1 : Nat) <<< f.width) - 1).toUInt32).toNat = ((1 : Nat) <<< f.width) - 1 :=
  Nat.mod_eq_of_lt (bitfield_maskNat_lt { f with lo := 0 } (by rw [Nat.zero_add]; exact Nat.le_trans (Nat.le_add_left _ _) hhi))

private theorem testBit_eq_false_of_and_mask_eq_zero {x : UInt32} {f : BitField} {i : Nat}
    (hhi : f.lo + f.width ≤ 32) (hi : i < f.width) (hdisj : x &&& f.mask = 0) :
    x.toNat.testBit (f.lo + i) = false := by
  have h0 : (x &&& f.mask).toNat.testBit (f.lo + i) = false := by
    rw [hdisj]; exact Nat.zero_testBit _
  rw [UInt32.toNat_and, bitfield_mask_toNat f hhi, Nat.testBit_and] at h0
  have hmaskBit : f.maskNat.testBit (f.lo + i) = true := by
    unfold BitField.maskNat
    rw [Nat.testBit_shiftLeft, decide_eq_true (Nat.le_add_right f.lo i), Bool.true_and,
      Nat.add_sub_cancel_left, testBit_one_shift_sub_one, decide_eq_true hi]
  rw [hmaskBit, Bool.and_true] at h0
  exact h0

private theorem bitfield_lo_toNat (f : BitField) (hhi : f.lo + f.width ≤ 32) :
    f.lo.toUInt32.toNat = f.lo :=
  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hhi) Nat.lt_two_pow_self)

private theorem bitfield_lo_lt_32 {f : BitField} {i : Nat}
    (hhi : f.lo + f.width ≤ 32) (hi : i < f.width) : f.lo < 32 :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)) hhi

/-- Every bit set in `val <<< f.lo` (for `val < 2^f.width`, `f.lo + f.width ≤ 32`) lies inside `f.mask`. -/
private theorem val_shiftLeft_subset_mask (val : UInt32) (f : BitField)
    (hhi : f.lo + f.width ≤ 32) (hval : val.toNat < 2 ^ f.width) :
    (val <<< f.lo.toUInt32) &&& ~~~f.mask = 0 :=
  u32_subset_iff.mpr fun i hi hbit => by
    rw [BitVec.getElem_eq_testBit_toNat] at hbit ⊢
    change (val <<< f.lo.toUInt32).toNat.testBit i = true at hbit
    change f.mask.toNat.testBit i = true
    rw [UInt32.toNat_shiftLeft, bitfield_lo_toNat f hhi] at hbit
    rw [bitfield_mask_toNat f hhi]
    by_cases h32 : f.lo = 32
    · have hw0 : f.width = 0 := Nat.le_zero.mp (Nat.add_le_add_iff_left.mp (h32 ▸ hhi))
      rw [hw0] at hval; rw [Nat.lt_one_iff.mp hval, Nat.zero_shiftLeft, Nat.zero_mod, Nat.zero_testBit] at hbit
      cases hbit
    · have hloLt : f.lo < 32 := Nat.lt_of_le_of_ne (Nat.le_trans (Nat.le_add_right _ _) hhi) h32
      rw [Nat.mod_eq_of_lt hloLt, show (val.toNat <<< f.lo) % 4294967296 = (val.toNat <<< f.lo) % 2 ^ 32 from rfl,
        Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, Nat.testBit_shiftLeft] at hbit
      obtain ⟨hge, htb⟩ := Bool.and_eq_true _ _ |>.mp hbit
      unfold BitField.maskNat
      rw [Nat.testBit_shiftLeft, hge, Bool.true_and, testBit_one_shift_sub_one, decide_eq_true_eq]
      exact Nat.lt_of_not_ge fun hle => by rw [testBit_eq_false_of_lt_two_pow hval hle] at htb; cases htb

private theorem decodeField_testBit (w : UInt32) (f : BitField) (hhi : f.lo + f.width ≤ 32) (i : Nat) :
    (decodeField w f).toNat.testBit i = if i < f.width then w.toNat.testBit (f.lo + i) else false := by
  unfold decodeField
  rw [UInt32.toNat_and, UInt32.toNat_shiftRight, bitfield_rawMask_toNat f hhi, bitfield_lo_toNat f hhi,
    Nat.testBit_and, Nat.testBit_shiftRight, testBit_one_shift_sub_one]
  by_cases hi : i < f.width
  · simp only [hi, decide_true, Bool.and_true, ↓reduceIte, Nat.mod_eq_of_lt (bitfield_lo_lt_32 hhi hi)]
  · simp only [hi, decide_false, Bool.and_false, ↓reduceIte]

/-- General bitfield round-trip theorem: OR-ing a width-bounded value `val < 2^f.width`
    shifted by `f.lo` into any disjoint `rest` (`rest &&& f.mask = 0`) decodes back to `val`. -/
theorem decodeField_or_shift (rest val : UInt32) (f : BitField)
    (hhi : f.lo + f.width ≤ 32)
    (hval : val.toNat < 2 ^ f.width)
    (hdisj : rest &&& f.mask = 0) :
    decodeField (rest ||| (val <<< f.lo.toUInt32)) f = val := by
  apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
  rw [decodeField_testBit _ f hhi]
  by_cases hi : i < f.width
  · simp only [hi, ↓reduceIte, UInt32.toNat_or, Nat.testBit_or,
      testBit_eq_false_of_and_mask_eq_zero hhi hi hdisj, Bool.false_or,
      UInt32.toNat_shiftLeft, bitfield_lo_toNat f hhi, Nat.mod_eq_of_lt (bitfield_lo_lt_32 hhi hi)]
    have hloAdd : f.lo + i < 32 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) hhi
    rw [show (val.toNat <<< f.lo) % 4294967296 = (val.toNat <<< f.lo) % 2 ^ 32 from rfl,
      Nat.testBit_mod_two_pow, decide_eq_true hloAdd, Bool.true_and,
      Nat.testBit_shiftLeft, decide_eq_true (Nat.le_add_right f.lo i), Bool.true_and, Nat.add_sub_cancel_left]
  · simp only [hi, ↓reduceIte]
    exact (testBit_eq_false_of_lt_two_pow hval (Nat.le_of_not_lt hi)).symm

/-- OR-ing bits disjoint from `f.mask` leaves `decodeField · f` unchanged. -/
theorem decodeField_or_disjoint (w x : UInt32) (f : BitField)
    (hhi : f.lo + f.width ≤ 32) (hdisj : x &&& f.mask = 0) :
    decodeField (w ||| x) f = decodeField w f := by
  apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
  rw [decodeField_testBit _ f hhi, decodeField_testBit _ f hhi]
  by_cases hi : i < f.width
  · simp only [hi, ↓reduceIte, UInt32.toNat_or, Nat.testBit_or,
      testBit_eq_false_of_and_mask_eq_zero hhi hi hdisj, Bool.or_false]
  · simp only [hi, ↓reduceIte]

/-- Soundness of `validateWordLayoutFields`: extracts mask monotonicity, field bounds,
    disjointness from `usedMask` and `fixedMask`, and pairwise disjointness & name uniqueness. -/
private theorem validateWordLayoutFields_sound
    (layoutName : String) (fixedMask : UInt32)
    (fs : List BitField) (usedMask finalMask : UInt32) (seen : List String)
    (h : validateWordLayoutFields layoutName fixedMask fs usedMask seen = .ok finalMask) :
    usedMask &&& ~~~finalMask = 0 ∧
    (∀ f ∈ fs,
      f.width ≥ 1 ∧ f.lo + f.width ≤ 32 ∧
      f.mask &&& fixedMask = 0 ∧
      f.mask &&& usedMask = 0 ∧
      f.mask &&& ~~~finalMask = 0 ∧
      f.name ∉ seen) ∧
    fs.Pairwise (fun a b => a.name ≠ b.name ∧ a.mask &&& b.mask = 0) := by
  induction fs generalizing usedMask seen with
  | nil =>
    cases Except.ok.inj h
    refine ⟨?_, ?_, List.Pairwise.nil⟩
    · exact UInt32.eq_of_toBitVec_eq (by
        rw [UInt32.toBitVec_and, UInt32.toBitVec_not, UInt32.toBitVec_ofNat]
        exact BitVec.and_not_self _)
    · intro f hf; cases hf
  | cons f rest ih =>
    obtain ⟨hw0, hhi, hseen, hfix, hused, hrest⟩ := validateWordLayoutFields_cons_ok h
    have hfix0 : f.mask &&& fixedMask = 0 := u32_eq_zero_of_not_bne hfix
    have hused0 : f.mask &&& usedMask = 0 := u32_eq_zero_of_not_bne hused
    have hnotSeen : f.name ∉ seen := fun hmem =>
      hseen (List.any_eq_true.mpr ⟨f.name, hmem, decide_eq_true rfl⟩)
    obtain ⟨hmono, hall, hpw⟩ := ih (usedMask ||| f.mask) (f.name :: seen) hrest
    have husedSub : usedMask &&& ~~~finalMask = 0 :=
      u32_subset_trans (u32_subset_or_left usedMask f.mask) hmono
    have hfSub : f.mask &&& ~~~finalMask = 0 :=
      u32_subset_trans (u32_subset_or_right usedMask f.mask) hmono
    refine ⟨husedSub, ?_, List.Pairwise.cons ?_ hpw⟩
    · intro g hg
      cases hg with
      | head =>
        have hwNe : f.width ≠ 0 := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hw0)
        exact ⟨Nat.pos_of_ne_zero hwNe, Nat.le_of_not_gt hhi, hfix0, hused0, hfSub, hnotSeen⟩
      | tail _ hmem =>
        obtain ⟨gw, ghi, gfix, gused, gsub, gseen⟩ := hall g hmem
        have gused' : g.mask &&& usedMask = 0 :=
          u32_and_comm_zero (u32_and_eq_zero_of_subset (u32_subset_or_left usedMask f.mask) (u32_and_comm_zero gused))
        have gnotSeen : g.name ∉ seen := fun hm => gseen (List.mem_cons_of_mem _ hm)
        exact ⟨gw, ghi, gfix, gused', gsub, gnotSeen⟩
    · intro g hmem
      obtain ⟨_, _, _, gused, _, gseen⟩ := hall g hmem
      have hne : f.name ≠ g.name := fun heq => gseen (by rw [heq]; exact List.mem_cons_self)
      have hdisj : f.mask &&& g.mask = 0 :=
        u32_and_eq_zero_of_subset (u32_subset_or_right usedMask f.mask) (u32_and_comm_zero gused)
      exact ⟨hne, hdisj⟩

/-- Soundness of `encodeWordFields`: preserves fixed bits, stays inside `finalMask`, leaves
    disjoint fields untouched, and decodes every encoded field back to its supplied value. -/
private theorem encodeWordFields_sound
    (layoutName : String) (fixedMask fixedValue : UInt32)
    (vals : List (String × UInt32)) (fs : List BitField)
    (usedMask finalMask word out : UInt32) (seen : List String)
    (hvalid : validateWordLayoutFields layoutName fixedMask fs usedMask seen = .ok finalMask)
    (hsub : word &&& ~~~usedMask = 0)
    (hfix : word &&& fixedMask = fixedValue)
    (henc : encodeWordFields layoutName vals fs word = .ok out) :
    out &&& ~~~finalMask = 0 ∧
    out &&& fixedMask = fixedValue ∧
    (∀ q : BitField, q.lo + q.width ≤ 32 → (∀ f ∈ fs, f.mask &&& q.mask = 0) →
      decodeField out q = decodeField word q) ∧
    (∀ f ∈ fs, ∃ val : UInt32,
      vals.find? (fun p => decide (p.1 = f.name)) = some (f.name, val) ∧
      decodeField out f = val) := by
  induction fs generalizing usedMask seen word with
  | nil =>
    cases Except.ok.inj hvalid
    cases Except.ok.inj henc
    refine ⟨hsub, hfix, fun _ _ _ => rfl, fun _ hf => by cases hf⟩
  | cons f rest ih =>
    obtain ⟨_, _, hpwAll⟩ := validateWordLayoutFields_sound layoutName fixedMask (f :: rest) usedMask finalMask seen hvalid
    obtain ⟨_, hhi, _, hfixDisj, husedDisj, hvalidRest⟩ := validateWordLayoutFields_cons_ok hvalid
    have hfixDisj0 : f.mask &&& fixedMask = 0 := u32_eq_zero_of_not_bne hfixDisj
    have husedDisj0 : f.mask &&& usedMask = 0 := u32_eq_zero_of_not_bne husedDisj
    have hhiLe : f.lo + f.width ≤ 32 := Nat.le_of_not_gt hhi

    unfold encodeWordFields at henc
    cases hfind : vals.find? (fun p => decide (p.1 = f.name)) with
    | none => rw [hfind] at henc; cases henc
    | some p =>
      rcases p with ⟨nm, val⟩
      have hnmEq : nm = f.name := by
        have hpred := List.find?_some hfind
        exact of_decide_eq_true hpred
      subst hnmEq
      rw [hfind] at henc
      obtain ⟨hvalLt, hencRest⟩ := except_if_err_ok henc
      have hvalPow : val.toNat < 2 ^ f.width := by
        rw [Nat.shiftLeft_eq, Nat.one_mul] at hvalLt
        exact Nat.lt_of_not_ge hvalLt
      have hshiftSub : (val <<< f.lo.toUInt32) &&& ~~~f.mask = 0 :=
        val_shiftLeft_subset_mask val f hhiLe hvalPow
      have hwordSub' : (word ||| (val <<< f.lo.toUInt32)) &&& ~~~(usedMask ||| f.mask) = 0 :=
        u32_or_subset hsub hshiftSub
      have hshiftFix0 : (val <<< f.lo.toUInt32) &&& fixedMask = 0 :=
        u32_and_eq_zero_of_subset hshiftSub hfixDisj0
      have hwordFix' : (word ||| (val <<< f.lo.toUInt32)) &&& fixedMask = fixedValue :=
        u32_and_or_eq_of_disj hfix hshiftFix0
      obtain ⟨houtSub, houtFix, houtDisj, houtFields⟩ :=
        ih (usedMask ||| f.mask) (word ||| (val <<< f.lo.toUInt32)) (f.name :: seen)
          hvalidRest hwordSub' hwordFix' hencRest
      refine ⟨houtSub, houtFix, ?_, ?_⟩
      · intro q hqHi hqDisj
        have hqRest : ∀ g ∈ rest, g.mask &&& q.mask = 0 :=
          fun g hg => hqDisj g (List.mem_cons_of_mem _ hg)
        have hqF : f.mask &&& q.mask = 0 := hqDisj f List.mem_cons_self
        rw [houtDisj q hqHi hqRest]
        have hshiftQ0 : (val <<< f.lo.toUInt32) &&& q.mask = 0 :=
          u32_and_eq_zero_of_subset hshiftSub hqF
        exact decodeField_or_disjoint word (val <<< f.lo.toUInt32) q hqHi hshiftQ0
      · intro g hg
        cases hg with
        | head =>
          refine ⟨val, hfind, ?_⟩
          have hrestDisjF : ∀ r ∈ rest, r.mask &&& f.mask = 0 := fun r hr =>
            u32_and_comm_zero ((List.pairwise_cons.mp hpwAll).1 r hr).2
          rw [houtDisj f hhiLe hrestDisjF]
          have hwordDisjF : word &&& f.mask = 0 :=
            u32_and_eq_zero_of_subset hsub (u32_and_comm_zero husedDisj0)
          exact decodeField_or_shift word val f hhiLe hvalPow hwordDisjF
        | tail _ hr =>
          exact houtFields g hr

private theorem validateEncodeValues_known
    (layoutName : String) (fields : List BitField)
    (vals : List (String × UInt32)) (seen : List String)
    (hv : validateEncodeValues layoutName fields vals seen = .ok ()) :
    ∀ p ∈ vals, ∃ f ∈ fields, f.name = p.1 := by
  induction vals generalizing seen with
  | nil => intro p hp; cases hp
  | cons p rest ih =>
    rcases p with ⟨fname, val⟩
    unfold validateEncodeValues at hv
    obtain ⟨_, hv⟩ := except_if_err_ok hv
    obtain ⟨hknown, hvRest⟩ := except_if_err_ok hv
    intro q hq
    cases hq with
    | head =>
      have hany : fields.any (fun f => decide (f.name = fname)) = true := by
        cases h : fields.any (fun f => decide (f.name = fname))
        · rw [h] at hknown; exact absurd rfl hknown
        · rfl
      obtain ⟨f, hf, hEq⟩ := List.any_eq_true.mp hany
      exact ⟨f, hf, of_decide_eq_true hEq⟩
    | tail _ hmem =>
      exact ih (fname :: seen) hvRest q hmem

private theorem pairwise_map_name_of_fields {fs : List BitField}
    (hpw : fs.Pairwise (fun a b => a.name ≠ b.name ∧ a.mask &&& b.mask = 0)) :
    (fs.map BitField.name).Pairwise (· ≠ ·) := by
  induction hpw with
  | nil => exact List.Pairwise.nil
  | @cons a tl ha _ ih =>
    exact List.Pairwise.cons (fun _ hnm => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hnm
      exact (ha b hb).1) ih

private theorem find?_eq_some_of_mem_nodup {α : Type} (key : α → String)
    (xs : List α) (x : α)
    (hnodup : (xs.map key).Pairwise (· ≠ ·)) (hmem : x ∈ xs) :
    xs.find? (fun y => decide (key y = key x)) = some x := by
  induction xs with
  | nil => cases hmem
  | cons hd tl ih =>
    have hpw := List.pairwise_cons.mp hnodup
    cases hmem with
    | head => simp only [List.find?, decide_true]
    | tail _ htl =>
      have hne : key hd ≠ key x := hpw.1 (key x) (List.mem_map_of_mem htl)
      simp only [List.find?, decide_eq_false hne]
      exact ih hpw.2 htl

private theorem validateWordLayout_sound {layout : WordLayout} {finalMask : UInt32}
    (h : validateWordLayout layout = .ok finalMask) :
    layout.fixedValue &&& ~~~layout.fixedMask = 0 ∧
    validateWordLayoutFields layout.name layout.fixedMask layout.fields.toList layout.fixedMask [] = .ok finalMask ∧
    (layout.fields.toList.map BitField.name).Pairwise (· ≠ ·) := by
  unfold validateWordLayout at h
  obtain ⟨hfixSub, hvalFields⟩ := except_if_err_ok h
  obtain ⟨_, _, hpw⟩ := validateWordLayoutFields_sound layout.name layout.fixedMask
    layout.fields.toList layout.fixedMask finalMask [] hvalFields
  exact ⟨u32_eq_zero_of_not_bne hfixSub, hvalFields, pairwise_map_name_of_fields hpw⟩

/-- General kernel-clean round-trip theorem on production `Vane.Register.encodeWord` and
    `Vane.Register.decodeFieldChecked`: for ANY `WordLayout`, any word successfully encoded by
    `encodeWord` passes `validateWordBits` and decodes every supplied field back identically. -/
theorem encodeWord_decodeFieldChecked
    (layout : WordLayout) (values : Array (String × UInt32)) (w : UInt32)
    (fname : String) (val : UInt32)
    (henc : encodeWord layout values = .ok w)
    (hfind : values.toList.find? (fun p => decide (p.1 = fname)) = some (fname, val)) :
    decodeFieldChecked layout w fname = .ok val := by
  unfold encodeWord at henc
  obtain ⟨finalMask, hvalLayout, henc⟩ := except_bind_ok henc
  obtain ⟨⟨⟩, hvalVals, hencFields⟩ := except_bind_ok henc
  obtain ⟨hfixSub0, hvalFields, hnodupFields⟩ := validateWordLayout_sound hvalLayout
  obtain ⟨hwSub, hwFix, _, hwFields⟩ :=
    encodeWordFields_sound layout.name layout.fixedMask layout.fixedValue
      values.toList layout.fields.toList layout.fixedMask finalMask
      layout.fixedValue w [] hvalFields hfixSub0 (u32_and_self_of_subset hfixSub0) hencFields
  obtain ⟨f, hfMem, hfName⟩ := validateEncodeValues_known layout.name layout.fields.toList
    values.toList [] hvalVals (fname, val) (List.mem_of_find?_eq_some hfind)
  dsimp only at hfName
  have hfindField : findBitField? layout.fields.toList fname = some f := by
    rw [← hfName]; exact find?_eq_some_of_mem_nodup BitField.name layout.fields.toList f hnodupFields hfMem
  obtain ⟨val', hfind', hdec⟩ := hwFields f hfMem
  rw [hfName, hfind] at hfind'; cases hfind'
  unfold decodeFieldChecked validateWordBits
  rw [hvalLayout]
  simp only [bind, Except.bind, hwFix, hwSub, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hfindField, hdec]

-- ============================================================================
-- Generalized encodeWord / decodeFieldChecked round-trip infrastructure
-- ============================================================================

theorem u32_not_ge_of_lt {x k : UInt32} (h : x < k) : ¬ x.toNat ≥ k.toNat :=
  Nat.not_le.mpr (UInt32.lt_iff_toNat_lt.mp h)

theorem u32_toNat_lt {x k : UInt32} (h : x < k) : x.toNat < k.toNat :=
  UInt32.lt_iff_toNat_lt.mp h

/-- Raw bit-packing loop matching `encodeWordFields` when field names and bounds are verified. -/
@[expose] def encodeWordRaw : List BitField → List (String × UInt32) → UInt32 → UInt32
  | [], _, word => word
  | f :: fs, (_, val) :: vs, word => encodeWordRaw fs vs (word ||| (val <<< f.lo.toUInt32))
  | _, _, word => word

/-- Right-associated conjunction of per-field width bounds `val.toNat < 2 ^ f.width`. -/
@[expose] def ValuesInBounds : List BitField → List (String × UInt32) → Prop
  | [], [] => True
  | [f], [(_, val)] => val.toNat < 2 ^ f.width
  | f :: f' :: fs, (_, val) :: v' :: vs =>
    val.toNat < 2 ^ f.width ∧ ValuesInBounds (f' :: fs) (v' :: vs)
  | _, _ => False

/-- Right-associated conjunction of `decodeFieldChecked layout w fname = .ok val` over a field list. -/
@[expose] def DecodeFieldsAll (layout : WordLayout) (w : UInt32) : List (String × UInt32) → Prop
  | [] => True
  | [(fname, val)] => decodeFieldChecked layout w fname = .ok val
  | (fname, val) :: p :: rest =>
    decodeFieldChecked layout w fname = .ok val ∧ DecodeFieldsAll layout w (p :: rest)

private theorem validateEncodeValues_ok_of_nodup
    (layoutName : String) (fields : List BitField)
    (vals : List (String × UInt32)) (seen : List String)
    (hknown : ∀ p ∈ vals, p.1 ∈ fields.map BitField.name)
    (hdisj : ∀ p ∈ vals, p.1 ∉ seen)
    (hnodup : (vals.map Prod.fst).Pairwise (· ≠ ·)) :
    validateEncodeValues layoutName fields vals seen = .ok () := by
  induction vals generalizing seen with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨fname, val⟩
    unfold validateEncodeValues
    have hnotSeen : seen.any (fun nm => decide (nm = fname)) = false := by
      cases h : seen.any (fun nm => decide (nm = fname)) with
      | false => rfl
      | true =>
        obtain ⟨nm, hnm, heq⟩ := List.any_eq_true.mp h
        exact absurd ((of_decide_eq_true heq) ▸ hnm) (hdisj (fname, val) List.mem_cons_self)
    have hmemFields : fields.any (fun f => decide (f.name = fname)) = true := by
      obtain ⟨f, hf, hfn⟩ := List.mem_map.mp (hknown (fname, val) List.mem_cons_self)
      exact List.any_eq_true.mpr ⟨f, hf, decide_eq_true hfn⟩
    simp only [hnotSeen, hmemFields, Bool.false_eq_true, ↓reduceIte, Bool.not_true]
    have hpwCons := List.pairwise_cons.mp hnodup
    exact ih (fname :: seen)
      (fun q hq => hknown q (List.mem_cons_of_mem _ hq))
      (fun q hq hqSeen => by
        cases hqSeen with
        | head => exact hpwCons.1 q.1 (List.mem_map_of_mem hq) rfl
        | tail _ htl => exact hdisj q (List.mem_cons_of_mem _ hq) htl)
      hpwCons.2

private theorem encodeWordFields_eq_ok_of_bounds
    (layoutName : String) (allVals : List (String × UInt32))
    (hnodup : (allVals.map Prod.fst).Pairwise (· ≠ ·))
    (fs : List BitField) (vs : List (String × UInt32)) (word : UInt32)
    (hsub : ∀ p ∈ vs, p ∈ allVals)
    (hnames : vs.map Prod.fst = fs.map BitField.name)
    (hbounds : ValuesInBounds fs vs) :
    encodeWordFields layoutName allVals fs word = .ok (encodeWordRaw fs vs word) := by
  induction fs generalizing vs word with
  | nil => cases vs with | nil => rfl | cons _ _ => cases hnames
  | cons f rest ih =>
    cases vs with
    | nil => cases hnames
    | cons p vrest =>
      rcases p with ⟨fname, val⟩
      injection hnames with hfn hnamesRest
      obtain ⟨hvalLt, hboundsRest⟩ : val.toNat < 2 ^ f.width ∧ ValuesInBounds rest vrest := by
        cases rest with
        | nil => cases vrest with | nil => exact ⟨hbounds, trivial⟩ | cons _ _ => cases hnamesRest
        | cons _ _ => cases vrest with | nil => cases hnamesRest | cons _ _ => exact hbounds
      have hfind : allVals.find? (fun q => decide (q.1 = f.name)) = some (f.name, val) :=
        find?_eq_some_of_mem_nodup Prod.fst allVals (f.name, val) hnodup
          (hfn ▸ hsub (fname, val) List.mem_cons_self)
      have hnotGe : ¬ val.toNat ≥ (1 : Nat) <<< f.width := by
        rw [Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.not_le.mpr hvalLt
      unfold encodeWordFields encodeWordRaw
      simp only [hfind, hnotGe, ↓reduceIte]
      exact ih vrest (word ||| (val <<< f.lo.toUInt32))
        (fun q hq => hsub q (List.mem_cons_of_mem _ hq)) hnamesRest hboundsRest

private theorem values_nodup_of_valid
    (layout : WordLayout) (values : Array (String × UInt32))
    (hvalid : (validateWordLayout layout).isOk = true)
    (hnames : values.toList.map Prod.fst = layout.fields.toList.map BitField.name) :
    (values.toList.map Prod.fst).Pairwise (· ≠ ·) :=
  let ⟨_, hvl⟩ := validateWordLayout_ok_of_isOk hvalid
  hnames ▸ (validateWordLayout_sound hvl).2.2

private theorem decodeFieldsAll_of_encodeWord
    (layout : WordLayout) (values : Array (String × UInt32)) (w : UInt32)
    (henc : encodeWord layout values = .ok w)
    (hnodup : (values.toList.map Prod.fst).Pairwise (· ≠ ·))
    (vs : List (String × UInt32)) (hsub : ∀ p ∈ vs, p ∈ values.toList) :
    DecodeFieldsAll layout w vs := by
  induction vs with
  | nil => trivial
  | cons p rest ih =>
    have hp := encodeWord_decodeFieldChecked layout values w p.1 p.2 henc
      (find?_eq_some_of_mem_nodup Prod.fst values.toList p hnodup (hsub p List.mem_cons_self))
    cases rest with
    | nil => exact hp
    | cons q tl => exact ⟨hp, ih (fun r hr => hsub r (List.mem_cons_of_mem _ hr))⟩

/-- Exact encoding theorem for any valid `WordLayout`: given matching field names and per-field
    width bounds (`ValuesInBounds`), `encodeWord` succeeds and produces `encodeWordRaw`. -/
theorem encodeWord_eq_ok_of_bounds
    (layout : WordLayout) (values : Array (String × UInt32))
    (hvalid : (validateWordLayout layout).isOk = true)
    (hnames : values.toList.map Prod.fst = layout.fields.toList.map BitField.name)
    (hbounds : ValuesInBounds layout.fields.toList values.toList) :
    encodeWord layout values = .ok (encodeWordRaw layout.fields.toList values.toList layout.fixedValue) := by
  obtain ⟨finalMask, hvl⟩ := validateWordLayout_ok_of_isOk hvalid
  have hnodup := values_nodup_of_valid layout values hvalid hnames
  have hvalVals : validateEncodeValues layout.name layout.fields.toList values.toList [] = .ok () :=
    validateEncodeValues_ok_of_nodup layout.name layout.fields.toList values.toList []
      (fun p hp => by rw [← hnames]; exact List.mem_map_of_mem hp)
      (fun _ _ h => False.elim (List.not_mem_nil h)) hnodup
  unfold encodeWord
  rw [hvl]
  simp only [bind, Except.bind, hvalVals]
  exact encodeWordFields_eq_ok_of_bounds layout.name values.toList hnodup
    layout.fields.toList values.toList layout.fixedValue (fun _ h => h) hnames hbounds

/-- Parameterized round-trip theorem for any valid `WordLayout`: given matching field names
    and per-field width bounds (`ValuesInBounds`), `encodeWord` succeeds and every field
    decodes back identically via `decodeFieldChecked`. -/
theorem encodeWord_roundTrip_of_bounds
    (layout : WordLayout) (values : Array (String × UInt32))
    (hvalid : (validateWordLayout layout).isOk = true)
    (hnames : values.toList.map Prod.fst = layout.fields.toList.map BitField.name)
    (hbounds : ValuesInBounds layout.fields.toList values.toList) :
    ∃ w, encodeWord layout values = .ok w ∧
         DecodeFieldsAll layout w values.toList :=
  let henc := encodeWord_eq_ok_of_bounds layout values hvalid hnames hbounds
  let hnodup := values_nodup_of_valid layout values hvalid hnames
  ⟨_, henc, decodeFieldsAll_of_encodeWord layout values _ henc hnodup values.toList (fun _ h => h)⟩

-- ============================================================================
-- Concrete round-trip theorems on the REAL production WordLayout definitions
-- (zero shadow layouts, zero bv_decide, zero custom axioms)
-- ============================================================================

theorem neTile_roundTrip (ocg fat wu : UInt32)
    (hocg : ocg < 8) (hfat : fat < 2) (hwu : wu < 4) :
    ∃ w, encodeWord neTileLayout #[("ocg", ocg), ("fat", fat), ("WU", wu)] = .ok w ∧
         decodeFieldChecked neTileLayout w "ocg" = .ok ocg ∧
         decodeFieldChecked neTileLayout w "fat" = .ok fat ∧
         decodeFieldChecked neTileLayout w "WU" = .ok wu :=
  encodeWord_roundTrip_of_bounds neTileLayout _ neTileLayout_valid rfl
    ⟨u32_toNat_lt hocg, u32_toNat_lt hfat, u32_toNat_lt hwu⟩

theorem neOp_roundTrip (bias relu lut edgePad : UInt32)
    (hbias : bias < 2) (hrelu : relu < 2) (hlut : lut < 2) (he : edgePad < 2) :
    ∃ w, encodeWord neOpLayout #[("biasInKernel", bias), ("relu", relu), ("lut", lut), ("edgePad", edgePad)] = .ok w ∧
         decodeFieldChecked neOpLayout w "biasInKernel" = .ok bias ∧
         decodeFieldChecked neOpLayout w "relu" = .ok relu ∧
         decodeFieldChecked neOpLayout w "lut" = .ok lut ∧
         decodeFieldChecked neOpLayout w "edgePad" = .ok edgePad :=
  encodeWord_roundTrip_of_bounds neOpLayout _ neOpLayout_valid rfl
    ⟨u32_toNat_lt hbias, u32_toNat_lt hrelu, u32_toNat_lt hlut, u32_toNat_lt he⟩

theorem neActOp_roundTrip (noShift relu lut : UInt32)
    (hns : noShift < 2) (hrelu : relu < 2) (hlut : lut < 2) :
    ∃ w, encodeWord neActOpLayout #[("noShift", noShift), ("relu", relu), ("lut", lut)] = .ok w ∧
         decodeFieldChecked neActOpLayout w "noShift" = .ok noShift ∧
         decodeFieldChecked neActOpLayout w "relu" = .ok relu ∧
         decodeFieldChecked neActOpLayout w "lut" = .ok lut :=
  encodeWord_roundTrip_of_bounds neActOpLayout _ neActOpLayout_valid rfl
    ⟨u32_toNat_lt hns, u32_toNat_lt hrelu, u32_toNat_lt hlut⟩

theorem peTile_roundTrip (k m : UInt32) (hk : k < 16) (hm : m < 16) :
    ∃ w, encodeWord peTileLayout #[("k", k), ("m", m)] = .ok w ∧
         decodeFieldChecked peTileLayout w "k" = .ok k ∧
         decodeFieldChecked peTileLayout w "m" = .ok m :=
  encodeWord_roundTrip_of_bounds peTileLayout _ peTileLayout_valid rfl
    ⟨u32_toNat_lt hk, u32_toNat_lt hm⟩

theorem peBcast_roundTrip (s1w s1h s1c s2w s2h s2c : UInt32)
    (h1w : s1w < 2) (h1h : s1h < 2) (h1c : s1c < 2)
    (h2w : s2w < 2) (h2h : s2h < 2) (h2c : s2c < 2) :
    ∃ w, encodeWord peBcastLayout #[
            ("src1W", s1w), ("src1H", s1h), ("src1C", s1c),
            ("src2W", s2w), ("src2H", s2h), ("src2C", s2c)
          ] = .ok w ∧
         decodeFieldChecked peBcastLayout w "src1W" = .ok s1w ∧
         decodeFieldChecked peBcastLayout w "src1H" = .ok s1h ∧
         decodeFieldChecked peBcastLayout w "src1C" = .ok s1c ∧
         decodeFieldChecked peBcastLayout w "src2W" = .ok s2w ∧
         decodeFieldChecked peBcastLayout w "src2H" = .ok s2h ∧
         decodeFieldChecked peBcastLayout w "src2C" = .ok s2c :=
  encodeWord_roundTrip_of_bounds peBcastLayout _ peBcastLayout_valid rfl
    ⟨u32_toNat_lt h1w, u32_toNat_lt h1h, u32_toNat_lt h1c,
     u32_toNat_lt h2w, u32_toNat_lt h2h, u32_toNat_lt h2c⟩

theorem resCfg_roundTrip (mode direct p : UInt32)
    (hmode : mode < 4) (hdir : direct < 2) (hp : p < 16) :
    ∃ w, encodeWord resCfgLayout #[("mode", mode), ("direct", direct), ("P", p)] = .ok w ∧
         decodeFieldChecked resCfgLayout w "mode" = .ok mode ∧
         decodeFieldChecked resCfgLayout w "direct" = .ok direct ∧
         decodeFieldChecked resCfgLayout w "P" = .ok p :=
  encodeWord_roundTrip_of_bounds resCfgLayout _ resCfgLayout_valid rfl
    ⟨u32_toNat_lt hmode, u32_toNat_lt hdir, u32_toNat_lt hp⟩

theorem kernelStage_roundTrip (sparse stage : UInt32)
    (hsp : sparse < 2) (hst : stage < 256) :
    ∃ w, encodeWord kernelStageLayout #[("sparse", sparse), ("stage", stage)] = .ok w ∧
         decodeFieldChecked kernelStageLayout w "sparse" = .ok sparse ∧
         decodeFieldChecked kernelStageLayout w "stage" = .ok stage :=
  encodeWord_roundTrip_of_bounds kernelStageLayout _ kernelStageLayout_valid rfl
    ⟨u32_toNat_lt hsp, u32_toNat_lt hst⟩

theorem taskHeader0_roundTrip (taskId taskWords : UInt32)
    (hid : taskId < 65536) (hw : taskWords < 2048) :
    ∃ w, encodeWord taskHeader0Layout #[("taskId", taskId), ("taskWords", taskWords)] = .ok w ∧
         decodeFieldChecked taskHeader0Layout w "taskId" = .ok taskId ∧
         decodeFieldChecked taskHeader0Layout w "taskWords" = .ok taskWords :=
  encodeWord_roundTrip_of_bounds taskHeader0Layout _ taskHeader0Layout_valid rfl
    ⟨u32_toNat_lt hid, u32_toNat_lt hw⟩

theorem taskHeader8_roundTrip (ene : UInt32) (hene : ene < 8) :
    ∃ w, encodeWord taskHeader8Layout #[("ene", ene)] = .ok w ∧
         decodeFieldChecked taskHeader8Layout w "ene" = .ok ene :=
  encodeWord_roundTrip_of_bounds taskHeader8Layout _ taskHeader8Layout_valid rfl
    (u32_toNat_lt hene)

theorem neCommon_roundTrip (kind shPref shMin shMax f wide3x3 : UInt32)
    (hk : kind < 256) (hsp : shPref < 8) (hsmn : shMin < 8)
    (hsmx : shMax < 8) (hf : f < 8) (hw : wide3x3 < 2) :
    ∃ w, encodeWord neCommonLayout #[
            ("kind", kind), ("shPref", shPref), ("shMin", shMin),
            ("shMax", shMax), ("F", f), ("wide3x3", wide3x3)
          ] = .ok w ∧
         decodeFieldChecked neCommonLayout w "kind" = .ok kind ∧
         decodeFieldChecked neCommonLayout w "shPref" = .ok shPref ∧
         decodeFieldChecked neCommonLayout w "shMin" = .ok shMin ∧
         decodeFieldChecked neCommonLayout w "shMax" = .ok shMax ∧
         decodeFieldChecked neCommonLayout w "F" = .ok f ∧
         decodeFieldChecked neCommonLayout w "wide3x3" = .ok wide3x3 :=
  encodeWord_roundTrip_of_bounds neCommonLayout _ neCommonLayout_valid rfl
    ⟨u32_toNat_lt hk, u32_toNat_lt hsp, u32_toNat_lt hsmn,
     u32_toNat_lt hsmx, u32_toNat_lt hf, u32_toNat_lt hw⟩

theorem convCfg_roundTrip (kw kh sx sy pl pt hx vy : UInt32)
    (hkw : kw < 64) (hkh : kh < 128) (hsx : sx < 4) (hsy : sy < 4)
    (hpl : pl < 32) (hpt : pt < 64) (hhx : hx < 4) (hvy : vy < 4) :
    ∃ w, encodeWord convCfgLayout #[
            ("kw", kw), ("kh", kh), ("sx", sx), ("sy", sy),
            ("pl", pl), ("pt", pt), ("hx", hx), ("vy", vy)
          ] = .ok w ∧
         decodeFieldChecked convCfgLayout w "kw" = .ok kw ∧
         decodeFieldChecked convCfgLayout w "kh" = .ok kh ∧
         decodeFieldChecked convCfgLayout w "sx" = .ok sx ∧
         decodeFieldChecked convCfgLayout w "sy" = .ok sy ∧
         decodeFieldChecked convCfgLayout w "pl" = .ok pl ∧
         decodeFieldChecked convCfgLayout w "pt" = .ok pt ∧
         decodeFieldChecked convCfgLayout w "hx" = .ok hx ∧
         decodeFieldChecked convCfgLayout w "vy" = .ok vy :=
  encodeWord_roundTrip_of_bounds convCfgLayout _ convCfgLayout_valid rfl
    ⟨u32_toNat_lt hkw, u32_toNat_lt hkh, u32_toNat_lt hsx,
     u32_toNat_lt hsy, u32_toNat_lt hpl, u32_toNat_lt hpt,
     u32_toNat_lt hhx, u32_toNat_lt hvy⟩

end Vane.Proofs
