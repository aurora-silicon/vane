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

/-- `alignUp n m` never shrinks `n`. -/
theorem alignUp_ge (n m : Nat) : n ≤ alignUp n m := by
  unfold alignUp
  split
  · exact Nat.le_refl n
  · dsimp only
    split
    · exact Nat.le_refl n
    · exact Nat.le_add_right n _

/-- For any positive alignment `m > 0`, `alignUp n m` is an exact multiple of `m`. -/
theorem alignUp_dvd (n m : Nat) (hm : m > 0) : alignUp n m % m = 0 := by
  unfold alignUp
  rw [beq_false_of_ne (Nat.ne_of_gt hm)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · exact beq_iff_eq.mp ‹_›
  · rw [← Nat.mod_add_mod, Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt n hm)), Nat.mod_self]

/-- `alignUp n 64` is always 64-byte aligned. -/
theorem alignUp_dvd_64 (n : Nat) : alignUp n 64 % 64 = 0 :=
  alignUp_dvd n 64 (Nat.zero_lt_succ 63)

/-- If `n` is already a multiple of `m`, `alignUp n m = n`. -/
theorem alignUp_of_dvd {n m : Nat} (hd : n % m = 0) : alignUp n m = n := by
  unfold alignUp
  split
  · rfl
  · simp only [hd, beq_self_eq_true, ↓reduceIte]

/-- Adding an exact multiple of `m` commutes with `alignUp · m`. -/
theorem alignUp_add_dvd (n k m : Nat) (hk : k % m = 0) :
    alignUp (n + k) m = alignUp n m + k := by
  unfold alignUp
  split
  · rfl
  · dsimp only
    rw [show (n + k) % m = n % m by rw [Nat.add_mod, hk, Nat.add_zero, Nat.mod_mod]]
    split
    · rfl
    · exact Nat.add_right_comm n k (m - n % m)

/-- If `a ≤ b` and `b` is a multiple of `m`, then `alignUp a m ≤ b`. -/
theorem alignUp_le_of_le_dvd {a b m : Nat} (hle : a ≤ b) (hdvd : b % m = 0) :
    alignUp a m ≤ b := by
  unfold alignUp
  split
  · exact hle
  · rename_i hm0
    have hm : 0 < m := Nat.pos_of_ne_zero (by simpa using hm0)
    dsimp only
    split
    · exact hle
    · rename_i hne
      have hremNe : a % m ≠ 0 := by simpa using hne
      have hlt : a < b := Nat.lt_of_le_of_ne hle fun heq => hremNe (heq ▸ hdvd)
      have hdivA := Nat.div_add_mod a m
      have hdivB := Nat.div_add_mod b m
      rw [hdvd, Nat.add_zero] at hdivB
      have hltDiv : a / m < b / m := ProofHelpers.div_lt_div_of_lt_dvd hlt hdvd
      have hEq : a + (m - a % m) = m * (a / m + 1) :=
        calc a + (m - a % m)
            = m * (a / m) + a % m + (m - a % m) := by rw [hdivA]
          _ = m * (a / m) + (a % m + (m - a % m)) := Nat.add_assoc _ _ _
          _ = m * (a / m) + m := by rw [Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt a hm))]
          _ = m * (a / m + 1) := by rw [Nat.mul_add, Nat.mul_one]
      rw [hEq, ← hdivB]
      exact Nat.mul_le_mul_left m hltDiv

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
    (h : (x >>= f) = .ok v) : ∃ a, x = .ok a ∧ f a = .ok v := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

theorem except_if_err_ok {α : Type} {c : Prop} [Decidable c] {e : String}
    {k : Except String α} {v : α}
    (h : (if c then Except.error e else k) = .ok v) : ¬ c ∧ k = .ok v := by
  by_cases hc : c
  · simp [hc] at h
  · simp [hc] at h
    exact ⟨hc, h⟩

theorem except_if_do_throw_ok {α β : Type} {c : Prop} [Decidable c] {e : String}
    {t : β → Except String α} {k : Except String α} {v : α}
    (h : (if c then (throw e >>= t) else k) = .ok v) : ¬ c ∧ k = .ok v := by
  by_cases hc : c
  · simp [hc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp [hc] at h
    exact ⟨hc, h⟩

private theorem validateWordLayoutFields_name_irrel
    (n1 n2 : String) (fixedMask : UInt32)
    (fs : List BitField) (usedMask finalMask : UInt32) (seen : List String)
    (h : validateWordLayoutFields n1 fixedMask fs usedMask seen = .ok finalMask) :
    validateWordLayoutFields n2 fixedMask fs usedMask seen = .ok finalMask := by
  induction fs generalizing usedMask seen with
  | nil => simpa [validateWordLayoutFields] using h
  | cons f rest ih =>
    unfold validateWordLayoutFields at h ⊢
    obtain ⟨h1, h⟩ := except_if_err_ok h
    obtain ⟨h2, h⟩ := except_if_err_ok h
    obtain ⟨h3, h⟩ := except_if_err_ok h
    dsimp only at h ⊢
    obtain ⟨h4, h⟩ := except_if_err_ok h
    obtain ⟨h5, hrest⟩ := except_if_err_ok h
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
  cases hok : validateWordLayout l1 with
  | error e => rw [hok] at h; cases h
  | ok m =>
    unfold validateWordLayout at hok ⊢
    obtain ⟨hfix, hfields⟩ := except_if_err_ok hok
    rw [← hfm, ← hfv, ← hfs, ite_eq_right hfix,
        validateWordLayoutFields_name_irrel l1.name l2.name l1.fixedMask l1.fields.toList
          l1.fixedMask m [] hfields]
    rfl

theorem taskHeader0Layout_valid : (validateWordLayout taskHeader0Layout).isOk = true := by decide
theorem taskHeader8Layout_valid : (validateWordLayout taskHeader8Layout).isOk = true := by decide
theorem convCfgLayout_valid : (validateWordLayout convCfgLayout).isOk = true := by decide
theorem dwGroupsLayout_valid : (validateWordLayout dwGroupsLayout).isOk = true := by decide
theorem neCommonLayout_valid : (validateWordLayout neCommonLayout).isOk = true := by decide
theorem neTileLayout_valid : (validateWordLayout neTileLayout).isOk = true := by decide
theorem src1CfgLayout_valid : (validateWordLayout src1CfgLayout).isOk = true := by decide
theorem resCfgLayout_valid : (validateWordLayout resCfgLayout).isOk = true := by decide
theorem neCfgLayout_h16_valid : (validateWordLayout (neCfgLayout .h16)).isOk = true := by decide
theorem neCfgLayout_h17_valid : (validateWordLayout (neCfgLayout .h17)).isOk = true := by decide
theorem neOpLayout_valid : (validateWordLayout neOpLayout).isOk = true := by decide
theorem neActOpLayout_valid : (validateWordLayout neActOpLayout).isOk = true := by decide
theorem neActShiftEnLayout_valid : (validateWordLayout neActShiftEnLayout).isOk = true := by decide
theorem peCommonLayout_valid : (validateWordLayout peCommonLayout).isOk = true := by decide
theorem peTileLayout_valid : (validateWordLayout peTileLayout).isOk = true := by decide
theorem peBcastLayout_valid : (validateWordLayout peBcastLayout).isOk = true := by decide
theorem kernelStageLayout_valid : (validateWordLayout kernelStageLayout).isOk = true := by decide
theorem dim16Layout_valid (name : String) : (validateWordLayout (dim16Layout name)).isOk = true :=
  validateWordLayout_isOk_of_name_irrel (l1 := dim16Layout "") rfl rfl rfl (by decide)
theorem u32Layout_valid (name : String) : (validateWordLayout (u32Layout name)).isOk = true :=
  validateWordLayout_isOk_of_name_irrel (l1 := u32Layout "") rfl rfl rfl (by decide)
theorem scalarBiasLayout_valid : (validateWordLayout scalarBiasLayout).isOk = true := by decide
theorem neScaleLayout_valid : (validateWordLayout neScaleLayout).isOk = true := by decide
theorem src1DepLayout_valid : (validateWordLayout src1DepLayout).isOk = true := by decide
theorem dmaFmtLayout_valid (name : String) : (validateWordLayout (dmaFmtLayout name)).isOk = true :=
  validateWordLayout_isOk_of_name_irrel (l1 := dmaFmtLayout "") rfl rfl rfl (by decide)
theorem resDepLayout_valid : (validateWordLayout resDepLayout).isOk = true := by decide
theorem chunkSlotLayout_valid : (validateWordLayout chunkSlotLayout).isOk = true := by decide
theorem out2Layout_valid : (validateWordLayout out2Layout).isOk = true := by decide
theorem taskHeader2Layout_valid : (validateWordLayout taskHeader2Layout).isOk = true := by decide
theorem taskHeader8MultiLayout_valid : (validateWordLayout taskHeader8MultiLayout).isOk = true := by decide
theorem resCfgMultiLayout_valid : (validateWordLayout resCfgMultiLayout).isOk = true := by decide
theorem kernelStageMultiLayout_valid : (validateWordLayout kernelStageMultiLayout).isOk = true := by decide
theorem portCfgMultiLayout_valid (name : String) : (validateWordLayout (portCfgMultiLayout name)).isOk = true :=
  validateWordLayout_isOk_of_name_irrel (l1 := portCfgMultiLayout "") rfl rfl rfl (by decide)
theorem srcDepMultiLayout_valid (name : String) : (validateWordLayout (srcDepMultiLayout name)).isOk = true :=
  validateWordLayout_isOk_of_name_irrel (l1 := srcDepMultiLayout "") rfl rfl rfl (by decide)

-- Kernel-clean BitVec / UInt32 bitwise algebra helpers (zero bv_decide, zero custom axioms)

theorem u32_eq_of_bit_iff {a b : UInt32} :
    a = b ↔ ∀ (i : Nat) (hi : i < 32), a.toBitVec[i] = b.toBitVec[i] :=
  ⟨fun h _ _ => h ▸ rfl, fun h => UInt32.eq_of_toBitVec_eq (BitVec.eq_of_getElem_eq h)⟩

theorem u32_eq_of_bit_eq {a b : UInt32}
    (h : ∀ (i : Nat) (hi : i < 32), a.toBitVec[i] = b.toBitVec[i]) : a = b :=
  u32_eq_of_bit_iff.mpr h

theorem u32_bit_and (a b : UInt32) (i : Nat) (hi : i < 32) :
    (a &&& b).toBitVec[i] = (a.toBitVec[i] && b.toBitVec[i]) := by
  simp [UInt32.toBitVec_and, BitVec.getElem_and]

theorem u32_bit_or (a b : UInt32) (i : Nat) (hi : i < 32) :
    (a ||| b).toBitVec[i] = (a.toBitVec[i] || b.toBitVec[i]) := by
  simp [UInt32.toBitVec_or, BitVec.getElem_or]

theorem u32_bit_shiftLeft_of_lt (x : UInt32) (s i : Nat) (hs : s < 32) (hi : i < 32) (hlt : i < s) :
    (x <<< s.toUInt32).toBitVec[i] = false := by
  rw [BitVec.getElem_eq_testBit_toNat]
  change (x <<< s.toUInt32).toNat.testBit i = false
  have htoNatS : s.toUInt32.toNat = s := Nat.mod_eq_of_lt (Nat.lt_trans hs Nat.lt_two_pow_self)
  rw [UInt32.toNat_shiftLeft, htoNatS, Nat.mod_eq_of_lt hs]
  change ((x.toNat <<< s) % 2 ^ 32).testBit i = false
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  have hnot : ¬ s ≤ i := Nat.not_le.mpr hlt
  simp [hi, hnot]

private theorem u32_bit_not (a : UInt32) (i : Nat) (hi : i < 32) :
    (~~~a).toBitVec[i] = !a.toBitVec[i] := by
  simp [UInt32.toBitVec_not, BitVec.getElem_not]

private theorem u32_bit_zero (i : Nat) (hi : i < 32) :
    (0 : UInt32).toBitVec[i] = false := by
  simp

private theorem u32_and_eq_zero_of_subset {x m k : UInt32}
    (hsub : x &&& ~~~m = 0) (hdisj : m &&& k = 0) : x &&& k = 0 :=
  u32_eq_of_bit_iff.mpr fun i hi => by
    have h1 := u32_eq_of_bit_iff.mp hsub i hi
    have h2 := u32_eq_of_bit_iff.mp hdisj i hi
    simp only [u32_bit_and _ _ i hi, u32_bit_not _ i hi, u32_bit_zero i hi] at h1 h2 ⊢
    cases hx : x.toBitVec[i] <;> cases hm : m.toBitVec[i] <;> cases hk : k.toBitVec[i] <;>
      simp [hx, hm, hk] at h1 h2 ⊢

private theorem u32_or_subset {x y m1 m2 : UInt32}
    (hx : x &&& ~~~m1 = 0) (hy : y &&& ~~~m2 = 0) :
    (x ||| y) &&& ~~~(m1 ||| m2) = 0 :=
  u32_eq_of_bit_iff.mpr fun i hi => by
    have h1 := u32_eq_of_bit_iff.mp hx i hi
    have h2 := u32_eq_of_bit_iff.mp hy i hi
    simp only [u32_bit_and _ _ i hi, u32_bit_or _ _ i hi, u32_bit_not _ i hi, u32_bit_zero i hi] at h1 h2 ⊢
    cases hx' : x.toBitVec[i] <;> cases hy' : y.toBitVec[i] <;>
      cases hm1 : m1.toBitVec[i] <;> cases hm2 : m2.toBitVec[i] <;>
      simp [hx', hy', hm1, hm2] at h1 h2 ⊢

private theorem u32_subset_trans {a b c : UInt32}
    (hab : a &&& ~~~b = 0) (hbc : b &&& ~~~c = 0) : a &&& ~~~c = 0 :=
  u32_eq_of_bit_iff.mpr fun i hi => by
    have h1 := u32_eq_of_bit_iff.mp hab i hi
    have h2 := u32_eq_of_bit_iff.mp hbc i hi
    simp only [u32_bit_and _ _ i hi, u32_bit_not _ i hi, u32_bit_zero i hi] at h1 h2 ⊢
    cases ha : a.toBitVec[i] <;> cases hb : b.toBitVec[i] <;> cases hc : c.toBitVec[i] <;>
      simp [ha, hb, hc] at h1 h2 ⊢

private theorem u32_subset_or_left (a b : UInt32) : a &&& ~~~(a ||| b) = 0 :=
  u32_eq_of_bit_iff.mpr fun i hi => by
    simp only [u32_bit_and _ _ i hi, u32_bit_or _ _ i hi, u32_bit_not _ i hi, u32_bit_zero i hi]
    cases a.toBitVec[i] <;> cases b.toBitVec[i] <;> rfl

private theorem u32_subset_or_right (a b : UInt32) : b &&& ~~~(a ||| b) = 0 :=
  u32_eq_of_bit_iff.mpr fun i hi => by
    simp only [u32_bit_and _ _ i hi, u32_bit_or _ _ i hi, u32_bit_not _ i hi, u32_bit_zero i hi]
    cases a.toBitVec[i] <;> cases b.toBitVec[i] <;> rfl

private theorem u32_and_comm_zero {a b : UInt32} (h : a &&& b = 0) : b &&& a = 0 :=
  UInt32.and_comm b a ▸ h

private theorem u32_and_or_eq_of_disj {w x k v : UInt32}
    (hw : w &&& k = v) (hx : x &&& k = 0) : (w ||| x) &&& k = v := by
  have hdist : (w ||| x) &&& k = (w &&& k) ||| (x &&& k) :=
    UInt32.eq_of_toBitVec_eq (by
      simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.and_or_distrib_right])
  rw [hdist, hw, hx, UInt32.or_zero]

private theorem u32_and_self_of_subset {a m : UInt32} (h : a &&& ~~~m = 0) : a &&& m = a :=
  u32_eq_of_bit_iff.mpr fun i hi => by
    have h1 := u32_eq_of_bit_iff.mp h i hi
    simp only [u32_bit_and _ _ i hi, u32_bit_not _ i hi, u32_bit_zero i hi] at h1 ⊢
    cases ha : a.toBitVec[i] <;> cases hm : m.toBitVec[i] <;> simp [ha, hm] at h1 ⊢

/-- Helper: `testBit` of `(1 <<< w) - 1` is `decide (i < w)`. -/
theorem testBit_one_shift_sub_one (w i : Nat) :
    (((1 : Nat) <<< w) - 1).testBit i = decide (i < w) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]

/-- Helper: any `val < 2 ^ w` has zero bits at positions `i ≥ w`. -/
theorem testBit_eq_false_of_lt_two_pow {x w i : Nat} (hx : x < 2 ^ w) (hi : w ≤ i) :
    x.testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right Nat.zero_lt_two hi)

private theorem bitfield_maskNat_lt (f : BitField) (hhi : f.lo + f.width ≤ 32) :
    f.maskNat < 2 ^ 32 := by
  unfold BitField.maskNat
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul]
  have h1 : (2 ^ f.width - 1) * 2 ^ f.lo < 2 ^ f.width * 2 ^ f.lo :=
    Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one) (Nat.two_pow_pos _)
  rw [← Nat.pow_add] at h1
  exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.add_comm f.width f.lo ▸ hhi))

private theorem bitfield_mask_toNat (f : BitField) (hhi : f.lo + f.width ≤ 32) :
    f.mask.toNat = f.maskNat := by
  unfold BitField.mask
  change f.maskNat % 2 ^ 32 = f.maskNat
  exact Nat.mod_eq_of_lt (bitfield_maskNat_lt f hhi)

private theorem bitfield_rawMask_toNat (f : BitField) (hhi : f.lo + f.width ≤ 32) :
    ((((1 : Nat) <<< f.width) - 1).toUInt32).toNat = ((1 : Nat) <<< f.width) - 1 := by
  have hmaskLt : ((1 : Nat) <<< f.width) - 1 < 2 ^ 32 := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one)
      (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_trans (Nat.le_add_left _ _) hhi))
  exact Nat.mod_eq_of_lt hmaskLt

private theorem testBit_eq_false_of_and_mask_eq_zero {x : UInt32} {f : BitField} {i : Nat}
    (hhi : f.lo + f.width ≤ 32) (hi : i < f.width) (hdisj : x &&& f.mask = 0) :
    x.toNat.testBit (f.lo + i) = false := by
  have h0 : (x &&& f.mask).toNat.testBit (f.lo + i) = false := by
    rw [hdisj]; simp
  rw [UInt32.toNat_and, bitfield_mask_toNat f hhi, Nat.testBit_and] at h0
  have hmaskBit : f.maskNat.testBit (f.lo + i) = true := by
    unfold BitField.maskNat
    rw [Nat.testBit_shiftLeft]
    simp [Nat.le_add_right, Nat.add_sub_cancel_left, testBit_one_shift_sub_one, hi]
  rw [hmaskBit, Bool.and_true] at h0
  exact h0

/-- Every bit set in `val <<< f.lo` (for `val < 2^f.width`, `f.lo + f.width ≤ 32`) lies inside `f.mask`. -/
private theorem val_shiftLeft_subset_mask (val : UInt32) (f : BitField)
    (hhi : f.lo + f.width ≤ 32) (hval : val.toNat < 2 ^ f.width) :
    (val <<< f.lo.toUInt32) &&& ~~~f.mask = 0 :=
  u32_eq_of_bit_iff.mpr fun i hi => by
    simp only [u32_bit_and _ _ i hi, u32_bit_not _ i hi, u32_bit_zero i hi]
    have htoNatLo : f.lo.toUInt32.toNat = f.lo :=
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hhi) Nat.lt_two_pow_self)
    have hbitL : (val <<< f.lo.toUInt32).toBitVec[i] = (val <<< f.lo.toUInt32).toNat.testBit i := by
      rw [BitVec.getElem_eq_testBit_toNat]; rfl
    have hbitM : f.mask.toBitVec[i] = f.mask.toNat.testBit i := by
      rw [BitVec.getElem_eq_testBit_toNat]; rfl
    rw [hbitL, hbitM, UInt32.toNat_shiftLeft, htoNatLo, bitfield_mask_toNat f hhi]
    by_cases h32 : f.lo = 32
    · have hw0 : f.width = 0 := Nat.le_zero.mp (Nat.add_le_add_iff_left.mp (h32 ▸ hhi))
      rw [hw0] at hval
      have hv0 : val.toNat = 0 := Nat.lt_one_iff.mp hval
      simp [hv0]
    · have hloLt : f.lo < 32 := Nat.lt_of_le_of_ne (Nat.le_trans (Nat.le_add_right _ _) hhi) h32
      rw [Nat.mod_eq_of_lt hloLt]
      have hmod2 : (val.toNat <<< f.lo) % 4294967296 = (val.toNat <<< f.lo) % 2 ^ 32 := rfl
      rw [hmod2, Nat.testBit_mod_two_pow]
      simp only [hi, decide_true, Bool.true_and, Nat.testBit_shiftLeft]
      unfold BitField.maskNat
      rw [Nat.testBit_shiftLeft]
      by_cases hge : f.lo ≤ i
      · simp only [hge, decide_true, Bool.true_and, testBit_one_shift_sub_one]
        by_cases hlt : i - f.lo < f.width
        · simp [hlt]
        · have hvFalse : val.toNat.testBit (i - f.lo) = false :=
            testBit_eq_false_of_lt_two_pow hval (Nat.le_of_not_lt hlt)
          simp [hvFalse]
      · simp [hge]

/-- General bitfield round-trip theorem: OR-ing a width-bounded value `val < 2^f.width`
    shifted by `f.lo` into any disjoint `rest` (`rest &&& f.mask = 0`) decodes back to `val`. -/
theorem decodeField_or_shift (rest val : UInt32) (f : BitField)
    (hhi : f.lo + f.width ≤ 32)
    (hval : val.toNat < 2 ^ f.width)
    (hdisj : rest &&& f.mask = 0) :
    decodeField (rest ||| (val <<< f.lo.toUInt32)) f = val := by
  apply UInt32.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  have htoNatLo : f.lo.toUInt32.toNat = f.lo :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hhi) Nat.lt_two_pow_self)
  unfold decodeField
  rw [UInt32.toNat_and, UInt32.toNat_shiftRight, UInt32.toNat_or, UInt32.toNat_shiftLeft,
      bitfield_rawMask_toNat f hhi, htoNatLo, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or,
      testBit_one_shift_sub_one]
  by_cases hi : i < f.width
  · simp only [hi, decide_true, Bool.and_true]
    have hloLt : f.lo < 32 :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)) hhi
    rw [Nat.mod_eq_of_lt hloLt]
    have hloAdd : f.lo + i < 32 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) hhi
    rw [testBit_eq_false_of_and_mask_eq_zero hhi hi hdisj, Bool.false_or]
    have hmod2 : (val.toNat <<< f.lo) % 4294967296 = (val.toNat <<< f.lo) % 2 ^ 32 := rfl
    rw [hmod2, Nat.testBit_mod_two_pow]
    simp only [hloAdd, decide_true, Bool.true_and, Nat.testBit_shiftLeft,
      Nat.le_add_right, Nat.add_sub_cancel_left]
  · simp only [hi, decide_false, Bool.and_false]
    symm
    exact testBit_eq_false_of_lt_two_pow hval (Nat.le_of_not_lt hi)

/-- OR-ing bits disjoint from `f.mask` leaves `decodeField · f` unchanged. -/
theorem decodeField_or_disjoint (w x : UInt32) (f : BitField)
    (hhi : f.lo + f.width ≤ 32) (hdisj : x &&& f.mask = 0) :
    decodeField (w ||| x) f = decodeField w f := by
  apply UInt32.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  have htoNatLo : f.lo.toUInt32.toNat = f.lo :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hhi) Nat.lt_two_pow_self)
  unfold decodeField
  rw [UInt32.toNat_and, UInt32.toNat_and, UInt32.toNat_shiftRight, UInt32.toNat_shiftRight,
      UInt32.toNat_or, bitfield_rawMask_toNat f hhi, htoNatLo, Nat.testBit_and, Nat.testBit_and,
      Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_or, testBit_one_shift_sub_one]
  by_cases hi : i < f.width
  · simp only [hi, decide_true, Bool.and_true]
    have hloLt : f.lo < 32 :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)) hhi
    rw [Nat.mod_eq_of_lt hloLt, testBit_eq_false_of_and_mask_eq_zero hhi hi hdisj, Bool.or_false]
  · simp only [hi, decide_false, Bool.and_false]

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
    simp only [validateWordLayoutFields, Except.ok.injEq] at h
    subst h
    refine ⟨?_, ?_, List.Pairwise.nil⟩
    · exact UInt32.eq_of_toBitVec_eq (by
        simp only [UInt32.toBitVec_and, UInt32.toBitVec_not, UInt32.toBitVec_ofNat]
        exact BitVec.and_not_self _)
    · intro f hf; cases hf
  | cons f rest ih =>
    unfold validateWordLayoutFields at h
    obtain ⟨hw0, h⟩ := except_if_err_ok h
    obtain ⟨hhi, h⟩ := except_if_err_ok h
    obtain ⟨hseen, h⟩ := except_if_err_ok h
    dsimp only at h
    obtain ⟨hfix, h⟩ := except_if_err_ok h
    obtain ⟨hused, hrest⟩ := except_if_err_ok h
    have hfix0 : f.mask &&& fixedMask = 0 := by simpa using hfix
    have hused0 : f.mask &&& usedMask = 0 := by simpa using hused
    have hnotSeen : f.name ∉ seen := by
      intro hmem
      apply hseen
      rw [List.any_eq_true]
      exact ⟨f.name, hmem, by simp⟩
    obtain ⟨hmono, hall, hpw⟩ := ih (usedMask ||| f.mask) (f.name :: seen) hrest
    have husedSub : usedMask &&& ~~~finalMask = 0 :=
      u32_subset_trans (u32_subset_or_left usedMask f.mask) hmono
    have hfSub : f.mask &&& ~~~finalMask = 0 :=
      u32_subset_trans (u32_subset_or_right usedMask f.mask) hmono
    refine ⟨husedSub, ?_, List.Pairwise.cons ?_ hpw⟩
    · intro g hg
      cases hg with
      | head =>
        have hwNe : f.width ≠ 0 := by simpa using hw0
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
    simp only [validateWordLayoutFields, Except.ok.injEq] at hvalid
    simp only [encodeWordFields, Except.ok.injEq] at henc
    subst hvalid; subst henc
    refine ⟨hsub, hfix, ?_, ?_⟩
    · intro _ _ _; rfl
    · intro f hf; cases hf
  | cons f rest ih =>
    have hvalidCopy := hvalid
    obtain ⟨_, hallAll, hpwAll⟩ := validateWordLayoutFields_sound layoutName fixedMask (f :: rest) usedMask finalMask seen hvalidCopy
    unfold validateWordLayoutFields at hvalid
    obtain ⟨hw0, hvalid⟩ := except_if_err_ok hvalid
    obtain ⟨hhi, hvalid⟩ := except_if_err_ok hvalid
    obtain ⟨_, hvalid⟩ := except_if_err_ok hvalid
    dsimp only at hvalid
    obtain ⟨hfixDisj, hvalid⟩ := except_if_err_ok hvalid
    obtain ⟨husedDisj, hvalidRest⟩ := except_if_err_ok hvalid
    have hfixDisj0 : f.mask &&& fixedMask = 0 := by simpa using hfixDisj
    have husedDisj0 : f.mask &&& usedMask = 0 := by simpa using husedDisj
    have hhiLe : f.lo + f.width ≤ 32 := Nat.le_of_not_gt hhi

    unfold encodeWordFields at henc
    cases hfind : vals.find? (fun p => decide (p.1 = f.name)) with
    | none => simp [hfind] at henc
    | some p =>
      rcases p with ⟨nm, val⟩
      have hnmEq : nm = f.name := by
        have hpred := List.find?_some hfind
        simpa using hpred
      subst hnmEq
      simp only [hfind] at henc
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
          have hrestDisjF : ∀ r ∈ rest, r.mask &&& f.mask = 0 := by
            intro r hr
            have hfr := (List.pairwise_cons.mp hpwAll).1 r hr
            exact u32_and_comm_zero hfr.2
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
        · simp [h] at hknown
        · rfl
      rw [List.any_eq_true] at hany
      obtain ⟨f, hf, hEq⟩ := hany
      exact ⟨f, hf, by simpa using hEq⟩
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
    | head => simp [List.find?]
    | tail _ htl =>
      have hne : key hd ≠ key x := hpw.1 (key x) (List.mem_map_of_mem htl)
      simp only [List.find?, decide_eq_false hne]
      exact ih hpw.2 htl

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
  have hvalLayoutCopy := hvalLayout
  unfold validateWordLayout at hvalLayout
  obtain ⟨hfixSub, hvalFields⟩ := except_if_err_ok hvalLayout
  have hfixSub0 : layout.fixedValue &&& ~~~layout.fixedMask = 0 := by simpa using hfixSub
  have hfixSelf : layout.fixedValue &&& layout.fixedMask = layout.fixedValue :=
    u32_and_self_of_subset hfixSub0
  obtain ⟨_, _, hpw⟩ :=
    validateWordLayoutFields_sound layout.name layout.fixedMask layout.fields.toList
      layout.fixedMask finalMask [] hvalFields
  obtain ⟨hwSub, hwFix, _, hwFields⟩ :=
    encodeWordFields_sound layout.name layout.fixedMask layout.fixedValue
      values.toList layout.fields.toList layout.fixedMask finalMask
      layout.fixedValue w [] hvalFields hfixSub0 hfixSelf hencFields
  have hpMem : (fname, val) ∈ values.toList := List.mem_of_find?_eq_some hfind
  obtain ⟨f, hfMem, hfName⟩ :=
    validateEncodeValues_known layout.name layout.fields.toList values.toList [] hvalVals
      (fname, val) hpMem
  dsimp only at hfName
  have hfindField : findBitField? layout.fields.toList fname = some f := by
    rw [← hfName]
    exact find?_eq_some_of_mem_nodup BitField.name layout.fields.toList f
      (pairwise_map_name_of_fields hpw) hfMem
  obtain ⟨val', hfind', hdec⟩ := hwFields f hfMem
  rw [hfName, hfind] at hfind'
  cases hfind'
  unfold decodeFieldChecked validateWordBits
  rw [hvalLayoutCopy]
  simp only [bind, Except.bind, hwFix, hwSub, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    hfindField, hdec]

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
      have ⟨hvalLt, hboundsRest⟩ : val.toNat < 2 ^ f.width ∧ ValuesInBounds rest vrest := by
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
    (values.toList.map Prod.fst).Pairwise (· ≠ ·) := by
  cases hvl : validateWordLayout layout with
  | error e => rw [hvl] at hvalid; cases hvalid
  | ok finalMask =>
    unfold validateWordLayout at hvl
    obtain ⟨_, hvalFields⟩ := except_if_err_ok hvl
    obtain ⟨_, _, hpw⟩ := validateWordLayoutFields_sound layout.name layout.fixedMask
      layout.fields.toList layout.fixedMask finalMask [] hvalFields
    exact hnames ▸ pairwise_map_name_of_fields hpw

private theorem decodeFieldsAll_of_encodeWord
    (layout : WordLayout) (values : Array (String × UInt32)) (w : UInt32)
    (henc : encodeWord layout values = .ok w)
    (hnodup : (values.toList.map Prod.fst).Pairwise (· ≠ ·)) :
    ∀ vs : List (String × UInt32), (∀ p ∈ vs, p ∈ values.toList) → DecodeFieldsAll layout w vs
  | [], _ => trivial
  | [(fname, val)], hsub =>
    encodeWord_decodeFieldChecked layout values w fname val henc
      (find?_eq_some_of_mem_nodup Prod.fst values.toList (fname, val) hnodup
        (hsub _ List.mem_cons_self))
  | (fname, val) :: p :: rest, hsub =>
    ⟨encodeWord_decodeFieldChecked layout values w fname val henc
       (find?_eq_some_of_mem_nodup Prod.fst values.toList (fname, val) hnodup
         (hsub _ List.mem_cons_self)),
     decodeFieldsAll_of_encodeWord layout values w henc hnodup (p :: rest)
       (fun q hq => hsub q (List.mem_cons_of_mem _ hq))⟩

/-- Exact encoding theorem for any valid `WordLayout`: given matching field names and per-field
    width bounds (`ValuesInBounds`), `encodeWord` succeeds and produces `encodeWordRaw`. -/
theorem encodeWord_eq_ok_of_bounds
    (layout : WordLayout) (values : Array (String × UInt32))
    (hvalid : (validateWordLayout layout).isOk = true)
    (hnames : values.toList.map Prod.fst = layout.fields.toList.map BitField.name)
    (hbounds : ValuesInBounds layout.fields.toList values.toList) :
    encodeWord layout values = .ok (encodeWordRaw layout.fields.toList values.toList layout.fixedValue) := by
  cases hvl : validateWordLayout layout with
  | error e => rw [hvl] at hvalid; cases hvalid
  | ok finalMask =>
    have hnodup := values_nodup_of_valid layout values hvalid hnames
    have hvalVals : validateEncodeValues layout.name layout.fields.toList values.toList [] = .ok () :=
      validateEncodeValues_ok_of_nodup layout.name layout.fields.toList values.toList []
        (fun p hp => by rw [← hnames]; exact List.mem_map_of_mem hp)
        (fun _ _ h => nomatch h) hnodup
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
    ⟨UInt32.lt_iff_toNat_lt.mp hocg, UInt32.lt_iff_toNat_lt.mp hfat, UInt32.lt_iff_toNat_lt.mp hwu⟩

theorem neOp_roundTrip (bias relu lut edgePad : UInt32)
    (hbias : bias < 2) (hrelu : relu < 2) (hlut : lut < 2) (he : edgePad < 2) :
    ∃ w, encodeWord neOpLayout #[("biasInKernel", bias), ("relu", relu), ("lut", lut), ("edgePad", edgePad)] = .ok w ∧
         decodeFieldChecked neOpLayout w "biasInKernel" = .ok bias ∧
         decodeFieldChecked neOpLayout w "relu" = .ok relu ∧
         decodeFieldChecked neOpLayout w "lut" = .ok lut ∧
         decodeFieldChecked neOpLayout w "edgePad" = .ok edgePad :=
  encodeWord_roundTrip_of_bounds neOpLayout _ neOpLayout_valid rfl
    ⟨UInt32.lt_iff_toNat_lt.mp hbias, UInt32.lt_iff_toNat_lt.mp hrelu,
     UInt32.lt_iff_toNat_lt.mp hlut, UInt32.lt_iff_toNat_lt.mp he⟩

theorem neActOp_roundTrip (noShift relu lut : UInt32)
    (hns : noShift < 2) (hrelu : relu < 2) (hlut : lut < 2) :
    ∃ w, encodeWord neActOpLayout #[("noShift", noShift), ("relu", relu), ("lut", lut)] = .ok w ∧
         decodeFieldChecked neActOpLayout w "noShift" = .ok noShift ∧
         decodeFieldChecked neActOpLayout w "relu" = .ok relu ∧
         decodeFieldChecked neActOpLayout w "lut" = .ok lut :=
  encodeWord_roundTrip_of_bounds neActOpLayout _ neActOpLayout_valid rfl
    ⟨UInt32.lt_iff_toNat_lt.mp hns, UInt32.lt_iff_toNat_lt.mp hrelu, UInt32.lt_iff_toNat_lt.mp hlut⟩

theorem peTile_roundTrip (k m : UInt32) (hk : k < 16) (hm : m < 16) :
    ∃ w, encodeWord peTileLayout #[("k", k), ("m", m)] = .ok w ∧
         decodeFieldChecked peTileLayout w "k" = .ok k ∧
         decodeFieldChecked peTileLayout w "m" = .ok m :=
  encodeWord_roundTrip_of_bounds peTileLayout _ peTileLayout_valid rfl
    ⟨UInt32.lt_iff_toNat_lt.mp hk, UInt32.lt_iff_toNat_lt.mp hm⟩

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
    ⟨UInt32.lt_iff_toNat_lt.mp h1w, UInt32.lt_iff_toNat_lt.mp h1h, UInt32.lt_iff_toNat_lt.mp h1c,
     UInt32.lt_iff_toNat_lt.mp h2w, UInt32.lt_iff_toNat_lt.mp h2h, UInt32.lt_iff_toNat_lt.mp h2c⟩

theorem resCfg_roundTrip (mode direct p : UInt32)
    (hmode : mode < 4) (hdir : direct < 2) (hp : p < 16) :
    ∃ w, encodeWord resCfgLayout #[("mode", mode), ("direct", direct), ("P", p)] = .ok w ∧
         decodeFieldChecked resCfgLayout w "mode" = .ok mode ∧
         decodeFieldChecked resCfgLayout w "direct" = .ok direct ∧
         decodeFieldChecked resCfgLayout w "P" = .ok p :=
  encodeWord_roundTrip_of_bounds resCfgLayout _ resCfgLayout_valid rfl
    ⟨UInt32.lt_iff_toNat_lt.mp hmode, UInt32.lt_iff_toNat_lt.mp hdir, UInt32.lt_iff_toNat_lt.mp hp⟩

theorem kernelStage_roundTrip (sparse stage : UInt32)
    (hsp : sparse < 2) (hst : stage < 256) :
    ∃ w, encodeWord kernelStageLayout #[("sparse", sparse), ("stage", stage)] = .ok w ∧
         decodeFieldChecked kernelStageLayout w "sparse" = .ok sparse ∧
         decodeFieldChecked kernelStageLayout w "stage" = .ok stage :=
  encodeWord_roundTrip_of_bounds kernelStageLayout _ kernelStageLayout_valid rfl
    ⟨UInt32.lt_iff_toNat_lt.mp hsp, UInt32.lt_iff_toNat_lt.mp hst⟩

theorem taskHeader0_roundTrip (taskId taskWords : UInt32)
    (hid : taskId < 65536) (hw : taskWords < 2048) :
    ∃ w, encodeWord taskHeader0Layout #[("taskId", taskId), ("taskWords", taskWords)] = .ok w ∧
         decodeFieldChecked taskHeader0Layout w "taskId" = .ok taskId ∧
         decodeFieldChecked taskHeader0Layout w "taskWords" = .ok taskWords :=
  encodeWord_roundTrip_of_bounds taskHeader0Layout _ taskHeader0Layout_valid rfl
    ⟨UInt32.lt_iff_toNat_lt.mp hid, UInt32.lt_iff_toNat_lt.mp hw⟩

theorem taskHeader8_roundTrip (ene : UInt32) (hene : ene < 8) :
    ∃ w, encodeWord taskHeader8Layout #[("ene", ene)] = .ok w ∧
         decodeFieldChecked taskHeader8Layout w "ene" = .ok ene :=
  encodeWord_roundTrip_of_bounds taskHeader8Layout _ taskHeader8Layout_valid rfl
    (UInt32.lt_iff_toNat_lt.mp hene)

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
    ⟨UInt32.lt_iff_toNat_lt.mp hk, UInt32.lt_iff_toNat_lt.mp hsp, UInt32.lt_iff_toNat_lt.mp hsmn,
     UInt32.lt_iff_toNat_lt.mp hsmx, UInt32.lt_iff_toNat_lt.mp hf, UInt32.lt_iff_toNat_lt.mp hw⟩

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
    ⟨UInt32.lt_iff_toNat_lt.mp hkw, UInt32.lt_iff_toNat_lt.mp hkh, UInt32.lt_iff_toNat_lt.mp hsx,
     UInt32.lt_iff_toNat_lt.mp hsy, UInt32.lt_iff_toNat_lt.mp hpl, UInt32.lt_iff_toNat_lt.mp hpt,
     UInt32.lt_iff_toNat_lt.mp hhx, UInt32.lt_iff_toNat_lt.mp hvy⟩

end Vane.Proofs
