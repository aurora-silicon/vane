module

public import Vane.Spec.LlmServer
import all Vane.Proofs.Elf.Core.GuardBridge

public section

/-!
# FP16, Top-K, Alignment, & Cleanliness Properties for `LlmServer` (`Vane.Proofs.Elf.LlmTopKProps`)

Pure mathematical lemmas shared by `LlmSpecProps`, `LlmLeafLoops`, and `LlmHostOps`:
1. Alignment helpers (`alignUp_pos_ge`, `alignUp_pos_mod`, `alignUp64_*`, `alignUp16K_*`).
2. FP16 canonicalization & `fp16OrderKey` exact `toNat` formula, bounds `[0x03ff, 0xfc00]`,
   and injectivity on canonical non-NaN halfwords.
3. `TopKSorted`, `TopKEntryValid`, and bit-exact equivalence between `fn_topk_scan_chunk`'s
   backward-shift insertion (`insertTopKBack`) and `Vane.Spec.insertTopKList`.
4. `encodeSlotTopKBytes_length`, `firstNaNInSurface` characterizations, and inductive
   `SurfaceClean` / `KvCacheClean` preservation across all host KV and mask operations.
-/

namespace Vane.Proofs.Elf.LlmTopKProps

open Vane.Binary
open Vane.Float16
open Vane.Pe
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.Drivers.AneH17
open Vane.Proofs.Elf.GuardBridge

theorem u16_eq_of_toNat {a b : UInt16} (h : a.toNat = b.toNat) : a = b :=
  UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

theorem u32_eq_of_toNat {a b : UInt32} (h : a.toNat = b.toNat) : a = b :=
  UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

-- ============================================================================
-- 1. Alignment Helpers
-- ============================================================================

theorem alignUp_pos_ge (n a : Nat) (ha : 0 < a) : n ≤ alignUp n a := by
  unfold alignUp
  have hne : (a == 0) = false := beq_false_of_ne (by omega)
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  split <;> omega

theorem alignUp_pos_mod (n a : Nat) (ha : 0 < a) : alignUp n a % a = 0 := by
  unfold alignUp
  have hne : (a == 0) = false := beq_false_of_ne (by omega)
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i h; exact Nat.eq_of_beq_eq_true h
  · rename_i h
    have hlt : n % a < a := Nat.mod_lt n ha
    have hpos : 0 < n % a := by
      have hnz : n % a ≠ 0 := fun hz => h (by simp [hz])
      omega
    have hmul : n + (a - n % a) = (n / a + 1) * a := by
      have hdm := Nat.div_add_mod n a
      have hcomm : a * (n / a) = (n / a) * a := Nat.mul_comm a (n / a)
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hmul, Nat.mul_mod_left]

theorem alignUp64_ge (n : Nat) : n ≤ alignUp64 n :=
  alignUp_pos_ge n LLM_ROW_ALIGN_BYTES (by decide)

theorem alignUp64_mod (n : Nat) : alignUp64 n % 64 = 0 :=
  alignUp_pos_mod n LLM_ROW_ALIGN_BYTES (by decide)

theorem alignUp16K_ge (n : Nat) : n ≤ alignUp16K n := by
  unfold alignUp16K ANE_PAGE_SIZE_16K; omega

theorem alignUp16K_mod (n : Nat) : alignUp16K n % ANE_PAGE_SIZE_16K = 0 := by
  unfold alignUp16K ANE_PAGE_SIZE_16K; omega

-- ============================================================================
-- 2. FP16 Canonicalization & `fp16OrderKey`
-- ============================================================================

theorem isF16NaN_iff (u : UInt16) :
    isF16NaN u = true ↔ 0x7c00 < (u &&& 0x7fff).toNat := by
  rw [← fp16WordIsNaN_eq_isF16NaN]
  unfold fp16WordIsNaN
  simp only [decide_eq_true_eq]
  rfl

theorem canonicalizeNegZeroU16_idem (u : UInt16) :
    canonicalizeNegZeroU16 (canonicalizeNegZeroU16 u) = canonicalizeNegZeroU16 u := by
  unfold canonicalizeNegZeroU16
  by_cases h : u = 0x8000
  · subst h; decide
  · simp [beq_false_of_ne h]

theorem canonicalizeNegZeroU16_nonNaN {u : UInt16} (h : isF16NaN u = false) :
    isF16NaN (canonicalizeNegZeroU16 u) = false := by
  unfold canonicalizeNegZeroU16
  split
  · decide
  · exact h

theorem canonicalizeNegZeroU16_neNorm {u : UInt16} (h : isF16NaN u = false) :
    neNorm (canonicalizeNegZeroU16 u) = canonicalizeNegZeroU16 u := by
  have hbad := fp16WordIsBadNeNorm_eq_neNorm_ne (canonicalizeNegZeroU16 u)
  have hnn : isF16NaN (canonicalizeNegZeroU16 u) = false := canonicalizeNegZeroU16_nonNaN h
  have hnot8 : (canonicalizeNegZeroU16 u == 0x8000) = false := by
    unfold canonicalizeNegZeroU16
    by_cases hz : u = 0x8000
    · subst hz; decide
    · simp [beq_false_of_ne hz]
  have hnotnan : fp16WordIsNaN (canonicalizeNegZeroU16 u) = false := by
    rw [fp16WordIsNaN_eq_isF16NaN, hnn]
  have hnotnan' : decide ((canonicalizeNegZeroU16 u &&& 0x7fff) > 0x7c00) = false := hnotnan
  have hf : fp16WordIsBadNeNorm (canonicalizeNegZeroU16 u) = false := by
    unfold fp16WordIsBadNeNorm; simp [hnot8, hnotnan']
  rw [hf] at hbad
  simpa [bne_iff_ne] using hbad.symm

theorem canonicalizeNegZeroU16_of_clean {u : UInt16} (_hnn : isF16NaN u = false) (hnorm : neNorm u = u) :
    canonicalizeNegZeroU16 u = u := by
  unfold canonicalizeNegZeroU16
  by_cases hz : u = 0x8000
  · subst hz; exfalso; revert hnorm; decide
  · simp [beq_false_of_ne hz]

private theorem u16_and_7fff_eq_mod (u : UInt16) : (u &&& 0x7fff).toNat = u.toNat % 0x8000 := by
  change (u.toBitVec &&& 0x7fff#16).toNat = u.toBitVec.toNat % 0x8000
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 15

private theorem uint16_sign_zero_iff (u : UInt16) :
    ((u &&& 0x8000) == 0) = true ↔ u.toNat < 0x8000 := by
  have hlt16 : u.toNat < 2 ^ 16 := u.toBitVec.isLt
  constructor
  · intro h
    have h0 : (u &&& 0x8000) = 0 := eq_of_beq h
    have h1 : (u.toBitVec &&& 0x8000#16).toNat = 0 := congrArg UInt16.toNat h0
    rw [BitVec.toNat_and] at h1
    have htb := congrArg (fun n => Nat.testBit n 15) h1
    simp only [Nat.testBit_and, show Nat.testBit (0x8000#16).toNat 15 = true by decide,
      Bool.and_true, Nat.zero_testBit] at htb
    have hmod : (u.toNat / 2 ^ 15) % 2 = 0 := by
      have hdiv : u.toNat.testBit 15 = decide (u.toNat / 2 ^ 15 % 2 = 1) :=
        Nat.testBit_eq_decide_div_mod_eq
      change u.toNat.testBit 15 = false at htb
      rw [htb] at hdiv
      have hf : decide (u.toNat / 2 ^ 15 % 2 = 1) = false := hdiv.symm
      rw [decide_eq_false_iff_not] at hf
      omega
    omega
  · intro hlt
    apply beq_iff_eq.mpr; apply u16_eq_of_toNat
    change (u.toBitVec &&& 0x8000#16).toNat = 0
    rw [BitVec.toNat_and]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.zero_testBit]
    by_cases hi : i = 15
    · subst hi; rw [Nat.testBit_lt_two_pow hlt]; rfl
    · have h8 : Nat.testBit 0x8000 i = false := by
        cases Nat.lt_or_ge i 16 with
        | inl h16 => match i with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 => rfl
          | 15 => contradiction
          | _ + 16 => omega
        | inr h16 =>
          exact Nat.testBit_lt_two_pow
            (Nat.lt_of_lt_of_le (by decide : (0x8000 : Nat) < 2 ^ 16) (Nat.pow_le_pow_right (by omega) h16))
      change (u.toNat.testBit i && Nat.testBit 0x8000 i) = false
      rw [h8, Bool.and_false]

private theorem nat_xor_pow15_of_lt {a : Nat} (hlt : a < 0x8000) : a ^^^ 0x8000 = a + 0x8000 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, Nat.testBit_eq_decide_div_mod_eq (x := a + 0x8000),
      Nat.testBit_eq_decide_div_mod_eq (x := a)]
  by_cases hi15 : i < 15
  · have hpow : 0x8000 = 2 ^ (15 - i) * 2 ^ i := by
      rw [← Nat.pow_add, show (15 - i) + i = 15 by omega]
    obtain ⟨k, hk⟩ : ∃ k, 15 - i = k + 1 := ⟨15 - i - 1, by omega⟩
    have h2 : 2 ^ (15 - i) = 2 * 2 ^ k := by rw [hk, Nat.pow_succ, Nat.mul_comm]
    have h8f : Nat.testBit 0x8000 i = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, hpow, Nat.mul_div_cancel _ (Nat.two_pow_pos i),
          h2, Nat.mul_mod_right]; rfl
    rw [h8f, Bool.xor_false]
    have hdiv : (a + 0x8000) / 2 ^ i = a / 2 ^ i + 2 ^ (15 - i) := by
      rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
    rw [hdiv, h2, Nat.add_mul_mod_self_left]
  · by_cases heq : i = 15
    · subst heq
      have h8t : Nat.testBit 0x8000 15 = true := by decide
      have ha0 : a / 2 ^ 15 = 0 := Nat.div_eq_of_lt hlt
      have hap1 : (a + 0x8000) / 2 ^ 15 = 1 := by omega
      rw [h8t, ha0, hap1]; rfl
    · have hgt : 16 ≤ i := by omega
      have hltPow : a + 0x8000 < 2 ^ i :=
        Nat.lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by omega) hgt)
      have haPow : a < 2 ^ i := by omega
      have h8Pow : 0x8000 < 2 ^ i := by omega
      rw [Nat.testBit_lt_two_pow h8Pow, Nat.div_eq_of_lt haPow, Nat.div_eq_of_lt hltPow]
      rfl

theorem fp16OrderKey_toNat (u : UInt16) :
    let u' := canonicalizeNegZeroU16 u
    (fp16OrderKey u).toNat = if u'.toNat < 0x8000 then u'.toNat + 0x8000 else 65535 - u'.toNat := by
  dsimp only [fp16OrderKey]
  generalize canonicalizeNegZeroU16 u = u'
  by_cases hneg : ((u' &&& 0x8000) == 0) = true
  · have hlt8 : u'.toNat < 0x8000 := (uint16_sign_zero_iff u').mp hneg
    simp only [hneg, hlt8, ↓reduceIte]
    have hxor : (u' ^^^ 0x8000).toNat = u'.toNat ^^^ 0x8000 := by
      change (u'.toBitVec ^^^ 0x8000#16).toNat = u'.toNat ^^^ 0x8000
      rw [BitVec.toNat_xor]; rfl
    rw [hxor, nat_xor_pow15_of_lt hlt8]
  · have hnegF : ((u' &&& 0x8000) == 0) = false := Bool.eq_false_iff.mpr hneg
    have hge8 : ¬ (u'.toNat < 0x8000) := fun h => hneg ((uint16_sign_zero_iff u').mpr h)
    simp only [hnegF, hge8, Bool.false_eq_true, ↓reduceIte]
    change (~~~u'.toBitVec).toNat = 65535 - u'.toNat
    simp [BitVec.toNat_not]

theorem fp16OrderKey_bounds_of_nonNaN {u : UInt16} (h : isF16NaN u = false) :
    0x03ff ≤ (fp16OrderKey u).toNat ∧ (fp16OrderKey u).toNat ≤ 0xfc00 := by
  have hNotNaN : ¬ (0x7c00 < (u &&& 0x7fff).toNat) := by
    intro hgt; have := (isF16NaN_iff u).mpr hgt; simp [h] at this
  have hCanonLe : (canonicalizeNegZeroU16 u &&& 0x7fff).toNat ≤ 0x7c00 := by
    unfold canonicalizeNegZeroU16
    split
    · decide
    · omega
  rw [fp16OrderKey_toNat]
  generalize canonicalizeNegZeroU16 u = u' at hCanonLe ⊢
  have hlt16 : u'.toNat < 65536 := u'.toBitVec.isLt
  have hMask := u16_and_7fff_eq_mod u'
  split <;> omega

theorem fp16OrderKey_inj_canon {u1 u2 : UInt16}
    (hc1 : canonicalizeNegZeroU16 u1 = u1) (hc2 : canonicalizeNegZeroU16 u2 = u2)
    (heq : fp16OrderKey u1 = fp16OrderKey u2) : u1 = u2 := by
  have h1 := fp16OrderKey_toNat u1
  have h2 := fp16OrderKey_toNat u2
  have htn := congrArg UInt16.toNat heq
  dsimp only at h1 h2
  rw [h1, h2, hc1, hc2] at htn
  have hne1 : u1.toNat ≠ 0x8000 := by
    intro h0
    have hu : u1 = 0x8000 := u16_eq_of_toNat h0
    rw [hu] at hc1; revert hc1; decide
  have hne2 : u2.toNat ≠ 0x8000 := by
    intro h0
    have hu : u2 = 0x8000 := u16_eq_of_toNat h0
    rw [hu] at hc2; revert hc2; decide
  have hlt1 : u1.toNat < 65536 := u1.toBitVec.isLt
  have hlt2 : u2.toNat < 65536 := u2.toBitVec.isLt
  apply u16_eq_of_toNat
  split at htn <;> split at htn <;> omega

-- ============================================================================
-- 3. `topKBetter`, `TopKSorted`, `TopKEntryValid`, & `insertTopKBack`
-- ============================================================================

theorem topKBetter_iff (k1 : UInt16) (t1 : UInt32) (k2 : UInt16) (t2 : UInt32) :
    topKBetter k1 t1 k2 t2 = true ↔
      k2.toNat < k1.toNat ∨ (k1.toNat = k2.toNat ∧ t1.toNat < t2.toNat) := by
  unfold topKBetter
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro (h | ⟨hk, ht⟩)
    · exact Or.inl h
    · exact Or.inr ⟨congrArg UInt16.toNat hk, ht⟩
  · rintro (h | ⟨hk, ht⟩)
    · exact Or.inl h
    · exact Or.inr ⟨u16_eq_of_toNat hk, ht⟩

theorem topKBetter_false_iff (k1 : UInt16) (t1 : UInt32) (k2 : UInt16) (t2 : UInt32) :
    topKBetter k1 t1 k2 t2 = false ↔
      k1.toNat < k2.toNat ∨ (k1.toNat = k2.toNat ∧ t2.toNat ≤ t1.toNat) := by
  rw [← Bool.not_eq_true, topKBetter_iff]
  omega

theorem topKBetter_irrefl (k : UInt16) (t : UInt32) : topKBetter k t k t = false := by
  rw [topKBetter_false_iff]; exact Or.inr ⟨rfl, Nat.le_refl _⟩

theorem topKBetter_asymm {k1 k2 : UInt16} {t1 t2 : UInt32}
    (h : topKBetter k1 t1 k2 t2 = true) : topKBetter k2 t2 k1 t1 = false := by
  rw [topKBetter_iff] at h
  rw [topKBetter_false_iff]
  omega

theorem topKBetter_not_trans {k1 k2 k3 : UInt16} {t1 t2 t3 : UInt32}
    (h12 : topKBetter k2 t2 k1 t1 = false) (h23 : topKBetter k3 t3 k2 t2 = false) :
    topKBetter k3 t3 k1 t1 = false := by
  rw [topKBetter_false_iff] at h12 h23 ⊢
  omega

theorem topKBetter_not_both {k1 k2 : UInt16} {t1 t2 : UInt32}
    (h12 : topKBetter k1 t1 k2 t2 = false) (h21 : topKBetter k2 t2 k1 t1 = false) :
    k1 = k2 ∧ t1 = t2 := by
  rw [topKBetter_false_iff] at h12 h21
  exact ⟨u16_eq_of_toNat (by omega), u32_eq_of_toNat (by omega)⟩

/-- Descending `(key, -tokenId)` sortedness of a Top-K accumulator. -/
def TopKSorted : List (UInt16 × TopKEntry) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest =>
    topKBetter b.1 b.2.tokenId a.1 a.2.tokenId = false ∧ TopKSorted (b :: rest)

/-- Validity invariant on every entry of a Top-K accumulator: either the sentinel
    `(0, { tokenId := TOKEN_INVALID, logitFp16 := 0 })` or a canonical non-NaN `(fp16OrderKey u', e)`. -/
def TopKEntryValid (p : UInt16 × TopKEntry) : Prop :=
  (p.1 = 0 ∧ p.2 = { tokenId := TOKEN_INVALID, logitFp16 := 0 }) ∨
  (p.1 = fp16OrderKey p.2.logitFp16 ∧ isF16NaN p.2.logitFp16 = false ∧
   canonicalizeNegZeroU16 p.2.logitFp16 = p.2.logitFp16)

theorem topKEntryValid_eq_of_key_tok {a b : UInt16 × TopKEntry}
    (ha : TopKEntryValid a) (hb : TopKEntryValid b)
    (hk : a.1 = b.1) (ht : a.2.tokenId = b.2.tokenId) : a = b := by
  rcases a with ⟨ak, ⟨at_, al⟩⟩
  rcases b with ⟨bk, ⟨bt_, bl⟩⟩
  unfold TopKEntryValid at ha hb
  dsimp only at hk ht ha hb
  subst hk ht
  rcases ha with ⟨rfl, ha2⟩ | ⟨hak, hann, hac⟩ <;> rcases hb with ⟨hbk, hb2⟩ | ⟨hbk, hbnn, hbc⟩
  · cases ha2; cases hb2; rfl
  · have hbd := fp16OrderKey_bounds_of_nonNaN hbnn
    have h0 : (fp16OrderKey bl).toNat = 0 := by rw [← hbk]; rfl
    omega
  · have hbd := fp16OrderKey_bounds_of_nonNaN hann
    have h0 : (fp16OrderKey al).toNat = 0 := by rw [← hak, hbk]; rfl
    omega
  · have hleq := fp16OrderKey_inj_canon hac hbc (hak.symm.trans hbk)
    subst hleq; rfl

theorem initTopKAcc_length (topK : Nat) : (initTopKAcc topK).length = topK := by
  simp [initTopKAcc]

theorem initTopKAcc_sorted (topK : Nat) : TopKSorted (initTopKAcc topK) := by
  induction topK with
  | zero => trivial
  | succ n ih =>
    cases n with
    | zero => trivial
    | succ m =>
      simp only [initTopKAcc, List.replicate_succ] at ih ⊢
      exact ⟨topKBetter_irrefl _ _, ih⟩

theorem initTopKAcc_valid (topK : Nat) : ∀ p ∈ initTopKAcc topK, TopKEntryValid p := by
  intro p hp
  simp only [initTopKAcc, List.mem_replicate] at hp
  rw [hp.2]; exact Or.inl ⟨rfl, rfl⟩

theorem insertTopKList_length (k : UInt16) (e : TopKEntry) (acc : List (UInt16 × TopKEntry)) :
    (insertTopKList k e acc).length = acc.length := by
  induction acc generalizing k e with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨sk, se⟩
    simp only [insertTopKList]
    split <;> simp [ih]

theorem insertTopKList_valid (k : UInt16) (e : TopKEntry) (acc : List (UInt16 × TopKEntry))
    (hv : TopKEntryValid (k, e)) (hacc : ∀ p ∈ acc, TopKEntryValid p) :
    ∀ p ∈ insertTopKList k e acc, TopKEntryValid p := by
  induction acc generalizing k e with
  | nil => intro p hp; simp [insertTopKList] at hp
  | cons a rest ih =>
    rcases a with ⟨sk, se⟩
    have ha : TopKEntryValid (sk, se) := hacc (sk, se) (by simp)
    have hr : ∀ p ∈ rest, TopKEntryValid p := fun p hp => hacc p (by simp [hp])
    intro p hp
    simp only [insertTopKList] at hp
    split at hp
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact hv
      · exact ih sk se ha hr p hp'
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact ha
      · exact ih k e hv hr p hp'

theorem insertTopKList_sorted (k : UInt16) (e : TopKEntry) (acc : List (UInt16 × TopKEntry))
    (hs : TopKSorted acc) :
    TopKSorted (insertTopKList k e acc) := by
  induction acc generalizing k e with
  | nil => trivial
  | cons p rest ih =>
    rcases p with ⟨sk, se⟩
    simp only [insertTopKList]
    cases hb : topKBetter k e.tokenId sk se.tokenId
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases rest with
      | nil => trivial
      | cons q rest' =>
        rcases hs with ⟨hpq, hs'⟩
        have hrec := ih k e hs'
        rcases q with ⟨qk, qe⟩
        simp only [insertTopKList] at hrec ⊢
        cases hbq : topKBetter k e.tokenId qk qe.tokenId <;>
          simp only [hbq, Bool.false_eq_true, ↓reduceIte] at hrec ⊢
        · exact ⟨hpq, hrec⟩
        · exact ⟨hb, hrec⟩
    · simp only [↓reduceIte]
      cases rest with
      | nil => trivial
      | cons q rest' =>
        rcases hs with ⟨hpq, hs'⟩
        have hrec := ih sk se hs'
        rcases q with ⟨qk, qe⟩
        simp only [insertTopKList] at hrec ⊢
        cases hbq : topKBetter sk se.tokenId qk qe.tokenId <;>
          simp only [hbq, Bool.false_eq_true, ↓reduceIte] at hrec ⊢
        · exact ⟨topKBetter_not_trans (topKBetter_asymm hb) hpq, hrec⟩
        · exact ⟨topKBetter_asymm hb, hrec⟩

theorem topKSorted_append_last_le {xs : List (UInt16 × TopKEntry)} {last : UInt16 × TopKEntry}
    (hs : TopKSorted (xs ++ [last])) :
    ∀ x ∈ xs, topKBetter last.1 last.2.tokenId x.1 x.2.tokenId = false := by
  induction xs with
  | nil => intro _ hx; simp at hx
  | cons a rest ih =>
    cases rest with
    | nil =>
      intro x hx
      simp only [List.mem_singleton] at hx; subst hx
      exact hs.1
    | cons b rest' =>
      intro x hx
      rcases hs with ⟨hab, hs'⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hmem
      · exact topKBetter_not_trans hab (ih hs' b (by simp))
      · exact ih hs' x (List.mem_cons.mpr hmem)

/-- Pure functional model of `fn_topk_scan_chunk`'s backward-shift insertion on a reversed prefix. -/
def insertTopKBackAux (candKey : UInt16) (candEntry : TopKEntry) :
    List (UInt16 × TopKEntry) → List (UInt16 × TopKEntry)
  | [] => [(candKey, candEntry)]
  | prev :: restRev =>
    if topKBetter candKey candEntry.tokenId prev.1 prev.2.tokenId then
      prev :: insertTopKBackAux candKey candEntry restRev
    else
      (candKey, candEntry) :: prev :: restRev

/-- Full backward-shift Top-K insertion matching `fn_topk_scan_chunk` instruction-for-instruction. -/
def insertTopKBack (candKey : UInt16) (candEntry : TopKEntry)
    (acc : List (UInt16 × TopKEntry)) : List (UInt16 × TopKEntry) :=
  match acc.reverse with
  | [] => []
  | last :: initRev =>
    if topKBetter candKey candEntry.tokenId last.1 last.2.tokenId then
      (insertTopKBackAux candKey candEntry initRev).reverse
    else
      acc

private theorem insertTopKList_of_all_ge (k : UInt16) (e : TopKEntry)
    (xs : List (UInt16 × TopKEntry))
    (hge : ∀ x ∈ xs, topKBetter k e.tokenId x.1 x.2.tokenId = false) :
    insertTopKList k e xs = xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    rcases a with ⟨sk, se⟩
    have ha := hge (sk, se) (by simp)
    simp only [insertTopKList, ha, Bool.false_eq_true, ↓reduceIte]
    rw [ih (fun x hx => hge x (by simp [hx]))]

private theorem insertTopKList_push_sorted (a : UInt16 × TopKEntry)
    (xs : List (UInt16 × TopKEntry)) (last : UInt16 × TopKEntry)
    (hs : TopKSorted (a :: (xs ++ [last])))
    (hv : ∀ p ∈ a :: (xs ++ [last]), TopKEntryValid p) :
    insertTopKList a.1 a.2 (xs ++ [last]) = a :: xs := by
  induction xs generalizing a with
  | nil =>
    rcases a with ⟨ak, ae⟩; rcases last with ⟨lk, le⟩
    simp only [List.nil_append, insertTopKList]
    cases hb : topKBetter ak ae.tokenId lk le.tokenId
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rcases topKBetter_not_both hb hs.1 with ⟨hk, ht⟩
      have heq := topKEntryValid_eq_of_key_tok (hv (ak, ae) (by simp)) (hv (lk, le) (by simp)) hk ht
      rw [heq]
    · simp
  | cons b rest ih =>
    rcases a with ⟨ak, ae⟩; rcases b with ⟨bk, be⟩
    simp only [List.cons_append, insertTopKList]
    have hs' : TopKSorted ((bk, be) :: (rest ++ [last])) := hs.2
    have hv' : ∀ p ∈ (bk, be) :: (rest ++ [last]), TopKEntryValid p := fun p hp => hv p (by simp [hp])
    cases hb : topKBetter ak ae.tokenId bk be.tokenId
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rcases topKBetter_not_both hb hs.1 with ⟨hk, ht⟩
      have heq := topKEntryValid_eq_of_key_tok (hv (ak, ae) (by simp)) (hv (bk, be) (by simp)) hk ht
      cases heq
      rw [ih (ak, ae) hs' hv']
    · simp only [↓reduceIte]
      rw [ih (bk, be) hs' hv']

private theorem insertTopKBackAux_reverse_eq (candKey : UInt16) (candEntry : TopKEntry)
    (xs : List (UInt16 × TopKEntry)) (last : UInt16 × TopKEntry)
    (hs : TopKSorted (xs ++ [last]))
    (hv : ∀ p ∈ xs ++ [last], TopKEntryValid p)
    (hlast : topKBetter candKey candEntry.tokenId last.1 last.2.tokenId = true) :
    (insertTopKBackAux candKey candEntry xs.reverse).reverse =
      insertTopKList candKey candEntry (xs ++ [last]) := by
  induction xs with
  | nil =>
    rcases last with ⟨lk, le⟩
    simp [insertTopKBackAux, insertTopKList, hlast]
  | cons a rest ih =>
    rcases a with ⟨ak, ae⟩
    simp only [List.cons_append, insertTopKList]
    cases hca : topKBetter candKey candEntry.tokenId ak ae.tokenId
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hsRest : TopKSorted (rest ++ [last]) := by
        cases rest with
        | nil => trivial
        | cons b br => exact hs.2
      have hrec := ih hsRest (fun p hp => hv p (by simp [hp]))
      rw [← hrec]
      clear ih hrec
      have hstep : ∀ (ys : List (UInt16 × TopKEntry)),
          (insertTopKBackAux candKey candEntry (ys ++ [(ak, ae)])).reverse =
            (ak, ae) :: (insertTopKBackAux candKey candEntry ys).reverse := by
        intro ys
        induction ys with
        | nil => simp [insertTopKBackAux, hca]
        | cons y yr ihy =>
          simp only [List.cons_append, insertTopKBackAux]
          split
          · simp only [List.reverse_cons, ihy, List.cons_append]
          · simp
      simpa [List.reverse_cons] using hstep rest.reverse
    · simp only [↓reduceIte]
      rw [insertTopKList_push_sorted (ak, ae) rest last hs hv]
      have hall : ∀ y ∈ rest.reverse, topKBetter candKey candEntry.tokenId y.1 y.2.tokenId = true := by
        intro y hy
        have hmem : y ∈ rest := List.mem_reverse.mp hy
        have hyLe : topKBetter y.1 y.2.tokenId ak ae.tokenId = false := by
          have hgen : ∀ (p : UInt16 × TopKEntry) (zs : List (UInt16 × TopKEntry)),
              TopKSorted (p :: zs) → ∀ w ∈ zs, topKBetter w.1 w.2.tokenId p.1 p.2.tokenId = false := by
            intro p zs
            induction zs generalizing p with
            | nil => intro _ _ hw; simp at hw
            | cons q qr ihz =>
              intro hsz w hw
              simp only [List.mem_cons] at hw
              rcases hw with rfl | hw'
              · exact hsz.1
              · exact topKBetter_not_trans hsz.1 (ihz q hsz.2 w hw')
          exact hgen (ak, ae) (rest ++ [last]) hs y (by simp [hmem])
        cases hcy : topKBetter candKey candEntry.tokenId y.1 y.2.tokenId
        · exfalso
          have hfalse := topKBetter_not_trans hyLe hcy
          rw [hca] at hfalse; cases hfalse
        · rfl
      have hshift : ∀ (ys : List (UInt16 × TopKEntry)),
          (∀ y ∈ ys, topKBetter candKey candEntry.tokenId y.1 y.2.tokenId = true) →
          insertTopKBackAux candKey candEntry (ys ++ [(ak, ae)]) =
            ys ++ [(ak, ae), (candKey, candEntry)] := by
        intro ys hys
        induction ys with
        | nil => simp [insertTopKBackAux, hca]
        | cons y yr ihy =>
          have hy := hys y (by simp)
          simp only [List.cons_append, insertTopKBackAux, hy, ↓reduceIte]
          rw [ihy (fun z hz => hys z (by simp [hz]))]
      simp only [List.reverse_cons]
      rw [hshift rest.reverse hall, List.reverse_append]
      simp

/-- Exact equivalence between `fn_topk_scan_chunk`'s backward-shift insertion (`insertTopKBack`)
    and the specification's forward insertion (`insertTopKList`) on any sorted valid accumulator. -/
theorem insertTopKBack_eq_insertTopKList (candKey : UInt16) (candEntry : TopKEntry)
    (acc : List (UInt16 × TopKEntry))
    (hs : TopKSorted acc) (hv : ∀ p ∈ acc, TopKEntryValid p) :
    insertTopKBack candKey candEntry acc = insertTopKList candKey candEntry acc := by
  cases hrev : acc.reverse with
  | nil =>
    have hnil : acc = [] := by
      have := congrArg List.reverse hrev; simpa using this
    subst hnil; rfl
  | cons last initRev =>
    have hacc : acc = initRev.reverse ++ [last] := by
      have := congrArg List.reverse hrev
      simpa using this
    unfold insertTopKBack
    rw [hrev]; dsimp only
    cases hlast : topKBetter candKey candEntry.tokenId last.1 last.2.tokenId
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hacc] at hs ⊢
      have hgeAll : ∀ x ∈ initRev.reverse ++ [last],
          topKBetter candKey candEntry.tokenId x.1 x.2.tokenId = false := by
        intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hmem | rfl
        · exact topKBetter_not_trans (topKSorted_append_last_le hs x hmem) hlast
        · exact hlast
      exact (insertTopKList_of_all_ge candKey candEntry _ hgeAll).symm
    · simp only [↓reduceIte]
      rw [hacc] at hs hv ⊢
      simpa using insertTopKBackAux_reverse_eq candKey candEntry initRev.reverse last hs hv hlast

theorem encodeU16LE_length (v : UInt16) : (encodeU16LE v).length = 2 := rfl
theorem encodeU32LE_length (v : UInt32) : (encodeU32LE v).length = 4 := rfl
theorem encodeTopKEntry_length (e : TopKEntry) : (encodeTopKEntry e).length = LLM_TOPK_ENTRY_BYTES := rfl

theorem encodeSlotTopKBytes_length (topK : Nat) (out : SlotTopKOut) :
    (encodeSlotTopKBytes topK out).length = alignUp64 (LLM_SHM_HEADER_BYTES + LLM_TOPK_ENTRY_BYTES * topK) := by
  unfold encodeSlotTopKBytes
  dsimp only
  have hge := alignUp64_ge (LLM_SHM_HEADER_BYTES + LLM_TOPK_ENTRY_BYTES * topK)
  have hflat : ∀ (xs : List TopKEntry), (xs.flatMap encodeTopKEntry).length = LLM_TOPK_ENTRY_BYTES * xs.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons e rest ih =>
      simp only [List.flatMap_cons, List.length_append, encodeTopKEntry_length, ih, List.length_cons]
      rw [Nat.mul_add, Nat.mul_one]; omega
  cases out with
  | ok entries =>
    simp only [List.length_append, encodeU32LE_length, hflat, List.length_take, List.length_replicate,
      Array.length_toList]
    have hHdr : LLM_SHM_HEADER_BYTES = 16 := rfl
    have hEnt : LLM_TOPK_ENTRY_BYTES = 8 := rfl
    have hmin : min topK entries.size + (topK - min entries.size topK) = topK := by omega
    have hmul : LLM_TOPK_ENTRY_BYTES * min topK entries.size +
        LLM_TOPK_ENTRY_BYTES * (topK - min entries.size topK) = LLM_TOPK_ENTRY_BYTES * topK := by
      rw [← Nat.mul_add, hmin]
    omega
  | nanReset stage off =>
    simp only [List.length_append, encodeU32LE_length, List.length_replicate]
    have hHdr : LLM_SHM_HEADER_BYTES = 16 := rfl
    have hEnt : LLM_TOPK_ENTRY_BYTES = 8 := rfl
    omega

-- ============================================================================
-- 4. `firstNaNInSurface` Specs & Inductive `SurfaceClean` / `KvCacheClean`
-- ============================================================================

/-- Every populated halfword of `s` is non-NaN and a fixed point of `neNorm` (no NaN, no `-0.0`). -/
def SurfaceClean (s : Machine.Surface UInt16) : Prop :=
  ∀ (i : Nat) (hi : i < s.size) (u : UInt16),
    s[i]'hi = some u → isF16NaN u = false ∧ neNorm u = u

/-- Inductive cleanliness invariant across all layers of one persistent KV slot. -/
def KvCacheClean (spec : LlmModelSpec) (slot : LlmKvSlotState) : Prop :=
  slot.kCache.size = spec.numLayers ∧
  slot.vCache.size = spec.numLayers ∧
  (∀ i (hi : i < slot.kCache.size), SurfaceClean (slot.kCache[i]'hi)) ∧
  (∀ i (hi : i < slot.vCache.size), SurfaceClean (slot.vCache[i]'hi))

theorem firstNaNInSurfaceAux_none_iff (s : Machine.Surface UInt16) (idx : Nat) :
    firstNaNInSurfaceAux s idx = none ↔
      ∀ j (hj : j < s.size), idx ≤ j → ∀ u, s[j]'hj = some u → isF16NaN u = false := by
  induction hrem : s.size - idx generalizing idx with
  | zero =>
    unfold firstNaNInSurfaceAux
    have hge : ¬ (idx < s.size) := by omega
    simp only [hge, ↓reduceDIte, true_iff]
    intro j hj hle; omega
  | succ r ih =>
    have hlt : idx < s.size := by omega
    unfold firstNaNInSurfaceAux
    simp only [hlt, ↓reduceDIte]
    cases hs : s[idx]'hlt with
    | none =>
      dsimp only
      rw [ih (idx + 1) (by omega)]
      constructor
      · intro h j hj hle u hu
        by_cases heq : j = idx
        · subst heq; rw [hs] at hu; cases hu
        · exact h j hj (by omega) u hu
      · intro h j hj hle u hu; exact h j hj (by omega) u hu
    | some u0 =>
      dsimp only
      cases hn : isF16NaN u0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih (idx + 1) (by omega)]
        constructor
        · intro h j hj hle u hu
          by_cases heq : j = idx
          · subst heq; rw [hs] at hu; cases hu; exact hn
          · exact h j hj (by omega) u hu
        · intro h j hj hle u hu; exact h j hj (by omega) u hu
      · simp only [↓reduceIte, reduceCtorEq, false_iff]
        intro hAll
        have h := hAll idx hlt (Nat.le_refl _) u0 hs
        rw [hn] at h; cases h

theorem firstNaNInSurface_none_iff (s : Machine.Surface UInt16) :
    firstNaNInSurface s = none ↔
      ∀ j (hj : j < s.size) u, s[j]'hj = some u → isF16NaN u = false := by
  unfold firstNaNInSurface
  rw [firstNaNInSurfaceAux_none_iff]
  exact ⟨fun h j hj u hu => h j hj (Nat.zero_le _) u hu, fun h j hj _ u hu => h j hj u hu⟩

theorem firstNaNInSurfaceAux_some_iff (s : Machine.Surface UInt16) (idx k : Nat) :
    firstNaNInSurfaceAux s idx = some k ↔
      idx ≤ k ∧ ∃ (hk : k < s.size) (u : UInt16),
        s[k]'hk = some u ∧ isF16NaN u = true ∧
        (∀ j (hj : j < s.size), idx ≤ j → j < k → ∀ v, s[j]'hj = some v → isF16NaN v = false) := by
  induction hrem : s.size - idx generalizing idx with
  | zero =>
    unfold firstNaNInSurfaceAux
    have hge : ¬ (idx < s.size) := by omega
    simp only [hge, ↓reduceDIte, reduceCtorEq, false_iff]
    rintro ⟨hle, hk, _⟩; omega
  | succ r ih =>
    have hlt : idx < s.size := by omega
    unfold firstNaNInSurfaceAux
    simp only [hlt, ↓reduceDIte]
    cases hs : s[idx]'hlt with
    | none =>
      dsimp only
      rw [ih (idx + 1) (by omega)]
      constructor
      · rintro ⟨hle, hk, u, hsu, hnan, hprev⟩
        refine ⟨by omega, hk, u, hsu, hnan, fun j hj hj1 hj2 v hv => ?_⟩
        by_cases heq : j = idx
        · subst heq; rw [hs] at hv; cases hv
        · exact hprev j hj (by omega) hj2 v hv
      · rintro ⟨hle, hk, u, hsu, hnan, hprev⟩
        have hne : idx ≠ k := by intro heq; subst heq; rw [hs] at hsu; cases hsu
        exact ⟨by omega, hk, u, hsu, hnan, fun j hj hj1 hj2 v hv => hprev j hj (by omega) hj2 v hv⟩
    | some u0 =>
      dsimp only
      cases hn : isF16NaN u0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih (idx + 1) (by omega)]
        constructor
        · rintro ⟨hle, hk, u, hsu, hnan, hprev⟩
          refine ⟨by omega, hk, u, hsu, hnan, fun j hj hj1 hj2 v hv => ?_⟩
          by_cases heq : j = idx
          · subst heq; rw [hs] at hv; cases hv; exact hn
          · exact hprev j hj (by omega) hj2 v hv
        · rintro ⟨hle, hk, u, hsu, hnan, hprev⟩
          have hne : idx ≠ k := by
            intro heq; subst heq; rw [hs] at hsu; cases hsu; rw [hn] at hnan; cases hnan
          exact ⟨by omega, hk, u, hsu, hnan, fun j hj hj1 hj2 v hv => hprev j hj (by omega) hj2 v hv⟩
      · simp only [↓reduceIte, Option.some.injEq]
        constructor
        · intro heq; subst heq
          exact ⟨Nat.le_refl _, hlt, u0, hs, hn, fun _ _ h1 h2 => by omega⟩
        · rintro ⟨hle, hk, u, hsu, hnan, hprev⟩
          by_cases heq : idx = k
          · exact heq
          · exfalso
            have := hprev idx hlt (Nat.le_refl _) (by omega) u0 hs
            rw [hn] at this; cases this

theorem surfaceClean_surfaceOf {d : TensorDims} {t : Tensor UInt16 d}
    (h : ∀ ch r col, isF16NaN (t ch r col) = false ∧ neNorm (t ch r col) = t ch r col) :
    SurfaceClean (surfaceOf d t) := by
  intro i hi u hu
  dsimp only [surfaceOf] at hi hu
  rw [Array.getElem_ofFn] at hu
  split at hu
  · cases hu; exact h _ _ _
  · cases hu

theorem surfaceClean_llmZeroSurface (c h w : Nat) : SurfaceClean (llmZeroSurface c h w) :=
  surfaceClean_surfaceOf fun _ _ _ => ⟨by decide, by decide⟩

theorem surfaceClean_canonicalizeNegZeroSurface {s : Machine.Surface UInt16}
    (hnn : firstNaNInSurface s = none) :
    SurfaceClean (canonicalizeNegZeroSurface s) := by
  intro i hi u hu
  dsimp only [canonicalizeNegZeroSurface] at hi hu
  rw [Array.getElem_map] at hu
  have hi' : i < s.size := by simpa using hi
  cases hs : s[i]'hi' with
  | none => rw [hs] at hu; cases hu
  | some u0 =>
    rw [hs] at hu; cases hu
    have h0 := (firstNaNInSurface_none_iff s).mp hnn i hi' u0 hs
    exact ⟨canonicalizeNegZeroU16_nonNaN h0, canonicalizeNegZeroU16_neNorm h0⟩

theorem surfaceClean_initLlmKvSlotState (spec : LlmModelSpec) :
    KvCacheClean spec (initLlmKvSlotState spec) := by
  refine ⟨by simp [initLlmKvSlotState], by simp [initLlmKvSlotState], fun i hi => ?_, fun i hi => ?_⟩
  · simpa [initLlmKvSlotState] using surfaceClean_llmZeroSurface spec.numKVHeads (spec.ctxLen - 1) spec.headDim
  · simpa [initLlmKvSlotState] using surfaceClean_llmZeroSurface spec.numKVHeads (spec.ctxLen - 1) spec.headDim

private theorem getD_none_nonNaN {s : Machine.Surface UInt16}
    (hnn : ∀ j (hj : j < s.size) u, s[j]'hj = some u → isF16NaN u = false) (idx : Nat) :
    isF16NaN ((s.getD idx none).getD 0x0000) = false := by
  by_cases h : idx < s.size
  · simp only [Array.getD, h, ↓reduceDIte]
    change isF16NaN ((s[idx]'h).getD 0x0000) = false
    cases hs : s[idx]'h with
    | none => decide
    | some u => exact hnn idx h u hs
  · simp only [Array.getD, h, ↓reduceDIte]; decide

private theorem getD_none_clean {s : Machine.Surface UInt16} (hc : SurfaceClean s) (idx : Nat) :
    let u := (s.getD idx none).getD 0x0000
    isF16NaN u = false ∧ neNorm u = u := by
  by_cases h : idx < s.size
  · dsimp only
    simp only [Array.getD, h, ↓reduceDIte]
    change isF16NaN ((s[idx]'h).getD 0x0000) = false ∧ neNorm ((s[idx]'h).getD 0x0000) = (s[idx]'h).getD 0x0000
    cases hs : s[idx]'h with
    | none => exact ⟨by decide, by decide⟩
    | some u => exact hc idx h u hs
  · dsimp only
    simp only [Array.getD, h, ↓reduceDIte]
    exact ⟨by decide, by decide⟩

theorem surfaceNonNaN_elem_getD {d : TensorDims} {s : Machine.Surface UInt16}
    (hn : firstNaNInSurface s = none) (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    isF16NaN ((elem d s ch r col).getD 0x0000) = false :=
  getD_none_nonNaN ((firstNaNInSurface_none_iff s).mp hn) _

theorem surfaceClean_elem_getD {d : TensorDims} {s : Machine.Surface UInt16}
    (hc : SurfaceClean s) (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    let u := (elem d s ch r col).getD 0x0000
    isF16NaN u = false ∧ neNorm u = u :=
  getD_none_clean hc _

theorem surfaceClean_writeKVDecodeSlot {cache newKV : Machine.Surface UInt16}
    (hc : SurfaceClean cache) (hn : firstNaNInSurface newKV = none)
    (pos numKVHeads cacheSlots headDim : Nat) :
    SurfaceClean (writeKVDecodeSlot cache newKV pos numKVHeads cacheSlots headDim) := by
  unfold writeKVDecodeSlot
  split
  · exact hc
  · apply surfaceClean_surfaceOf; intro h r col
    split
    · have hnn := surfaceNonNaN_elem_getD (d := { c := numKVHeads, h := 1, w := headDim }) hn h ⟨0, Nat.zero_lt_one⟩ col
      exact ⟨canonicalizeNegZeroU16_nonNaN hnn, canonicalizeNegZeroU16_neNorm hnn⟩
    · exact surfaceClean_elem_getD hc h r col

theorem surfaceClean_writeKVPrefillBlock {cache prefillNew : Machine.Surface UInt16}
    (hc : SurfaceClean cache) (hn : firstNaNInSurface prefillNew = none)
    (p0 prefillLen numKVHeads cacheSlots headDim : Nat) :
    SurfaceClean (writeKVPrefillBlock cache prefillNew p0 prefillLen numKVHeads cacheSlots headDim) := by
  unfold writeKVPrefillBlock
  split
  · exact hc
  · apply surfaceClean_surfaceOf; intro h r col
    split
    · dsimp only
      split
      · rename_i hLt
        have hnn := surfaceNonNaN_elem_getD
          (d := { c := numKVHeads, h := prefillLen, w := headDim }) hn h ⟨r.val - p0, hLt⟩ col
        exact ⟨canonicalizeNegZeroU16_nonNaN hnn, canonicalizeNegZeroU16_neNorm hnn⟩
      · exact surfaceClean_elem_getD hc h r col
    · exact surfaceClean_elem_getD hc h r col

theorem surfaceClean_copyKVCacheToPrefill {persistCache : Machine.Surface UInt16}
    (hc : SurfaceClean persistCache)
    (p0 numKVHeads persistSlots prefillSlots headDim : Nat) :
    SurfaceClean (copyKVCacheToPrefill persistCache p0 numKVHeads persistSlots prefillSlots headDim) := by
  unfold copyKVCacheToPrefill
  apply surfaceClean_surfaceOf; intro h r col
  split
  · rename_i hcond
    have hlt : r.val < persistSlots := hcond.2
    exact surfaceClean_elem_getD
      (d := { c := numKVHeads, h := persistSlots, w := headDim }) hc h ⟨r.val, hlt⟩ col
  · exact ⟨by decide, by decide⟩

theorem surfaceClean_fillDecodeMask {pos ctxLen : Nat} {maskFP16 : UInt16}
    (hnn : isF16NaN maskFP16 = false) :
    SurfaceClean (fillDecodeMask pos ctxLen maskFP16) := by
  unfold fillDecodeMask
  apply surfaceClean_surfaceOf; intro _ _ _
  split
  · exact ⟨canonicalizeNegZeroU16_nonNaN hnn, canonicalizeNegZeroU16_neNorm hnn⟩
  · exact ⟨by decide, by decide⟩

theorem surfaceClean_fillPrefillMask {p0 prefillLen ctxLen : Nat} {maskFP16 : UInt16}
    (hnn : isF16NaN maskFP16 = false) :
    SurfaceClean (fillPrefillMask p0 prefillLen ctxLen maskFP16) := by
  unfold fillPrefillMask
  apply surfaceClean_surfaceOf; intro _ _ _
  split
  · exact ⟨canonicalizeNegZeroU16_nonNaN hnn, canonicalizeNegZeroU16_neNorm hnn⟩
  · exact ⟨by decide, by decide⟩

end Vane.Proofs.Elf.LlmTopKProps
