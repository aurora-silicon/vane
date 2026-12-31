module

public import Vane.Spec.VaneMachine
public import Vane.Spec.OnnxGraphSem
import Vane.Proofs.Elf.Core.Padding
import Vane.Proofs.Elf.Core.StepRules

public section

/-!
# FP16 Halfword Precondition Guard Equivalence (`Vane.Proofs.Elf.GuardBridge`)

Proves the exact equivalence between `_start`'s Phase 2b AArch64 halfword byte-scan over
`surfacesToBytes inputs` (`inputCheckMode = 0` none, `1` non-NaN `(u &&& 0x7fff) > 0x7c00`,
`2` neNorm `u == 0x8000 ∨ (u &&& 0x7fff) > 0x7c00`) and `Vane.Spec.FramePreconditionsOk`
(`InputsNonNaN` / `InputsNeNorm`), including padding cells (`none` → `0x0000`, which are both
non-NaN and `neNorm`-fixed).
-/

namespace Vane.Proofs.Elf.GuardBridge

open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Proofs.Elf.Padding
open Vane.Proofs.Elf.StepRules

/-- Halfword NaN check performed by `_start` Mode 1 (`(u &&& 0x7fff) > 0x7c00`). -/
def fp16WordIsNaN (u : UInt16) : Bool :=
  decide ((u &&& 0x7fff) > 0x7c00)

/-- Halfword `neNorm` violation check performed by `_start` Mode 2
    (`u == 0x8000 || (u &&& 0x7fff) > 0x7c00`). -/
def fp16WordIsBadNeNorm (u : UInt16) : Bool :=
  u == 0x8000 || decide ((u &&& 0x7fff) > 0x7c00)

private theorem u16_and_7fff_toNat (u : UInt16) :
    (u &&& 0x7fff).toNat = u.toNat % 0x8000 := by
  change (u.toBitVec &&& 0x7fff#16).toNat = u.toBitVec.toNat % 0x8000
  rw [BitVec.toNat_and]
  have hmask : (0x7fff#16).toNat = 2 ^ 15 - 1 := rfl
  rw [hmask, Nat.and_two_pow_sub_one_eq_mod]

private theorem u16_and_7c00_toNat (u : UInt16) :
    (u &&& 0x7c00).toNat = ((u.toNat % 0x8000) / 0x0400) * 0x0400 := by
  change (u.toBitVec &&& 0x7c00#16).toNat = _
  have h : u.toBitVec &&& 0x7c00#16 = BitVec.ofNat 16 (((u.toBitVec.toNat % 0x8000) / 0x0400) * 0x0400) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    have hmul : (((u.toBitVec.toNat % 0x8000) / 0x0400) * 0x0400) =
        (((u.toBitVec.toNat % 2 ^ 15) >>> 10) <<< 10) := by
      simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    rw [hmul, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, BitVec.getLsbD]
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9
    | 10 | 11 | 12 | 13 | 14 | 15 =>
      simp; try (intro _; decide)
    | _ + 16 => omega
  rw [h, BitVec.toNat_ofNat]
  have hlt := u.toBitVec.isLt
  exact Nat.mod_eq_of_lt (by omega)

private theorem u16_and_03ff_toNat (u : UInt16) :
    (u &&& 0x03ff).toNat = u.toNat % 0x0400 := by
  change (u.toBitVec &&& 0x03ff#16).toNat = u.toBitVec.toNat % 0x0400
  rw [BitVec.toNat_and]
  have hmask : (0x03ff#16).toNat = 2 ^ 10 - 1 := rfl
  rw [hmask, Nat.and_two_pow_sub_one_eq_mod]

private theorem u16_and_fc00_toNat (u : UInt16) :
    (u &&& 0xfc00).toNat = (u.toNat / 0x0400) * 0x0400 := by
  change (u.toBitVec &&& 0xfc00#16).toNat = _
  have h : u.toBitVec &&& 0xfc00#16 = BitVec.ofNat 16 ((u.toBitVec.toNat / 0x0400) * 0x0400) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    have hmul : (u.toBitVec.toNat / 0x0400) * 0x0400 = (u.toBitVec.toNat >>> 10) <<< 10 := by
      simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    rw [hmul, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, BitVec.getLsbD]
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9
    | 10 | 11 | 12 | 13 | 14 | 15 =>
      simp; try (intro _; decide)
    | _ + 16 => omega
  rw [h, BitVec.toNat_ofNat]
  have hlt := u.toBitVec.isLt
  exact Nat.mod_eq_of_lt (by omega)

theorem fp16WordIsNaN_eq_isF16NaN (u : UInt16) :
    fp16WordIsNaN u = isF16NaN u := by
  unfold fp16WordIsNaN isF16NaN
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  have h7f := u16_and_7fff_toNat u
  have h7c := u16_and_7c00_toNat u
  have h03 := u16_and_03ff_toNat u
  have hlt : u.toNat < 65536 := u.toBitVec.isLt
  have hlt_iff : (u &&& 0x7fff) > 0x7c00 ↔ (u &&& 0x7fff).toNat > 0x7c00 := Iff.rfl
  have heq7c : (u &&& 0x7c00) = 0x7c00 ↔ (u &&& 0x7c00).toNat = 0x7c00 :=
    ⟨fun h => congrArg UInt16.toNat h, fun h => UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)⟩
  have hne03 : (u &&& 0x03ff) ≠ 0 ↔ (u &&& 0x03ff).toNat ≠ 0 :=
    ⟨fun h heq => h (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heq)),
     fun h heq => h (congrArg UInt16.toNat heq)⟩
  rw [hlt_iff, heq7c, hne03, h7f, h7c, h03]
  omega

theorem fp16WordIsBadNeNorm_eq_neNorm_ne (u : UInt16) :
    fp16WordIsBadNeNorm u = (neNorm u != u) := by
  unfold fp16WordIsBadNeNorm neNorm
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  have h7f := u16_and_7fff_toNat u
  have h7c := u16_and_7c00_toNat u
  have hfc := u16_and_fc00_toNat u
  have hlt : u.toNat < 65536 := u.toBitVec.isLt
  have hgt_iff : (u &&& 0x7fff) > 0x7c00 ↔ (u &&& 0x7fff).toNat > 0x7c00 := Iff.rfl
  have heq7c : (u &&& 0x7c00) = 0x7c00 ↔ (u &&& 0x7c00).toNat = 0x7c00 :=
    ⟨fun h => congrArg UInt16.toNat h, fun h => UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)⟩
  have heqFc : (u &&& 0xfc00) = u ↔ (u &&& 0xfc00).toNat = u.toNat :=
    ⟨fun h => congrArg UInt16.toNat h, fun h => UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)⟩
  by_cases hneg0 : u = 0x8000
  · subst hneg0; simp
  · simp only [hneg0, ↓reduceIte, false_or]
    by_cases hexp : (u &&& 0x7c00) = 0x7c00
    · simp only [hexp, ↓reduceIte, hgt_iff, h7f]
      rw [heq7c, h7c] at hexp
      constructor
      · intro hgt heq; rw [heqFc, hfc] at heq; omega
      · intro hne
        exact Decidable.byContradiction fun hle => by
          apply hne
          rw [heqFc, hfc]
          generalize u.toNat = n at hlt hexp hle ⊢
          have hm : n % 32768 = 31744 := by omega
          have hdiv : n = 32768 * (n / 32768) + 31744 := by omega
          by_cases hq : n / 32768 = 0
          · rw [hq] at hdiv; subst hdiv; decide
          · have hq1 : n / 32768 = 1 := by omega
            rw [hq1] at hdiv; subst hdiv; decide
    · simp only [hexp, ↓reduceIte, ne_eq, not_true_eq_false, iff_false]
      rw [hgt_iff, h7f]; rw [heq7c, h7c] at hexp; omega

theorem isF16NaN_zero : isF16NaN 0x0000 = false := rfl

theorem neNorm_zero : neNorm 0x0000 = 0x0000 := rfl

/-- Exact 64-bit register check performed by `_start` Mode 1 (`and x0, x0, #0x7fff; cmp x0, #0x7c00; b.hi`). -/
theorem bv64_nan_check_iff (u : BitVec 16) :
    (u.zeroExtend 64 &&& 0x7fff#64).toNat > 0x7c00 ↔ isF16NaN (UInt16.ofBitVec u) = true := by
  rw [← fp16WordIsNaN_eq_isF16NaN]
  unfold fp16WordIsNaN
  simp only [decide_eq_true_eq]
  have h1 : (u.zeroExtend 64 &&& 0x7fff#64).toNat = (UInt16.ofBitVec u &&& 0x7fff).toNat := by
    change (u.zeroExtend 64 &&& 0x7fff#64).toNat = (u &&& 0x7fff#16).toNat
    simp only [BitVec.zeroExtend, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have hlt := u.isLt
    rw [Nat.mod_eq_of_lt (by omega)]
  exact h1 ▸ Iff.rfl

/-- Exact 64-bit register check performed by `_start` Mode 2 (`cmp x0, #0x8000; b.eq; and ...; b.hi`). -/
theorem bv64_nenorm_check_iff (u : BitVec 16) :
    (u.zeroExtend 64 = 0x8000#64 ∨ (u.zeroExtend 64 &&& 0x7fff#64).toNat > 0x7c00) ↔
      neNorm (UInt16.ofBitVec u) ≠ UInt16.ofBitVec u := by
  have h1 := fp16WordIsBadNeNorm_eq_neNorm_ne (UInt16.ofBitVec u)
  rw [← bne_iff_ne, ← h1]
  unfold fp16WordIsBadNeNorm
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  rw [bv64_nan_check_iff, ← fp16WordIsNaN_eq_isF16NaN]
  unfold fp16WordIsNaN
  simp only [decide_eq_true_eq]
  have h80 : u.zeroExtend 64 = 0x8000#64 ↔ UInt16.ofBitVec u = 0x8000 := by
    constructor
    · intro h
      apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      have ht := congrArg BitVec.toNat h
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at ht
      have hlt := u.isLt
      rw [Nat.mod_eq_of_lt (by omega)] at ht
      exact ht
    · intro h
      have ht := congrArg UInt16.toNat h
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      have hlt := u.isLt
      rw [Nat.mod_eq_of_lt (by omega)]
      exact ht
  rw [h80]

/-- Read the `i`-th little-endian 16-bit halfword from a byte list `bs`. -/
def readHalfwordLE (bs : List (BitVec 8)) (i : Nat) : UInt16 :=
  let b0 := bs.getD (2 * i) 0#8
  let b1 := bs.getD (2 * i + 1) 0#8
  b0.toNat.toUInt16 ||| (b1.toNat.toUInt16 <<< 8)

/-- Predicate asserting that every 16-bit halfword in `bs` passes `_start`'s Phase 2b check mode
    (`0`: no check, `1`: non-NaN, `2`: `neNorm`). -/
@[expose] def bytesPassCheckMode (mode : Nat) (bs : List (BitVec 8)) : Prop :=
  if mode = 0 then True
  else if mode = 1 then
    ∀ i, 2 * i + 1 < bs.length → isF16NaN (readHalfwordLE bs i) = false
  else
    ∀ i, 2 * i + 1 < bs.length → neNorm (readHalfwordLE bs i) = readHalfwordLE bs i

theorem readHalfwordLE_surfaceToBytes (s : Surface UInt16) {i : Nat} (hi : i < s.size) :
    readHalfwordLE (surfaceToBytes s) i = (s[i]'hi).getD 0x0000 := by
  unfold readHalfwordLE surfaceToBytes byteArrayToBytes
  have hlen : (bytesOfSurface s).data.toList.length = 2 * s.size := by
    rw [Array.length_toList, ← ByteArray.size, bytesOfSurface_size]
  have hlt0 : 2 * i < (bytesOfSurface s).data.toList.length := by omega
  have hlt1 : 2 * i + 1 < (bytesOfSurface s).data.toList.length := by omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hlt0, List.getElem?_eq_getElem hlt1, Option.map_some, Option.getD_some,
    Array.getElem_toList]
  have h0 : (bytesOfSurface s).data[2 * i]'(by simpa using hlt0) = ((s[i]'hi).getD 0x0000).toUInt8 := by
    simp only [bytesOfSurface, Array.getElem_ofFn, Nat.mul_div_cancel_left _ (by omega : 0 < 2),
      Nat.mul_mod_right, beq_self_eq_true, ↓reduceIte, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem hi, Option.getD_some]
    cases s[i]'hi <;> rfl
  have h1 : (bytesOfSurface s).data[2 * i + 1]'(by simpa using hlt1) = (((s[i]'hi).getD 0x0000) >>> 8).toUInt8 := by
    have hdiv : (2 * i + 1) / 2 = i := by omega
    have hmod : ((2 * i + 1) % 2 == 0) = false := by
      have : (2 * i + 1) % 2 = 1 := by omega
      simp [this]
    simp only [bytesOfSurface, Array.getElem_ofFn, hdiv, hmod, Bool.false_eq_true, ↓reduceIte,
      Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
    cases s[i]'hi <;> rfl
  rw [h0, h1]
  have hbv8 : ∀ (b : UInt8), (BitVec.ofNat 8 b.toNat).toNat.toUInt16 = b.toUInt16 := by
    intro b
    apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    have hlt := b.toBitVec.isLt
    simp only [BitVec.toNat_ofNat, UInt8.toBitVec_toUInt16,
      BitVec.toNat_setWidth, UInt8.toNat, Nat.mod_eq_of_lt hlt]
    rfl
  rw [hbv8, hbv8, u16_lo_hi_reconstruct]

private theorem readHalfwordLE_append_left {a b : List (BitVec 8)} {i : Nat}
    (hi : 2 * i + 1 < a.length) :
    readHalfwordLE (a ++ b) i = readHalfwordLE a i := by
  unfold readHalfwordLE
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (show 2 * i < a.length by omega),
    List.getElem?_append_left hi]

private theorem readHalfwordLE_append_right {a b : List (BitVec 8)} {k i : Nat}
    (ha : a.length = 2 * k) :
    readHalfwordLE (a ++ b) (k + i) = readHalfwordLE b i := by
  unfold readHalfwordLE
  have h0 : 2 * (k + i) = a.length + 2 * i := by omega
  rw [h0, Nat.add_assoc]
  simp only [List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_add_right a.length (2 * i)),
    List.getElem?_append_right (Nat.le_add_right a.length (2 * i + 1)),
    Nat.add_sub_cancel_left]

private theorem flatMap_surfaceToBytes_all_halfwords (P : UInt16 → Prop) (h0 : P 0x0000)
    (ss : List (Surface UInt16)) :
    (∀ i, 2 * i + 1 < (ss.flatMap surfaceToBytes).length → P (readHalfwordLE (ss.flatMap surfaceToBytes) i)) ↔
    (∀ (k : Fin ss.length) (j : Fin (ss[k]'k.isLt).size) (u : UInt16),
      (ss[k]'k.isLt)[j]'j.isLt = some u → P u) := by
  induction ss with
  | nil =>
    simp
  | cons s rest ih =>
    simp only [List.flatMap_cons]
    have hslen : (surfaceToBytes s).length = 2 * s.size := surfaceToBytes_length s
    constructor
    · intro H k j u hcell
      cases hk : k.val with
      | zero =>
        have hj : j.val < s.size := by simpa [hk] using j.isLt
        have hcell' : (s[j.val]'hj) = some u := by simpa [hk] using hcell
        have hlt : 2 * j.val + 1 < (surfaceToBytes s ++ rest.flatMap surfaceToBytes).length := by
          rw [List.length_append, hslen]; omega
        have hp := H j.val hlt
        rw [readHalfwordLE_append_left (by rw [hslen]; omega),
            readHalfwordLE_surfaceToBytes s hj, hcell'] at hp
        exact hp
      | succ k' =>
        have hk' : k' < rest.length := by
          have hklt := k.isLt; simp only [List.length_cons] at hklt; omega
        have Hrest : ∀ i, 2 * i + 1 < (rest.flatMap surfaceToBytes).length →
            P (readHalfwordLE (rest.flatMap surfaceToBytes) i) := by
          intro i hi
          have hlt : 2 * (s.size + i) + 1 < (surfaceToBytes s ++ rest.flatMap surfaceToBytes).length := by
            rw [List.length_append, hslen]; omega
          have hp := H (s.size + i) hlt
          rwa [readHalfwordLE_append_right hslen] at hp
        exact (ih.mp Hrest) ⟨k', hk'⟩ ⟨j.val, by simpa [hk] using j.isLt⟩ u (by simpa [hk] using hcell)
    · intro H i hi
      by_cases hlt : i < s.size
      · rw [readHalfwordLE_append_left (by rw [hslen]; omega),
            readHalfwordLE_surfaceToBytes s hlt]
        cases hcell : s[i]'hlt with
        | none => exact h0
        | some u =>
          exact H ⟨0, by simp⟩ ⟨i, by simpa using hlt⟩ u (by simpa using hcell)
      · have hi' : 2 * (i - s.size) + 1 < (rest.flatMap surfaceToBytes).length := by
          rw [List.length_append, hslen] at hi; omega
        have heq : i = s.size + (i - s.size) := by omega
        rw [heq, readHalfwordLE_append_right hslen]
        have Hrest : ∀ (k : Fin rest.length) (j : Fin (rest[k]'k.isLt).size) (u : UInt16),
            (rest[k]'k.isLt)[j]'j.isLt = some u → P u := by
          intro k j u hcell
          exact H ⟨k.val + 1, by simp⟩ ⟨j.val, by simp⟩ u (by simpa using hcell)
        exact (ih.mpr Hrest) (i - s.size) hi'

theorem bytesPassCheckMode_one_iff_inputsNonNaN (inputs : Array (Surface UInt16)) :
    bytesPassCheckMode 1 (surfacesToBytes inputs) ↔ InputsNonNaN inputs := by
  unfold bytesPassCheckMode surfacesToBytes InputsNonNaN
  simp only [show ¬(1 = 0) by decide, ↓reduceIte]
  rw [flatMap_surfaceToBytes_all_halfwords (fun u => isF16NaN u = false) isF16NaN_zero inputs.toList]
  constructor
  · intro H i j u hcell
    exact H ⟨i.val, by simp⟩ ⟨j.val, by simp⟩ u (by simpa using hcell)
  · intro H i j u hcell
    exact H ⟨i.val, by simp⟩ ⟨j.val, by simp⟩ u (by simpa using hcell)

theorem bytesPassCheckMode_two_iff_inputsNeNorm (inputs : Array (Surface UInt16)) :
    bytesPassCheckMode 2 (surfacesToBytes inputs) ↔ InputsNeNorm inputs := by
  unfold bytesPassCheckMode surfacesToBytes InputsNeNorm
  simp only [show ¬(2 = 0) by decide, show ¬(2 = 1) by decide, ↓reduceIte]
  rw [flatMap_surfaceToBytes_all_halfwords (fun u => neNorm u = u) neNorm_zero inputs.toList]
  constructor
  · intro H i j u hcell
    exact H ⟨i.val, by simp⟩ ⟨j.val, by simp⟩ u (by simpa using hcell)
  · intro H i j u hcell
    exact H ⟨i.val, by simp⟩ ⟨j.val, by simp⟩ u (by simpa using hcell)

theorem bv16_append_toUInt16 (b1 b0 : BitVec 8) :
    UInt16.ofBitVec (b1 ++ b0) = b0.toNat.toUInt16 ||| (b1.toNat.toUInt16 <<< 8) := by
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hb0 : b0.toNat < 2 ^ 8 := b0.isLt
  have hb1 : b1.toNat < 2 ^ 8 := b1.isLt
  have h1 : (b0.toNat.toUInt16).toBitVec = BitVec.ofNat 16 b0.toNat := rfl
  have h2 : (b1.toNat.toUInt16).toBitVec = BitVec.ofNat 16 b1.toNat := rfl
  change (b1 ++ b0).getLsbD k = ((b0.toNat.toUInt16).toBitVec ||| ((b1.toNat.toUInt16).toBitVec <<< (8#16 % 16#16))).getLsbD k
  rw [h1, h2, show (8#16 % 16#16 : BitVec 16) = 8#16 from rfl]
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_ofNat, hk, decide_true, Bool.true_and]
  have hsh : ((BitVec.ofNat 16 b1.toNat) <<< 8#16).getLsbD k = (decide (8 ≤ k) && b1.toNat.testBit (k - 8)) := by
    have hbv : (BitVec.ofNat 16 b1.toNat <<< 8#16) = BitVec.ofNat 16 (b1.toNat <<< 8) := by
      apply BitVec.eq_of_toNat_eq
      change (BitVec.ofNat 16 b1.toNat).toNat <<< (8#16).toNat % 2 ^ 16 = (b1.toNat <<< 8) % 2 ^ 16
      simp [Nat.mod_eq_of_lt (show b1.toNat < 2 ^ 16 by omega)]
    rw [hbv, BitVec.getLsbD_ofNat, show decide (k < 16) = true by simp [hk], Bool.true_and, Nat.testBit_shiftLeft]
  rw [hsh]
  by_cases hk8 : k < 8
  · have hge : ¬(8 ≤ k) := by omega
    simp [hk8, hge, BitVec.getLsbD]
  · have hge : 8 ≤ k := by omega
    have hb0zero : b0.toNat.testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb0 (Nat.pow_le_pow_right (by omega) hge))
    simp [hk8, hge, hb0zero, BitVec.getLsbD]

theorem read16_of_readBytes_bv {m : Arm64.Memory} {base : BitVec 64} {n i : Nat} {bs : List (BitVec 8)}
    (hread : m.readBytes base n = bs) (hi : 2 * i + 1 < n) :
    UInt16.ofBitVec (m.read16 (base + BitVec.ofNat 64 (2 * i))) = readHalfwordLE bs i := by
  have hlen : bs.length = n := by rw [← hread, readBytes_len]
  have h0 : bs.getD (2 * i) 0#8 = m.read8 (base + BitVec.ofNat 64 (2 * i)) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    subst hread; exact readBytes_getElem m base n (2 * i) (by omega)
  have h1 : bs.getD (2 * i + 1) 0#8 = m.read8 (base + BitVec.ofNat 64 (2 * i) + 1#64) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    subst hread
    simpa [bv64_add_add_ofNat] using readBytes_getElem m base n (2 * i + 1) hi
  unfold Arm64.Mem.read16 readHalfwordLE
  rw [BitVec.add_zero, h0, h1]
  exact bv16_append_toUInt16 _ _

end Vane.Proofs.Elf.GuardBridge
