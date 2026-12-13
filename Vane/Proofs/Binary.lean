module

public import Vane.Register
import Vane.Proofs.WordLayout

public section

namespace Vane.Proofs

open Vane.Binary
open Vane.TaskStream
open Vane.Register

-- ============================================================================
-- 16. Binary Codec & Little-Endian Round-Trip Soundness (Vane.Binary)
-- ============================================================================

private theorem byteArray_get!_eq_getElem {bs : ByteArray} {i : Nat} (hi : i < bs.size) :
    bs.get! i = bs[i] := by
  cases bs with
  | mk data => exact getElem!_pos data i hi

private theorem byteArray_get!_append_left (a b : ByteArray) (k : Nat) (hk : k < a.size) :
    (a ++ b).get! k = a.get! k := by
  rw [byteArray_get!_eq_getElem (ByteArray.size_append ▸ Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)),
      byteArray_get!_eq_getElem hk]
  exact ByteArray.getElem_append_left hk

private theorem byteArray_get!_append_right_add (a b : ByteArray) (k : Nat) (hk : k < b.size) :
    (a ++ b).get! (a.size + k) = b.get! k := by
  have hi' : a.size + k < (a ++ b).size := ByteArray.size_append ▸ Nat.add_lt_add_left hk _
  rw [byteArray_get!_eq_getElem hi', byteArray_get!_eq_getElem hk,
      ByteArray.getElem_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left]

private theorem zeroBytes_size (n : Nat) : (zeroBytes n).size = n :=
  Array.size_replicate

private theorem zeroBytes_get! (n i : Nat) (hi : i < n) : (zeroBytes n).get! i = 0 := by
  have hi' : i < (zeroBytes n).size := (zeroBytes_size n).symm ▸ hi
  rw [byteArray_get!_eq_getElem hi']
  exact show (Array.replicate n 0)[i]'(Array.size_replicate.symm ▸ hi) = 0 from Array.getElem_replicate _

private def u16Bytes (v : UInt16) : ByteArray :=
  ByteArray.mk #[(v &&& 0xff).toUInt8, ((v >>> 8) &&& 0xff).toUInt8]

private def u32Bytes (v : UInt32) : ByteArray :=
  ByteArray.mk #[
    (v &&& 0xff).toUInt8, ((v >>> 8) &&& 0xff).toUInt8,
    ((v >>> 16) &&& 0xff).toUInt8, ((v >>> 24) &&& 0xff).toUInt8]

private theorem pushU16LE_eq_append (bs : ByteArray) (v : UInt16) :
    pushU16LE bs v = bs ++ u16Bytes v := by
  cases bs; unfold pushU16LE u16Bytes
  exact congrArg ByteArray.mk (Array.ext' (by
    simp only [Array.toList_push, List.append_assoc, List.cons_append, List.nil_append]))

private theorem pushU32LE_eq_append (bs : ByteArray) (v : UInt32) :
    pushU32LE bs v = bs ++ u32Bytes v := by
  cases bs; unfold pushU32LE u32Bytes
  exact congrArg ByteArray.mk (Array.ext' (by
    simp only [Array.toList_push, List.append_assoc, List.cons_append, List.nil_append]))

/-- `pushU16LE` appends exactly 2 bytes. -/
theorem pushU16LE_size (bs : ByteArray) (v : UInt16) :
    (pushU16LE bs v).size = bs.size + 2 := by
  rw [pushU16LE_eq_append, ByteArray.size_append]; rfl

/-- `pushU32LE` appends exactly 4 bytes. -/
theorem pushU32LE_size (bs : ByteArray) (v : UInt32) :
    (pushU32LE bs v).size = bs.size + 4 := by
  rw [pushU32LE_eq_append, ByteArray.size_append]; rfl

/-- `pushU64LE` appends exactly 8 bytes. -/
theorem pushU64LE_size (bs : ByteArray) (v : UInt64) :
    (pushU64LE bs v).size = bs.size + 8 := by
  unfold pushU64LE; rw [pushU32LE_size, pushU32LE_size, Nat.add_assoc]

/-- `pushU16LE` preserves all prefix bytes before `bs.size`. -/
theorem pushU16LE_get_prefix (bs : ByteArray) (v : UInt16) (i : Nat) (hi : i < bs.size) :
    (pushU16LE bs v).get! i = bs.get! i :=
  pushU16LE_eq_append bs v ▸ byteArray_get!_append_left bs _ i hi

/-- `pushU32LE` preserves all prefix bytes before `bs.size`. -/
theorem pushU32LE_get_prefix (bs : ByteArray) (v : UInt32) (i : Nat) (hi : i < bs.size) :
    (pushU32LE bs v).get! i = bs.get! i :=
  pushU32LE_eq_append bs v ▸ byteArray_get!_append_left bs _ i hi

/-- `pushU64LE` preserves all prefix bytes before `bs.size`. -/
theorem pushU64LE_get_prefix (bs : ByteArray) (v : UInt64) (i : Nat) (hi : i < bs.size) :
    (pushU64LE bs v).get! i = bs.get! i := by
  unfold pushU64LE
  dsimp only
  rw [pushU32LE_get_prefix _ _ i (by rw [pushU32LE_size]; exact Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)),
      pushU32LE_get_prefix _ _ i hi]

private theorem nat_low_or_high (x k : Nat) :
    (x % 2 ^ k) ||| ((x >>> k) <<< k) = x := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  by_cases h : i < k
  · rw [decide_eq_true h, decide_eq_false (Nat.not_le.mpr h), Bool.true_and, Bool.false_and, Bool.or_false]
  · have hge : k ≤ i := Nat.le_of_not_lt h
    rw [decide_eq_false h, decide_eq_true hge, Bool.false_and, Bool.true_and, Bool.false_or,
      Nat.testBit_shiftRight, Nat.add_sub_cancel' hge]

private theorem nat_low_or_high_shl (x k s : Nat) :
    ((x >>> s) % 2 ^ k) <<< s ||| (x >>> (s + k)) <<< (s + k) = (x >>> s) <<< s := by
  rw [Nat.add_comm s k, Nat.shiftLeft_add, ← Nat.shiftLeft_or_distrib,
      Nat.add_comm k s, Nat.shiftRight_add, nat_low_or_high]

private theorem nat_shr_lt_of_lt {x k w : Nat} (hx : x < 2 ^ (k + w)) : x >>> k < 2 ^ w := by
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact hx)

private theorem nat_shl_lt {x k w : Nat} (hx : x < 2 ^ w) : x <<< k < 2 ^ (w + k) := by
  rw [Nat.shiftLeft_eq, Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos k)

private theorem u32_byte_shl_toNat (v s : UInt32) (hs : s.toNat ≤ 24) :
    (((v >>> s) &&& 0xff).toUInt8.toUInt32 <<< s).toNat =
      ((v.toNat >>> s.toNat) % 2 ^ 8) <<< s.toNat := by
  have hs32 : s.toNat < 32 := Nat.lt_of_le_of_lt hs (Nat.ble_eq.mp rfl)
  have hb : ((v >>> s) &&& 0xff).toUInt8.toUInt32.toNat = (v.toNat >>> s.toNat) % 2 ^ 8 := by
    rw [UInt8.toNat_toUInt32, UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.toNat_shiftRight,
      Nat.mod_eq_of_lt hs32]
    change ((v.toNat >>> s.toNat) &&& (2 ^ 8 - 1)) % 2 ^ 8 = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  rw [UInt32.toNat_shiftLeft, hb, Nat.mod_eq_of_lt hs32]
  exact Nat.mod_eq_of_lt
    (Nat.lt_of_lt_of_le (nat_shl_lt (Nat.mod_lt _ (Nat.two_pow_pos 8)))
      (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.add_le_add_left hs 8)))

/-- Exact little-endian round-trip for `pushU16LE` followed by `readU16LE` at arbitrary prefix `bs`. -/
theorem readU16LE_pushU16LE (bs : ByteArray) (v : UInt16) :
    readU16LE (pushU16LE bs v) bs.size = .ok v := by
  unfold readU16LE
  have hnot : ¬ (bs.size + 2 > (pushU16LE bs v).size) := by
    rw [pushU16LE_size]; exact Nat.lt_irrefl _
  simp only [hnot, ↓reduceIte, pure, Except.pure, Except.ok.injEq]
  rw [pushU16LE_eq_append]
  have hb0 := byteArray_get!_append_right_add bs (u16Bytes v) 0 (Nat.zero_lt_succ 1)
  have hb1 := byteArray_get!_append_right_add bs (u16Bytes v) 1 (Nat.lt_succ_self 1)
  rw [Nat.add_zero] at hb0
  rw [hb0, hb1]
  change (v &&& 0xff).toUInt8.toUInt16 ||| (((v >>> 8) &&& 0xff).toUInt8.toUInt16 <<< 8) = v
  apply UInt16.toNat_inj.mp
  rw [UInt16.toNat_or, UInt16.toNat_shiftLeft]
  have h0 : (v &&& 0xff).toUInt8.toUInt16.toNat = v.toNat % 2 ^ 8 := by
    rw [UInt8.toNat_toUInt16, UInt16.toNat_toUInt8, UInt16.toNat_and]
    change (v.toNat &&& (2 ^ 8 - 1)) % 2 ^ 8 = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  have hhiLt : v.toNat >>> 8 < 2 ^ 8 := nat_shr_lt_of_lt (k := 8) (w := 8) v.toNat_lt
  have h1 : ((v >>> 8) &&& 0xff).toUInt8.toUInt16.toNat = v.toNat >>> 8 := by
    rw [UInt8.toNat_toUInt16, UInt16.toNat_toUInt8, UInt16.toNat_and, UInt16.toNat_shiftRight]
    change ((v.toNat >>> 8) &&& (2 ^ 8 - 1)) % 2 ^ 8 = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod, Nat.mod_eq_of_lt hhiLt]
  have h8 : (8 : UInt16).toNat % 16 = 8 := rfl
  rw [h0, h1, h8, Nat.mod_eq_of_lt (nat_shl_lt (k := 8) (w := 8) hhiLt)]
  exact nat_low_or_high v.toNat 8

/-- Exact little-endian round-trip for `pushU32LE` followed by `readU32LE` at arbitrary prefix `bs`. -/
theorem readU32LE_pushU32LE (bs : ByteArray) (v : UInt32) :
    readU32LE (pushU32LE bs v) bs.size = .ok v := by
  unfold readU32LE
  have hnot : ¬ (bs.size + 4 > (pushU32LE bs v).size) := by
    rw [pushU32LE_size]; exact Nat.lt_irrefl _
  simp only [hnot, ↓reduceIte, pure, Except.pure, Except.ok.injEq]
  rw [pushU32LE_eq_append]
  have hb0 := byteArray_get!_append_right_add bs (u32Bytes v) 0 (Nat.zero_lt_succ 3)
  have hb1 := byteArray_get!_append_right_add bs (u32Bytes v) 1 (Nat.ble_eq.mp rfl)
  have hb2 := byteArray_get!_append_right_add bs (u32Bytes v) 2 (Nat.ble_eq.mp rfl)
  have hb3 := byteArray_get!_append_right_add bs (u32Bytes v) 3 (Nat.lt_succ_self 3)
  rw [Nat.add_zero] at hb0
  rw [hb0, hb1, hb2, hb3]
  change (v &&& 0xff).toUInt8.toUInt32 |||
    (((v >>> 8) &&& 0xff).toUInt8.toUInt32 <<< 8) |||
    (((v >>> 16) &&& 0xff).toUInt8.toUInt32 <<< 16) |||
    (((v >>> 24) &&& 0xff).toUInt8.toUInt32 <<< 24) = v
  apply UInt32.toNat_inj.mp
  have h0 : (v &&& 0xff).toUInt8.toUInt32.toNat = v.toNat % 2 ^ 8 := by
    rw [UInt8.toNat_toUInt32, UInt32.toNat_toUInt8, UInt32.toNat_and]
    change (v.toNat &&& (2 ^ 8 - 1)) % 2 ^ 8 = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  rw [UInt32.toNat_or, UInt32.toNat_or, UInt32.toNat_or, h0,
      u32_byte_shl_toNat v 8 (Nat.ble_eq.mp rfl),
      u32_byte_shl_toNat v 16 (Nat.ble_eq.mp rfl),
      u32_byte_shl_toNat v 24 (Nat.le_refl 24)]
  change v.toNat % 2 ^ 8 ||| ((v.toNat >>> 8) % 2 ^ 8) <<< 8 |||
    ((v.toNat >>> 16) % 2 ^ 8) <<< 16 ||| ((v.toNat >>> 24) % 2 ^ 8) <<< 24 = v.toNat
  rw [Nat.mod_eq_of_lt (nat_shr_lt_of_lt (k := 24) (w := 8) v.toNat_lt),
      Nat.or_assoc, Nat.or_assoc,
      nat_low_or_high_shl v.toNat 8 16, nat_low_or_high_shl v.toNat 8 8]
  exact nat_low_or_high v.toNat 8

/-- `readU16LE` is preserved when any suffix `tail` is appended after `[off, off + 2)`. -/
theorem readU16LE_append_prefix (bs tail : ByteArray) (off : Nat) (h : off + 2 ≤ bs.size) :
    readU16LE (bs ++ tail) off = readU16LE bs off := by
  unfold readU16LE
  have h1 : ¬ (off + 2 > (bs ++ tail).size) :=
    Nat.not_lt.mpr (ByteArray.size_append ▸ Nat.le_trans h (Nat.le_add_right _ _))
  have h2 : ¬ (off + 2 > bs.size) := Nat.not_lt.mpr h
  simp only [h1, h2, ↓reduceIte]
  rw [byteArray_get!_append_left bs tail off (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 1)) h),
      byteArray_get!_append_left bs tail (off + 1) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h)]

/-- `readU32LE` is preserved when any suffix `tail` is appended after `[off, off + 4)`. -/
theorem readU32LE_append_prefix (bs tail : ByteArray) (off : Nat) (h : off + 4 ≤ bs.size) :
    readU32LE (bs ++ tail) off = readU32LE bs off := by
  unfold readU32LE
  have h1 : ¬ (off + 4 > (bs ++ tail).size) :=
    Nat.not_lt.mpr (ByteArray.size_append ▸ Nat.le_trans h (Nat.le_add_right _ _))
  have h2 : ¬ (off + 4 > bs.size) := Nat.not_lt.mpr h
  simp only [h1, h2, ↓reduceIte]
  rw [byteArray_get!_append_left bs tail off (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 3)) h),
      byteArray_get!_append_left bs tail (off + 1) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.ble_eq.mp rfl) off) h),
      byteArray_get!_append_left bs tail (off + 2) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.ble_eq.mp rfl) off) h),
      byteArray_get!_append_left bs tail (off + 3) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h)]

/-- `readU64LE` is preserved when any suffix `tail` is appended after `[off, off + 8)`. -/
theorem readU64LE_append_prefix (bs tail : ByteArray) (off : Nat) (h : off + 8 ≤ bs.size) :
    readU64LE (bs ++ tail) off = readU64LE bs off := by
  unfold readU64LE
  have h1 : ¬ (off + 8 > (bs ++ tail).size) :=
    Nat.not_lt.mpr (ByteArray.size_append ▸ Nat.le_trans h (Nat.le_add_right _ _))
  have h2 : ¬ (off + 8 > bs.size) := Nat.not_lt.mpr h
  simp only [h1, h2, ↓reduceIte]
  rw [readU32LE_append_prefix bs tail off (Nat.le_trans (Nat.add_le_add_left (Nat.ble_eq.mp rfl) off) h),
      readU32LE_append_prefix bs tail (off + 4) (Nat.add_assoc off 4 4 ▸ h)]

private theorem readU32LE_pushU32LE_prefix (bs : ByteArray) (v : UInt32) (off : Nat)
    (h : off + 4 ≤ bs.size) :
    readU32LE (pushU32LE bs v) off = readU32LE bs off := by
  rw [pushU32LE_eq_append]
  exact readU32LE_append_prefix bs _ off h

/-- Exact little-endian round-trip for `pushU64LE` followed by `readU64LE` at arbitrary prefix `bs`. -/
theorem readU64LE_pushU64LE (bs : ByteArray) (v : UInt64) :
    readU64LE (pushU64LE bs v) bs.size = .ok v := by
  unfold readU64LE pushU64LE
  dsimp only
  have hnot : ¬ (bs.size + 8 > (pushU32LE (pushU32LE bs (v &&& 0xffffffff).toUInt32)
      ((v >>> 32) &&& 0xffffffff).toUInt32).size) := by
    simp only [pushU32LE_size, Nat.add_assoc]; exact Nat.lt_irrefl _
  simp only [hnot, ↓reduceIte]
  have hlo : readU32LE (pushU32LE (pushU32LE bs (v &&& 0xffffffff).toUInt32)
      ((v >>> 32) &&& 0xffffffff).toUInt32) bs.size = .ok (v &&& 0xffffffff).toUInt32 := by
    rw [readU32LE_pushU32LE_prefix _ _ bs.size (by rw [pushU32LE_size]; exact Nat.le_refl _)]
    exact readU32LE_pushU32LE bs _
  have hhi : readU32LE (pushU32LE (pushU32LE bs (v &&& 0xffffffff).toUInt32)
      ((v >>> 32) &&& 0xffffffff).toUInt32) (bs.size + 4) =
      .ok ((v >>> 32) &&& 0xffffffff).toUInt32 := by
    rw [← pushU32LE_size bs (v &&& 0xffffffff).toUInt32]
    exact readU32LE_pushU32LE _ _
  rw [hlo, hhi]
  simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq]
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft]
  have hlon : (v &&& 0xffffffff).toUInt32.toUInt64.toNat = v.toNat % 2 ^ 32 := by
    rw [UInt32.toNat_toUInt64, UInt64.toNat_toUInt32, UInt64.toNat_and]
    change (v.toNat &&& (2 ^ 32 - 1)) % 2 ^ 32 = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  have hhiLt : v.toNat >>> 32 < 2 ^ 32 := nat_shr_lt_of_lt (k := 32) (w := 32) v.toNat_lt
  have hhin : ((v >>> 32) &&& 0xffffffff).toUInt32.toUInt64.toNat = v.toNat >>> 32 := by
    rw [UInt32.toNat_toUInt64, UInt64.toNat_toUInt32, UInt64.toNat_and, UInt64.toNat_shiftRight]
    change ((v.toNat >>> 32) &&& (2 ^ 32 - 1)) % 2 ^ 32 = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod, Nat.mod_eq_of_lt hhiLt]
  have s32 : (32 : UInt64).toNat % 64 = 32 := rfl
  rw [hlon, hhin, s32, Nat.mod_eq_of_lt (nat_shl_lt (k := 32) (w := 32) hhiLt)]
  exact nat_low_or_high v.toNat 32

/-- `pushZeros` increases length by exactly `count`. -/
theorem pushZeros_size (bs : ByteArray) (count : Nat) :
    (pushZeros bs count).size = bs.size + count := by
  unfold pushZeros
  cases count with
  | zero => exact (Nat.add_zero bs.size).symm
  | succ n =>
    rw [beq_false_of_ne (Nat.succ_ne_zero n), ite_eq_right Bool.false_ne_true,
      ByteArray.size_append, zeroBytes_size]

/-- `pushZeros` preserves all prefix bytes before `bs.size`. -/
theorem pushZeros_get_prefix (bs : ByteArray) (count i : Nat) (hi : i < bs.size) :
    (pushZeros bs count).get! i = bs.get! i := by
  unfold pushZeros
  cases count with
  | zero => rfl
  | succ n =>
    rw [beq_false_of_ne (Nat.succ_ne_zero n), ite_eq_right Bool.false_ne_true]
    exact byteArray_get!_append_left bs (zeroBytes (n + 1)) i hi

/-- Every byte appended by `pushZeros` is `0`. -/
theorem pushZeros_get_zero (bs : ByteArray) (count i : Nat)
    (hlo : bs.size ≤ i) (hhi : i < bs.size + count) :
    (pushZeros bs count).get! i = 0 := by
  unfold pushZeros
  cases count with
  | zero =>
    rw [Nat.add_zero] at hhi
    exact absurd hhi (Nat.not_lt.mpr hlo)
  | succ n =>
    rw [beq_false_of_ne (Nat.succ_ne_zero n), ite_eq_right Bool.false_ne_true]
    have hsub : i - bs.size < n + 1 := Nat.sub_lt_left_of_lt_add hlo hhi
    have hi' : i < (bs ++ zeroBytes (n + 1)).size := by
      rw [ByteArray.size_append, zeroBytes_size]; exact hhi
    rw [byteArray_get!_eq_getElem hi', ByteArray.getElem_append_right hlo,
        ← byteArray_get!_eq_getElem ((zeroBytes_size (n + 1)).symm ▸ hsub)]
    exact zeroBytes_get! (n + 1) (i - bs.size) hsub

/-- `padToAlign` produces a `ByteArray` of exact length `alignUp bs.size align`. -/
theorem padToAlign_size (bs : ByteArray) (align : Nat) :
    (padToAlign bs align).size = alignUp bs.size align := by
  unfold padToAlign
  dsimp only
  rw [pushZeros_size, Nat.add_sub_cancel' (alignUp_ge bs.size align)]

/-- For any positive `align > 0`, `(padToAlign bs align).size` is divisible by `align`. -/
theorem padToAlign_dvd (bs : ByteArray) (align : Nat) (halign : align > 0) :
    (padToAlign bs align).size % align = 0 := by
  rw [padToAlign_size]
  exact alignUp_dvd bs.size align halign

/-- `padToAlign` preserves all original prefix bytes before `bs.size`. -/
theorem padToAlign_get_prefix (bs : ByteArray) (align i : Nat) (hi : i < bs.size) :
    (padToAlign bs align).get! i = bs.get! i :=
  pushZeros_get_prefix bs _ i hi

/-- Every padding byte added by `padToAlign` in `[bs.size, (padToAlign bs align).size)` is `0`. -/
theorem padToAlign_get_pad (bs : ByteArray) (align i : Nat)
    (hlo : bs.size ≤ i) (hhi : i < (padToAlign bs align).size) :
    (padToAlign bs align).get! i = 0 := by
  rw [padToAlign_size] at hhi
  exact pushZeros_get_zero bs (alignUp bs.size align - bs.size) i hlo
    (by rwa [Nat.add_sub_cancel' (alignUp_ge bs.size align)])

-- ============================================================================
-- 17. Task-Stream Record Codec Round-Trip Soundness (Vane.TaskStream / Vane.Register)
-- ============================================================================

private theorem pushU32LEs_eq_append (bs : ByteArray) (vals : List UInt32) :
    pushU32LEs bs vals = bs ++ pushU32LEs ByteArray.empty vals := by
  induction vals generalizing bs with
  | nil =>
    exact ByteArray.append_empty.symm
  | cons v rest ih =>
    simp only [pushU32LEs]
    rw [ih (pushU32LE bs v), ih (pushU32LE ByteArray.empty v),
        pushU32LE_eq_append bs v, pushU32LE_eq_append ByteArray.empty v,
        ByteArray.empty_append, ByteArray.append_assoc]

private theorem pushU32LEs_size (bs : ByteArray) (vals : List UInt32) :
    (pushU32LEs bs vals).size = bs.size + 4 * vals.length := by
  induction vals generalizing bs with
  | nil => exact (Nat.add_zero bs.size).symm
  | cons v rest ih =>
    simp only [pushU32LEs, List.length_cons]
    rw [ih (pushU32LE bs v), pushU32LE_size, Nat.mul_succ, Nat.add_assoc, Nat.add_comm 4]

private theorem readU32LE_pushU32LEs_prefix (bs : ByteArray) (vals : List UInt32) (off : Nat)
    (h : off + 4 ≤ bs.size) :
    readU32LE (pushU32LEs bs vals) off = readU32LE bs off := by
  rw [pushU32LEs_eq_append]
  exact readU32LE_append_prefix bs _ off h

private theorem readU32LE_pushU32LEs_at (bs : ByteArray) (vals : List UInt32) (i : Nat)
    (hi : i < vals.length) :
    readU32LE (pushU32LEs bs vals) (bs.size + 4 * i) = .ok vals[i] := by
  induction vals generalizing bs i with
  | nil => cases hi
  | cons v rest ih =>
    cases i with
    | zero =>
      simp only [pushU32LEs, Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero]
      rw [readU32LE_pushU32LEs_prefix (pushU32LE bs v) rest bs.size
            (by rw [pushU32LE_size]; exact Nat.le_refl _)]
      exact readU32LE_pushU32LE bs v
    | succ k =>
      simp only [pushU32LEs, List.getElem_cons_succ]
      have hoff : bs.size + 4 * (k + 1) = (pushU32LE bs v).size + 4 * k := by
        rw [pushU32LE_size, Nat.mul_succ, Nat.add_assoc, Nat.add_comm (4 * k) 4, ← Nat.add_assoc]
      rw [hoff]
      exact ih (pushU32LE bs v) k (Nat.lt_of_succ_lt_succ hi)

private theorem u32_or_and (a b m : UInt32) :
    (a ||| b) &&& m = (a &&& m) ||| (b &&& m) :=
  UInt32.eq_of_toBitVec_eq (by
    rw [UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_or,
      UInt32.toBitVec_and, UInt32.toBitVec_and, BitVec.and_or_distrib_right])

private theorem u32_or_shr_and (a b s m : UInt32) :
    ((a ||| b) >>> s) &&& m = ((a >>> s) &&& m) ||| ((b >>> s) &&& m) :=
  u32_eq_of_bit_iff.mpr fun i hi => by
    simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_shiftRight,
      BitVec.getElem_and, BitVec.getElem_or, BitVec.ushiftRight_eq', BitVec.getElem_ushiftRight,
      BitVec.getLsbD_or, Bool.and_or_distrib_right]

private theorem u32_shl_shr_and_eq_zero {x : UInt32} (p s m : UInt32) {w k : Nat}
    (hx : x.toNat < 2 ^ w) (hm : m.toNat = 2 ^ k - 1)
    (hp : Nat.ble (p.toNat + 1) 32 = true) (hs : Nat.ble (s.toNat + 1) 32 = true)
    (hdisj : (Nat.ble (p.toNat + w) s.toNat || Nat.ble (s.toNat + k) p.toNat) = true) :
    ((x <<< p) >>> s) &&& m = 0 := by
  have hdisj' : p.toNat + w ≤ s.toNat ∨ s.toNat + k ≤ p.toNat :=
    (Bool.or_eq_true _ _).mp hdisj |>.elim (fun h => Or.inl (Nat.ble_eq.mp h)) (fun h => Or.inr (Nat.ble_eq.mp h))
  apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
  rw [UInt32.toNat_and, UInt32.toNat_shiftRight, UInt32.toNat_shiftLeft,
      Nat.mod_eq_of_lt (Nat.ble_eq.mp hp), Nat.mod_eq_of_lt (Nat.ble_eq.mp hs), hm,
      UInt32.toNat_zero, Nat.zero_testBit, Nat.testBit_and, Nat.testBit_shiftRight,
      Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  by_cases hik : i < k
  · rw [decide_eq_true hik, Bool.and_true]
    rcases hdisj' with hle | hge
    · rw [testBit_eq_false_of_lt_two_pow hx (Nat.le_sub_of_add_le' (Nat.le_trans hle (Nat.le_add_right s.toNat i))),
        Bool.and_false, Bool.and_false]
    · rw [decide_eq_false (Nat.not_le.mpr (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hik s.toNat) hge)),
        Bool.false_and, Bool.and_false]
  · rw [decide_eq_false hik, Bool.and_false]

private theorem u32_shl_shr_and_self {x : UInt32} (s m : UInt32) {k : Nat}
    (hx : x.toNat < 2 ^ k) (hm : m.toNat = 2 ^ k - 1) (hsk : Nat.ble (s.toNat + k) 32 = true) :
    ((x <<< s) >>> s) &&& m = x := by
  have hsk' : s.toNat + k ≤ 32 := Nat.ble_eq.mp hsk
  apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
  by_cases hk : k = 0
  · subst hk; rw [UInt32.toNat_and, hm, Nat.lt_one_iff.mp hx, Nat.testBit_and, Nat.zero_testBit, Bool.and_false]
  · have hs : s.toNat < 32 := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero hk)) hsk'
    rw [UInt32.toNat_and, UInt32.toNat_shiftRight, UInt32.toNat_shiftLeft, Nat.mod_eq_of_lt hs, hm,
        Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
    by_cases hik : i < k
    · rw [decide_eq_true hik, decide_eq_true (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hik s.toNat) hsk'),
        decide_eq_true (Nat.le_add_right s.toNat i), Nat.add_sub_cancel_left, Bool.true_and, Bool.true_and, Bool.and_true]
    · rw [decide_eq_false hik, Bool.and_false]
      exact (testBit_eq_false_of_lt_two_pow hx (Nat.le_of_not_lt hik)).symm

private theorem u32_shl_and_eq_zero {x : UInt32} (p m : UInt32) {w k : Nat}
    (hx : x.toNat < 2 ^ w) (hm : m.toNat = 2 ^ k - 1)
    (hp : Nat.ble (p.toNat + 1) 32 = true) (hdisj : Nat.ble k p.toNat = true) :
    (x <<< p) &&& m = 0 := by
  have h := u32_shl_shr_and_eq_zero p 0 m hx hm hp rfl (by rw [UInt32.toNat_zero, Nat.zero_add, hdisj, Bool.or_true])
  rwa [UInt32.shiftRight_zero] at h

private theorem u32_shr_and_eq_zero {x : UInt32} (s m : UInt32) {w k : Nat}
    (hx : x.toNat < 2 ^ w) (hm : m.toNat = 2 ^ k - 1)
    (hs : Nat.ble (s.toNat + 1) 32 = true) (hdisj : Nat.ble w s.toNat = true) :
    (x >>> s) &&& m = 0 := by
  have h := u32_shl_shr_and_eq_zero 0 s m hx hm rfl hs (by rw [UInt32.toNat_zero, Nat.zero_add, hdisj, Bool.true_or])
  rwa [UInt32.shiftLeft_zero] at h

private theorem u32_and_eq_self {x : UInt32} (m : UInt32) {k : Nat}
    (hx : x.toNat < 2 ^ k) (hm : m.toNat = 2 ^ k - 1) (hk : Nat.ble k 32 = true) :
    x &&& m = x := by
  have h := u32_shl_shr_and_self 0 m hx hm (by rw [UInt32.toNat_zero, Nat.zero_add]; exact hk)
  rwa [UInt32.shiftLeft_zero, UInt32.shiftRight_zero] at h

private theorem u32_barBits_fields (barSlot : Option UInt8) (barBits : UInt32)
    (h : (barSlot = none ∧ barBits = 0) ∨
         ∃ slot : UInt8, barSlot = some slot ∧ slot.toUInt32.toNat < 2 ^ 6 ∧
           barBits = ((1 : UInt32) <<< 29 ||| slot.toUInt32 <<< 23)) :
    ((barBits >>> 31) &&& 1 = 0) ∧
    (barBits &&& 0x7fff = 0) ∧
    ((barBits >>> 15) &&& 0x3f = 0) ∧
    ((barBits >>> 29) &&& 1 = if barSlot.isSome then 1 else 0) ∧
    (∀ slot : UInt8, barSlot = some slot → ((barBits >>> 23) &&& 0x3f) = slot.toUInt32) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨slot, rfl, hslotLt, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, fun _ h => by cases h⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [u32_or_shr_and, u32_shl_shr_and_eq_zero 23 31 1 (w := 6) (k := 1) hslotLt rfl rfl rfl rfl]; rfl
    · rw [u32_or_and, u32_shl_and_eq_zero 23 0x7fff (w := 6) (k := 15) hslotLt rfl rfl rfl]; rfl
    · rw [u32_or_shr_and, u32_shl_shr_and_eq_zero 23 15 0x3f (w := 6) (k := 6) hslotLt rfl rfl rfl rfl]; rfl
    · rw [u32_or_shr_and, u32_shl_shr_and_eq_zero 23 29 1 (w := 6) (k := 1) hslotLt rfl rfl rfl rfl]; rfl
    · intro slot' hs
      cases Option.some.inj hs
      rw [u32_or_shr_and, u32_shl_shr_and_self 23 0x3f (k := 6) hslotLt rfl rfl,
          show ((((1 : UInt32) <<< 29) >>> 23) &&& 0x3f) = 0 from rfl, UInt32.zero_or]

/-- Encoding a valid sequential register record recovers exact `isBitmask = false`, `base`,
    `count = values.size`, `barSlot`, and `values` from the encoded 32-bit record header. -/
theorem encodeRegRecord_sequential_header
    (base : UInt16) (barSlot : Option UInt8) (values : Array UInt32)
    (hdr : UInt32) (vals : Array UInt32)
    (henc : encodeRegRecord (.sequential base barSlot values) = .ok (hdr, vals)) :
    vals = values ∧
    1 ≤ values.size ∧ values.size ≤ 64 ∧
    ((hdr >>> 31) &&& 1) = 0 ∧
    (hdr &&& 0x7fff).toNat = base.toNat ∧
    (((hdr >>> 15) &&& 0x3f).toNat) + 1 = values.size ∧
    (if ((hdr >>> 29) &&& 1) == 1 then some ((hdr >>> 23) &&& 0x3f).toUInt8 else none) = barSlot := by
  unfold encodeRegRecord at henc
  dsimp only at henc
  obtain ⟨hbase, henc1⟩ := except_if_err_ok henc; clear henc
  obtain ⟨hsz, henc2⟩ := except_if_err_ok henc1; clear henc1
  obtain ⟨⟨⟩, hfor, henc3⟩ := except_bind_ok henc2; clear henc2 hfor
  have hbaseLt : base.toUInt32.toNat < 2 ^ 15 := by
    rw [UInt16.toNat_toUInt32]
    exact Nat.lt_succ_of_le (Nat.le_of_not_gt hbase)
  have hszBounds : 1 ≤ values.size ∧ values.size ≤ 64 := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hsz
    have hne0 : values.size ≠ 0 := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hsz.1)
    exact ⟨Nat.pos_of_ne_zero hne0, Nat.le_of_not_gt hsz.2⟩
  have hcntSubLt : values.size - 1 < 64 :=
    Nat.sub_lt_right_of_lt_add hszBounds.1 (Nat.lt_succ_of_le hszBounds.2)
  have hcntToNat : (values.size - 1).toUInt32.toNat = values.size - 1 :=
    Nat.mod_eq_of_lt (Nat.lt_trans hcntSubLt (Nat.ble_eq.mp rfl))
  have hcntLt : (values.size - 1).toUInt32.toNat < 2 ^ 6 := by rw [hcntToNat]; exact hcntSubLt
  have hbarExtract : ∃ barBits : UInt32,
      ((barSlot = none ∧ barBits = 0) ∨
       (∃ slot : UInt8, barSlot = some slot ∧ slot.toUInt32.toNat < 2 ^ 6 ∧
         barBits = (((1 : UInt32) <<< 29) ||| (slot.toUInt32 <<< 23)))) ∧
      hdr = (barBits ||| (((values.size - 1).toUInt32 &&& 0x3f) <<< 15) |||
             (base.toUInt32 &&& 0x7fff)) ∧
      vals = values := by
    cases barSlot with
    | none =>
      simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at henc3
      exact ⟨0, Or.inl ⟨rfl, rfl⟩, henc3.1.symm, henc3.2.symm⟩
    | some slot =>
      dsimp only at henc3
      obtain ⟨hslot, henc4⟩ := except_if_err_ok henc3
      simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at henc4
      have hslotLt : slot.toUInt32.toNat < 2 ^ 6 := by
        rw [UInt8.toNat_toUInt32]
        exact Nat.lt_succ_of_le (Nat.le_of_not_gt hslot)
      exact ⟨(((1 : UInt32) <<< 29) ||| (slot.toUInt32 <<< 23)),
             Or.inr ⟨slot, rfl, hslotLt, rfl⟩, henc4.1.symm, henc4.2.symm⟩
  clear henc3 hbase hsz hcntSubLt
  obtain ⟨barBits, hbarSpec, hhdrEq, hvalsEq⟩ := hbarExtract
  obtain ⟨hb31, hbBase, hbCnt, hb29, hbSlot⟩ := u32_barBits_fields barSlot barBits hbarSpec
  clear hbarSpec
  subst vals
  have hcntSelf : (values.size - 1).toUInt32 &&& 0x3f = (values.size - 1).toUInt32 :=
    u32_and_eq_self 0x3f (k := 6) hcntLt rfl rfl
  have hbaseSelf : base.toUInt32 &&& 0x7fff = base.toUInt32 :=
    u32_and_eq_self 0x7fff (k := 15) hbaseLt rfl rfl
  rw [hcntSelf, hbaseSelf] at hhdrEq
  subst hdr
  refine ⟨rfl, hszBounds.1, hszBounds.2, ?_, ?_, ?_, ?_⟩
  · rw [u32_or_shr_and, u32_or_shr_and, hb31,
        u32_shl_shr_and_eq_zero 15 31 1 (w := 6) (k := 1) hcntLt rfl rfl rfl rfl,
        u32_shr_and_eq_zero 31 1 (w := 15) (k := 1) hbaseLt rfl rfl rfl]
    rfl
  · rw [u32_or_and, u32_or_and, hbBase, hbaseSelf,
        u32_shl_and_eq_zero 15 0x7fff (w := 6) (k := 15) hcntLt rfl rfl rfl,
        UInt32.zero_or, UInt32.zero_or, UInt16.toNat_toUInt32]
  · rw [u32_or_shr_and, u32_or_shr_and, hbCnt,
        u32_shl_shr_and_self 15 0x3f (k := 6) hcntLt rfl rfl,
        u32_shr_and_eq_zero 15 0x3f (w := 15) (k := 6) hbaseLt rfl rfl rfl,
        UInt32.zero_or, UInt32.or_zero, hcntToNat, Nat.sub_add_cancel hszBounds.1]
  · rw [u32_or_shr_and, u32_or_shr_and, hb29,
        u32_shl_shr_and_eq_zero 15 29 1 (w := 6) (k := 1) hcntLt rfl rfl rfl rfl,
        u32_shr_and_eq_zero 29 1 (w := 15) (k := 1) hbaseLt rfl rfl rfl,
        UInt32.or_zero, UInt32.or_zero]
    cases barSlot with
    | none => rfl
    | some slot =>
      simp only [Option.isSome_some, ↓reduceIte, beq_self_eq_true, Option.some.injEq]
      rw [u32_or_shr_and, u32_or_shr_and, hbSlot slot rfl,
          u32_shl_shr_and_eq_zero 15 23 0x3f (w := 6) (k := 6) hcntLt rfl rfl rfl rfl,
          u32_shr_and_eq_zero 23 0x3f (w := 15) (k := 6) hbaseLt rfl rfl rfl,
          UInt32.or_zero, UInt32.or_zero]
      apply UInt8.toNat_inj.mp
      rw [UInt32.toNat_toUInt8, UInt8.toNat_toUInt32]
      exact Nat.mod_eq_of_lt slot.toNat_lt

/-- Encoding a valid bitmask register record recovers exact `isBitmask = true`, `base`, `mask`,
    and `values.size = 1 + popcount16 mask` from the encoded 32-bit record header. -/
theorem encodeRegRecord_bitmask_header
    (base mask : UInt16) (values : Array UInt32)
    (hdr : UInt32) (vals : Array UInt32)
    (henc : encodeRegRecord (.bitmask base mask values) = .ok (hdr, vals)) :
    vals = values ∧
    values.size = 1 + popcount16 mask ∧
    ((hdr >>> 31) &&& 1) = 1 ∧
    (hdr &&& 0x7fff).toNat = base.toNat ∧
    ((hdr >>> 15) &&& 0xffff).toNat = mask.toNat := by
  unfold encodeRegRecord at henc
  dsimp only at henc
  obtain ⟨hbase, henc1⟩ := except_if_err_ok henc; clear henc
  obtain ⟨hsz, henc2⟩ := except_if_err_ok henc1; clear henc1
  obtain ⟨hallow, henc3⟩ := except_if_err_ok henc2; clear henc2 hallow
  obtain ⟨⟨⟩, hfor, henc4⟩ := except_bind_ok henc3; clear henc3 hfor
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at henc4
  rcases henc4 with ⟨rfl, rfl⟩
  have hbaseLt : base.toUInt32.toNat < 2 ^ 15 := by
    rw [UInt16.toNat_toUInt32]
    exact Nat.lt_succ_of_le (Nat.le_of_not_gt hbase)
  have hmaskLt : mask.toUInt32.toNat < 2 ^ 16 := by
    rw [UInt16.toNat_toUInt32]; exact mask.toNat_lt
  have hbaseSelf : base.toUInt32 &&& 0x7fff = base.toUInt32 :=
    u32_and_eq_self 0x7fff (k := 15) hbaseLt rfl rfl
  have hszEq : values.size = 1 + popcount16 mask := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hsz)
  clear hbase hsz
  refine ⟨rfl, hszEq, ?_, ?_, ?_⟩
  · rw [hbaseSelf, u32_or_shr_and, u32_or_shr_and,
        u32_shl_shr_and_eq_zero 15 31 1 (w := 16) (k := 1) hmaskLt rfl rfl rfl rfl,
        u32_shr_and_eq_zero 31 1 (w := 15) (k := 1) hbaseLt rfl rfl rfl]
    rfl
  · rw [hbaseSelf, u32_or_and, u32_or_and,
        u32_shl_and_eq_zero 15 0x7fff (w := 16) (k := 15) hmaskLt rfl rfl rfl,
        hbaseSelf, show ((1 : UInt32) <<< 31) &&& 0x7fff = 0 from rfl,
        UInt32.zero_or, UInt32.zero_or, UInt16.toNat_toUInt32]
  · rw [hbaseSelf, u32_or_shr_and, u32_or_shr_and,
        u32_shl_shr_and_self 15 0xffff (k := 16) hmaskLt rfl rfl,
        u32_shr_and_eq_zero 15 0xffff (w := 15) (k := 16) hbaseLt rfl rfl rfl,
        show ((((1 : UInt32) <<< 31) >>> 15) &&& 0xffff) = 0 from rfl,
        UInt32.zero_or, UInt32.or_zero, UInt16.toNat_toUInt32]

private theorem decodeBitmaskAddrsAux_length (base mask k : Nat) (acc : List Nat) :
    (decodeBitmaskAddrsAux base mask k acc).length = acc.length + popcountBits mask k := by
  induction k generalizing acc with
  | zero => exact (Nat.add_zero acc.length).symm
  | succ i ih =>
    simp only [decodeBitmaskAddrsAux, popcountBits]
    cases (((mask >>> i) &&& 1) == 1)
    · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, ih, Nat.add_zero]
    · rw [ite_eq_left rfl, ite_eq_left rfl, ih, List.length_cons, Nat.add_right_comm, Nat.add_assoc]

/-- The number of register addresses decoded by `decodeBitmaskAddrs` equals `1 + popcount16 mask`. -/
theorem decodeBitmaskAddrs_length (base : Nat) (mask : UInt16) :
    (decodeBitmaskAddrs base mask.toNat).length = 1 + popcount16 mask := by
  unfold decodeBitmaskAddrs popcount16
  rw [List.length_cons, decodeBitmaskAddrsAux_length, List.length_nil, Nat.zero_add, Nat.add_comm]

/-- The first address of `decodeBitmaskAddrs base mask` is always `base * 4`. -/
theorem decodeBitmaskAddrs_head (base mask : Nat) :
    (decodeBitmaskAddrs base mask)[0]? = some (base * 4) := rfl

private theorem exists_lt_succ {P : Nat → Prop} {j : Nat} :
    (∃ i < j + 1, P i) ↔ (∃ i < j, P i) ∨ P j := by
  constructor
  · rintro ⟨i, hi, hp⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact Or.inl ⟨i, hi, hp⟩
    · exact Or.inr hp
  · rintro (⟨i, hi, hp⟩ | hp)
    · exact ⟨i, Nat.lt_succ_of_lt hi, hp⟩
    · exact ⟨j, Nat.lt_succ_self j, hp⟩

private theorem mem_decodeBitmaskAddrsAux_iff (base mask k : Nat) (acc : List Nat) (addr : Nat) :
    addr ∈ decodeBitmaskAddrsAux base mask k acc ↔
      addr ∈ acc ∨ ∃ i < k, ((mask >>> i) &&& 1) = 1 ∧ addr = (base + i + 1) * 4 := by
  induction k generalizing acc with
  | zero =>
    unfold decodeBitmaskAddrsAux
    exact ⟨Or.inl, fun h => h.elim id (by rintro ⟨_, hi, _⟩; exact absurd hi (Nat.not_lt_zero _))⟩
  | succ j ih =>
    simp only [decodeBitmaskAddrsAux, exists_lt_succ]
    cases hbit : (((mask >>> j) &&& 1) == 1)
    · rw [ite_eq_right Bool.false_ne_true, ih]
      simp only [beq_eq_false_iff_ne.mp hbit, false_and, or_false]
    · rw [ite_eq_left rfl, ih]
      simp only [List.mem_cons, beq_iff_eq.mp hbit, true_and, or_comm, or_assoc]

/-- Exact membership characterization for `decodeBitmaskAddrs`: an address is targeted iff it is
    `base * 4` or `(base + i + 1) * 4` for a set bit `i < 16` of `mask`. -/
theorem mem_decodeBitmaskAddrs_iff (base mask addr : Nat) :
    addr ∈ decodeBitmaskAddrs base mask ↔
      addr = base * 4 ∨ ∃ i < 16, ((mask >>> i) &&& 1) = 1 ∧ addr = (base + i + 1) * 4 := by
  unfold decodeBitmaskAddrs
  simp only [List.mem_cons, mem_decodeBitmaskAddrsAux_iff, List.not_mem_nil, false_or]

private theorem readU32LE_cons_head {bs : ByteArray} {recPos i : Nat} {v : UInt32} {rest : List UInt32}
    (hread : ∀ k (hk : k < (v :: rest).length), readU32LE bs (recPos + 4 * (i + k)) = .ok (v :: rest)[k]) :
    readU32LE bs (recPos + 4 * i) = .ok v := by
  have h := hread 0 (Nat.zero_lt_succ _); rw [Nat.add_zero] at h; exact h

private theorem readU32LE_cons_tail {bs : ByteArray} {recPos i : Nat} {v : UInt32} {rest : List UInt32}
    (hread : ∀ k (hk : k < (v :: rest).length), readU32LE bs (recPos + 4 * (i + k)) = .ok (v :: rest)[k]) :
    ∀ k (hk : k < rest.length), readU32LE bs (recPos + 4 * (i + 1 + k)) = .ok rest[k] := fun k hk => by
  have h := hread (k + 1) (Nat.succ_lt_succ hk)
  rw [List.getElem_cons_succ, Nat.add_comm k 1, ← Nat.add_assoc] at h; exact h

private theorem decodeSequentialWrites_spec
    (bs : ByteArray) (recPos base cnt : Nat) (slot? : Option UInt8)
    (vals : List UInt32) (i : Nat) (acc : Array DecodedWrite)
    (hread : ∀ k (hk : k < vals.length), readU32LE bs (recPos + 4 * (i + k)) = .ok vals[k]) :
    decodeSequentialWrites bs recPos base cnt slot? i vals.length acc =
      .ok (acc ++ (List.ofFn (n := vals.length) fun j => {
        byteAddr := (base + (i + j.val)) * 4
        value := vals[j.val]
        barSlot := slot?
        payloadOffset := recPos + 4 * (i + j.val)
        recordLen := cnt
      }).toArray) := by
  induction vals generalizing i acc with
  | nil =>
    unfold decodeSequentialWrites; simp only [List.length_nil, List.ofFn_zero]
    exact congrArg Except.ok (Array.append_empty (xs := acc)).symm
  | cons v rest ih =>
    simp only [List.length_cons, decodeSequentialWrites]
    rw [readU32LE_cons_head hread]; simp only [bind, Except.bind]
    rw [ih (i + 1) _ (readU32LE_cons_tail hread)]; congr 1; apply Array.ext'
    simp only [Array.toList_append, Array.toList_push, List.ofFn_succ, Fin.val_zero, Fin.val_succ,
      Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ, List.append_assoc,
      List.singleton_append, Nat.add_assoc, Nat.add_comm 1]

private theorem decodeBitmaskWrites_spec
    (bs : ByteArray) (recPos recLen : Nat)
    (addrs : List Nat) (vals : List UInt32) (i : Nat) (acc : Array DecodedWrite)
    (hlen : addrs.length = vals.length)
    (hread : ∀ k (hk : k < vals.length), readU32LE bs (recPos + 4 * (i + k)) = .ok vals[k]) :
    decodeBitmaskWrites bs recPos recLen i addrs acc =
      .ok (acc ++ (List.ofFn (n := vals.length) fun j => {
        byteAddr := addrs[j.val]'(Nat.lt_of_lt_of_eq j.isLt hlen.symm)
        value := vals[j.val]
        barSlot := none
        payloadOffset := recPos + 4 * (i + j.val)
        recordLen := recLen
      }).toArray) := by
  induction addrs generalizing vals i acc with
  | nil =>
    cases vals with
    | nil =>
      unfold decodeBitmaskWrites; simp only [List.length_nil, List.ofFn_zero]
      exact congrArg Except.ok (Array.append_empty (xs := acc)).symm
    | cons _ _ => cases hlen
  | cons a restA ih =>
    cases vals with
    | nil => cases hlen
    | cons v restV =>
      simp only [decodeBitmaskWrites]
      rw [readU32LE_cons_head hread]; simp only [bind, Except.bind]
      rw [ih restV (i + 1) _ (Nat.succ.inj hlen) (readU32LE_cons_tail hread)]; congr 1; apply Array.ext'
      simp only [Array.toList_append, Array.toList_push, List.length_cons, List.ofFn_succ,
        Fin.val_zero, Fin.val_succ, Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ,
        List.append_assoc, List.singleton_append, Nat.add_assoc, Nat.add_comm 1]

private theorem readU32LE_record_hdr (bs suffix : ByteArray) (hdr : UInt32) (vals : List UInt32) :
    readU32LE (pushU32LEs (pushU32LE bs hdr) vals ++ suffix) bs.size = .ok hdr := by
  rw [pushU32LEs_eq_append, ByteArray.append_assoc,
      readU32LE_append_prefix _ _ bs.size (by rw [pushU32LE_size]; exact Nat.le_refl _)]
  exact readU32LE_pushU32LE bs hdr

private theorem readU32LE_record_val (bs suffix : ByteArray) (hdr : UInt32) (vals : List UInt32)
    (k : Nat) (hk : k < vals.length) :
    readU32LE (pushU32LEs (pushU32LE bs hdr) vals ++ suffix) (bs.size + 4 + 4 * (0 + k)) =
      .ok vals[k] := by
  have hle : bs.size + 4 + 4 * k + 4 ≤ (pushU32LEs (pushU32LE bs hdr) vals).size := by
    rw [pushU32LEs_size, pushU32LE_size, Nat.add_assoc]
    exact Nat.add_le_add_left (Nat.mul_succ 4 k ▸ Nat.mul_le_mul_left 4 hk) _
  rw [Nat.zero_add, readU32LE_append_prefix _ suffix _ hle, ← pushU32LE_size bs hdr]
  exact readU32LE_pushU32LEs_at (pushU32LE bs hdr) vals k hk

/-- Full byte-level round-trip soundness for production `encodeRegRecord` + `decodeRegRecordAt`
    on any valid single-word or multi-word sequential register record (plain or BAR-tagged) at
    arbitrary prefix `bs` and trailing bytes `suffix`. -/
theorem decodeRegRecordAt_sequential_roundTrip
    (bs suffix : ByteArray) (acc : Array DecodedWrite)
    (base : UInt16) (barSlot : Option UInt8) (values : Array UInt32)
    (hdr : UInt32) (vals : Array UInt32)
    (henc : encodeRegRecord (.sequential base barSlot values) = .ok (hdr, vals)) :
    let encoded := pushU32LEs (pushU32LE bs hdr) vals.toList ++ suffix
    decodeRegRecordAt encoded bs.size acc =
      .ok (acc ++ (List.ofFn (n := values.size) fun j => {
        byteAddr := (base.toNat + j.val) * 4
        value := values[j.val]
        barSlot := barSlot
        payloadOffset := bs.size + 4 + 4 * j.val
        recordLen := values.size
      }).toArray, bs.size + 4 + 4 * values.size) := by
  obtain ⟨hvalsEq, _, _, hbit31, hbase, hcnt, hslot⟩ :=
    encodeRegRecord_sequential_header base barSlot values hdr vals henc
  subst vals
  dsimp only
  unfold decodeRegRecordAt
  rw [readU32LE_record_hdr bs suffix hdr values.toList]
  simp only [bind, Except.bind, hbit31, hbase, hcnt, hslot]
  have hnotBm : ((0 : UInt32) == 1) = false := rfl
  simp only [hnotBm, Bool.false_eq_true, ↓reduceIte]
  have hseq := decodeSequentialWrites_spec (pushU32LEs (pushU32LE bs hdr) values.toList ++ suffix)
    (bs.size + 4) base.toNat values.size barSlot values.toList 0 acc
    (readU32LE_record_val bs suffix hdr values.toList)
  simp only [Array.length_toList] at hseq
  rw [hseq]
  simp only [Nat.zero_add, pure, Except.pure, Array.getElem_toList]

/-- Specialized single-word sequential register record round-trip: encoding `(base, barSlot, #[val])`
    and decoding via `decodeRegRecordAt` recovers exact `byteAddr = base * 4`, `value = val`,
    `barSlot`, `payloadOffset = bs.size + 4`, and `recordLen = 1`. -/
theorem decodeRegRecordAt_single_roundTrip
    (bs suffix : ByteArray) (acc : Array DecodedWrite)
    (base : UInt16) (barSlot : Option UInt8) (val : UInt32)
    (hdr : UInt32) (vals : Array UInt32)
    (henc : encodeRegRecord (.sequential base barSlot #[val]) = .ok (hdr, vals)) :
    let encoded := pushU32LEs (pushU32LE bs hdr) vals.toList ++ suffix
    decodeRegRecordAt encoded bs.size acc =
      .ok (acc.push {
        byteAddr := base.toNat * 4
        value := val
        barSlot := barSlot
        payloadOffset := bs.size + 4
        recordLen := 1
      }, bs.size + 8) := by
  have h := decodeRegRecordAt_sequential_roundTrip bs suffix acc base barSlot #[val] hdr vals henc
  dsimp only at h ⊢
  rw [h]
  apply congrArg Except.ok
  apply Prod.ext
  · apply Array.ext'
    simp only [Array.toList_append, Array.toList_push, List.ofFn_succ, List.ofFn_zero,
      Fin.val_zero, Nat.add_zero, Nat.mul_zero]
    rfl
  · exact Nat.add_assoc bs.size 4 4

/-- Full byte-level round-trip soundness for production `encodeRegRecord` + `decodeRegRecordAt`
    on any valid bitmask register record at arbitrary prefix `bs` and trailing bytes `suffix`. -/
theorem decodeRegRecordAt_bitmask_roundTrip
    (bs suffix : ByteArray) (acc : Array DecodedWrite)
    (base mask : UInt16) (values : Array UInt32)
    (hdr : UInt32) (vals : Array UInt32)
    (henc : encodeRegRecord (.bitmask base mask values) = .ok (hdr, vals)) :
    let encoded := pushU32LEs (pushU32LE bs hdr) vals.toList ++ suffix
    let addrs := decodeBitmaskAddrs base.toNat mask.toNat
    decodeRegRecordAt encoded bs.size acc =
      .ok (acc ++ (List.ofFn (n := values.size) fun j => {
        byteAddr := addrs[j.val]'(by
          have h1 := (encodeRegRecord_bitmask_header base mask values hdr vals henc).2.1
          have h2 := decodeBitmaskAddrs_length base.toNat mask
          show j.val < (decodeBitmaskAddrs base.toNat mask.toNat).length
          rw [h2, ← h1]; exact j.isLt)
        value := values[j.val]
        barSlot := none
        payloadOffset := bs.size + 4 + 4 * j.val
        recordLen := values.size
      }).toArray, bs.size + 4 + 4 * values.size) := by
  obtain ⟨hvalsEq, hsz, hbit31, hbase, hmask⟩ :=
    encodeRegRecord_bitmask_header base mask values hdr vals henc
  subst vals
  dsimp only
  unfold decodeRegRecordAt
  rw [readU32LE_record_hdr bs suffix hdr values.toList]
  simp only [bind, Except.bind, hbit31, hbase, hmask, beq_self_eq_true, ↓reduceIte]
  have hlenVal : (decodeBitmaskAddrs base.toNat mask.toNat).length = values.size := by
    rw [decodeBitmaskAddrs_length base.toNat mask, ← hsz]
  rw [decodeBitmaskWrites_spec (pushU32LEs (pushU32LE bs hdr) values.toList ++ suffix) (bs.size + 4)
        (decodeBitmaskAddrs base.toNat mask.toNat).length
        (decodeBitmaskAddrs base.toNat mask.toNat) values.toList 0 acc
        (Array.length_toList.symm ▸ hlenVal) (readU32LE_record_val bs suffix hdr values.toList)]
  simp only [Nat.zero_add, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, hlenVal,
             Array.getElem_toList, and_true]
  congr 1

/-- Expected `DecodedWrite` list produced by encoding a single `RegRecord` starting at byte offset `off`. -/
def expectedRecordWrites (off : Nat) : RegRecord → List DecodedWrite
  | .sequential base barSlot values =>
    List.ofFn (n := values.size) fun j => {
      byteAddr := (base.toNat + j.val) * 4
      value := values[j.val]
      barSlot := barSlot
      payloadOffset := off + 4 + 4 * j.val
      recordLen := values.size
    }
  | .bitmask base mask values =>
    let addrs := decodeBitmaskAddrs base.toNat mask.toNat
    List.ofFn (n := values.size) fun j => {
      byteAddr := addrs.getD j.val 0
      value := values[j.val]
      barSlot := none
      payloadOffset := off + 4 + 4 * j.val
      recordLen := values.size
    }

/-- Encode a list of `RegRecord`s into bytes (appending onto `bs`) and compute the exact expected
    sequence of `DecodedWrite`s. -/
def encodeRecordList (bs : ByteArray) : List RegRecord → Except String (ByteArray × List DecodedWrite)
  | [] => .ok (bs, [])
  | r :: rest =>
    encodeRegRecord r >>= fun (hdr, vals) =>
    let ws := expectedRecordWrites bs.size r
    let bs' := pushU32LEs (pushU32LE bs hdr) vals.toList
    encodeRecordList bs' rest >>= fun (outBs, restWs) =>
    .ok (outBs, ws ++ restWs)

private theorem encodeRecordList_append_split (bs : ByteArray) (recs : List RegRecord)
    (outBs : ByteArray) (ws : List DecodedWrite)
    (h : encodeRecordList bs recs = .ok (outBs, ws)) :
    ∃ tail : ByteArray, outBs = bs ++ tail := by
  induction recs generalizing bs outBs ws with
  | nil =>
    simp only [encodeRecordList, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    exact ⟨ByteArray.empty, ByteArray.append_empty.symm⟩
  | cons r rest ih =>
    unfold encodeRecordList at h
    obtain ⟨⟨hdr, vals⟩, _, h⟩ := except_bind_ok h
    obtain ⟨⟨outBs', restWs⟩, hrest, h⟩ := except_bind_ok h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    obtain ⟨tail2, hout⟩ := ih _ _ _ hrest
    refine ⟨u32Bytes hdr ++ (pushU32LEs ByteArray.empty vals.toList ++ tail2), ?_⟩
    rw [hout, pushU32LEs_eq_append, pushU32LE_eq_append, ByteArray.append_assoc, ByteArray.append_assoc]

/-- Whole-task record-sequence round-trip soundness: encoding ANY list of valid `RegRecord`s
    via `encodeRegRecord` + `pushU32LE` and decoding `[bs.size, outBs.size)` via production
    `decodeTaskRecords` (called by `decodeTaskStream`) succeeds and recovers EVERY encoded write
    in exact order, proving the decoder/verifier can never silently drop an emitted register write. -/
theorem decodeTaskRecords_roundTrip
    (bs suffix : ByteArray) (recs : List RegRecord)
    (outBs : ByteArray) (ws : List DecodedWrite) (acc : Array DecodedWrite)
    (henc : encodeRecordList bs recs = .ok (outBs, ws)) :
    decodeTaskRecords (outBs ++ suffix) bs.size outBs.size acc = .ok (acc ++ ws.toArray) := by
  induction recs generalizing bs outBs ws acc with
  | nil =>
    simp only [encodeRecordList, Except.ok.injEq, Prod.mk.injEq] at henc
    rcases henc with ⟨rfl, rfl⟩
    unfold decodeTaskRecords
    simp only [Nat.lt_irrefl, ↓reduceDIte]
    exact congrArg Except.ok (Array.append_empty (xs := acc)).symm
  | cons r rest ih =>
    unfold encodeRecordList at henc
    obtain ⟨⟨hdr, vals⟩, hr, henc1⟩ := except_bind_ok henc; clear henc
    obtain ⟨⟨outBs', restWs⟩, hrest, henc2⟩ := except_bind_ok henc1; clear henc1
    simp only [Except.ok.injEq, Prod.mk.injEq] at henc2
    rcases henc2 with ⟨rfl, rfl⟩
    let bs' := pushU32LEs (pushU32LE bs hdr) vals.toList
    obtain ⟨tailRest, houtEq⟩ := encodeRecordList_append_split bs' rest outBs' restWs hrest
    have hbs'Sz : bs'.size = bs.size + 4 + 4 * vals.size := by
      simp only [bs', pushU32LEs_size, pushU32LE_size, Array.length_toList]
    have hgt : bs.size < bs'.size := by
      rw [hbs'Sz, Nat.add_assoc]
      exact Nat.lt_add_of_pos_right (Nat.add_pos_left (Nat.zero_lt_succ 3) _)
    have hlt : bs.size < outBs'.size :=
      Nat.lt_of_lt_of_le hgt (by rw [houtEq, ByteArray.size_append]; exact Nat.le_add_right _ _)
    have hstep : decodeRegRecordAt (outBs' ++ suffix) bs.size acc =
        .ok (acc ++ (expectedRecordWrites bs.size r).toArray, bs'.size) := by
      rw [houtEq, ByteArray.append_assoc]
      cases r with
      | sequential base barSlot values =>
        have hseq := decodeRegRecordAt_sequential_roundTrip bs (tailRest ++ suffix) acc
          base barSlot values hdr vals hr
        obtain ⟨hveq, _⟩ := encodeRegRecord_sequential_header base barSlot values hdr vals hr
        dsimp only at hseq
        rw [hbs'Sz, hveq]
        exact hseq
      | bitmask base mask values =>
        have hbm := decodeRegRecordAt_bitmask_roundTrip bs (tailRest ++ suffix) acc
          base mask values hdr vals hr
        obtain ⟨hveq, hsz, _⟩ := encodeRegRecord_bitmask_header base mask values hdr vals hr
        have hlenAddrs : (decodeBitmaskAddrs base.toNat mask.toNat).length = values.size := by
          rw [decodeBitmaskAddrs_length, ← hsz]
        have hlistEq :
            (List.ofFn (n := values.size) fun j => {
              byteAddr := (decodeBitmaskAddrs base.toNat mask.toNat)[j.val]'(Nat.lt_of_lt_of_eq j.isLt hlenAddrs.symm)
              value := values[j.val]
              barSlot := none
              payloadOffset := bs.size + 4 + 4 * j.val
              recordLen := values.size
            }) = expectedRecordWrites bs.size (.bitmask base mask values) := by
          unfold expectedRecordWrites
          congr 1; funext j
          have hjLt : j.val < (decodeBitmaskAddrs base.toNat mask.toNat).length :=
            Nat.lt_of_lt_of_eq j.isLt hlenAddrs.symm
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjLt, Option.getD_some]
        dsimp only at hbm
        rw [hbs'Sz, hveq, ← hlistEq]
        exact hbm
    unfold decodeTaskRecords
    simp only [hlt, hgt, ↓reduceDIte, hstep]
    rw [ih bs' outBs' restWs (acc ++ (expectedRecordWrites bs.size r).toArray) hrest]
    congr 1
    apply Array.ext'
    simp only [Array.toList_append, List.append_assoc]

end Vane.Proofs
