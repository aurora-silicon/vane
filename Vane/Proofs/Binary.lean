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

private theorem byteArray_get!_append_right_add (a b : ByteArray) (k : Nat) (hk : k < b.size) :
    (a ++ b).get! (a.size + k) = b.get! k := by
  have hi' : a.size + k < (a ++ b).size := ByteArray.size_append ▸ Nat.add_lt_add_left hk _
  rw [byteArray_get!_eq_getElem hi', byteArray_get!_eq_getElem hk,
      ByteArray.getElem_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left]

private theorem zeroBytes_size (n : Nat) : (zeroBytes n).size = n := by
  simp [zeroBytes, ByteArray.size]

private theorem zeroBytes_get! (n i : Nat) (hi : i < n) : (zeroBytes n).get! i = 0 := by
  have hi' : i < (zeroBytes n).size := by rw [zeroBytes_size]; exact hi
  rw [byteArray_get!_eq_getElem hi']
  exact show (Array.replicate n 0)[i]'(by rw [Array.size_replicate]; exact hi) = 0 from Array.getElem_replicate _

private def u16Bytes (v : UInt16) : ByteArray :=
  ByteArray.mk #[(v &&& 0xff).toUInt8, ((v >>> 8) &&& 0xff).toUInt8]

private def u32Bytes (v : UInt32) : ByteArray :=
  ByteArray.mk #[
    (v &&& 0xff).toUInt8, ((v >>> 8) &&& 0xff).toUInt8,
    ((v >>> 16) &&& 0xff).toUInt8, ((v >>> 24) &&& 0xff).toUInt8]

private theorem u16Bytes_size (v : UInt16) : (u16Bytes v).size = 2 := rfl

private theorem u32Bytes_size (v : UInt32) : (u32Bytes v).size = 4 := rfl

private theorem pushU16LE_eq_append (bs : ByteArray) (v : UInt16) :
    pushU16LE bs v = bs ++ u16Bytes v := by
  cases bs with
  | mk data =>
    unfold pushU16LE u16Bytes
    apply congrArg ByteArray.mk
    apply Array.ext'
    simp

private theorem pushU32LE_eq_append (bs : ByteArray) (v : UInt32) :
    pushU32LE bs v = bs ++ u32Bytes v := by
  cases bs with
  | mk data =>
    unfold pushU32LE u32Bytes
    apply congrArg ByteArray.mk
    apply Array.ext'
    simp

/-- `pushU16LE` appends exactly 2 bytes. -/
theorem pushU16LE_size (bs : ByteArray) (v : UInt16) :
    (pushU16LE bs v).size = bs.size + 2 := by
  simp [pushU16LE, ByteArray.size_push]

/-- `pushU32LE` appends exactly 4 bytes. -/
theorem pushU32LE_size (bs : ByteArray) (v : UInt32) :
    (pushU32LE bs v).size = bs.size + 4 := by
  simp [pushU32LE, ByteArray.size_push]

/-- `pushU64LE` appends exactly 8 bytes. -/
theorem pushU64LE_size (bs : ByteArray) (v : UInt64) :
    (pushU64LE bs v).size = bs.size + 8 := by
  simp [pushU64LE, pushU32LE_size]

/-- `pushU16LE` preserves all prefix bytes before `bs.size`. -/
theorem pushU16LE_get_prefix (bs : ByteArray) (v : UInt16) (i : Nat) (hi : i < bs.size) :
    (pushU16LE bs v).get! i = bs.get! i := by
  rw [pushU16LE_eq_append, byteArray_get!_eq_getElem (ByteArray.size_append ▸ Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)),
      byteArray_get!_eq_getElem hi]
  exact ByteArray.getElem_append_left hi

/-- `pushU32LE` preserves all prefix bytes before `bs.size`. -/
theorem pushU32LE_get_prefix (bs : ByteArray) (v : UInt32) (i : Nat) (hi : i < bs.size) :
    (pushU32LE bs v).get! i = bs.get! i := by
  rw [pushU32LE_eq_append, byteArray_get!_eq_getElem (ByteArray.size_append ▸ Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)),
      byteArray_get!_eq_getElem hi]
  exact ByteArray.getElem_append_left hi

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
  · have hge : ¬ k ≤ i := Nat.not_le.mpr h
    simp [h, hge]
  · have hge : k ≤ i := Nat.le_of_not_lt h
    simp [h, hge, Nat.testBit_shiftRight, Nat.add_sub_cancel' hge]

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
  have hs32 : s.toNat < 32 := Nat.lt_of_le_of_lt hs (by decide)
  have hb : ((v >>> s) &&& 0xff).toUInt8.toUInt32.toNat = (v.toNat >>> s.toNat) % 2 ^ 8 := by
    simp [UInt32.toNat_and, UInt32.toNat_shiftRight, Nat.mod_eq_of_lt hs32]
    rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  rw [UInt32.toNat_shiftLeft, hb, Nat.mod_eq_of_lt hs32]
  exact Nat.mod_eq_of_lt
    (Nat.lt_of_lt_of_le (nat_shl_lt (Nat.mod_lt _ (by decide)))
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left hs 8)))

/-- Exact little-endian round-trip for `pushU16LE` followed by `readU16LE` at arbitrary prefix `bs`. -/
theorem readU16LE_pushU16LE (bs : ByteArray) (v : UInt16) :
    readU16LE (pushU16LE bs v) bs.size = .ok v := by
  unfold readU16LE
  have hnot : ¬ (bs.size + 2 > (pushU16LE bs v).size) := by
    rw [pushU16LE_size]; exact Nat.lt_irrefl _
  simp only [hnot, ↓reduceIte, pure, Except.pure, Except.ok.injEq]
  rw [pushU16LE_eq_append]
  have hb0 := byteArray_get!_append_right_add bs (u16Bytes v) 0 (u16Bytes_size v ▸ by decide)
  have hb1 := byteArray_get!_append_right_add bs (u16Bytes v) 1 (u16Bytes_size v ▸ by decide)
  rw [Nat.add_zero] at hb0
  rw [hb0, hb1]
  change (v &&& 0xff).toUInt8.toUInt16 ||| (((v >>> 8) &&& 0xff).toUInt8.toUInt16 <<< 8) = v
  apply UInt16.toNat_inj.mp
  rw [UInt16.toNat_or, UInt16.toNat_shiftLeft]
  have h0 : (v &&& 0xff).toUInt8.toUInt16.toNat = v.toNat % 2 ^ 8 := by
    simp [UInt16.toNat_and]
    rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  have hhiLt : v.toNat >>> 8 < 2 ^ 8 := nat_shr_lt_of_lt (k := 8) (w := 8) v.toNat_lt
  have h1 : ((v >>> 8) &&& 0xff).toUInt8.toUInt16.toNat = v.toNat >>> 8 := by
    simp [UInt16.toNat_and, UInt16.toNat_shiftRight]
    rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod,
        Nat.mod_eq_of_lt hhiLt]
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
  have hb0 := byteArray_get!_append_right_add bs (u32Bytes v) 0 (u32Bytes_size v ▸ by decide)
  have hb1 := byteArray_get!_append_right_add bs (u32Bytes v) 1 (u32Bytes_size v ▸ by decide)
  have hb2 := byteArray_get!_append_right_add bs (u32Bytes v) 2 (u32Bytes_size v ▸ by decide)
  have hb3 := byteArray_get!_append_right_add bs (u32Bytes v) 3 (u32Bytes_size v ▸ by decide)
  rw [Nat.add_zero] at hb0
  rw [hb0, hb1, hb2, hb3]
  change (v &&& 0xff).toUInt8.toUInt32 |||
    (((v >>> 8) &&& 0xff).toUInt8.toUInt32 <<< 8) |||
    (((v >>> 16) &&& 0xff).toUInt8.toUInt32 <<< 16) |||
    (((v >>> 24) &&& 0xff).toUInt8.toUInt32 <<< 24) = v
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_or, UInt32.toNat_or, UInt32.toNat_or,
      show (v &&& 0xff).toUInt8.toUInt32.toNat = v.toNat % 2 ^ 8 by
        simpa using u32_byte_shl_toNat v 0 (by decide),
      u32_byte_shl_toNat v 8 (by decide),
      u32_byte_shl_toNat v 16 (by decide),
      u32_byte_shl_toNat v 24 (by decide)]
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
  have hL : ∀ k (hk : k < bs.size), (bs ++ tail).get! k = bs.get! k := fun k hk => by
    rw [byteArray_get!_eq_getElem (ByteArray.size_append ▸ Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)),
        byteArray_get!_eq_getElem hk]
    exact ByteArray.getElem_append_left hk
  simp only [h1, h2, ↓reduceIte]
  rw [hL off (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) h),
      hL (off + 1) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h)]

/-- `readU32LE` is preserved when any suffix `tail` is appended after `[off, off + 4)`. -/
theorem readU32LE_append_prefix (bs tail : ByteArray) (off : Nat) (h : off + 4 ≤ bs.size) :
    readU32LE (bs ++ tail) off = readU32LE bs off := by
  unfold readU32LE
  have h1 : ¬ (off + 4 > (bs ++ tail).size) :=
    Nat.not_lt.mpr (ByteArray.size_append ▸ Nat.le_trans h (Nat.le_add_right _ _))
  have h2 : ¬ (off + 4 > bs.size) := Nat.not_lt.mpr h
  have hL : ∀ k (hk : k < bs.size), (bs ++ tail).get! k = bs.get! k := fun k hk => by
    rw [byteArray_get!_eq_getElem (ByteArray.size_append ▸ Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)),
        byteArray_get!_eq_getElem hk]
    exact ByteArray.getElem_append_left hk
  simp only [h1, h2, ↓reduceIte]
  rw [hL off (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) h),
      hL (off + 1) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) off) h),
      hL (off + 2) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) off) h),
      hL (off + 3) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h)]

/-- `readU64LE` is preserved when any suffix `tail` is appended after `[off, off + 8)`. -/
theorem readU64LE_append_prefix (bs tail : ByteArray) (off : Nat) (h : off + 8 ≤ bs.size) :
    readU64LE (bs ++ tail) off = readU64LE bs off := by
  unfold readU64LE
  have h1 : ¬ (off + 8 > (bs ++ tail).size) :=
    Nat.not_lt.mpr (ByteArray.size_append ▸ Nat.le_trans h (Nat.le_add_right _ _))
  have h2 : ¬ (off + 8 > bs.size) := Nat.not_lt.mpr h
  simp only [h1, h2, ↓reduceIte]
  rw [readU32LE_append_prefix bs tail off (Nat.le_trans (Nat.add_le_add_left (by decide) off) h),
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
    simp [UInt64.toNat_and]
    rw [show (4294967295 : Nat) = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  have hhiLt : v.toNat >>> 32 < 2 ^ 32 := nat_shr_lt_of_lt (k := 32) (w := 32) v.toNat_lt
  have hhin : ((v >>> 32) &&& 0xffffffff).toUInt32.toUInt64.toNat = v.toNat >>> 32 := by
    simp [UInt64.toNat_and, UInt64.toNat_shiftRight]
    rw [show (4294967295 : Nat) = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod,
        Nat.mod_eq_of_lt hhiLt]
  have s32 : (32 : UInt64).toNat % 64 = 32 := rfl
  rw [hlon, hhin, s32, Nat.mod_eq_of_lt (nat_shl_lt (k := 32) (w := 32) hhiLt)]
  exact nat_low_or_high v.toNat 32

/-- `pushZeros` increases length by exactly `count`. -/
theorem pushZeros_size (bs : ByteArray) (count : Nat) :
    (pushZeros bs count).size = bs.size + count := by
  unfold pushZeros
  split
  · rename_i h
    have hc : count = 0 := by simpa using h
    rw [hc, Nat.add_zero]
  · rw [ByteArray.size_append, zeroBytes_size]

/-- `pushZeros` preserves all prefix bytes before `bs.size`. -/
theorem pushZeros_get_prefix (bs : ByteArray) (count i : Nat) (hi : i < bs.size) :
    (pushZeros bs count).get! i = bs.get! i := by
  unfold pushZeros
  split
  · rfl
  · rw [byteArray_get!_eq_getElem (ByteArray.size_append ▸ Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)),
        byteArray_get!_eq_getElem hi]
    exact ByteArray.getElem_append_left hi

/-- Every byte appended by `pushZeros` is `0`. -/
theorem pushZeros_get_zero (bs : ByteArray) (count i : Nat)
    (hlo : bs.size ≤ i) (hhi : i < bs.size + count) :
    (pushZeros bs count).get! i = 0 := by
  unfold pushZeros
  split
  · rename_i h
    have hc : count = 0 := by simpa using h
    rw [hc, Nat.add_zero] at hhi
    exact absurd hhi (Nat.not_lt.mpr hlo)
  · have hsub : i - bs.size < count := Nat.sub_lt_left_of_lt_add hlo hhi
    have hi' : i < (bs ++ zeroBytes count).size := by rw [ByteArray.size_append, zeroBytes_size]; exact hhi
    rw [byteArray_get!_eq_getElem hi', ByteArray.getElem_append_right hlo,
        ← byteArray_get!_eq_getElem ((zeroBytes_size count).symm ▸ hsub)]
    exact zeroBytes_get! count (i - bs.size) hsub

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
    (padToAlign bs align).get! i = bs.get! i := by
  unfold padToAlign
  exact pushZeros_get_prefix bs _ i hi

/-- Every padding byte added by `padToAlign` in `[bs.size, (padToAlign bs align).size)` is `0`. -/
theorem padToAlign_get_pad (bs : ByteArray) (align i : Nat)
    (hlo : bs.size ≤ i) (hhi : i < (padToAlign bs align).size) :
    (padToAlign bs align).get! i = 0 := by
  rw [padToAlign_size] at hhi
  unfold padToAlign
  exact pushZeros_get_zero bs (alignUp bs.size align - bs.size) i hlo
    (by rwa [Nat.add_sub_cancel' (alignUp_ge bs.size align)])

-- ============================================================================
-- 17. Task-Stream Record Codec Round-Trip Soundness (Vane.TaskStream / Vane.Register)
-- ============================================================================

private theorem pushU32LEs_eq_append (bs : ByteArray) (vals : List UInt32) :
    pushU32LEs bs vals = bs ++ pushU32LEs ByteArray.empty vals := by
  induction vals generalizing bs with
  | nil =>
    simp [pushU32LEs, ByteArray.append_empty]
  | cons v rest ih =>
    simp only [pushU32LEs]
    rw [ih (pushU32LE bs v), ih (pushU32LE ByteArray.empty v),
        pushU32LE_eq_append bs v, pushU32LE_eq_append ByteArray.empty v,
        ByteArray.empty_append, ByteArray.append_assoc]

private theorem pushU32LEs_size (bs : ByteArray) (vals : List UInt32) :
    (pushU32LEs bs vals).size = bs.size + 4 * vals.length := by
  induction vals generalizing bs with
  | nil => simp [pushU32LEs]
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

private theorem u32_or_shr_and (a b s m : UInt32) :
    ((a ||| b) >>> s) &&& m = ((a >>> s) &&& m) ||| ((b >>> s) &&& m) :=
  u32_eq_of_bit_iff.mpr fun i hi => by
    simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_shiftRight,
      BitVec.getElem_and, BitVec.getElem_or]
    simp only [BitVec.ushiftRight_eq', BitVec.getElem_ushiftRight, BitVec.getLsbD_or,
      Bool.and_or_distrib_right]

private theorem u32_shl_shr_and_eq_zero {x : UInt32} (p s m : UInt32) {w k : Nat}
    (hx : x.toNat < 2 ^ w) (hm : m.toNat = 2 ^ k - 1)
    (hp : p.toNat < 32) (hs : s.toNat < 32)
    (hdisj : p.toNat + w ≤ s.toNat ∨ s.toNat + k ≤ p.toNat) :
    ((x <<< p) >>> s) &&& m = 0 := by
  apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
  rw [UInt32.toNat_and, UInt32.toNat_shiftRight, UInt32.toNat_shiftLeft,
      Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hs, hm,
      UInt32.toNat_zero, Nat.zero_testBit, Nat.testBit_and, Nat.testBit_shiftRight,
      Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  by_cases hik : i < k
  · simp only [hik, decide_true, Bool.and_true]
    rcases hdisj with hle | hge
    · have hge_w : w ≤ s.toNat + i - p.toNat :=
        Nat.le_sub_of_add_le' (Nat.le_trans hle (Nat.le_add_right s.toNat i))
      rw [testBit_eq_false_of_lt_two_pow hx hge_w]
      simp
    · have hlt_p : ¬ p.toNat ≤ s.toNat + i :=
        Nat.not_le.mpr (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hik s.toNat) hge)
      simp [hlt_p]
  · simp [hik]

private theorem u32_shl_shr_and_self {x : UInt32} (s m : UInt32) {k : Nat}
    (hx : x.toNat < 2 ^ k) (hm : m.toNat = 2 ^ k - 1) (hsk : s.toNat + k ≤ 32) :
    ((x <<< s) >>> s) &&& m = x := by
  apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
  by_cases hk : k = 0
  · subst hk
    have hx0 : x.toNat = 0 := Nat.lt_one_iff.mp hx
    simp [UInt32.toNat_and, hm, hx0]
  · have hs : s.toNat < 32 :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero hk)) hsk
    rw [UInt32.toNat_and, UInt32.toNat_shiftRight, UInt32.toNat_shiftLeft,
        Nat.mod_eq_of_lt hs, hm, Nat.testBit_and, Nat.testBit_shiftRight,
        Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
    by_cases hik : i < k
    · have hlt32 : s.toNat + i < 32 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hik s.toNat) hsk
      simp [hik, hlt32, Nat.le_add_right, Nat.add_sub_cancel_left]
    · simp only [hik, decide_false, Bool.and_false]
      exact (testBit_eq_false_of_lt_two_pow hx (Nat.le_of_not_lt hik)).symm

private theorem u32_shl_and_eq_zero {x : UInt32} (p m : UInt32) {w k : Nat}
    (hx : x.toNat < 2 ^ w) (hm : m.toNat = 2 ^ k - 1) (hp : p.toNat < 32) (hdisj : k ≤ p.toNat) :
    (x <<< p) &&& m = 0 := by
  simpa using u32_shl_shr_and_eq_zero p 0 m hx hm hp (by decide) (Or.inr (by simpa using hdisj))

private theorem u32_shr_and_eq_zero {x : UInt32} (s m : UInt32) {w k : Nat}
    (hx : x.toNat < 2 ^ w) (hm : m.toNat = 2 ^ k - 1) (hs : s.toNat < 32) (hdisj : w ≤ s.toNat) :
    (x >>> s) &&& m = 0 := by
  simpa using u32_shl_shr_and_eq_zero 0 s m hx hm (by decide) hs (Or.inl (by simpa using hdisj))

private theorem u32_and_eq_self {x : UInt32} (m : UInt32) {k : Nat}
    (hx : x.toNat < 2 ^ k) (hm : m.toNat = 2 ^ k - 1) (hk : k ≤ 32) :
    x &&& m = x := by
  simpa using u32_shl_shr_and_self 0 m hx hm (by simpa using hk)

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
  · exact ⟨rfl, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [u32_or_shr_and,
          u32_shl_shr_and_eq_zero 23 31 1 (w := 6) (k := 1) hslotLt rfl (by decide) (by decide) (Or.inl (by decide))]
      decide
    · have hdist : (((1 : UInt32) <<< 29 ||| slot.toUInt32 <<< 23) &&& (0x7fff : UInt32)) =
          (((1 : UInt32) <<< 29) &&& (0x7fff : UInt32)) ||| ((slot.toUInt32 <<< 23) &&& (0x7fff : UInt32)) :=
        UInt32.eq_of_toBitVec_eq (by
          simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.and_or_distrib_right])
      rw [hdist,
          u32_shl_and_eq_zero 23 0x7fff (w := 6) (k := 15) hslotLt rfl (by decide) (by decide)]
      decide
    · rw [u32_or_shr_and,
          u32_shl_shr_and_eq_zero 23 15 0x3f (w := 6) (k := 6) hslotLt rfl (by decide) (by decide) (Or.inr (by decide))]
      decide
    · rw [u32_or_shr_and,
          u32_shl_shr_and_eq_zero 23 29 1 (w := 6) (k := 1) hslotLt rfl (by decide) (by decide) (Or.inl (by decide))]
      rfl
    · intro slot' hs
      cases Option.some.inj hs
      rw [u32_or_shr_and,
          u32_shl_shr_and_self 23 0x3f (k := 6) hslotLt rfl (by decide),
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
    simpa using Nat.lt_succ_of_le (Nat.le_of_not_gt hbase)
  have hszBounds : 1 ≤ values.size ∧ values.size ≤ 64 := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hsz
    have hne0 : values.size ≠ 0 := by
      simpa [Array.isEmpty] using Bool.eq_false_iff.mpr hsz.1
    exact ⟨Nat.pos_of_ne_zero hne0, Nat.le_of_not_gt hsz.2⟩
  have hcntSubLt : values.size - 1 < 64 :=
    Nat.sub_lt_right_of_lt_add hszBounds.1 (Nat.lt_succ_of_le hszBounds.2)
  have hcntToNat : (values.size - 1).toUInt32.toNat = values.size - 1 := by
    change (values.size - 1) % 2 ^ 32 = values.size - 1
    exact Nat.mod_eq_of_lt (Nat.lt_trans hcntSubLt (by decide))
  have hcntLt : (values.size - 1).toUInt32.toNat < 2 ^ 6 := by
    rw [hcntToNat]; exact hcntSubLt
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
        simpa using Nat.lt_succ_of_le (Nat.le_of_not_gt hslot)
      exact ⟨(((1 : UInt32) <<< 29) ||| (slot.toUInt32 <<< 23)),
             Or.inr ⟨slot, rfl, hslotLt, rfl⟩, henc4.1.symm, henc4.2.symm⟩
  clear henc3 hbase hsz hcntSubLt
  obtain ⟨barBits, hbarSpec, hhdrEq, hvalsEq⟩ := hbarExtract
  obtain ⟨hb31, hbBase, hbCnt, hb29, hbSlot⟩ := u32_barBits_fields barSlot barBits hbarSpec
  clear hbarSpec
  subst vals
  have hcntSelf : (values.size - 1).toUInt32 &&& 0x3f = (values.size - 1).toUInt32 :=
    u32_and_eq_self 0x3f (k := 6) hcntLt rfl (by decide)
  have hbaseSelf : base.toUInt32 &&& 0x7fff = base.toUInt32 :=
    u32_and_eq_self 0x7fff (k := 15) hbaseLt rfl (by decide)
  rw [hcntSelf, hbaseSelf] at hhdrEq
  subst hdr
  refine ⟨rfl, hszBounds.1, hszBounds.2, ?_, ?_, ?_, ?_⟩
  · rw [u32_or_shr_and, u32_or_shr_and, hb31,
        u32_shl_shr_and_eq_zero 15 31 1 (w := 6) (k := 1) hcntLt rfl (by decide) (by decide) (Or.inl (by decide)),
        u32_shr_and_eq_zero 31 1 (w := 15) (k := 1) hbaseLt rfl (by decide) (by decide)]
    rfl
  · have hOrAnd : ∀ a b m : UInt32, (a ||| b) &&& m = (a &&& m) ||| (b &&& m) := fun _ _ _ =>
      UInt32.eq_of_toBitVec_eq (by simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.and_or_distrib_right])
    rw [hOrAnd, hOrAnd, hbBase, hbaseSelf,
        u32_shl_and_eq_zero 15 0x7fff (w := 6) (k := 15) hcntLt rfl (by decide) (by decide),
        UInt32.zero_or, UInt32.zero_or]
    simp
  · rw [u32_or_shr_and, u32_or_shr_and, hbCnt,
        u32_shl_shr_and_self 15 0x3f (k := 6) hcntLt rfl (by decide),
        u32_shr_and_eq_zero 15 0x3f (w := 15) (k := 6) hbaseLt rfl (by decide) (by decide),
        UInt32.zero_or, UInt32.or_zero, hcntToNat, Nat.sub_add_cancel hszBounds.1]
  · rw [u32_or_shr_and, u32_or_shr_and, hb29,
        u32_shl_shr_and_eq_zero 15 29 1 (w := 6) (k := 1) hcntLt rfl (by decide) (by decide) (Or.inl (by decide)),
        u32_shr_and_eq_zero 29 1 (w := 15) (k := 1) hbaseLt rfl (by decide) (by decide),
        UInt32.or_zero, UInt32.or_zero]
    cases barSlot with
    | none => rfl
    | some slot =>
      simp only [Option.isSome_some, ↓reduceIte, beq_self_eq_true, Option.some.injEq]
      rw [u32_or_shr_and, u32_or_shr_and, hbSlot slot rfl,
          u32_shl_shr_and_eq_zero 15 23 0x3f (w := 6) (k := 6) hcntLt rfl (by decide) (by decide) (Or.inl (by decide)),
          u32_shr_and_eq_zero 23 0x3f (w := 15) (k := 6) hbaseLt rfl (by decide) (by decide),
          UInt32.or_zero, UInt32.or_zero]
      apply UInt8.toNat_inj.mp
      change slot.toUInt32.toNat % 256 = slot.toNat
      simp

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
    simpa using Nat.lt_succ_of_le (Nat.le_of_not_gt hbase)
  have hmaskLt : mask.toUInt32.toNat < 2 ^ 16 := by simpa using mask.toNat_lt
  have hbaseSelf : base.toUInt32 &&& 0x7fff = base.toUInt32 :=
    u32_and_eq_self 0x7fff (k := 15) hbaseLt rfl (by decide)
  have hszEq : values.size = 1 + popcount16 mask := by simpa using hsz
  clear hbase hsz
  refine ⟨rfl, hszEq, ?_, ?_, ?_⟩
  · rw [hbaseSelf, u32_or_shr_and, u32_or_shr_and,
        u32_shl_shr_and_eq_zero 15 31 1 (w := 16) (k := 1) hmaskLt rfl (by decide) (by decide) (Or.inl (by decide)),
        u32_shr_and_eq_zero 31 1 (w := 15) (k := 1) hbaseLt rfl (by decide) (by decide)]
    decide
  · have hOrAnd : ∀ a b m : UInt32, (a ||| b) &&& m = (a &&& m) ||| (b &&& m) := fun _ _ _ =>
      UInt32.eq_of_toBitVec_eq (by simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.and_or_distrib_right])
    rw [hbaseSelf, hOrAnd, hOrAnd,
        u32_shl_and_eq_zero 15 0x7fff (w := 16) (k := 15) hmaskLt rfl (by decide) (by decide),
        hbaseSelf, show ((1 : UInt32) <<< 31) &&& 0x7fff = 0 from rfl,
        UInt32.zero_or, UInt32.zero_or]
    simp
  · rw [hbaseSelf, u32_or_shr_and, u32_or_shr_and,
        u32_shl_shr_and_self 15 0xffff (k := 16) hmaskLt rfl (by decide),
        u32_shr_and_eq_zero 15 0xffff (w := 15) (k := 16) hbaseLt rfl (by decide) (by decide),
        show ((((1 : UInt32) <<< 31) >>> 15) &&& 0xffff) = 0 from rfl,
        UInt32.zero_or, UInt32.or_zero]
    simp

private theorem decodeBitmaskAddrsAux_length (base mask k : Nat) (acc : List Nat) :
    (decodeBitmaskAddrsAux base mask k acc).length = acc.length + popcountBits mask k := by
  induction k generalizing acc with
  | zero => simp [decodeBitmaskAddrsAux, popcountBits]
  | succ i ih =>
    simp only [decodeBitmaskAddrsAux, popcountBits]
    split
    · rw [ih]; simp [Nat.add_assoc, Nat.add_comm]
    · rw [ih]; simp

/-- The number of register addresses decoded by `decodeBitmaskAddrs` equals `1 + popcount16 mask`. -/
theorem decodeBitmaskAddrs_length (base : Nat) (mask : UInt16) :
    (decodeBitmaskAddrs base mask.toNat).length = 1 + popcount16 mask := by
  unfold decodeBitmaskAddrs popcount16
  simp [decodeBitmaskAddrsAux_length, Nat.add_comm]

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
  | zero => simp [decodeBitmaskAddrsAux]
  | succ j ih =>
    simp only [decodeBitmaskAddrsAux, exists_lt_succ]
    split <;> rename_i hbit <;> rw [ih]
    · have hbitEq : ((mask >>> j) &&& 1) = 1 := by simpa using hbit
      simp only [List.mem_cons, hbitEq, true_and, or_comm, or_assoc]
    · have hbitNe : ((mask >>> j) &&& 1) ≠ 1 := by simpa using hbit
      simp only [hbitNe, false_and, or_false]

/-- Exact membership characterization for `decodeBitmaskAddrs`: an address is targeted iff it is
    `base * 4` or `(base + i + 1) * 4` for a set bit `i < 16` of `mask`. -/
theorem mem_decodeBitmaskAddrs_iff (base mask addr : Nat) :
    addr ∈ decodeBitmaskAddrs base mask ↔
      addr = base * 4 ∨ ∃ i < 16, ((mask >>> i) &&& 1) = 1 ∧ addr = (base + i + 1) * 4 := by
  unfold decodeBitmaskAddrs
  simp only [List.mem_cons, mem_decodeBitmaskAddrsAux_iff, List.not_mem_nil, false_or]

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
  | nil => simp [decodeSequentialWrites]
  | cons v rest ih =>
    simp only [List.length_cons, decodeSequentialWrites]
    have h0 : readU32LE bs (recPos + 4 * i) = .ok v := by
      simpa using hread 0 (Nat.zero_lt_succ _)
    have hrest : ∀ k (hk : k < rest.length),
        readU32LE bs (recPos + 4 * (i + 1 + k)) = .ok rest[k] := by
      intro k hk
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using hread (k + 1) (Nat.succ_lt_succ hk)
    rw [h0]
    simp only [bind, Except.bind]
    rw [ih (i + 1) _ hrest]
    congr 1
    apply Array.ext'
    simp [List.ofFn_succ, List.append_assoc, Nat.add_assoc, Nat.add_comm 1]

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
    | nil => simp [decodeBitmaskWrites]
    | cons _ _ => cases hlen
  | cons a restA ih =>
    cases vals with
    | nil => cases hlen
    | cons v restV =>
      simp only [decodeBitmaskWrites]
      have h0 : readU32LE bs (recPos + 4 * i) = .ok v := by
        simpa using hread 0 (Nat.zero_lt_succ _)
      have hlen' : restA.length = restV.length := Nat.succ.inj hlen
      have hrest : ∀ k (hk : k < restV.length),
          readU32LE bs (recPos + 4 * (i + 1 + k)) = .ok restV[k] := by
        intro k hk
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using hread (k + 1) (Nat.succ_lt_succ hk)
      rw [h0]
      simp only [bind, Except.bind]
      rw [ih restV (i + 1) _ hlen' hrest]
      congr 1
      apply Array.ext'
      simp [List.ofFn_succ, List.append_assoc, Nat.add_assoc, Nat.add_comm 1]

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
  simpa using decodeRegRecordAt_sequential_roundTrip bs suffix acc base barSlot #[val] hdr vals henc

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
        (by simpa using hlenVal) (readU32LE_record_val bs suffix hdr values.toList)]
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
    simp
  | cons r rest ih =>
    unfold encodeRecordList at henc
    obtain ⟨⟨hdr, vals⟩, hr, henc1⟩ := except_bind_ok henc; clear henc
    obtain ⟨⟨outBs', restWs⟩, hrest, henc2⟩ := except_bind_ok henc1; clear henc1
    simp only [Except.ok.injEq, Prod.mk.injEq] at henc2
    rcases henc2 with ⟨rfl, rfl⟩
    let bs' := pushU32LEs (pushU32LE bs hdr) vals.toList
    obtain ⟨tailRest, houtEq⟩ := encodeRecordList_append_split bs' rest outBs' restWs hrest
    have hbs'Sz : bs'.size = bs.size + 4 + 4 * vals.size := by
      simp [bs', pushU32LEs_size, pushU32LE_size]
    have hgt : bs.size < bs'.size := by
      rw [hbs'Sz, Nat.add_assoc]
      exact Nat.lt_add_of_pos_right (Nat.add_pos_left (by decide) _)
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
        rw [hbs'Sz, hveq]
        simpa [bs', hveq, expectedRecordWrites] using hseq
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
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjLt]
        rw [hbs'Sz, hveq]
        simpa [bs', hveq, hlistEq] using hbm
    unfold decodeTaskRecords
    simp only [hlt, hgt, ↓reduceDIte, hstep]
    rw [ih bs' outBs' restWs (acc ++ (expectedRecordWrites bs.size r).toArray) hrest]
    congr 1
    apply Array.ext'
    simp

end Vane.Proofs
