module

public import Vane.Binary
public import Vane.TaskStream
public import Vane.Register
public import Vane.Proofs.WordLayout

@[expose] public section

namespace Vane.Proofs

open Vane.Binary
open Vane.TaskStream
open Vane.Register

-- ============================================================================
-- 16. Binary Codec & Little-Endian Round-Trip Soundness (Vane.Binary)
-- ============================================================================

private theorem byteArray_get!_eq_getElem {bs : ByteArray} {i : Nat} (hi : i < bs.size) :
    bs.get! i = bs.data[i] := by
  cases bs with
  | mk data =>
    change data[i]! = data[i]
    exact getElem!_pos data i hi

private theorem byteArray_get!_push_lt (bs : ByteArray) (b : UInt8) (i : Nat) (hi : i < bs.size) :
    (bs.push b).get! i = bs.get! i := by
  have hi' : i < (bs.push b).size := by rw [ByteArray.size_push]; omega
  rw [byteArray_get!_eq_getElem hi', byteArray_get!_eq_getElem hi]
  cases bs with
  | mk data =>
    exact Array.getElem_push_lt hi

private theorem byteArray_get!_push_eq (bs : ByteArray) (b : UInt8) :
    (bs.push b).get! bs.size = b := by
  have hi' : bs.size < (bs.push b).size := by rw [ByteArray.size_push]; omega
  rw [byteArray_get!_eq_getElem hi']
  cases bs with
  | mk data =>
    exact Array.getElem_push_eq

private theorem byteArray_get!_append_left (a b : ByteArray) (i : Nat) (hi : i < a.size) :
    (a ++ b).get! i = a.get! i := by
  have hi' : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  rw [byteArray_get!_eq_getElem hi', byteArray_get!_eq_getElem hi]
  exact ByteArray.getElem_append_left hi

private theorem byteArray_get!_append_right (a b : ByteArray) (i : Nat)
    (hlo : a.size ≤ i) (hhi : i < a.size + b.size) :
    (a ++ b).get! i = b.get! (i - a.size) := by
  have hi' : i < (a ++ b).size := by rw [ByteArray.size_append]; exact hhi
  have hsub : i - a.size < b.size := by omega
  rw [byteArray_get!_eq_getElem hi', byteArray_get!_eq_getElem hsub]
  exact ByteArray.getElem_append_right hlo

private theorem zeroBytes_size (n : Nat) : (zeroBytes n).size = n := by
  simp [zeroBytes, ByteArray.size]

private theorem zeroBytes_get! (n i : Nat) (hi : i < n) : (zeroBytes n).get! i = 0 := by
  have hi' : i < (zeroBytes n).size := by rw [zeroBytes_size]; exact hi
  rw [byteArray_get!_eq_getElem hi']
  simp [zeroBytes]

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
  unfold pushU16LE
  rw [byteArray_get!_push_lt _ _ i (by rw [ByteArray.size_push]; omega),
      byteArray_get!_push_lt _ _ i hi]

/-- `pushU32LE` preserves all prefix bytes before `bs.size`. -/
theorem pushU32LE_get_prefix (bs : ByteArray) (v : UInt32) (i : Nat) (hi : i < bs.size) :
    (pushU32LE bs v).get! i = bs.get! i := by
  unfold pushU32LE
  dsimp only
  rw [byteArray_get!_push_lt _ _ i (by simp [ByteArray.size_push]; omega),
      byteArray_get!_push_lt _ _ i (by simp [ByteArray.size_push]; omega),
      byteArray_get!_push_lt _ _ i (by simp [ByteArray.size_push]; omega),
      byteArray_get!_push_lt _ _ i hi]

/-- `pushU64LE` preserves all prefix bytes before `bs.size`. -/
theorem pushU64LE_get_prefix (bs : ByteArray) (v : UInt64) (i : Nat) (hi : i < bs.size) :
    (pushU64LE bs v).get! i = bs.get! i := by
  unfold pushU64LE
  dsimp only
  rw [pushU32LE_get_prefix _ _ i (by rw [pushU32LE_size]; omega),
      pushU32LE_get_prefix _ _ i hi]

private theorem testBit_ff (i : Nat) : (255 : Nat).testBit i = decide (i < 8) := by
  have h : (255 : Nat) = 2 ^ 8 - 1 := rfl
  rw [h, Nat.testBit_two_pow_sub_one]

private theorem testBit_ffffffff (i : Nat) : (4294967295 : Nat).testBit i = decide (i < 32) := by
  have h : (4294967295 : Nat) = 2 ^ 32 - 1 := rfl
  rw [h, Nat.testBit_two_pow_sub_one]

/-- Exact little-endian round-trip for `pushU16LE` followed by `readU16LE` at arbitrary prefix `bs`. -/
theorem readU16LE_pushU16LE (bs : ByteArray) (v : UInt16) :
    readU16LE (pushU16LE bs v) bs.size = .ok v := by
  unfold readU16LE
  have hsz : (pushU16LE bs v).size = bs.size + 2 := pushU16LE_size bs v
  have hnot : ¬ (bs.size + 2 > (pushU16LE bs v).size) := by omega
  simp only [hnot, ↓reduceIte, pure, Except.pure, Except.ok.injEq]
  have hb0 : (pushU16LE bs v).get! bs.size = (v &&& 0xff).toUInt8 := by
    unfold pushU16LE
    rw [byteArray_get!_push_lt _ _ bs.size (by rw [ByteArray.size_push]; omega),
        byteArray_get!_push_eq]
  have hb1 : (pushU16LE bs v).get! (bs.size + 1) = ((v >>> 8) &&& 0xff).toUInt8 := by
    unfold pushU16LE
    have heq : bs.size + 1 = (bs.push (v &&& 0xff).toUInt8).size := by rw [ByteArray.size_push]
    rw [heq, byteArray_get!_push_eq]
  rw [hb0, hb1]
  apply UInt16.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  rw [UInt16.toNat_or, UInt16.toNat_shiftLeft, Nat.testBit_or]
  have hmod16 : ∀ x : Nat, (x % 65536).testBit i = (decide (i < 16) && x.testBit i) := by
    intro x
    change (x % 2 ^ 16).testBit i = _
    exact Nat.testBit_mod_two_pow x 16 i
  have h0toNat : (v &&& 0xff).toUInt8.toUInt16.toNat = v.toNat % 256 := by
    simp [UInt16.toNat_and]
    rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  have h1toNat : ((v >>> 8) &&& 0xff).toUInt8.toUInt16.toNat = (v.toNat >>> 8) % 256 := by
    simp [UInt16.toNat_and, UInt16.toNat_shiftRight]
    rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  have h8 : (8 : UInt16).toNat % 16 = 8 := rfl
  rw [h0toNat, h1toNat, h8, hmod16, Nat.testBit_shiftLeft]
  have h256 : ∀ x k : Nat, (x % 256).testBit k = (decide (k < 8) && x.testBit k) := by
    intro x k
    change (x % 2 ^ 8).testBit k = _
    exact Nat.testBit_mod_two_pow x 8 k
  by_cases hi8 : i < 8
  · have hi16 : i < 16 := by omega
    have hge8 : ¬ (8 ≤ i) := by omega
    simp [h256, hi8, hi16, hge8]
  · by_cases hi16 : i < 16
    · have hge8 : 8 ≤ i := by omega
      have hsub8 : i - 8 < 8 := by omega
      have hadd : 8 + (i - 8) = i := by omega
      simp [h256, hi8, hi16, hge8, hsub8, Nat.testBit_shiftRight, hadd]
    · simp [h256, hi8, hi16]
      exact testBit_eq_false_of_lt_two_pow v.toNat_lt (Nat.le_of_not_lt hi16)

/-- Exact little-endian round-trip for `pushU32LE` followed by `readU32LE` at arbitrary prefix `bs`. -/
theorem readU32LE_pushU32LE (bs : ByteArray) (v : UInt32) :
    readU32LE (pushU32LE bs v) bs.size = .ok v := by
  unfold readU32LE
  have hsz : (pushU32LE bs v).size = bs.size + 4 := pushU32LE_size bs v
  have hnot : ¬ (bs.size + 4 > (pushU32LE bs v).size) := by omega
  simp only [hnot, ↓reduceIte, pure, Except.pure, Except.ok.injEq]
  have hb0 : (pushU32LE bs v).get! bs.size = (v &&& 0xff).toUInt8 := by
    unfold pushU32LE; dsimp only
    rw [byteArray_get!_push_lt _ _ bs.size (by rw [ByteArray.size_push, ByteArray.size_push, ByteArray.size_push]; omega),
        byteArray_get!_push_lt _ _ bs.size (by rw [ByteArray.size_push, ByteArray.size_push]; omega),
        byteArray_get!_push_lt _ _ bs.size (by rw [ByteArray.size_push]; omega),
        byteArray_get!_push_eq]
  have hb1 : (pushU32LE bs v).get! (bs.size + 1) = ((v >>> 8) &&& 0xff).toUInt8 := by
    unfold pushU32LE; dsimp only
    rw [byteArray_get!_push_lt _ _ (bs.size + 1) (by rw [ByteArray.size_push, ByteArray.size_push, ByteArray.size_push]; omega),
        byteArray_get!_push_lt _ _ (bs.size + 1) (by rw [ByteArray.size_push, ByteArray.size_push]; omega)]
    have heq : bs.size + 1 = (bs.push (v &&& 0xff).toUInt8).size := by rw [ByteArray.size_push]
    rw [heq, byteArray_get!_push_eq]
  have hb2 : (pushU32LE bs v).get! (bs.size + 2) = ((v >>> 16) &&& 0xff).toUInt8 := by
    unfold pushU32LE; dsimp only
    rw [byteArray_get!_push_lt _ _ (bs.size + 2) (by rw [ByteArray.size_push, ByteArray.size_push, ByteArray.size_push]; omega)]
    have heq : bs.size + 2 = ((bs.push (v &&& 0xff).toUInt8).push ((v >>> 8) &&& 0xff).toUInt8).size := by
      rw [ByteArray.size_push, ByteArray.size_push]
    rw [heq, byteArray_get!_push_eq]
  have hb3 : (pushU32LE bs v).get! (bs.size + 3) = ((v >>> 24) &&& 0xff).toUInt8 := by
    unfold pushU32LE; dsimp only
    have heq : bs.size + 3 =
        (((bs.push (v &&& 0xff).toUInt8).push ((v >>> 8) &&& 0xff).toUInt8).push
          ((v >>> 16) &&& 0xff).toUInt8).size := by
      rw [ByteArray.size_push, ByteArray.size_push, ByteArray.size_push]
    rw [heq, byteArray_get!_push_eq]
  rw [hb0, hb1, hb2, hb3]
  apply UInt32.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  rw [UInt32.toNat_or, UInt32.toNat_or, UInt32.toNat_or,
      UInt32.toNat_shiftLeft, UInt32.toNat_shiftLeft, UInt32.toNat_shiftLeft,
      Nat.testBit_or, Nat.testBit_or, Nat.testBit_or]
  have hmod32 : ∀ x : Nat, (x % 4294967296).testBit i = (decide (i < 32) && x.testBit i) := by
    intro x
    change (x % 2 ^ 32).testBit i = _
    exact Nat.testBit_mod_two_pow x 32 i
  have h256 : ∀ x k : Nat, (x % 256).testBit k = (decide (k < 8) && x.testBit k) := by
    intro x k
    change (x % 2 ^ 8).testBit k = _
    exact Nat.testBit_mod_two_pow x 8 k
  have h0n : (v &&& 0xff).toUInt8.toUInt32.toNat = v.toNat % 256 := by
    simp [UInt32.toNat_and]
    rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  have h1n : ((v >>> 8) &&& 0xff).toUInt8.toUInt32.toNat = (v.toNat >>> 8) % 256 := by
    simp [UInt32.toNat_and, UInt32.toNat_shiftRight]
    rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  have h2n : ((v >>> 16) &&& 0xff).toUInt8.toUInt32.toNat = (v.toNat >>> 16) % 256 := by
    simp [UInt32.toNat_and, UInt32.toNat_shiftRight]
    rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  have h3n : ((v >>> 24) &&& 0xff).toUInt8.toUInt32.toNat = (v.toNat >>> 24) % 256 := by
    simp [UInt32.toNat_and, UInt32.toNat_shiftRight]
    rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  have s8 : (8 : UInt32).toNat % 32 = 8 := rfl
  have s16 : (16 : UInt32).toNat % 32 = 16 := rfl
  have s24 : (24 : UInt32).toNat % 32 = 24 := rfl
  rw [h0n, h1n, h2n, h3n, s8, s16, s24, hmod32, hmod32, hmod32,
      Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  by_cases hi8 : i < 8
  · have hi32 : i < 32 := by omega
    have hge8 : ¬ (8 ≤ i) := by omega
    have hge16 : ¬ (16 ≤ i) := by omega
    have hge24 : ¬ (24 ≤ i) := by omega
    simp [h256, hi8, hi32, hge8, hge16, hge24]
  · by_cases hi16 : i < 16
    · have hi32 : i < 32 := by omega
      have hge8 : 8 ≤ i := by omega
      have hge16 : ¬ (16 ≤ i) := by omega
      have hge24 : ¬ (24 ≤ i) := by omega
      have hsub8 : i - 8 < 8 := by omega
      have hadd : 8 + (i - 8) = i := by omega
      simp [h256, hi8, hi32, hge8, hge16, hge24, hsub8, Nat.testBit_shiftRight, hadd]
    · by_cases hi24 : i < 24
      · have hi32 : i < 32 := by omega
        have hge8 : 8 ≤ i := by omega
        have hge16 : 16 ≤ i := by omega
        have hge24 : ¬ (24 ≤ i) := by omega
        have hsub8 : ¬ (i - 8 < 8) := by omega
        have hsub16 : i - 16 < 8 := by omega
        have hadd : 16 + (i - 16) = i := by omega
        simp [h256, hi8, hi32, hge8, hge16, hge24, hsub8, hsub16, Nat.testBit_shiftRight, hadd]
      · by_cases hi32 : i < 32
        · have hge8 : 8 ≤ i := by omega
          have hge16 : 16 ≤ i := by omega
          have hge24 : 24 ≤ i := by omega
          have hsub8 : ¬ (i - 8 < 8) := by omega
          have hsub16 : ¬ (i - 16 < 8) := by omega
          have hsub24 : i - 24 < 8 := by omega
          have hadd : 24 + (i - 24) = i := by omega
          simp [h256, hi8, hi32, hge8, hge16, hge24, hsub8, hsub16, hsub24,
                Nat.testBit_shiftRight, hadd]
        · simp [h256, hi8, hi32]
          exact testBit_eq_false_of_lt_two_pow v.toNat_lt (Nat.le_of_not_lt hi32)

/-- `readU16LE` is preserved when any suffix `tail` is appended after `[off, off + 2)`. -/
theorem readU16LE_append_prefix (bs tail : ByteArray) (off : Nat) (h : off + 2 ≤ bs.size) :
    readU16LE (bs ++ tail) off = readU16LE bs off := by
  unfold readU16LE
  have h1 : ¬ (off + 2 > (bs ++ tail).size) := by rw [ByteArray.size_append]; omega
  have h2 : ¬ (off + 2 > bs.size) := by omega
  simp only [h1, h2, ↓reduceIte]
  rw [byteArray_get!_append_left bs tail off (by omega),
      byteArray_get!_append_left bs tail (off + 1) (by omega)]

/-- `readU32LE` is preserved when any suffix `tail` is appended after `[off, off + 4)`. -/
theorem readU32LE_append_prefix (bs tail : ByteArray) (off : Nat) (h : off + 4 ≤ bs.size) :
    readU32LE (bs ++ tail) off = readU32LE bs off := by
  unfold readU32LE
  have h1 : ¬ (off + 4 > (bs ++ tail).size) := by rw [ByteArray.size_append]; omega
  have h2 : ¬ (off + 4 > bs.size) := by omega
  simp only [h1, h2, ↓reduceIte]
  rw [byteArray_get!_append_left bs tail off (by omega),
      byteArray_get!_append_left bs tail (off + 1) (by omega),
      byteArray_get!_append_left bs tail (off + 2) (by omega),
      byteArray_get!_append_left bs tail (off + 3) (by omega)]

/-- `readU64LE` is preserved when any suffix `tail` is appended after `[off, off + 8)`. -/
theorem readU64LE_append_prefix (bs tail : ByteArray) (off : Nat) (h : off + 8 ≤ bs.size) :
    readU64LE (bs ++ tail) off = readU64LE bs off := by
  unfold readU64LE
  have h1 : ¬ (off + 8 > (bs ++ tail).size) := by rw [ByteArray.size_append]; omega
  have h2 : ¬ (off + 8 > bs.size) := by omega
  simp only [h1, h2, ↓reduceIte]
  rw [readU32LE_append_prefix bs tail off (by omega),
      readU32LE_append_prefix bs tail (off + 4) (by omega)]

private theorem readU32LE_pushU32LE_prefix (bs : ByteArray) (v : UInt32) (off : Nat)
    (h : off + 4 ≤ bs.size) :
    readU32LE (pushU32LE bs v) off = readU32LE bs off := by
  unfold readU32LE
  have h1 : ¬ (off + 4 > (pushU32LE bs v).size) := by rw [pushU32LE_size]; omega
  have h2 : ¬ (off + 4 > bs.size) := by omega
  simp only [h1, h2, ↓reduceIte]
  rw [pushU32LE_get_prefix bs v off (by omega),
      pushU32LE_get_prefix bs v (off + 1) (by omega),
      pushU32LE_get_prefix bs v (off + 2) (by omega),
      pushU32LE_get_prefix bs v (off + 3) (by omega)]

/-- Exact little-endian round-trip for `pushU64LE` followed by `readU64LE` at arbitrary prefix `bs`. -/
theorem readU64LE_pushU64LE (bs : ByteArray) (v : UInt64) :
    readU64LE (pushU64LE bs v) bs.size = .ok v := by
  unfold readU64LE pushU64LE
  dsimp only
  have hsz : (pushU32LE (pushU32LE bs (v &&& 0xffffffff).toUInt32)
      ((v >>> 32) &&& 0xffffffff).toUInt32).size = bs.size + 8 := by
    simp [pushU32LE_size]
  have hnot : ¬ (bs.size + 8 > (pushU32LE (pushU32LE bs (v &&& 0xffffffff).toUInt32)
      ((v >>> 32) &&& 0xffffffff).toUInt32).size) := by omega
  simp only [hnot, ↓reduceIte]
  have hlo : readU32LE (pushU32LE (pushU32LE bs (v &&& 0xffffffff).toUInt32)
      ((v >>> 32) &&& 0xffffffff).toUInt32) bs.size = .ok (v &&& 0xffffffff).toUInt32 := by
    rw [readU32LE_pushU32LE_prefix _ _ bs.size (by rw [pushU32LE_size]; omega)]
    exact readU32LE_pushU32LE bs _
  have hhi : readU32LE (pushU32LE (pushU32LE bs (v &&& 0xffffffff).toUInt32)
      ((v >>> 32) &&& 0xffffffff).toUInt32) (bs.size + 4) =
      .ok ((v >>> 32) &&& 0xffffffff).toUInt32 := by
    have heq : bs.size + 4 = (pushU32LE bs (v &&& 0xffffffff).toUInt32).size := by
      rw [pushU32LE_size]
    rw [heq]
    exact readU32LE_pushU32LE _ _
  rw [hlo, hhi]
  simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq]
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, Nat.testBit_or]
  have hmod64 : ∀ x : Nat, (x % 18446744073709551616).testBit i = (decide (i < 64) && x.testBit i) := by
    intro x
    change (x % 2 ^ 64).testBit i = _
    exact Nat.testBit_mod_two_pow x 64 i
  have hmod32 : ∀ x k : Nat, (x % 4294967296).testBit k = (decide (k < 32) && x.testBit k) := by
    intro x k
    change (x % 2 ^ 32).testBit k = _
    exact Nat.testBit_mod_two_pow x 32 k
  have hlon : (v &&& 0xffffffff).toUInt32.toUInt64.toNat = v.toNat % 4294967296 := by
    simp [UInt64.toNat_and]
    rw [show (4294967295 : Nat) = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  have hhin : ((v >>> 32) &&& 0xffffffff).toUInt32.toUInt64.toNat =
      (v.toNat >>> 32) % 4294967296 := by
    simp [UInt64.toNat_and, UInt64.toNat_shiftRight]
    rw [show (4294967295 : Nat) = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  have s32 : (32 : UInt64).toNat % 64 = 32 := rfl
  rw [hlon, hhin, s32, hmod64, Nat.testBit_shiftLeft]
  by_cases hi32 : i < 32
  · have hi64 : i < 64 := by omega
    have hge32 : ¬ (32 ≤ i) := by omega
    simp [hmod32, hi32, hi64, hge32]
  · by_cases hi64 : i < 64
    · have hge32 : 32 ≤ i := by omega
      have hsub32 : i - 32 < 32 := by omega
      have hadd : 32 + (i - 32) = i := by omega
      simp [hmod32, hi32, hi64, hge32, hsub32, Nat.testBit_shiftRight, hadd]
    · simp [hmod32, hi32, hi64]
      exact testBit_eq_false_of_lt_two_pow v.toNat_lt (Nat.le_of_not_lt hi64)

/-- `pushZeros` increases length by exactly `count`. -/
theorem pushZeros_size (bs : ByteArray) (count : Nat) :
    (pushZeros bs count).size = bs.size + count := by
  unfold pushZeros
  split
  · rename_i h
    have hc : count = 0 := by simpa using h
    subst hc; omega
  · rw [ByteArray.size_append, zeroBytes_size]

/-- `pushZeros` preserves all prefix bytes before `bs.size`. -/
theorem pushZeros_get_prefix (bs : ByteArray) (count i : Nat) (hi : i < bs.size) :
    (pushZeros bs count).get! i = bs.get! i := by
  unfold pushZeros
  split
  · rfl
  · exact byteArray_get!_append_left bs (zeroBytes count) i hi

/-- Every byte appended by `pushZeros` is `0`. -/
theorem pushZeros_get_zero (bs : ByteArray) (count i : Nat)
    (hlo : bs.size ≤ i) (hhi : i < bs.size + count) :
    (pushZeros bs count).get! i = 0 := by
  unfold pushZeros
  split
  · rename_i h
    have hc : count = 0 := by simpa using h
    omega
  · rw [byteArray_get!_append_right bs (zeroBytes count) i hlo (by rw [zeroBytes_size]; exact hhi)]
    exact zeroBytes_get! count (i - bs.size) (by omega)

/-- `padToAlign` produces a `ByteArray` of exact length `alignUp bs.size align`. -/
theorem padToAlign_size (bs : ByteArray) (align : Nat) :
    (padToAlign bs align).size = alignUp bs.size align := by
  unfold padToAlign
  dsimp only
  rw [pushZeros_size]
  have hge := alignUp_ge bs.size align
  omega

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
  have hge := alignUp_ge bs.size align
  exact pushZeros_get_zero bs (alignUp bs.size align - bs.size) i hlo (by omega)

-- ============================================================================
-- 17. Task-Stream Record Codec Round-Trip Soundness (Vane.TaskStream / Vane.Register)
-- ============================================================================

private theorem pushU32LEs_size (bs : ByteArray) (vals : List UInt32) :
    (pushU32LEs bs vals).size = bs.size + 4 * vals.length := by
  induction vals generalizing bs with
  | nil => simp [pushU32LEs]
  | cons v rest ih =>
    simp only [pushU32LEs, List.length_cons]
    rw [ih (pushU32LE bs v), pushU32LE_size]
    omega

private theorem readU32LE_pushU32LEs_prefix (bs : ByteArray) (vals : List UInt32) (off : Nat)
    (h : off + 4 ≤ bs.size) :
    readU32LE (pushU32LEs bs vals) off = readU32LE bs off := by
  induction vals generalizing bs with
  | nil => rfl
  | cons v rest ih =>
    simp only [pushU32LEs]
    rw [ih (pushU32LE bs v) (by rw [pushU32LE_size]; omega)]
    exact readU32LE_pushU32LE_prefix bs v off h

private theorem readU32LE_pushU32LEs_at (bs : ByteArray) (vals : List UInt32) (i : Nat)
    (hi : i < vals.length) :
    readU32LE (pushU32LEs bs vals) (bs.size + 4 * i) = .ok vals[i] := by
  induction vals generalizing bs i with
  | nil => simp at hi
  | cons v rest ih =>
    cases i with
    | zero =>
      simp only [pushU32LEs, Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero]
      rw [readU32LE_pushU32LEs_prefix (pushU32LE bs v) rest bs.size (by rw [pushU32LE_size]; omega)]
      exact readU32LE_pushU32LE bs v
    | succ k =>
      simp only [pushU32LEs, List.getElem_cons_succ]
      have hk : k < rest.length := by simp at hi; omega
      have hoff : bs.size + 4 * (k + 1) = (pushU32LE bs v).size + 4 * k := by
        rw [pushU32LE_size]; omega
      rw [hoff]
      exact ih (pushU32LE bs v) k hk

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
  obtain ⟨hbase, henc⟩ := except_if_err_ok henc
  obtain ⟨hsz, henc⟩ := except_if_err_ok henc
  obtain ⟨⟨⟩, _, henc⟩ := except_bind_ok henc
  have hbaseLe : base.toNat ≤ 0x7fff := by omega
  have hszBounds : 1 ≤ values.size ∧ values.size ≤ 64 := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hsz
    have hnot1 : values.isEmpty = false := by cases h : values.isEmpty <;> simp_all
    have hne0 : values.size ≠ 0 := by
      unfold Array.isEmpty at hnot1
      simpa using hnot1
    have hle64 : values.size ≤ 64 := by omega
    omega
  have hbarExtract : ∃ barBits : UInt32,
      ((barSlot = none ∧ barBits = 0) ∨
       (∃ slot : UInt8, barSlot = some slot ∧ slot.toNat ≤ 63 ∧
         barBits = (((1 : UInt32) <<< 29) ||| (slot.toUInt32 <<< 23)))) ∧
      hdr = (barBits ||| (((values.size - 1).toUInt32 &&& 0x3f) <<< 15) |||
             (base.toUInt32 &&& 0x7fff)) ∧
      vals = values := by
    cases barSlot with
    | none =>
      simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at henc
      exact ⟨0, Or.inl ⟨rfl, rfl⟩, henc.1.symm, henc.2.symm⟩
    | some slot =>
      dsimp only at henc
      obtain ⟨hslot, henc⟩ := except_if_err_ok henc
      simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at henc
      exact ⟨(((1 : UInt32) <<< 29) ||| (slot.toUInt32 <<< 23)),
             Or.inr ⟨slot, rfl, by omega, rfl⟩, henc.1.symm, henc.2.symm⟩
  obtain ⟨barBits, hbarSpec, hhdrEq, hvalsEq⟩ := hbarExtract
  subst hdr
  subst vals
  have hbit31 : (((barBits ||| (((values.size - 1).toUInt32 &&& 0x3f) <<< 15) |||
      (base.toUInt32 &&& 0x7fff)) >>> 31) &&& 1) = 0 := by
    apply UInt32.toNat_inj.mp
    apply Nat.eq_of_testBit_eq; intro i
    rw [UInt32.toNat_and, UInt32.toNat_shiftRight, UInt32.toNat_or, UInt32.toNat_or,
        UInt32.toNat_shiftLeft, UInt32.toNat_and, UInt32.toNat_and]
    simp only [UInt32.toNat_zero, Nat.zero_testBit, Nat.testBit_and, Nat.testBit_shiftRight,
               Nat.testBit_or]
    have s31 : (31 : UInt32).toNat % 32 = 31 := rfl
    have s15 : (15 : UInt32).toNat % 32 = 15 := rfl
    rw [s31, s15]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [Nat.add_zero]
      have h1 : (1 : UInt32).toNat.testBit 0 = true := by decide
      have hcnt : (((values.size - 1).toUInt32.toNat &&& (0x3f : UInt32).toNat) <<< 15 % 2 ^ 32).testBit 31 = false := by
        rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_and]
        have : (0x3f : UInt32).toNat.testBit (31 - 15) = false := by decide
        rw [this]; simp
      have hbase0 : (0x7fff : UInt32).toNat.testBit 31 = false := by decide
      have hbar31 : barBits.toNat.testBit 31 = false := by
        rcases hbarSpec with ⟨_, rfl⟩ | ⟨slot, _, hslot, rfl⟩
        · simp
        · rw [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt32.toNat_shiftLeft, Nat.testBit_or]
          have hs23 : (23 : UInt32).toNat % 32 = 23 := rfl
          have hs29 : (29 : UInt32).toNat % 32 = 29 := rfl
          rw [hs23, hs29]
          have hslotLt : slot.toUInt32.toNat < 2 ^ 6 := by
            have : slot.toUInt32.toNat = slot.toNat := by simp
            omega
          have hslot31 : (slot.toUInt32.toNat <<< 23 % 2 ^ 32).testBit 31 = false := by
            rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
            have hlt : slot.toUInt32.toNat.testBit (31 - 23) = false :=
              testBit_eq_false_of_lt_two_pow hslotLt (by omega)
            rw [hlt]; simp
          have h29' : ((1 : UInt32).toNat <<< 29 % 2 ^ 32).testBit 31 = false := by decide
          rw [h29', hslot31]; rfl
      rw [h1, hcnt, hbase0, hbar31]; simp
    · have h1 : (1 : UInt32).toNat.testBit i = false :=
        testBit_eq_false_of_lt_two_pow (w := 1) (by decide) (by omega)
      rw [h1, Bool.and_false]
  have hbaseRec : ((barBits ||| (((values.size - 1).toUInt32 &&& 0x3f) <<< 15) |||
      (base.toUInt32 &&& 0x7fff)) &&& 0x7fff).toNat = base.toNat := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [UInt32.toNat_and, UInt32.toNat_or, UInt32.toNat_or, UInt32.toNat_shiftLeft,
        UInt32.toNat_and, UInt32.toNat_and,
        Nat.testBit_and, Nat.testBit_or, Nat.testBit_or, Nat.testBit_and]
    have hmask : (0x7fff : UInt32).toNat.testBit i = decide (i < 15) := by
      change (2 ^ 15 - 1 : Nat).testBit i = _
      exact Nat.testBit_two_pow_sub_one 15 i
    have s15 : (15 : UInt32).toNat % 32 = 15 := rfl
    rw [hmask, s15]
    by_cases hi15 : i < 15
    · have hcnt0 : (((values.size - 1).toUInt32.toNat &&& (0x3f : UInt32).toNat) <<< 15 % 2 ^ 32).testBit i = false := by
        rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
        have : ¬ (15 ≤ i) := by omega
        simp [this]
      have hbar0 : barBits.toNat.testBit i = false := by
        rcases hbarSpec with ⟨_, rfl⟩ | ⟨slot, _, _, rfl⟩
        · simp
        · rw [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt32.toNat_shiftLeft, Nat.testBit_or]
          have hs29 : (29 : UInt32).toNat % 32 = 29 := rfl
          have hs23 : (23 : UInt32).toNat % 32 = 23 := rfl
          rw [hs29, hs23]
          have h29 : ((1 : UInt32).toNat <<< 29 % 2 ^ 32).testBit i = false := by
            rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
            have : ¬ (29 ≤ i) := by omega
            simp [this]
          have h23 : (slot.toUInt32.toNat <<< 23 % 2 ^ 32).testBit i = false := by
            rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
            have : ¬ (23 ≤ i) := by omega
            simp [this]
          rw [h29, h23]; rfl
      have hbEq : base.toUInt32.toNat = base.toNat := by simp
      rw [hcnt0, hbar0, hbEq]
      simp [hi15]
    · simp only [hi15, decide_false, Bool.and_false]
      exact (testBit_eq_false_of_lt_two_pow (w := 15) (by omega) (Nat.le_of_not_lt hi15)).symm
  have hcntRec : ((((barBits ||| (((values.size - 1).toUInt32 &&& 0x3f) <<< 15) |||
      (base.toUInt32 &&& 0x7fff)) >>> 15) &&& 0x3f).toNat) + 1 = values.size := by
    have hsub : ((((barBits ||| (((values.size - 1).toUInt32 &&& 0x3f) <<< 15) |||
        (base.toUInt32 &&& 0x7fff)) >>> 15) &&& 0x3f).toNat) = values.size - 1 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [UInt32.toNat_and, UInt32.toNat_shiftRight, UInt32.toNat_or, UInt32.toNat_or,
          UInt32.toNat_shiftLeft, UInt32.toNat_and, UInt32.toNat_and,
          Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_or, Nat.testBit_and]
      have hmask : (0x3f : UInt32).toNat.testBit i = decide (i < 6) := by
        change (2 ^ 6 - 1 : Nat).testBit i = _
        exact Nat.testBit_two_pow_sub_one 6 i
      have s15 : (15 : UInt32).toNat % 32 = 15 := rfl
      rw [hmask, s15]
      by_cases hi6 : i < 6
      · have hbar0 : barBits.toNat.testBit (15 + i) = false := by
          rcases hbarSpec with ⟨_, rfl⟩ | ⟨slot, _, _, rfl⟩
          · simp
          · rw [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt32.toNat_shiftLeft, Nat.testBit_or]
            have hs29 : (29 : UInt32).toNat % 32 = 29 := rfl
            have hs23 : (23 : UInt32).toNat % 32 = 23 := rfl
            rw [hs29, hs23]
            have h29 : ((1 : UInt32).toNat <<< 29 % 2 ^ 32).testBit (15 + i) = false := by
              rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
              have : ¬ (29 ≤ 15 + i) := by omega
              simp [this]
            have h23 : (slot.toUInt32.toNat <<< 23 % 2 ^ 32).testBit (15 + i) = false := by
              rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
              have : ¬ (23 ≤ 15 + i) := by omega
              simp [this]
            rw [h29, h23]; rfl
        have hbase0 : (0x7fff : UInt32).toNat.testBit (15 + i) = false := by
          change (2 ^ 15 - 1 : Nat).testBit (15 + i) = false
          rw [Nat.testBit_two_pow_sub_one]
          have : ¬ (15 + i < 15) := by omega
          simp [this]
        have hcntBit : (((values.size - 1).toUInt32.toNat &&& (0x3f : UInt32).toNat) <<< 15 % 2 ^ 32).testBit (15 + i) =
            (values.size - 1).testBit i := by
          rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_and]
          have hlt32 : 15 + i < 32 := by omega
          have hge15 : 15 ≤ 15 + i := by omega
          have hsub15 : 15 + i - 15 = i := by omega
          have hm6 : (0x3f : UInt32).toNat.testBit i = true := by
            change (2 ^ 6 - 1 : Nat).testBit i = true
            rw [Nat.testBit_two_pow_sub_one]; simp [hi6]
          have htoNat : (values.size - 1).toUInt32.toNat = values.size - 1 := by
            change (values.size - 1) % 2 ^ 32 = values.size - 1
            exact Nat.mod_eq_of_lt (by omega)
          rw [hsub15, hm6, htoNat]
          simp [hlt32, hge15]
        rw [hbar0, hbase0, hcntBit]
        simp [hi6]
      · simp only [hi6, decide_false, Bool.and_false]
        exact (testBit_eq_false_of_lt_two_pow (w := 6) (by omega) (Nat.le_of_not_lt hi6)).symm
    omega
  have hbarRec : (if (((barBits ||| (((values.size - 1).toUInt32 &&& 0x3f) <<< 15) |||
      (base.toUInt32 &&& 0x7fff)) >>> 29) &&& 1) == 1 then
      some (((barBits ||| (((values.size - 1).toUInt32 &&& 0x3f) <<< 15) |||
        (base.toUInt32 &&& 0x7fff)) >>> 23) &&& 0x3f).toUInt8 else none) = barSlot := by
    have hbit29 : (((barBits ||| (((values.size - 1).toUInt32 &&& 0x3f) <<< 15) |||
        (base.toUInt32 &&& 0x7fff)) >>> 29) &&& 1) = (if barSlot.isSome then 1 else 0) := by
      apply UInt32.toNat_inj.mp
      apply Nat.eq_of_testBit_eq; intro i
      rw [UInt32.toNat_and, UInt32.toNat_shiftRight, UInt32.toNat_or, UInt32.toNat_or,
          UInt32.toNat_shiftLeft, UInt32.toNat_and, UInt32.toNat_and,
          Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_or, Nat.testBit_and]
      have s29 : (29 : UInt32).toNat % 32 = 29 := rfl
      have s15 : (15 : UInt32).toNat % 32 = 15 := rfl
      rw [s29, s15]
      by_cases hi0 : i = 0
      · subst hi0
        simp only [Nat.add_zero]
        have hcnt0 : (((values.size - 1).toUInt32.toNat &&& (0x3f : UInt32).toNat) <<< 15 % 2 ^ 32).testBit 29 = false := by
          rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_and]
          have : (0x3f : UInt32).toNat.testBit (29 - 15) = false := by decide
          rw [this]; simp
        have hbase0 : (0x7fff : UInt32).toNat.testBit 29 = false := by decide
        have h1 : (1 : UInt32).toNat.testBit 0 = true := by decide
        rcases hbarSpec with ⟨rfl, rfl⟩ | ⟨slot, rfl, hslot, rfl⟩
        · rw [hcnt0, hbase0]; simp
        · have hbar29 : (((1 : UInt32) <<< 29) ||| (slot.toUInt32 <<< 23)).toNat.testBit 29 = true := by
            rw [UInt32.toNat_or, Nat.testBit_or]
            have : ((1 : UInt32) <<< 29).toNat.testBit 29 = true := by decide
            rw [this]; rfl
          rw [hcnt0, hbase0, hbar29, h1]; simp
      · have h1 : (1 : UInt32).toNat.testBit i = false :=
          testBit_eq_false_of_lt_two_pow (w := 1) (by decide) (by omega)
        rcases hbarSpec with ⟨rfl, rfl⟩ | ⟨slot, rfl, _, rfl⟩
        · rw [h1, Bool.and_false]; simp
        · rw [h1, Bool.and_false]
          change false = (1 : UInt32).toNat.testBit i
          exact h1.symm
    rw [hbit29]
    rcases hbarSpec with ⟨rfl, rfl⟩ | ⟨slot, rfl, hslot, rfl⟩
    · simp
    · simp only [Option.isSome_some, ↓reduceIte, beq_self_eq_true, Option.some.injEq]
      apply UInt8.toNat_inj.mp
      apply Nat.eq_of_testBit_eq; intro i
      have htoU8 : ∀ x : UInt32, x.toUInt8.toNat = x.toNat % 256 := fun _ => rfl
      rw [htoU8]
      change (((((1 : UInt32) <<< 29 ||| slot.toUInt32 <<< 23 |||
          ((values.size - 1).toUInt32 &&& 0x3f) <<< 15 |||
          (base.toUInt32 &&& 0x7fff)) >>> 23) &&& 0x3f).toNat % 2 ^ 8).testBit i = _
      rw [Nat.testBit_mod_two_pow, UInt32.toNat_and, UInt32.toNat_shiftRight,
          UInt32.toNat_or, UInt32.toNat_or, UInt32.toNat_or,
          UInt32.toNat_shiftLeft, UInt32.toNat_shiftLeft, UInt32.toNat_shiftLeft,
          UInt32.toNat_and, UInt32.toNat_and,
          Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or,
          Nat.testBit_and]
      have hmask : (0x3f : UInt32).toNat.testBit i = decide (i < 6) := by
        change (2 ^ 6 - 1 : Nat).testBit i = _
        exact Nat.testBit_two_pow_sub_one 6 i
      have s29 : (29 : UInt32).toNat % 32 = 29 := rfl
      have s23 : (23 : UInt32).toNat % 32 = 23 := rfl
      have s15 : (15 : UInt32).toNat % 32 = 15 := rfl
      rw [hmask, s29, s23, s15]
      by_cases hi6 : i < 6
      · have hi8 : i < 8 := by omega
        have h29 : ((1 : UInt32).toNat <<< 29 % 2 ^ 32).testBit (23 + i) = false := by
          rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
          have : ¬ (29 ≤ 23 + i) := by omega
          simp [this]
        have hcnt0 : (((values.size - 1).toUInt32.toNat &&& (0x3f : UInt32).toNat) <<< 15 % 2 ^ 32).testBit (23 + i) = false := by
          rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_and]
          have hm6 : (0x3f : UInt32).toNat.testBit (23 + i - 15) = false :=
            testBit_eq_false_of_lt_two_pow (w := 6) (by decide) (by omega)
          rw [hm6]; simp
        have hbase0 : (0x7fff : UInt32).toNat.testBit (23 + i) = false := by
          change (2 ^ 15 - 1 : Nat).testBit (23 + i) = false
          rw [Nat.testBit_two_pow_sub_one]
          have : ¬ (23 + i < 15) := by omega
          simp [this]
        have hslotBit : (slot.toUInt32.toNat <<< 23 % 2 ^ 32).testBit (23 + i) = slot.toNat.testBit i := by
          rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
          have hlt32 : 23 + i < 32 := by omega
          have hge23 : 23 ≤ 23 + i := by omega
          have hsub23 : 23 + i - 23 = i := by omega
          have hsn : slot.toUInt32.toNat = slot.toNat := by simp
          simp [hlt32, hge23, hsub23, hsn]
        rw [h29, hcnt0, hbase0, hslotBit]
        simp [hi6, hi8]
      · simp only [hi6, decide_false, Bool.and_false]
        exact (testBit_eq_false_of_lt_two_pow (w := 6) (by omega) (Nat.le_of_not_lt hi6)).symm
  exact ⟨rfl, hszBounds.1, hszBounds.2, hbit31, hbaseRec, hcntRec, hbarRec⟩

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
  obtain ⟨hbase, henc⟩ := except_if_err_ok henc
  obtain ⟨hsz, henc⟩ := except_if_err_ok henc
  obtain ⟨_, henc⟩ := except_if_err_ok henc
  obtain ⟨⟨⟩, _, henc⟩ := except_bind_ok henc
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at henc
  rcases henc with ⟨rfl, rfl⟩
  have hbaseLe : base.toNat ≤ 0x7fff := by omega
  have hszEq : values.size = 1 + popcount16 mask := by simpa using hsz
  have hbit31 : ((((1 : UInt32) <<< 31 ||| (mask.toUInt32 <<< 15) |||
      (base.toUInt32 &&& 0x7fff)) >>> 31) &&& 1) = 1 := by
    apply UInt32.toNat_inj.mp
    apply Nat.eq_of_testBit_eq; intro i
    rw [UInt32.toNat_and, UInt32.toNat_shiftRight, UInt32.toNat_or, UInt32.toNat_or,
        Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_or]
    have s31 : (31 : UInt32).toNat % 32 = 31 := rfl
    rw [s31]
    by_cases hi0 : i = 0
    · subst hi0
      have h31 : ((1 : UInt32) <<< 31).toNat.testBit (31 + 0) = true := by decide
      have h1 : (1 : UInt32).toNat.testBit 0 = true := by decide
      rw [h31, h1]; rfl
    · have h1 : (1 : UInt32).toNat.testBit i = false :=
        testBit_eq_false_of_lt_two_pow (w := 1) (by decide) (by omega)
      rw [h1, Bool.and_false]
  have hbaseRec : (((1 : UInt32) <<< 31 ||| (mask.toUInt32 <<< 15) |||
      (base.toUInt32 &&& 0x7fff)) &&& 0x7fff).toNat = base.toNat := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [UInt32.toNat_and, UInt32.toNat_or, UInt32.toNat_or, UInt32.toNat_shiftLeft,
        UInt32.toNat_shiftLeft, UInt32.toNat_and,
        Nat.testBit_and, Nat.testBit_or, Nat.testBit_or, Nat.testBit_and]
    have hmask : (0x7fff : UInt32).toNat.testBit i = decide (i < 15) := by
      change (2 ^ 15 - 1 : Nat).testBit i = _
      exact Nat.testBit_two_pow_sub_one 15 i
    have s15 : (15 : UInt32).toNat % 32 = 15 := rfl
    have s31 : (31 : UInt32).toNat % 32 = 31 := rfl
    rw [hmask, s15, s31]
    by_cases hi15 : i < 15
    · have h31 : ((1 : UInt32).toNat <<< 31 % 2 ^ 32).testBit i = false := by
        rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
        have : ¬ (31 ≤ i) := by omega
        simp [this]
      have hm0 : (mask.toUInt32.toNat <<< 15 % 2 ^ 32).testBit i = false := by
        rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
        have : ¬ (15 ≤ i) := by omega
        simp [this]
      have hbEq : base.toUInt32.toNat = base.toNat := by simp
      rw [h31, hm0, hbEq]
      simp [hi15]
    · simp only [hi15, decide_false, Bool.and_false]
      symm
      exact testBit_eq_false_of_lt_two_pow (w := 15) (by omega) (by omega)
  have hmaskRec : ((((1 : UInt32) <<< 31 ||| (mask.toUInt32 <<< 15) |||
      (base.toUInt32 &&& 0x7fff)) >>> 15) &&& 0xffff).toNat = mask.toNat := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [UInt32.toNat_and, UInt32.toNat_shiftRight, UInt32.toNat_or, UInt32.toNat_or,
        UInt32.toNat_shiftLeft, UInt32.toNat_shiftLeft, UInt32.toNat_and,
        Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_or, Nat.testBit_and]
    have hmask : (0xffff : UInt32).toNat.testBit i = decide (i < 16) := by
      change (2 ^ 16 - 1 : Nat).testBit i = _
      exact Nat.testBit_two_pow_sub_one 16 i
    have s15 : (15 : UInt32).toNat % 32 = 15 := rfl
    have s31 : (31 : UInt32).toNat % 32 = 31 := rfl
    rw [hmask, s15, s31]
    by_cases hi16 : i < 16
    · have h31 : ((1 : UInt32).toNat <<< 31 % 2 ^ 32).testBit (15 + i) = false := by
        rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
        have : ¬ (31 ≤ 15 + i) := by omega
        simp [this]
      have hbase0 : (0x7fff : UInt32).toNat.testBit (15 + i) = false := by
        change (2 ^ 15 - 1 : Nat).testBit (15 + i) = false
        rw [Nat.testBit_two_pow_sub_one]
        have : ¬ (15 + i < 15) := by omega
        simp [this]
      have hmBit : (mask.toUInt32.toNat <<< 15 % 2 ^ 32).testBit (15 + i) = mask.toNat.testBit i := by
        rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
        have hlt32 : 15 + i < 32 := by omega
        have hge15 : 15 ≤ 15 + i := by omega
        have hsub15 : 15 + i - 15 = i := by omega
        have hmEq : mask.toUInt32.toNat = mask.toNat := by simp
        simp [hlt32, hge15, hsub15, hmEq]
      rw [h31, hmBit, hbase0]
      simp [hi16]
    · simp only [hi16, decide_false, Bool.and_false]
      exact (testBit_eq_false_of_lt_two_pow mask.toNat_lt (Nat.le_of_not_lt hi16)).symm
  exact ⟨rfl, hszEq, hbit31, hbaseRec, hmaskRec⟩

private theorem decodeBitmaskAddrsAux_length (base mask k : Nat) (acc : List Nat) :
    (decodeBitmaskAddrsAux base mask k acc).length = acc.length + popcountBits mask k := by
  induction k generalizing acc with
  | zero => simp [decodeBitmaskAddrsAux, popcountBits]
  | succ i ih =>
    simp only [decodeBitmaskAddrsAux, popcountBits]
    split
    · rw [ih]; simp; omega
    · rw [ih]; omega

/-- The number of register addresses decoded by `decodeBitmaskAddrs` equals `1 + popcount16 mask`. -/
theorem decodeBitmaskAddrs_length (base : Nat) (mask : UInt16) :
    (decodeBitmaskAddrs base mask.toNat).length = 1 + popcount16 mask := by
  unfold decodeBitmaskAddrs popcount16
  simp only [List.length_cons, decodeBitmaskAddrsAux_length, List.length_nil]
  omega

/-- The first address of `decodeBitmaskAddrs base mask` is always `base * 4`. -/
theorem decodeBitmaskAddrs_head (base mask : Nat) :
    (decodeBitmaskAddrs base mask)[0]? = some (base * 4) := rfl

private theorem mem_decodeBitmaskAddrsAux_iff (base mask k : Nat) (acc : List Nat) (addr : Nat) :
    addr ∈ decodeBitmaskAddrsAux base mask k acc ↔
      addr ∈ acc ∨ ∃ i < k, ((mask >>> i) &&& 1) = 1 ∧ addr = (base + i + 1) * 4 := by
  induction k generalizing acc with
  | zero =>
    simp [decodeBitmaskAddrsAux]
  | succ j ih =>
    simp only [decodeBitmaskAddrsAux]
    split
    · rename_i hbit
      have hbitEq : ((mask >>> j) &&& 1) = 1 := by simpa using hbit
      rw [ih]
      simp only [List.mem_cons]
      constructor
      · rintro ((rfl | hacc) | ⟨i, hi, hb, rfl⟩)
        · right; exact ⟨j, by omega, hbitEq, rfl⟩
        · left; exact hacc
        · right; exact ⟨i, by omega, hb, rfl⟩
      · rintro (hacc | ⟨i, hi, hb, rfl⟩)
        · left; right; exact hacc
        · by_cases hij : i = j
          · subst hij; left; left; rfl
          · right; exact ⟨i, by omega, hb, rfl⟩
    · rename_i hbit
      have hbitNe : ((mask >>> j) &&& 1) ≠ 1 := by simpa using hbit
      rw [ih]
      constructor
      · rintro (hacc | ⟨i, hi, hb, rfl⟩)
        · left; exact hacc
        · right; exact ⟨i, by omega, hb, rfl⟩
      · rintro (hacc | ⟨i, hi, hb, rfl⟩)
        · left; exact hacc
        · by_cases hij : i = j
          · subst hij; exact absurd hb hbitNe
          · right; exact ⟨i, by omega, hb, rfl⟩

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
  | nil =>
    simp [decodeSequentialWrites]
  | cons v rest ih =>
    simp only [List.length_cons, decodeSequentialWrites]
    have h0 : readU32LE bs (recPos + 4 * i) = .ok v := by
      have h := hread 0 (by simp)
      simp only [Nat.add_zero] at h
      exact h
    rw [h0]
    simp only [bind, Except.bind]
    have hrest : ∀ k (hk : k < rest.length), readU32LE bs (recPos + 4 * (i + 1 + k)) = .ok rest[k] := by
      intro k hk
      have h' := hread (k + 1) (by simp; omega)
      have hidx : i + (k + 1) = i + 1 + k := by omega
      rw [hidx] at h'
      simpa using h'
    rw [ih (i + 1) _ hrest]
    congr 1
    apply Array.ext'
    simp only [Array.toList_append, Array.toList_push, List.ofFn_succ]
    simp only [List.append_assoc, List.singleton_append]
    congr 2
    apply List.ext_getElem (by simp)
    intro j h1 h2
    simp only [List.getElem_ofFn, Fin.val_succ, List.getElem_cons_succ]
    have hadd : i + 1 + j = i + (j + 1) := by omega
    simp [hadd]

private theorem decodeBitmaskWrites_spec
    (bs : ByteArray) (recPos recLen : Nat)
    (addrs : List Nat) (vals : List UInt32) (i : Nat) (acc : Array DecodedWrite)
    (hlen : addrs.length = vals.length)
    (hread : ∀ k (hk : k < vals.length), readU32LE bs (recPos + 4 * (i + k)) = .ok vals[k]) :
    decodeBitmaskWrites bs recPos recLen i addrs acc =
      .ok (acc ++ (List.ofFn (n := vals.length) fun j => {
        byteAddr := addrs[j.val]'(by omega)
        value := vals[j.val]
        barSlot := none
        payloadOffset := recPos + 4 * (i + j.val)
        recordLen := recLen
      }).toArray) := by
  induction addrs generalizing vals i acc with
  | nil =>
    cases vals with
    | nil => simp [decodeBitmaskWrites]
    | cons _ _ => simp at hlen
  | cons a restA ih =>
    cases vals with
    | nil => simp at hlen
    | cons v restV =>
      simp only [decodeBitmaskWrites]
      have h0 : readU32LE bs (recPos + 4 * i) = .ok v := by
        have h := hread 0 (by simp)
        simp only [Nat.add_zero] at h
        exact h
      rw [h0]
      simp only [bind, Except.bind]
      have hlen' : restA.length = restV.length := by simp at hlen; omega
      have hrest : ∀ k (hk : k < restV.length), readU32LE bs (recPos + 4 * (i + 1 + k)) = .ok restV[k] := by
        intro k hk
        have h' := hread (k + 1) (by simp; omega)
        have hidx : i + (k + 1) = i + 1 + k := by omega
        rw [hidx] at h'
        simpa using h'
      rw [ih restV (i + 1) _ hlen' hrest]
      congr 1
      apply Array.ext'
      simp only [Array.toList_append, Array.toList_push, List.length_cons,
                 List.ofFn_succ, List.append_assoc, List.singleton_append]
      congr 2
      apply List.ext_getElem (by simp)
      intro j h1 h2
      simp only [List.getElem_ofFn, Fin.val_succ, List.getElem_cons_succ]
      have hadd : i + 1 + j = i + (j + 1) := by omega
      simp [hadd]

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
  obtain ⟨hvalsEq, hsz1, hsz64, hbit31, hbase, hcnt, hslot⟩ :=
    encodeRegRecord_sequential_header base barSlot values hdr vals henc
  subst vals
  dsimp only
  unfold decodeRegRecordAt
  let pre := pushU32LEs (pushU32LE bs hdr) values.toList
  have hpreSz : pre.size = bs.size + 4 + 4 * values.size := by
    simp [pre, pushU32LEs_size, pushU32LE_size]
  have hhdrRead : readU32LE (pre ++ suffix) bs.size = .ok hdr := by
    rw [readU32LE_append_prefix pre suffix bs.size (by omega)]
    rw [readU32LE_pushU32LEs_prefix (pushU32LE bs hdr) values.toList bs.size (by rw [pushU32LE_size]; omega)]
    exact readU32LE_pushU32LE bs hdr
  rw [show readU32LE (pushU32LEs (pushU32LE bs hdr) values.toList ++ suffix) bs.size = .ok hdr from hhdrRead]
  simp only [bind, Except.bind, hbit31, hbase, hcnt, hslot]
  have hnotBm : ((0 : UInt32) == 1) = false := rfl
  simp only [hnotBm, Bool.false_eq_true, ↓reduceIte]
  have hread : ∀ k (hk : k < values.toList.length),
      readU32LE (pre ++ suffix) (bs.size + 4 + 4 * (0 + k)) = .ok values.toList[k] := by
    intro k hk
    have hk' : k < values.size := by simpa using hk
    rw [readU32LE_append_prefix pre suffix (bs.size + 4 + 4 * (0 + k)) (by omega)]
    have hoff : bs.size + 4 + 4 * (0 + k) = (pushU32LE bs hdr).size + 4 * k := by
      rw [pushU32LE_size]; omega
    rw [hoff]
    exact readU32LE_pushU32LEs_at (pushU32LE bs hdr) values.toList k hk
  have hseq := decodeSequentialWrites_spec (pre ++ suffix) (bs.size + 4) base.toNat values.size barSlot
        values.toList 0 acc hread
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
  simpa using h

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
  let pre := pushU32LEs (pushU32LE bs hdr) values.toList
  have hpreSz : pre.size = bs.size + 4 + 4 * values.size := by
    simp [pre, pushU32LEs_size, pushU32LE_size]
  have hhdrRead : readU32LE (pre ++ suffix) bs.size = .ok hdr := by
    rw [readU32LE_append_prefix pre suffix bs.size (by omega)]
    rw [readU32LE_pushU32LEs_prefix (pushU32LE bs hdr) values.toList bs.size (by rw [pushU32LE_size]; omega)]
    exact readU32LE_pushU32LE bs hdr
  rw [show readU32LE (pushU32LEs (pushU32LE bs hdr) values.toList ++ suffix) bs.size = .ok hdr from hhdrRead]
  simp only [bind, Except.bind, hbit31, hbase, hmask, beq_self_eq_true, ↓reduceIte]
  have haddrsLen : (decodeBitmaskAddrs base.toNat mask.toNat).length = values.toList.length := by
    rw [decodeBitmaskAddrs_length base.toNat mask]
    simp [hsz]
  have hread : ∀ k (hk : k < values.toList.length),
      readU32LE (pre ++ suffix) (bs.size + 4 + 4 * (0 + k)) = .ok values.toList[k] := by
    intro k hk
    have hk' : k < values.size := by simpa using hk
    rw [readU32LE_append_prefix pre suffix (bs.size + 4 + 4 * (0 + k)) (by omega)]
    have hoff : bs.size + 4 + 4 * (0 + k) = (pushU32LE bs hdr).size + 4 * k := by
      rw [pushU32LE_size]; omega
    rw [hoff]
    exact readU32LE_pushU32LEs_at (pushU32LE bs hdr) values.toList k hk
  rw [decodeBitmaskWrites_spec (pre ++ suffix) (bs.size + 4)
        (decodeBitmaskAddrs base.toNat mask.toNat).length
        (decodeBitmaskAddrs base.toNat mask.toNat) values.toList 0 acc haddrsLen hread]
  have hlenVal : (decodeBitmaskAddrs base.toNat mask.toNat).length = values.size := by
    simpa using haddrsLen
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

private theorem byteArray_append_empty (a : ByteArray) : a ++ ByteArray.empty = a := by
  cases a with
  | mk da =>
    cases da with
    | mk la =>
      change ByteArray.mk (Array.mk (la ++ [])) = ByteArray.mk (Array.mk la)
      simp

private theorem byteArray_append_assoc (a b c : ByteArray) : (a ++ b) ++ c = a ++ (b ++ c) := by
  cases a with
  | mk da =>
    cases da with
    | mk la =>
      cases b with
      | mk db =>
        cases db with
        | mk lb =>
          cases c with
          | mk dc =>
            cases dc with
            | mk lc =>
              change ByteArray.mk (Array.mk ((la ++ lb) ++ lc)) = ByteArray.mk (Array.mk (la ++ (lb ++ lc)))
              simp [List.append_assoc]

private theorem encodeRecordList_append_split (bs : ByteArray) (recs : List RegRecord)
    (outBs : ByteArray) (ws : List DecodedWrite)
    (h : encodeRecordList bs recs = .ok (outBs, ws)) :
    ∃ tail : ByteArray, outBs = bs ++ tail := by
  induction recs generalizing bs outBs ws with
  | nil =>
    simp only [encodeRecordList, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    exact ⟨ByteArray.empty, (byteArray_append_empty bs).symm⟩
  | cons r rest ih =>
    unfold encodeRecordList at h
    obtain ⟨⟨hdr, vals⟩, henc, h⟩ := except_bind_ok h
    obtain ⟨⟨outBs', restWs⟩, hrest, h⟩ := except_bind_ok h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    obtain ⟨tail2, hout⟩ := ih _ _ _ hrest
    have hpush : ∀ (a : ByteArray) (b : UInt8), ∃ t, a.push b = a ++ t := by
      intro a b
      refine ⟨ByteArray.mk #[b], ?_⟩
      cases a with
      | mk da =>
        cases da with
        | mk la =>
          change ByteArray.mk (Array.push (Array.mk la) b) = ByteArray.mk (Array.mk (la ++ [b]))
          congr 1
          apply Array.ext'
          simp
    have hpush32 : ∀ (a : ByteArray) (v : UInt32), ∃ t, pushU32LE a v = a ++ t := by
      intro a v
      unfold pushU32LE; dsimp only
      obtain ⟨t1, h1⟩ := hpush a _
      obtain ⟨t2, h2⟩ := hpush _ _
      obtain ⟨t3, h3⟩ := hpush _ _
      obtain ⟨t4, h4⟩ := hpush _ _
      refine ⟨t1 ++ (t2 ++ (t3 ++ t4)), ?_⟩
      rw [h4, h3, h2, h1, byteArray_append_assoc, byteArray_append_assoc, byteArray_append_assoc]
    have hpush32s : ∀ (a : ByteArray) (vs : List UInt32), ∃ t, pushU32LEs a vs = a ++ t := by
      intro a vs
      induction vs generalizing a with
      | nil =>
        exact ⟨ByteArray.empty, (byteArray_append_empty a).symm⟩
      | cons v vs' ihv =>
        obtain ⟨t1, h1⟩ := hpush32 a v
        obtain ⟨t2, h2⟩ := ihv (pushU32LE a v)
        refine ⟨t1 ++ t2, ?_⟩
        simp only [pushU32LEs]
        rw [h2, h1, byteArray_append_assoc]
    obtain ⟨tHdr, hHdr⟩ := hpush32 bs hdr
    obtain ⟨tVals, hVals⟩ := hpush32s (pushU32LE bs hdr) vals.toList
    refine ⟨tHdr ++ (tVals ++ tail2), ?_⟩
    rw [hout, hVals, hHdr, byteArray_append_assoc, byteArray_append_assoc]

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
    obtain ⟨⟨hdr, vals⟩, hr, henc⟩ := except_bind_ok henc
    obtain ⟨⟨outBs', restWs⟩, hrest, henc⟩ := except_bind_ok henc
    simp only [Except.ok.injEq, Prod.mk.injEq] at henc
    rcases henc with ⟨rfl, rfl⟩
    let bs' := pushU32LEs (pushU32LE bs hdr) vals.toList
    obtain ⟨tailRest, houtEq⟩ := encodeRecordList_append_split bs' rest outBs' restWs hrest
    have hrecLenPos : 1 ≤ vals.size := by
      cases r with
      | sequential base barSlot values =>
        obtain ⟨hveq, h1, _⟩ := encodeRegRecord_sequential_header base barSlot values hdr vals hr
        rw [hveq]; exact h1
      | bitmask base mask values =>
        obtain ⟨hveq, hsz, _⟩ := encodeRegRecord_bitmask_header base mask values hdr vals hr
        rw [hveq, hsz]; omega
    have hbs'Sz : bs'.size = bs.size + 4 + 4 * vals.size := by
      simp [bs', pushU32LEs_size, pushU32LE_size]
    have houtSz : outBs'.size = bs'.size + tailRest.size := by
      rw [houtEq, ByteArray.size_append]
    have hlt : bs.size < outBs'.size := by omega
    have hstep : decodeRegRecordAt (outBs' ++ suffix) bs.size acc =
        .ok (acc ++ (expectedRecordWrites bs.size r).toArray, bs'.size) := by
      have happAssoc : outBs' ++ suffix = bs' ++ (tailRest ++ suffix) := by
        rw [houtEq, byteArray_append_assoc]
      rw [happAssoc]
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
              byteAddr := (decodeBitmaskAddrs base.toNat mask.toNat)[j.val]'(by omega)
              value := values[j.val]
              barSlot := none
              payloadOffset := bs.size + 4 + 4 * j.val
              recordLen := values.size
            }) = expectedRecordWrites bs.size (.bitmask base mask values) := by
          unfold expectedRecordWrites
          apply List.ext_getElem (by simp)
          intro j hj1 hj2
          simp only [List.getElem_ofFn]
          have hjLt : j < (decodeBitmaskAddrs base.toNat mask.toNat).length := by simp at hj1; omega
          have hgetD : (decodeBitmaskAddrs base.toNat mask.toNat).getD j 0 =
              (decodeBitmaskAddrs base.toNat mask.toNat)[j]'hjLt := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjLt]; rfl
          rw [hgetD]
        rw [hbs'Sz, hveq]
        simpa [bs', hveq, hlistEq] using hbm
    unfold decodeTaskRecords
    simp only [hlt, ↓reduceDIte, hstep]
    have hgt : bs.size < bs'.size := by omega
    simp only [hgt, ↓reduceDIte]
    rw [ih bs' outBs' restWs (acc ++ (expectedRecordWrites bs.size r).toArray) hrest]
    congr 1
    apply Array.ext'
    simp

end Vane.Proofs
