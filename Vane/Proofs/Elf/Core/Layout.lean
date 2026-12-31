module

public import AsmCore.Pure.Align
public import AsmCore.Pure.Bytes
public import Vane.Elf.Common

public section

/-!
# Shared ELF64 Segment 0 Byte-Slice & Rodata Layout Helpers (`Vane.Proofs.Elf.Layout`)

Provides byte-slice (`BytesAt`), little-endian integer readout (`listReadU32LE`/`64`),
`SlotLayoutInv` / `StepLayoutInv` rodata layout specifications (`layoutSlotsRodataAux_spec`,
`layoutStepsRodataAux_spec`), and `CopyOpsSeparated` invariants reused by `ServerLayout`,
`ServerLoader`, `ServerRodata`, and `ServerExecLoops`.
-/

namespace Vane.Proofs.Elf.Layout

open AsmCore.Process
open Vane.Elf

-- ============================================================================
-- 1. Pure ByteArray / BytesAt / Alignment / Little-Endian Lemmas
-- ============================================================================

theorem bv64_add_ofNat (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp

/-- Public alignment helper matching `Vane.Elf.alignUpNat`. -/
def alignUp (n a : Nat) : Nat :=
  if a == 0 then n else ((n + a - 1) / a) * a

/-- Convert a `ByteArray` to `List (BitVec 8)` (matching `Array.toList` byte order). -/
@[expose] def baBytes (ba : ByteArray) : List (BitVec 8) :=
  ba.data.toList.map fun b => BitVec.ofNat 8 b.toNat

/-- 2-byte little-endian `BitVec 8` encoding of `v : Nat`. -/
def u16BytesLE (v : Nat) : List (BitVec 8) :=
  [BitVec.ofNat 8 (v &&& 0xff), BitVec.ofNat 8 ((v >>> 8) &&& 0xff)]

/-- 4-byte little-endian `BitVec 8` encoding of `v : Nat`. -/
@[expose] def u32NatBytesLE (v : Nat) : List (BitVec 8) :=
  [BitVec.ofNat 8 (v &&& 0xff), BitVec.ofNat 8 ((v >>> 8) &&& 0xff),
   BitVec.ofNat 8 ((v >>> 16) &&& 0xff), BitVec.ofNat 8 ((v >>> 24) &&& 0xff)]

/-- 8-byte little-endian `BitVec 8` encoding of `v : Nat`. -/
@[expose] def u64BytesLE (v : Nat) : List (BitVec 8) :=
  [BitVec.ofNat 8 (v &&& 0xff), BitVec.ofNat 8 ((v >>> 8) &&& 0xff),
   BitVec.ofNat 8 ((v >>> 16) &&& 0xff), BitVec.ofNat 8 ((v >>> 24) &&& 0xff),
   BitVec.ofNat 8 ((v >>> 32) &&& 0xff), BitVec.ofNat 8 ((v >>> 40) &&& 0xff),
   BitVec.ofNat 8 ((v >>> 48) &&& 0xff), BitVec.ofNat 8 ((v >>> 56) &&& 0xff)]

/-- `sub` appears contiguously inside `bs` starting at byte offset `off`. -/
@[expose] def BytesAt (bs : List (BitVec 8)) (off : Nat) (sub : List (BitVec 8)) : Prop :=
  ∃ hlen : off + sub.length ≤ bs.length,
    ∀ i (hi : i < sub.length), bs[off + i]'(by omega) = sub[i]'hi

theorem baBytes_length (ba : ByteArray) : (baBytes ba).length = ba.size := by
  unfold baBytes; rw [List.length_map, Array.length_toList, ByteArray.size]

private theorem uint8_bv8_ofNat (n : Nat) :
    BitVec.ofNat 8 n.toUInt8.toNat = BitVec.ofNat 8 n := by
  apply BitVec.eq_of_toNat_eq; simp

theorem baBytes_push (ba : ByteArray) (b : UInt8) :
    baBytes (ba.push b) = baBytes ba ++ [BitVec.ofNat 8 b.toNat] := by
  simp [baBytes, ByteArray.push]

theorem baBytes_append (a b : ByteArray) :
    baBytes (a ++ b) = baBytes a ++ baBytes b := by
  simp only [baBytes]
  have h : (a ++ b).data = a.data ++ b.data := by
    change (ByteArray.append a b).data = a.data ++ b.data
    simp [ByteArray.append]
  rw [h, Array.toList_append, List.map_append]

private theorem baBytes_pushZeroBytes (ba : ByteArray) (n : Nat) :
    baBytes (pushZeroBytes ba n) = baBytes ba ++ List.replicate n 0#8 := by
  induction n generalizing ba with
  | zero => simp [pushZeroBytes]
  | succ k ih =>
    simp only [pushZeroBytes, ih, baBytes_push, List.replicate_succ]
    simp [List.append_assoc]

private theorem pushZeroBytes_size (ba : ByteArray) (n : Nat) :
    (pushZeroBytes ba n).size = ba.size + n := by
  have h := congrArg List.length (baBytes_pushZeroBytes ba n)
  simpa [baBytes_length] using h

private theorem alignUp_eq_alignUpNat (n a : Nat) : alignUp n a = alignUpNat n a := by rfl

theorem alignUp_ge (n a : Nat) : n ≤ alignUp n a := by
  unfold alignUp
  by_cases ha : a = 0
  · simp [ha]
  · have hne : (a == 0) = false := beq_false_of_ne ha
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have ha' : 0 < a := Nat.pos_of_ne_zero ha
    have hmod := Nat.div_add_mod (n + a - 1) a
    have hlt := Nat.mod_lt (n + a - 1) ha'
    have hmul : a * ((n + a - 1) / a) = ((n + a - 1) / a) * a := Nat.mul_comm _ _
    omega

theorem alignUp_mod (n a : Nat) (ha : 0 < a) : alignUp n a % a = 0 := by
  unfold alignUp
  have hne : (a == 0) = false := beq_false_of_ne (by omega)
  simp [hne]

theorem alignUp_pos (n a : Nat) (hn : 0 < n) : 0 < alignUp n a :=
  Nat.lt_of_lt_of_le hn (alignUp_ge n a)

theorem alignUp_pageAlignUp_le (n : Nat) :
    pageAlignUp n ≤ alignUp n PAGE_ALIGN := by
  unfold pageAlignUp AsmCore.Obj.pageSize alignUp PAGE_ALIGN
  have hge := alignUp_ge n 65536
  unfold alignUp at hge
  have hne : (65536 == 0) = false := rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at hge ⊢
  omega

private theorem baBytes_padToAlign (ba : ByteArray) (a : Nat) :
    baBytes (padToAlign ba a) = baBytes ba ++ List.replicate (alignUpNat ba.size a - ba.size) 0#8 :=
  baBytes_pushZeroBytes ba (alignUpNat ba.size a - ba.size)

private theorem padToAlign_size (ba : ByteArray) (a : Nat) :
    (padToAlign ba a).size = alignUpNat ba.size a := by
  unfold padToAlign
  rw [pushZeroBytes_size, ← alignUp_eq_alignUpNat]
  have := alignUp_ge ba.size a
  omega

private theorem baBytes_pushU16LE (ba : ByteArray) (v : Nat) :
    baBytes (pushU16LE ba v) = baBytes ba ++ u16BytesLE v := by
  simp only [pushU16LE, u16BytesLE, baBytes_push, List.append_assoc, List.cons_append,
    List.nil_append, uint8_bv8_ofNat]

private theorem baBytes_pushU32NatLE (ba : ByteArray) (v : Nat) :
    baBytes (pushU32NatLE ba v) = baBytes ba ++ u32NatBytesLE v := by
  simp only [pushU32NatLE, u32NatBytesLE, baBytes_push, List.append_assoc, List.cons_append,
    List.nil_append, uint8_bv8_ofNat]

private theorem baBytes_pushU64LE (ba : ByteArray) (v : Nat) :
    baBytes (pushU64LE ba v) = baBytes ba ++ u64BytesLE v := by
  simp only [pushU64LE, u64BytesLE, baBytes_push, List.append_assoc, List.cons_append,
    List.nil_append, uint8_bv8_ofNat]

private theorem baBytes_pushCString (ba : ByteArray) (s : String) :
    baBytes (pushCString ba s) = baBytes ba ++ baBytes s.toUTF8 ++ [0#8] := by
  simp only [pushCString, baBytes_push, baBytes_append]; rfl

private theorem pushU64LE_size (ba : ByteArray) (v : Nat) : (pushU64LE ba v).size = ba.size + 8 := by
  have h := congrArg List.length (baBytes_pushU64LE ba v)
  simpa [baBytes_length, u64BytesLE] using h

theorem BytesAt.append_left {a b sub : List (BitVec 8)} {off : Nat} (h : BytesAt a off sub) :
    BytesAt (a ++ b) off sub := by
  rcases h with ⟨hlen, hget⟩
  refine ⟨by simp; omega, fun i hi => ?_⟩
  rw [List.getElem_append_left (by omega)]
  exact hget i hi

theorem BytesAt.append_right {a b sub : List (BitVec 8)} {off : Nat} (h : BytesAt b off sub) :
    BytesAt (a ++ b) (a.length + off) sub := by
  rcases h with ⟨hlen, hget⟩
  refine ⟨by simp; omega, fun i hi => ?_⟩
  rw [List.getElem_append_right (by omega)]
  have hsub : a.length + off + i - a.length = off + i := by omega
  simp only [hsub]
  exact hget i hi

theorem BytesAt.self_right (a b : List (BitVec 8)) : BytesAt (a ++ b) a.length b := by
  refine ⟨by simp, fun i hi => ?_⟩
  rw [List.getElem_append_right (by omega)]
  simp

theorem BytesAt.trans {bs mid sub : List (BitVec 8)} {off1 off2 : Nat}
    (h1 : BytesAt bs off1 mid) (h2 : BytesAt mid off2 sub) :
    BytesAt bs (off1 + off2) sub := by
  rcases h1 with ⟨hl1, hg1⟩
  rcases h2 with ⟨hl2, hg2⟩
  refine ⟨by omega, fun i hi => ?_⟩
  have heq1 := hg1 (off2 + i) (by omega)
  have heq2 := hg2 i hi
  grind

theorem BytesAt.prefix_of_ba {b1 b2 : ByteArray} {suf : List (BitVec 8)}
    (h : baBytes b2 = baBytes b1 ++ suf) : BytesAt (baBytes b2) b1.size suf := by
  rw [h, ← baBytes_length b1]; exact BytesAt.self_right _ _

theorem BytesAt.mono_ba {b1 b2 : ByteArray} {suf sub : List (BitVec 8)} {off : Nat}
    (h1 : BytesAt (baBytes b1) off sub) (h2 : baBytes b2 = baBytes b1 ++ suf) :
    BytesAt (baBytes b2) off sub := by
  rw [h2]; exact h1.append_left

private theorem nat_and_ff (v : Nat) : v &&& 0xff = v % 256 := by
  change v &&& (2 ^ 8 - 1) = v % 2 ^ 8
  exact Nat.and_two_pow_sub_one_eq_mod v 8

private theorem bv8_ofNat_and_ff_toNat (v : Nat) : (BitVec.ofNat 8 (v &&& 0xff)).toNat = v % 256 := by
  rw [BitVec.toNat_ofNat, nat_and_ff, Nat.mod_mod]

private theorem nat_or_shift_eq_add {a b k : Nat} (ha : a < 2 ^ k) :
    a ||| (b <<< k) = a + b * 2 ^ k := by
  rw [Nat.shiftLeft_eq]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or]
  by_cases hi : i < k
  · have h1 : (b * 2 ^ k).testBit i = false := by
      rw [Nat.mul_comm, Nat.testBit_two_pow_mul]; simp [show ¬(k ≤ i) by omega]
    have h2 : (a + b * 2 ^ k).testBit i = a.testBit i := by
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ k = 2 ^ (k - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      have hdiv : (a + b * 2 ^ k) / 2 ^ i = a / 2 ^ i + b * 2 ^ (k - i) := by
        rw [hpow, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
      have heven : 2 ∣ 2 ^ (k - i) := by
        have h1' : k - i = (k - i - 1) + 1 := by omega
        rw [h1', Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
      rcases heven with ⟨m, hm⟩
      rw [hdiv, hm, show b * (2 * m) = (b * m) * 2 by rw [Nat.mul_left_comm, Nat.mul_comm 2]]
      have hmod2 : (a / 2 ^ i + b * m * 2) % 2 = (a / 2 ^ i) % 2 := by omega
      simp only [Nat.one_and_eq_mod_two, hmod2]
    simp [h1, h2]
  · have ha0 : a.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
    have h1 : (b * 2 ^ k).testBit i = b.testBit (i - k) := by
      rw [Nat.mul_comm, Nat.testBit_two_pow_mul]; simp [show k ≤ i by omega]
    have h2 : (a + b * 2 ^ k).testBit i = b.testBit (i - k) := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hdiv : (a + b * 2 ^ k) / 2 ^ i = b / 2 ^ (i - k) := by
        have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
        rw [hpow, ← Nat.div_div_eq_div_mul]
        have hstep : (a + b * 2 ^ k) / 2 ^ k = b := by
          rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt ha, Nat.zero_add]
        rw [hstep]
      rw [hdiv, ← Nat.shiftRight_eq_div_pow, ← Nat.testBit]
    simp [ha0, h1, h2]

theorem listGetByte_of_BytesAt {bs : List (BitVec 8)} {off : Nat} {b : BitVec 8}
    (h : BytesAt bs off [b]) : listGetByte bs off = b.toNat := by
  rcases h with ⟨hlen, hget⟩
  unfold listGetByte
  have hlt : off < bs.length := by simp at hlen; omega
  rw [List.head?_drop, List.getElem?_eq_getElem hlt]
  simpa using congrArg BitVec.toNat (hget 0 (by simp))

theorem BytesAt.drop_cons {bs : List (BitVec 8)} {off : Nat} {b : BitVec 8} {rest : List (BitVec 8)}
    (h : BytesAt bs off (b :: rest)) :
    ∃ tail, bs.drop off = b :: tail ∧ BytesAt tail 0 rest := by
  rcases h with ⟨hlen, hget⟩
  have hlt : off < bs.length := by simp at hlen; omega
  have hhd : bs[off]'hlt = b := by
    have h0 := hget 0 (by simp)
    simpa only [Nat.add_zero, List.getElem_cons_zero] using h0
  have hdrop : bs.drop off = bs[off]'hlt :: bs.drop (off + 1) := List.drop_eq_getElem_cons hlt
  refine ⟨bs.drop (off + 1), by rw [hdrop, hhd], ⟨by simp; simp at hlen; omega, fun i hi => ?_⟩⟩
  simp only [Nat.zero_add, List.getElem_drop]
  have heq := hget (i + 1) (by simp; omega)
  grind

theorem listReadU32LE_of_BytesAt {bs : List (BitVec 8)} {off v : Nat} (hv : v < 2 ^ 32)
    (h : BytesAt bs off (u32NatBytesLE v)) : listReadU32LE bs off = v := by
  rcases h.drop_cons with ⟨t1, ht1, h1⟩
  rcases h1.drop_cons with ⟨t2, ht2, h2⟩
  rcases h2.drop_cons with ⟨t3, ht3, h3⟩
  rcases h3.drop_cons with ⟨t4, ht4, _⟩
  simp only [List.drop_zero] at ht2 ht3 ht4; rw [ht4] at ht3; rw [ht3] at ht2; rw [ht2] at ht1
  unfold listReadU32LE; rw [ht1]
  simp only [bv8_ofNat_and_ff_toNat, Nat.shiftRight_eq_div_pow]
  rw [nat_or_shift_eq_add (show v % 256 < 2 ^ 8 by omega),
      nat_or_shift_eq_add (show v % 256 + v / 2 ^ 8 % 256 * 2 ^ 8 < 2 ^ 16 by omega),
      nat_or_shift_eq_add (show v % 256 + v / 2 ^ 8 % 256 * 2 ^ 8 + v / 2 ^ 16 % 256 * 2 ^ 16 < 2 ^ 24 by omega)]
  omega

theorem listReadU64LE_of_BytesAt {bs : List (BitVec 8)} {off v : Nat} (hv : v < 2 ^ 64)
    (h : BytesAt bs off (u64BytesLE v)) : listReadU64LE bs off = v := by
  rcases h.drop_cons with ⟨t1, ht1, h1⟩; rcases h1.drop_cons with ⟨t2, ht2, h2⟩
  rcases h2.drop_cons with ⟨t3, ht3, h3⟩; rcases h3.drop_cons with ⟨t4, ht4, h4⟩
  rcases h4.drop_cons with ⟨t5, ht5, h5⟩; rcases h5.drop_cons with ⟨t6, ht6, h6⟩
  rcases h6.drop_cons with ⟨t7, ht7, h7⟩; rcases h7.drop_cons with ⟨t8, ht8, _⟩
  simp only [List.drop_zero] at ht2 ht3 ht4 ht5 ht6 ht7 ht8
  rw [ht8] at ht7; rw [ht7] at ht6; rw [ht6] at ht5; rw [ht5] at ht4
  rw [ht4] at ht3; rw [ht3] at ht2; rw [ht2] at ht1
  unfold listReadU64LE; rw [ht1]
  simp only [bv8_ofNat_and_ff_toNat, Nat.shiftRight_eq_div_pow]
  rw [nat_or_shift_eq_add (show v % 256 < 2 ^ 8 by omega),
      nat_or_shift_eq_add (show v % 256 + v / 2 ^ 8 % 256 * 2 ^ 8 < 2 ^ 16 by omega),
      nat_or_shift_eq_add (show v % 256 + v / 2 ^ 8 % 256 * 2 ^ 8 + v / 2 ^ 16 % 256 * 2 ^ 16 < 2 ^ 24 by omega),
      nat_or_shift_eq_add (show v % 256 + v / 2 ^ 8 % 256 * 2 ^ 8 + v / 2 ^ 16 % 256 * 2 ^ 16 + v / 2 ^ 24 % 256 * 2 ^ 24 < 2 ^ 32 by omega),
      nat_or_shift_eq_add (show v % 256 + v / 2 ^ 8 % 256 * 2 ^ 8 + v / 2 ^ 16 % 256 * 2 ^ 16 + v / 2 ^ 24 % 256 * 2 ^ 24 + v / 2 ^ 32 % 256 * 2 ^ 32 < 2 ^ 40 by omega),
      nat_or_shift_eq_add (show v % 256 + v / 2 ^ 8 % 256 * 2 ^ 8 + v / 2 ^ 16 % 256 * 2 ^ 16 + v / 2 ^ 24 % 256 * 2 ^ 24 + v / 2 ^ 32 % 256 * 2 ^ 32 + v / 2 ^ 40 % 256 * 2 ^ 40 < 2 ^ 48 by omega),
      nat_or_shift_eq_add (show v % 256 + v / 2 ^ 8 % 256 * 2 ^ 8 + v / 2 ^ 16 % 256 * 2 ^ 16 + v / 2 ^ 24 % 256 * 2 ^ 24 + v / 2 ^ 32 % 256 * 2 ^ 32 + v / 2 ^ 40 % 256 * 2 ^ 40 + v / 2 ^ 48 % 256 * 2 ^ 48 < 2 ^ 56 by omega)]
  omega

-- ============================================================================
-- 2. Public Layout Witness & Exact Segment 0 Serialization Correspondence
-- ============================================================================

structure ElfBufSpec where
  inRodata : Bool
  offset : Nat
  size : Nat

structure ElfCopyOp where
  dstBssOff : Nat
  srcBssOff : Nat
  byteLen : Nat

structure ElfSlotLayout where
  hwxOff : Nat
  hwxSize : Nat
  genOff : Nat
  genSize : Nat
  opOff : Nat
  opSize : Nat
  procOff : Nat
  procSize : Nat
  tpropOff : Nat
  tpropSize : Nat
  secTableOff : Nat

structure ElfStepLayout where
  slotIdx : Nat
  bufTableOff : Nat
  bufCount : Nat
  copyTableOff : Nat
  copyCount : Nat
  bufs : List ElfBufSpec
  copies : List ElfCopyOp

def elfHeaderBytes : List (BitVec 8) :=
  [0x7f#8, 0x45#8, 0x4c#8, 0x46#8, 2#8, 1#8, 1#8] ++ List.replicate 9 0#8 ++
  u16BytesLE 2 ++ u16BytesLE 183 ++ u32NatBytesLE 1 ++
  u64BytesLE ENTRY_VADDR ++ u64BytesLE 64 ++ u64BytesLE 0 ++ u32NatBytesLE 0 ++
  u16BytesLE 64 ++ u16BytesLE 56 ++ u16BytesLE 2 ++ u16BytesLE 0 ++ u16BytesLE 0 ++ u16BytesLE 0

def phdrBytes (flags pOffset pVaddr pFilesz pMemsz : Nat) : List (BitVec 8) :=
  u32NatBytesLE 1 ++ u32NatBytesLE flags ++ u64BytesLE pOffset ++ u64BytesLE pVaddr ++
  u64BytesLE pVaddr ++ u64BytesLE pFilesz ++ u64BytesLE pMemsz ++ u64BytesLE PAGE_ALIGN

@[expose] def h16SectionBytes (kind size dataVaddr : Nat) : List (BitVec 8) :=
  u32NatBytesLE kind ++ u32NatBytesLE size ++ u64BytesLE dataVaddr

@[expose] def slotTableEntryBytes (lay : ElfSlotLayout) : List (BitVec 8) :=
  u64BytesLE (SEG0_VADDR + lay.hwxOff) ++ u64BytesLE lay.hwxSize ++
  u64BytesLE (SEG0_VADDR + lay.secTableOff) ++ u64BytesLE 0

def bufSpecEntryBytes (seg1Vaddr : Nat) (b : ElfBufSpec) : List (BitVec 8) :=
  u64BytesLE (if b.inRodata then SEG0_VADDR + b.offset else seg1Vaddr + b.offset) ++ u64BytesLE b.size

def copyOpEntryBytes (seg1Vaddr : Nat) (cp : ElfCopyOp) : List (BitVec 8) :=
  u64BytesLE (seg1Vaddr + cp.dstBssOff) ++ u64BytesLE (seg1Vaddr + cp.srcBssOff) ++
  u64BytesLE cp.byteLen ++ u64BytesLE 0

def stepTableEntryBytes (lay : ElfStepLayout) : List (BitVec 8) :=
  u64BytesLE lay.slotIdx ++ u64BytesLE (SEG0_VADDR + lay.bufTableOff) ++ u64BytesLE lay.bufCount ++
  u64BytesLE (if lay.copyCount == 0 then 0 else SEG0_VADDR + lay.copyTableOff) ++
  u64BytesLE lay.copyCount ++ u64BytesLE 0

private def toElfBufSpec (b : BufSpec) : ElfBufSpec := ⟨b.inRodata, b.offset, b.size⟩
private def toElfCopyOp (c : CopyOpSpec) : ElfCopyOp := ⟨c.dstBssOff, c.srcBssOff, c.byteLen⟩
private def toElfSlotLayout (s : SlotRodataLayout) : ElfSlotLayout :=
  ⟨s.hwxOff, s.hwxSize, s.genOff, s.genSize, s.opOff, s.opSize,
   s.procOff, s.procSize, s.tpropOff, s.tpropSize, s.secTableOff⟩
private def toElfStepLayout (s : StepRodataLayout) : ElfStepLayout :=
  ⟨s.slotIdx, s.bufTableOff, s.bufCount, s.copyTableOff, s.copyCount,
   s.bufs.map toElfBufSpec, s.copies.map toElfCopyOp⟩

private theorem baBytes_emitElfHeader (buf : ByteArray) :
    baBytes (emitElfHeader buf) = baBytes buf ++ elfHeaderBytes := by
  unfold emitElfHeader elfHeaderBytes
  simp only [baBytes_push, baBytes_pushZeroBytes, baBytes_pushU16LE, baBytes_pushU32NatLE,
             baBytes_pushU64LE, List.append_assoc]; rfl

private theorem baBytes_emitPhdr (buf : ByteArray) (flags pOffset pVaddr pFilesz pMemsz : Nat) :
    baBytes (emitPhdr buf flags pOffset pVaddr pFilesz pMemsz) =
      baBytes buf ++ phdrBytes flags pOffset pVaddr pFilesz pMemsz := by
  unfold emitPhdr phdrBytes
  simp only [baBytes_pushU32NatLE, baBytes_pushU64LE, List.append_assoc]

private theorem baBytes_emitH16Section (buf : ByteArray) (kind size dataVaddr : Nat) :
    baBytes (emitH16Section buf kind size dataVaddr) =
      baBytes buf ++ h16SectionBytes kind size dataVaddr := by
  unfold emitH16Section h16SectionBytes
  simp only [baBytes_pushU32NatLE, baBytes_pushU64LE, List.append_assoc]

private theorem emitH16Section_size (buf : ByteArray) (kind size dataVaddr : Nat) :
    (emitH16Section buf kind size dataVaddr).size = buf.size + 16 := by
  have h := congrArg List.length (baBytes_emitH16Section buf kind size dataVaddr)
  simpa [baBytes_length, h16SectionBytes, u32NatBytesLE, u64BytesLE] using h

private theorem baBytes_emitSlotTableAux (buf : ByteArray) (lays : List SlotRodataLayout) :
    baBytes (emitSlotTableAux buf lays) =
      baBytes buf ++ lays.flatMap (fun l => slotTableEntryBytes (toElfSlotLayout l)) := by
  induction lays generalizing buf with
  | nil => simp [emitSlotTableAux]
  | cons l rest ih =>
    simp only [emitSlotTableAux, List.flatMap_cons, ih, baBytes_pushU64LE,
      slotTableEntryBytes, toElfSlotLayout, List.append_assoc]

private theorem baBytes_emitBufSpecsAux (buf : ByteArray) (seg1Vaddr : Nat) (bs : List BufSpec) :
    baBytes (emitBufSpecsAux buf seg1Vaddr bs) =
      baBytes buf ++ bs.flatMap (fun b => bufSpecEntryBytes seg1Vaddr (toElfBufSpec b)) := by
  induction bs generalizing buf with
  | nil => simp [emitBufSpecsAux]
  | cons b rest ih =>
    simp only [emitBufSpecsAux, List.flatMap_cons, ih, baBytes_pushU64LE,
      bufSpecEntryBytes, toElfBufSpec, List.append_assoc]; rfl

private theorem baBytes_emitCopyOpsAux (buf : ByteArray) (seg1Vaddr : Nat) (cps : List CopyOpSpec) :
    baBytes (emitCopyOpsAux buf seg1Vaddr cps) =
      baBytes buf ++ cps.flatMap (fun c => copyOpEntryBytes seg1Vaddr (toElfCopyOp c)) := by
  induction cps generalizing buf with
  | nil => simp [emitCopyOpsAux]
  | cons c rest ih =>
    simp only [emitCopyOpsAux, List.flatMap_cons, ih, baBytes_pushU64LE,
      copyOpEntryBytes, toElfCopyOp, List.append_assoc]

private theorem baBytes_emitStepTableAux (buf : ByteArray) (lays : List StepRodataLayout) :
    baBytes (emitStepTableAux buf lays) =
      baBytes buf ++ lays.flatMap (fun l => stepTableEntryBytes (toElfStepLayout l)) := by
  induction lays generalizing buf with
  | nil => simp [emitStepTableAux]
  | cons l rest ih =>
    simp only [emitStepTableAux, List.flatMap_cons, ih, baBytes_pushU64LE,
      stepTableEntryBytes, toElfStepLayout, List.append_assoc]; rfl

theorem flatMap_fixed_BytesAt {α : Type} (xs : List α) (f : α → List (BitVec 8)) (stride : Nat)
    (hlen : ∀ x ∈ xs, (f x).length = stride) (i : Nat) (hi : i < xs.length) :
    BytesAt (xs.flatMap f) (stride * i) (f (xs[i]'hi)) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero =>
      simp only [List.flatMap_cons, Nat.mul_zero, List.getElem_cons_zero]
      exact (show BytesAt (f x) 0 (f x) from ⟨by simp, fun _ _ => by simp⟩).append_left
    | succ i' =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      have hfx : (f x).length = stride := hlen x (by simp)
      have hrec := ih (fun y hy => hlen y (by simp [hy])) i' (by simpa using hi)
      have h := hrec.append_right (a := f x)
      rw [hfx, show stride + stride * i' = stride * (i' + 1) by rw [Nat.mul_succ]; omega] at h
      exact h

private theorem flatMap_fixed_length {α : Type} (xs : List α) (f : α → List (BitVec 8)) (stride : Nat)
    (hlen : ∀ x ∈ xs, (f x).length = stride) :
    (xs.flatMap f).length = stride * xs.length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      hlen x (by simp), ih (fun y hy => hlen y (by simp [hy])), Nat.mul_succ]
    omega

private def SlotLayoutInv (stageHwx : Array Vane.VerifiedHwx.VerifiedHwx) (idx : Nat)
    (lays : List SlotRodataLayout) (startOff endOff : Nat) : Prop :=
  lays.length = stageHwx.size - idx ∧
  ∀ buf : ByteArray, buf.size = startOff →
    let out := emitSlotBlobsAux buf stageHwx lays idx
    (∃ suf, baBytes out = baBytes buf ++ suf) ∧
    out.size = endOff ∧
    ∀ k (hk : k < lays.length) (hvh : idx + k < stageHwx.size),
      let lay := lays[k]'hk
      let vh := stageHwx[idx + k]'hvh
      lay.hwxSize = vh.hwx.size ∧
      lay.genSize = vh.sections.generic.size ∧
      lay.opSize = vh.sections.operation.size ∧
      lay.procSize = vh.sections.procedure.size ∧
      lay.tpropSize = vh.sections.textProperties.size ∧
      BytesAt (baBytes out) lay.hwxOff (baBytes vh.hwx) ∧
      BytesAt (baBytes out) lay.genOff (baBytes vh.sections.generic) ∧
      BytesAt (baBytes out) lay.opOff (baBytes vh.sections.operation) ∧
      BytesAt (baBytes out) lay.procOff (baBytes vh.sections.procedure) ∧
      BytesAt (baBytes out) lay.tpropOff (baBytes vh.sections.textProperties) ∧
      BytesAt (baBytes out) lay.secTableOff
        (h16SectionBytes 1 lay.genSize (SEG0_VADDR + lay.genOff) ++
         h16SectionBytes 2 lay.opSize (SEG0_VADDR + lay.opOff) ++
         h16SectionBytes 3 lay.procSize (SEG0_VADDR + lay.procOff) ++
         h16SectionBytes 4 lay.tpropSize (SEG0_VADDR + lay.tpropOff))

private def mkSlotLay (vh : Vane.VerifiedHwx.VerifiedHwx) (curOff : Nat) : SlotRodataLayout × Nat :=
  let hwxOff := alignUpNat curOff 64
  let genOff := alignUpNat (hwxOff + vh.hwx.size) 8
  let opOff := alignUpNat (genOff + vh.sections.generic.size) 8
  let procOff := alignUpNat (opOff + vh.sections.operation.size) 8
  let tpropOff := alignUpNat (procOff + vh.sections.procedure.size) 8
  let secTableOff := alignUpNat (tpropOff + vh.sections.textProperties.size) 8
  (⟨hwxOff, vh.hwx.size, genOff, vh.sections.generic.size, opOff, vh.sections.operation.size,
    procOff, vh.sections.procedure.size, tpropOff, vh.sections.textProperties.size, secTableOff⟩,
   secTableOff + 64)

private theorem layoutSlotsRodataAux_acc (stageHwx : Array Vane.VerifiedHwx.VerifiedHwx)
    (idx curOff : Nat) (acc : List SlotRodataLayout) :
    let r := layoutSlotsRodataAux stageHwx idx curOff acc
    let r0 := layoutSlotsRodataAux stageHwx idx curOff []
    r.1 = acc.reverse ++ r0.1 ∧ r.2 = r0.2 := by
  unfold layoutSlotsRodataAux
  split
  · next h =>
    let p := mkSlotLay stageHwx[idx] curOff
    have ih1 := layoutSlotsRodataAux_acc stageHwx (idx + 1) p.2 (p.1 :: acc)
    have ih2 := layoutSlotsRodataAux_acc stageHwx (idx + 1) p.2 [p.1]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.append_assoc] at ih1 ih2
    exact ⟨by change (layoutSlotsRodataAux stageHwx (idx + 1) p.2 (p.1 :: acc)).1 =
                acc.reverse ++ (layoutSlotsRodataAux stageHwx (idx + 1) p.2 [p.1]).1
              rw [ih1.1, ih2.1],
           by change (layoutSlotsRodataAux stageHwx (idx + 1) p.2 (p.1 :: acc)).2 =
                (layoutSlotsRodataAux stageHwx (idx + 1) p.2 [p.1]).2
              rw [ih1.2, ih2.2]⟩
  · simp
termination_by stageHwx.size - idx

private theorem layoutSlotsRodataAux_spec (stageHwx : Array Vane.VerifiedHwx.VerifiedHwx)
    (idx curOff : Nat) :
    let r := layoutSlotsRodataAux stageHwx idx curOff []
    SlotLayoutInv stageHwx idx r.1 curOff r.2 := by
  unfold layoutSlotsRodataAux
  split
  · next h =>
    let vh := stageHwx[idx]
    let p := mkSlotLay vh curOff
    let lay := p.1
    let nextOff := p.2
    change SlotLayoutInv stageHwx idx (layoutSlotsRodataAux stageHwx (idx + 1) nextOff [lay]).1 curOff
      (layoutSlotsRodataAux stageHwx (idx + 1) nextOff [lay]).2
    have hacc := layoutSlotsRodataAux_acc stageHwx (idx + 1) nextOff [lay]
    have hrec := layoutSlotsRodataAux_spec stageHwx (idx + 1) nextOff
    let r0 := layoutSlotsRodataAux stageHwx (idx + 1) nextOff []
    have hr1 : (layoutSlotsRodataAux stageHwx (idx + 1) nextOff [lay]).1 = lay :: r0.1 := by
      simpa [r0] using hacc.1
    have hr2 : (layoutSlotsRodataAux stageHwx (idx + 1) nextOff [lay]).2 = r0.2 := hacc.2
    rw [hr1, hr2]
    refine ⟨by simp [r0, hrec.1]; omega, fun buf hsz => ?_⟩
    have hget : stageHwx[idx]? = some vh := Array.getElem?_eq_getElem h
    simp only [emitSlotBlobsAux, hget]
    let b1 := padToAlign buf 64; let b2 := b1 ++ vh.hwx
    let b3 := padToAlign b2 8; let b4 := b3 ++ vh.sections.generic
    let b5 := padToAlign b4 8; let b6 := b5 ++ vh.sections.operation
    let b7 := padToAlign b6 8; let b8 := b7 ++ vh.sections.procedure
    let b9 := padToAlign b8 8; let b10 := b9 ++ vh.sections.textProperties
    let b11 := padToAlign b10 8
    let b12 := emitH16Section (emitH16Section (emitH16Section (emitH16Section b11
      1 lay.genSize (SEG0_VADDR + lay.genOff)) 2 lay.opSize (SEG0_VADDR + lay.opOff))
      3 lay.procSize (SEG0_VADDR + lay.procOff)) 4 lay.tpropSize (SEG0_VADDR + lay.tpropOff)
    have hs1 : b1.size = lay.hwxOff := by simp [b1, padToAlign_size, hsz, lay, p, mkSlotLay]
    have hs2 : b2.size = lay.hwxOff + vh.hwx.size := by simp [b2, ByteArray.size_append, hs1]
    have hs3 : b3.size = lay.genOff := by simp [b3, padToAlign_size, hs2, lay, p, mkSlotLay]
    have hs4 : b4.size = lay.genOff + vh.sections.generic.size := by simp [b4, ByteArray.size_append, hs3]
    have hs5 : b5.size = lay.opOff := by simp [b5, padToAlign_size, hs4, lay, p, mkSlotLay]
    have hs6 : b6.size = lay.opOff + vh.sections.operation.size := by simp [b6, ByteArray.size_append, hs5]
    have hs7 : b7.size = lay.procOff := by simp [b7, padToAlign_size, hs6, lay, p, mkSlotLay]
    have hs8 : b8.size = lay.procOff + vh.sections.procedure.size := by simp [b8, ByteArray.size_append, hs7]
    have hs9 : b9.size = lay.tpropOff := by simp [b9, padToAlign_size, hs8, lay, p, mkSlotLay]
    have hs10 : b10.size = lay.tpropOff + vh.sections.textProperties.size := by simp [b10, ByteArray.size_append, hs9]
    have hs11 : b11.size = lay.secTableOff := by simp [b11, padToAlign_size, hs10, lay, p, mkSlotLay]
    have hs12 : b12.size = nextOff := by
      have h12 : b12.size = b11.size + 16 + 16 + 16 + 16 := by simp [b12, emitH16Section_size]
      have hnxt : nextOff = lay.secTableOff + 64 := rfl; omega
    rcases hrec.2 b12 hs12 with ⟨⟨sufRest, hsufRest⟩, houtSz, hrestAt⟩
    have hs0 : ∃ s, baBytes b12 = baBytes buf ++ s := ⟨_, by simp only [b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, baBytes_padToAlign, baBytes_append, baBytes_emitH16Section, List.append_assoc]; rfl⟩
    have hs2b : ∃ s, baBytes b12 = baBytes b2 ++ s := ⟨_, by simp only [b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, baBytes_padToAlign, baBytes_append, baBytes_emitH16Section, List.append_assoc]; rfl⟩
    have hs4b : ∃ s, baBytes b12 = baBytes b4 ++ s := ⟨_, by simp only [b12, b11, b10, b9, b8, b7, b6, b5, baBytes_padToAlign, baBytes_append, baBytes_emitH16Section, List.append_assoc]; rfl⟩
    have hs6b : ∃ s, baBytes b12 = baBytes b6 ++ s := ⟨_, by simp only [b12, b11, b10, b9, b8, b7, baBytes_padToAlign, baBytes_append, baBytes_emitH16Section, List.append_assoc]; rfl⟩
    have hs8b : ∃ s, baBytes b12 = baBytes b8 ++ s := ⟨_, by simp only [b12, b11, b10, b9, baBytes_padToAlign, baBytes_append, baBytes_emitH16Section, List.append_assoc]; rfl⟩
    have hs10b : ∃ s, baBytes b12 = baBytes b10 ++ s := ⟨_, by simp only [b12, b11, baBytes_padToAlign, baBytes_emitH16Section, List.append_assoc]; rfl⟩
    have h12_11 : baBytes b12 = baBytes b11 ++
        (h16SectionBytes 1 lay.genSize (SEG0_VADDR + lay.genOff) ++ h16SectionBytes 2 lay.opSize (SEG0_VADDR + lay.opOff) ++
         h16SectionBytes 3 lay.procSize (SEG0_VADDR + lay.procOff) ++ h16SectionBytes 4 lay.tpropSize (SEG0_VADDR + lay.tpropOff)) := by
      simp only [b12, baBytes_emitH16Section, List.append_assoc]
    rcases hs0 with ⟨s0, hs0⟩
    refine ⟨⟨s0 ++ sufRest, by rw [hsufRest, hs0, List.append_assoc]⟩, houtSz, fun k hk hvh => ?_⟩
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero, Nat.add_zero]
      rcases hs2b with ⟨s2, hs2b⟩; rcases hs4b with ⟨s4, hs4b⟩; rcases hs6b with ⟨s6, hs6b⟩
      rcases hs8b with ⟨s8, hs8b⟩; rcases hs10b with ⟨s10, hs10b⟩
      refine ⟨rfl, rfl, rfl, rfl, rfl,
        (BytesAt.mono_ba (by rw [← hs1]; exact BytesAt.prefix_of_ba (baBytes_append b1 vh.hwx)) hs2b).mono_ba hsufRest,
        (BytesAt.mono_ba (by rw [← hs3]; exact BytesAt.prefix_of_ba (baBytes_append b3 vh.sections.generic)) hs4b).mono_ba hsufRest,
        (BytesAt.mono_ba (by rw [← hs5]; exact BytesAt.prefix_of_ba (baBytes_append b5 vh.sections.operation)) hs6b).mono_ba hsufRest,
        (BytesAt.mono_ba (by rw [← hs7]; exact BytesAt.prefix_of_ba (baBytes_append b7 vh.sections.procedure)) hs8b).mono_ba hsufRest,
        (BytesAt.mono_ba (by rw [← hs9]; exact BytesAt.prefix_of_ba (baBytes_append b9 vh.sections.textProperties)) hs10b).mono_ba hsufRest,
        BytesAt.mono_ba (by rw [← hs11]; exact BytesAt.prefix_of_ba h12_11) hsufRest⟩
    | succ k' =>
      simp only [List.getElem_cons_succ]
      have hsub := hrestAt k' (by simpa using hk) (by omega)
      grind
  · next h =>
    dsimp only []
    refine ⟨by simp; omega, fun buf hsz => ?_⟩
    simp only [List.reverse_nil, emitSlotBlobsAux]
    exact ⟨⟨[], by simp⟩, hsz, fun k hk _ => by simp at hk⟩
termination_by stageHwx.size - idx

private def mkStepLay (st : StepSpec) (curOff : Nat) : StepRodataLayout × Nat :=
  let bufTableOff := alignUpNat curOff 8
  let afterBufs := bufTableOff + st.bufs.length * 16
  let (copyTableOff, nextOff) :=
    if st.copies.isEmpty then (0, afterBufs)
    else let co := alignUpNat afterBufs 8; (co, co + st.copies.length * 32)
  (⟨st.slotIdx, bufTableOff, st.bufs.length, copyTableOff, st.copies.length, st.bufs, st.copies⟩, nextOff)

private theorem layoutStepsRodataAux_acc (steps : List StepSpec) (curOff : Nat)
    (acc : List StepRodataLayout) :
    let r := layoutStepsRodataAux steps curOff acc
    let r0 := layoutStepsRodataAux steps curOff []
    r.1 = acc.reverse ++ r0.1 ∧ r.2 = r0.2 := by
  induction steps generalizing curOff acc with
  | nil => simp [layoutStepsRodataAux]
  | cons st rest ih =>
    let p := mkStepLay st curOff
    have h1 := ih p.2 (p.1 :: acc)
    have h2 := ih p.2 [p.1]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.append_assoc] at h1 h2
    exact ⟨by change (layoutStepsRodataAux rest p.2 (p.1 :: acc)).1 =
                acc.reverse ++ (layoutStepsRodataAux rest p.2 [p.1]).1
              rw [h1.1, h2.1],
           by change (layoutStepsRodataAux rest p.2 (p.1 :: acc)).2 =
                (layoutStepsRodataAux rest p.2 [p.1]).2
              rw [h1.2, h2.2]⟩

private def StepLayoutInv (seg1Vaddr : Nat) (lays : List StepRodataLayout) (startOff endOff : Nat) : Prop :=
  ∀ buf : ByteArray, buf.size = startOff →
    let out := emitStepPayloadsAux buf seg1Vaddr lays
    (∃ suf, baBytes out = baBytes buf ++ suf) ∧
    out.size = endOff ∧
    ∀ k (hk : k < lays.length),
      let lay := lays[k]'hk
      lay.bufCount = lay.bufs.length ∧
      lay.copyCount = lay.copies.length ∧
      (∀ j (hj : j < lay.bufs.length),
        BytesAt (baBytes out) (lay.bufTableOff + 16 * j)
          (bufSpecEntryBytes seg1Vaddr (toElfBufSpec (lay.bufs[j]'hj)))) ∧
      (∀ j (hj : j < lay.copies.length),
        BytesAt (baBytes out) (lay.copyTableOff + 32 * j)
          (copyOpEntryBytes seg1Vaddr (toElfCopyOp (lay.copies[j]'hj))))

private theorem layoutStepsRodataAux_spec (seg1Vaddr : Nat) (steps : List StepSpec) (curOff : Nat) :
    let r := layoutStepsRodataAux steps curOff []
    StepLayoutInv seg1Vaddr r.1 curOff r.2 ∧ r.1.length = steps.length ∧
    r.1.map (fun l => (l.slotIdx, l.bufs, l.copies)) = steps.map (fun s => (s.slotIdx, s.bufs, s.copies)) := by
  induction steps generalizing curOff with
  | nil =>
    refine ⟨fun buf hsz => ?_, rfl, rfl⟩
    simp only [layoutStepsRodataAux, List.reverse_nil, emitStepPayloadsAux]
    exact ⟨⟨[], by simp⟩, hsz, fun k hk => by simp at hk⟩
  | cons st rest ih =>
    let p := mkStepLay st curOff
    let lay := p.1
    let nextOff := p.2
    change StepLayoutInv seg1Vaddr (layoutStepsRodataAux rest nextOff [lay]).1 curOff
        (layoutStepsRodataAux rest nextOff [lay]).2 ∧
      (layoutStepsRodataAux rest nextOff [lay]).1.length = (st :: rest).length ∧
      (layoutStepsRodataAux rest nextOff [lay]).1.map (fun l => (l.slotIdx, l.bufs, l.copies)) =
        (st :: rest).map (fun s => (s.slotIdx, s.bufs, s.copies))
    have hacc := layoutStepsRodataAux_acc rest nextOff [lay]
    rcases ih nextOff with ⟨hrec, hrecLen, hrecMatch⟩
    let r0 := layoutStepsRodataAux rest nextOff []
    have hr1 : (layoutStepsRodataAux rest nextOff [lay]).1 = lay :: r0.1 := by simpa [r0] using hacc.1
    have hr2 : (layoutStepsRodataAux rest nextOff [lay]).2 = r0.2 := hacc.2
    rw [hr1, hr2]
    refine ⟨fun buf hsz => ?_, by simp [r0, hrecLen], by simp [r0, lay, p, mkStepLay, hrecMatch]⟩
    simp only [emitStepPayloadsAux]
    let b1 := padToAlign buf 8
    let b2 := emitBufSpecsAux b1 seg1Vaddr lay.bufs
    let b3 := if lay.copies.isEmpty then b2 else emitCopyOpsAux (padToAlign b2 8) seg1Vaddr lay.copies
    have hs1 : b1.size = lay.bufTableOff := by simp [b1, padToAlign_size, hsz, lay, p, mkStepLay]
    have hbufLen : (lay.bufs.flatMap (fun b => bufSpecEntryBytes seg1Vaddr (toElfBufSpec b))).length =
        16 * lay.bufs.length := flatMap_fixed_length _ _ 16 (fun _ _ => rfl)
    have hs2 : b2.size = lay.bufTableOff + lay.bufs.length * 16 := by
      have h := congrArg List.length (baBytes_emitBufSpecsAux b1 seg1Vaddr lay.bufs)
      simp only [baBytes_length, List.length_append, hbufLen, hs1] at h
      exact (show b2.size = _ from h).trans (by omega)
    have hbufAt2 : ∀ j (hj : j < lay.bufs.length),
        BytesAt (baBytes b2) (lay.bufTableOff + 16 * j)
          (bufSpecEntryBytes seg1Vaddr (toElfBufSpec (lay.bufs[j]'hj))) := by
      intro j hj
      have h1 := BytesAt.prefix_of_ba (baBytes_emitBufSpecsAux b1 seg1Vaddr lay.bufs)
      have h2 := flatMap_fixed_BytesAt lay.bufs (fun b => bufSpecEntryBytes seg1Vaddr (toElfBufSpec b))
        16 (fun _ _ => rfl) j hj
      simpa [hs1] using h1.trans h2
    have hb3_props : (∃ s, baBytes b3 = baBytes b2 ++ s) ∧ b3.size = nextOff ∧
        ∀ j (hj : j < lay.copies.length),
          BytesAt (baBytes b3) (lay.copyTableOff + 32 * j)
            (copyOpEntryBytes seg1Vaddr (toElfCopyOp (lay.copies[j]'hj))) := by
      by_cases hemp : lay.copies.isEmpty = true
      · have hnil : lay.copies = [] := List.isEmpty_iff.mp hemp
        have hstemp : st.copies.isEmpty = true := hemp
        refine ⟨⟨[], by simp [b3, hemp]⟩, ?_, fun j hj => by simp [hnil] at hj⟩
        simp [b3, hs2, nextOff, lay, p, mkStepLay, hstemp]
      · have hne : lay.copies.isEmpty = false := Bool.eq_false_iff.mpr hemp
        have hstne : st.copies.isEmpty = false := hne
        have hcpLen : (lay.copies.flatMap (fun c => copyOpEntryBytes seg1Vaddr (toElfCopyOp c))).length =
            32 * lay.copies.length := flatMap_fixed_length _ _ 32 (fun _ _ => rfl)
        have hpadSz : (padToAlign b2 8).size = lay.copyTableOff := by
          simp [padToAlign_size, hs2, lay, p, mkStepLay, hstne]
        have hb3ba : baBytes b3 = baBytes (padToAlign b2 8) ++
            lay.copies.flatMap (fun c => copyOpEntryBytes seg1Vaddr (toElfCopyOp c)) := by
          simp only [b3, hne, Bool.false_eq_true, ↓reduceIte, baBytes_emitCopyOpsAux]
        refine ⟨⟨_, by rw [hb3ba, baBytes_padToAlign, List.append_assoc]⟩, ?_, fun j hj => ?_⟩
        · have h := congrArg List.length hb3ba
          simp only [baBytes_length, List.length_append, hcpLen, hpadSz] at h
          have hnxt : nextOff = lay.copyTableOff + lay.copies.length * 32 := by
            simp [nextOff, lay, p, mkStepLay, hstne]
          omega
        · have h1 := BytesAt.prefix_of_ba hb3ba
          have h2 := flatMap_fixed_BytesAt lay.copies (fun c => copyOpEntryBytes seg1Vaddr (toElfCopyOp c))
            32 (fun _ _ => rfl) j hj
          simpa [hpadSz] using h1.trans h2
    rcases hb3_props with ⟨⟨s23, hs23⟩, hs3, hcpAt3⟩
    rcases hrec b3 hs3 with ⟨⟨sufRest, hsufRest⟩, houtSz, hrestAt⟩
    have hb2_from_buf : ∃ s, baBytes b2 = baBytes buf ++ s :=
      ⟨_, by simp only [b2, b1, baBytes_emitBufSpecsAux, baBytes_padToAlign, List.append_assoc]; rfl⟩
    rcases hb2_from_buf with ⟨s02, hs02⟩
    refine ⟨⟨s02 ++ (s23 ++ sufRest), by rw [hsufRest, hs23, hs02, List.append_assoc, List.append_assoc]⟩,
      houtSz, fun k hk => ?_⟩
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero]
      exact ⟨rfl, rfl,
        fun j hj => ((hbufAt2 j hj).mono_ba hs23).mono_ba hsufRest,
        fun j hj => (hcpAt3 j hj).mono_ba hsufRest⟩
    | succ k' => exact hrestAt k' (by simpa using hk)

private theorem except_ite_ok {α : Type} {p : Prop} [Decidable p] {e : String} {k : Except String α} {x : α}
    (h : (if p then Except.error e else k) = .ok x) : ¬ p ∧ k = .ok x := by
  by_cases hp : p
  · simp [hp] at h
  · simp [hp] at h; exact ⟨hp, h⟩

private theorem except_bind_ok {α β : Type} {m : Except String α} {f : α → Except String β} {y : β}
    (h : (m >>= f) = .ok y) : ∃ x, m = .ok x ∧ f x = .ok y := by
  cases m with
  | error e => simp [bind, Except.bind] at h
  | ok x => exact ⟨x, rfl, h⟩

theorem bytesAt_u64_chunk {bs : List (BitVec 8)} {off : Nat} {xs : List Nat}
    (hba : BytesAt bs off (xs.flatMap u64BytesLE)) {k : Nat} (hk : k < xs.length) :
    BytesAt bs (off + 8 * k) (u64BytesLE (xs[k]'hk)) := by
  induction xs generalizing off k with
  | nil => simp at hk
  | cons x rest ih =>
    cases k with
    | zero =>
      simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero]
      have hlen : (u64BytesLE x).length = 8 := rfl
      refine ⟨by have := hba.1; simp [List.flatMap_cons, hlen] at this ⊢; omega, fun i hi => ?_⟩
      have h := hba.2 i (by simp [List.flatMap_cons, hlen] at hi ⊢; omega)
      simpa only [List.flatMap_cons, List.getElem_append_left hi] using h
    | succ k' =>
      have hlen : (u64BytesLE x).length = 8 := rfl
      have hrest : BytesAt bs (off + 8) (rest.flatMap u64BytesLE) := by
        refine ⟨by have := hba.1; simp [List.flatMap_cons, hlen] at this ⊢; omega, fun i hi => ?_⟩
        have h := hba.2 (8 + i) (by simp [List.flatMap_cons, hlen] at hi ⊢; omega)
        simp only [← Nat.add_assoc, List.flatMap_cons] at h
        rw [List.getElem_append_right (by omega)] at h
        simpa [hlen] using h
      have h := ih hrest (by simpa using hk)
      simpa only [show off + 8 + 8 * k' = off + 8 * (k' + 1) by omega, List.getElem_cons_succ] using h

/-- Well-formedness of a list of `.bss`-to-`.bss` copy ops separated by threshold `dstMin`:
    every source lies below `dstMin`, every destination lies in `[dstMin, seg1MemSz)`,
    every `byteLen` is a multiple of 8, and destination ranges are pairwise disjoint. -/
def CopyOpsSeparated (seg1MemSz dstMin : Nat) : List ElfCopyOp → Prop
  | [] => True
  | cp :: rest =>
    cp.byteLen % 8 = 0 ∧
    cp.srcBssOff + cp.byteLen ≤ dstMin ∧
    dstMin ≤ cp.dstBssOff ∧
    cp.dstBssOff + cp.byteLen ≤ seg1MemSz ∧
    (∀ cp' ∈ rest, cp.dstBssOff + cp.byteLen ≤ cp'.dstBssOff ∨ cp'.dstBssOff + cp'.byteLen ≤ cp.dstBssOff) ∧
    CopyOpsSeparated seg1MemSz dstMin rest

theorem CopyOpsSeparated.src_le {seg1MemSz dstMin : Nat} {ops : List ElfCopyOp}
    (h : CopyOpsSeparated seg1MemSz dstMin ops) {c : ElfCopyOp} (hc : c ∈ ops) :
    c.srcBssOff + c.byteLen ≤ dstMin := by
  induction ops with
  | nil => cases hc
  | cons x xs ih =>
    rcases h with ⟨_, hxs, _, _, _, hxr⟩
    rcases List.mem_cons.mp hc with rfl | hx'
    · exact hxs
    · exact ih hxr hx'

theorem copyOpsSeparated_append {seg1MemSz dstMin : Nat} {a b : List ElfCopyOp}
    (ha : CopyOpsSeparated seg1MemSz dstMin a) (hb : CopyOpsSeparated seg1MemSz dstMin b)
    (hdisj : ∀ x ∈ a, ∀ y ∈ b, x.dstBssOff + x.byteLen ≤ y.dstBssOff ∨ y.dstBssOff + y.byteLen ≤ x.dstBssOff) :
    CopyOpsSeparated seg1MemSz dstMin (a ++ b) := by
  induction a with
  | nil => exact hb
  | cons x xs ih =>
    rcases ha with ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, h2, h3, h4, ?_, ih h6 (fun u hu => hdisj u (List.mem_cons_of_mem _ hu))⟩
    intro y hy
    rcases List.mem_append.mp hy with hy1 | hy2
    · exact h5 y hy1
    · exact hdisj x List.mem_cons_self y hy2

theorem copyOpsSeparated_reverse {seg1MemSz dstMin : Nat} {a : List ElfCopyOp}
    (ha : CopyOpsSeparated seg1MemSz dstMin a) :
    CopyOpsSeparated seg1MemSz dstMin a.reverse := by
  induction a with
  | nil => trivial
  | cons x xs ih =>
    rcases ha with ⟨h1, h2, h3, h4, h5, h6⟩
    rw [List.reverse_cons]
    refine copyOpsSeparated_append (ih h6) ⟨h1, h2, h3, h4, (fun _ h => by cases h), trivial⟩ ?_
    intro u hu y hy
    rcases List.mem_singleton.mp hy with rfl
    rcases h5 u (List.mem_reverse.mp hu) with hl | hr
    · exact Or.inr hl
    · exact Or.inl hr

end Vane.Proofs.Elf.Layout
