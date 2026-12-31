module

public import Vane.Proofs.Elf.Core.LeafMem
public import Vane.Spec.VaneServer
import Vane.Proofs.Elf.Core.VaneSep.Hoare
import Vane.Proofs.Elf.Core.StepRules
import Vane.Proofs.Elf.Core.OnnxFramingComb

public section

/-!
# Pure-Vane `VaneSep` Struct & Packet Packing Lemmas (`Vane.Proofs.Elf.Core.VaneSep.StructPack`)

One-shot pure-Vane struct- and packet-packing theorems backed by `VaneSep`'s
`vaneSep_packFields` (zero `ProofLib.*` imports, zero manual `read8` write-frame
cascades): `packResp20_mem`, `packResp24_mem`, `packH16Section_mem`, `pack4xU32_mem`,
`pack2xU32_out`, `packU64_mem`, `packU32_mem`.
-/

namespace Vane.Proofs.Elf.Core.VaneSep

open AsmCore
open Arm64
open Vane.Spec
open Vane.Spec.Drivers.AneH17
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.Core.LeafMem
open Vane.Proofs.Elf.Core.OnnxFramingComb

private theorem extractLsb'_8_eq {w : Nat} (v : BitVec w) (k : Nat) :
    v.extractLsb' (8 * k) 8 = BitVec.ofNat 8 ((v.toNat >>> (8 * k)) &&& 0xff) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat]
  simp only [hi, decide_true, Bool.true_and, Nat.testBit_and, Nat.testBit_shiftRight]
  have hff : (0xff : Nat).testBit i = true := by
    match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega
  rw [hff, Bool.and_true]; rfl

private theorem leBytes32_eq_encodeU32LE (v : UInt32) : AsmCore.leBytes32 v.toBitVec = encodeU32LE v := by
  have hb := extractLsb'_8_eq v.toBitVec; unfold AsmCore.leBytes32 encodeU32LE
  rw [show (0 : Nat) = 8 * 0 from rfl, hb 0, show (8 : Nat) = 8 * 1 from rfl, hb 1,
      show (16 : Nat) = 8 * 2 from rfl, hb 2, show (24 : Nat) = 8 * 3 from rfl, hb 3]; rfl

private theorem leBytes64_eq_encodeU64LE (v : UInt64) : AsmCore.leBytes64 v.toBitVec = encodeU64LE v := by
  have hb := extractLsb'_8_eq v.toBitVec; unfold AsmCore.leBytes64 encodeU64LE
  rw [show (0 : Nat) = 8 * 0 from rfl, hb 0, show (8 : Nat) = 8 * 1 from rfl, hb 1,
      show (16 : Nat) = 8 * 2 from rfl, hb 2, show (24 : Nat) = 8 * 3 from rfl, hb 3,
      show (32 : Nat) = 8 * 4 from rfl, hb 4, show (40 : Nat) = 8 * 5 from rfl, hb 5,
      show (48 : Nat) = 8 * 6 from rfl, hb 6, show (56 : Nat) = 8 * 7 from rfl, hb 7]; rfl

private theorem readBytes_split_head {m : Arm64.Memory} {addr : BitVec 64} {a b : Nat}
    {xs ys : List (BitVec 8)} (hxs : xs.length = a) (h : m.readBytes addr (a + b) = xs ++ ys) :
    m.readBytes addr a = xs ∧ m.readBytes (addr + BitVec.ofNat 64 a) b = ys := by
  have hadd : ∀ (a : Nat) (addr : BitVec 64), m.readBytes addr (a + b) = m.readBytes addr a ++ m.readBytes (addr + BitVec.ofNat 64 a) b := by
    intro a; induction a with
    | zero => intro addr; simp [Mem.readBytes]
    | succ k ih =>
      intro addr; rw [Nat.succ_add]; simp only [Mem.readBytes, List.cons_append]; congr 1
      rw [ih (addr + 1#64), BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, Nat.add_comm]
  rw [hadd] at h
  exact ⟨by have ht := congrArg (List.take a) h; rwa [List.take_left' (readBytes_len m addr a), List.take_left' hxs] at ht,
         by have hd := congrArg (List.drop a) h; rwa [List.drop_left' (readBytes_len m addr a), List.drop_left' hxs] at hd⟩

private theorem memFramePreserved_applyFieldWritesAt (fs : List VaneFieldWrite) :
    ∀ {m : Arm64.Memory} {base : BitVec 64} {off : Nat},
      m.canWrite (base + BitVec.ofNat 64 off) (fieldWritesBytes fs).length = true →
      MemFramePreserved m (applyFieldWritesAt m base off fs) := by
  induction fs with
  | nil => intro m _ _ _; exact MemFramePreserved.refl m
  | cons f rest ih =>
    intro m base off hw
    have hlen : f.bytesOf.length = f.byteLen := by cases f <;> rfl
    simp only [fieldWritesBytes, List.flatMap_cons, List.length_append, hlen] at hw
    have ⟨hw1, hw2⟩ := canWrite_split_add hw
    have hf1 : MemFramePreserved m (f.apply m (base + BitVec.ofNat 64 off)) := by
      cases f with
      | u16 v =>
        unfold VaneFieldWrite.apply Mem.write16; rw [BitVec.add_zero]
        have ⟨h0, h1⟩ := canWrite_split_add (a := 1) (b := 1) hw1
        have hf0 := memFramePreserved_write8 (v.extractLsb' 0 8) h0
        exact hf0.trans (memFramePreserved_write8 (v.extractLsb' 8 8) (hf0.canWrite h1))
      | u32 v => exact memFramePreserved_write32 v hw1
      | u64 v => exact memFramePreserved_write64 v hw1
      | bytes bs => exact memFramePreserved_writeBytes bs hw1
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hw2
    exact hf1.trans (ih (hf1.canWrite hw2))

private theorem packFields_core {m m' : Arm64.Memory} {base : BitVec 64} {n : Nat}
    {bs : List (BitVec 8)} (fs : List VaneFieldWrite)
    (hApp : applyFieldWritesAt m base 0 fs = m')
    (hLen : (fieldWritesBytes fs).length = n) (hBytes : fieldWritesBytes fs = bs)
    (hn : n ≤ 2 ^ 64) (hcw : m.canWrite base n = true) :
    MemFramePreserved m m' ∧ m'.readBytes base n = bs ∧
    ∀ a : BitVec 64, (∀ j < n, a ≠ base + BitVec.ofNat 64 j) → m'.read8 a = m.read8 a := by
  have ⟨hrd, hout⟩ := vaneSep_packFields m base fs (by omega) (by rwa [hLen])
  have hf := memFramePreserved_applyFieldWritesAt fs (m := m) (base := base) (off := 0) (by simpa [hLen] using hcw)
  rw [hApp] at hf; rw [hApp, hLen, hBytes] at hrd; rw [hApp, hLen] at hout
  exact ⟨hf, hrd, hout⟩

/-- 4-store 20-byte response packet (`u32 tag`, `u32 0`, `u64 reqId`, `u32 val`). -/
theorem packResp20_mem (m : Arm64.Memory) (base : BitVec 64) (tag val : UInt32) (reqId : UInt64)
    (hcw : m.canWrite base 20 = true) :
    let m' := (((m.write32 base tag.toBitVec).write32 (base + 4#64) 0#32).write64
      (base + 8#64) reqId.toBitVec).write32 (base + 16#64) val.toBitVec
    MemFramePreserved m m' ∧
    m'.readBytes base 20 = encodePacketHeader { tag := tag, reqId := reqId } ++ encodeU32LE val ∧
    ∀ a : BitVec 64, (∀ j < 20, a ≠ base + BitVec.ofNat 64 j) → m'.read8 a = m.read8 a :=
  packFields_core [.u32 tag.toBitVec, .u32 0#32, .u64 reqId.toBitVec, .u32 val.toBitVec]
    (by simp only [applyFieldWritesAt, VaneFieldWrite.apply, VaneFieldWrite.byteLen, BitVec.add_zero])
    (by simp [fieldWritesBytes, VaneFieldWrite.bytesOf, AsmCore.leBytes32, AsmCore.leBytes64])
    (by simp only [fieldWritesBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil, VaneFieldWrite.bytesOf,
          leBytes32_eq_encodeU32LE, show (0#32 : BitVec 32) = (0 : UInt32).toBitVec from rfl,
          leBytes64_eq_encodeU64LE, encodePacketHeader, List.append_assoc]) (by omega) hcw

/-- 5-store 24-byte response packet (`u32 tag`, `u32 0`, `u64 reqId`, `u32 v1`, `u32 v2`). -/
theorem packResp24_mem (m : Arm64.Memory) (base : BitVec 64) (tag v1 v2 : UInt32) (reqId : UInt64)
    (hcw : m.canWrite base 24 = true) :
    let m' := ((((m.write32 base tag.toBitVec).write32 (base + 4#64) 0#32).write64
      (base + 8#64) reqId.toBitVec).write32 (base + 16#64) v1.toBitVec).write32 (base + 20#64) v2.toBitVec
    MemFramePreserved m m' ∧
    m'.readBytes base 24 = encodePacketHeader { tag := tag, reqId := reqId } ++ encodeU32LE v1 ++ encodeU32LE v2 ∧
    ∀ a : BitVec 64, (∀ j < 24, a ≠ base + BitVec.ofNat 64 j) → m'.read8 a = m.read8 a :=
  packFields_core [.u32 tag.toBitVec, .u32 0#32, .u64 reqId.toBitVec, .u32 v1.toBitVec, .u32 v2.toBitVec]
    (by simp only [applyFieldWritesAt, VaneFieldWrite.apply, VaneFieldWrite.byteLen, BitVec.add_zero])
    (by simp [fieldWritesBytes, VaneFieldWrite.bytesOf, AsmCore.leBytes32, AsmCore.leBytes64])
    (by simp only [fieldWritesBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil, VaneFieldWrite.bytesOf,
          leBytes32_eq_encodeU32LE, show (0#32 : BitVec 32) = (0 : UInt32).toBitVec from rfl,
          leBytes64_eq_encodeU64LE, encodePacketHeader, List.append_assoc]) (by omega) hcw

/-- 3-store 16-byte `H16Section` descriptor (`u32 kind`, `u32 size`, `u64 dataPtr`). -/
theorem packH16Section_mem (m : Arm64.Memory) (base : BitVec 64) (kind sz : BitVec 32) (ptr : BitVec 64)
    (hcw : m.canWrite base 16 = true) :
    let m' := ((m.write32 base kind).write32 (base + 4#64) sz).write64 (base + 8#64) ptr
    MemFramePreserved m m' ∧ readH16Section m' base = { kind := kind, size := sz, dataPtr := ptr } ∧
    ∀ a : BitVec 64, (∀ j < 16, a ≠ base + BitVec.ofNat 64 j) → m'.read8 a = m.read8 a := by
  obtain ⟨hf, hrd, hout⟩ := packFields_core
    (m' := ((m.write32 base kind).write32 (base + 4#64) sz).write64 (base + 8#64) ptr)
    [.u32 kind, .u32 sz, .u64 ptr]
    (by simp only [applyFieldWritesAt, VaneFieldWrite.apply, VaneFieldWrite.byteLen, BitVec.add_zero])
    (by simp [fieldWritesBytes, VaneFieldWrite.bytesOf, AsmCore.leBytes32, AsmCore.leBytes64])
    (bs := encodeU32LE (UInt32.ofBitVec kind) ++ (encodeU32LE (UInt32.ofBitVec sz) ++ encodeU64LE (UInt64.ofBitVec ptr)))
    (by simp only [fieldWritesBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          VaneFieldWrite.bytesOf, ← leBytes32_eq_encodeU32LE, ← leBytes64_eq_encodeU64LE]) (by omega) hcw
  obtain ⟨hb0, hbR⟩ := readBytes_split_head (a := 4) (b := 12) (by simp [encodeU32LE]) hrd
  obtain ⟨hb4, hb8⟩ := readBytes_split_head (a := 4) (b := 8) (by simp [encodeU32LE]) hbR
  rw [bv64_add_ofNat_eq] at hb8
  exact ⟨hf, by unfold readH16Section; rw [read32_of_encodeU32LE hb0, read32_of_encodeU32LE hb4, read64_of_encodeU64LE hb8], hout⟩

/-- 4-store 16-byte 4×`u32` header (`w0, w1, w2, w3`). -/
theorem pack4xU32_mem (m : Arm64.Memory) (base : BitVec 64) (w0 w1 w2 w3 : BitVec 32)
    (hcw : m.canWrite base 16 = true) :
    let m' := (((m.write32 base w0).write32 (base + 4#64) w1).write32 (base + 8#64) w2).write32 (base + 12#64) w3
    MemFramePreserved m m' ∧
    (m'.read32 base = w0 ∧ m'.read32 (base + 4#64) = w1 ∧ m'.read32 (base + 8#64) = w2 ∧ m'.read32 (base + 12#64) = w3) ∧
    ∀ a : BitVec 64, (∀ j < 16, a ≠ base + BitVec.ofNat 64 j) → m'.read8 a = m.read8 a := by
  obtain ⟨hf, hrd, hout⟩ := packFields_core
    (m' := (((m.write32 base w0).write32 (base + 4#64) w1).write32 (base + 8#64) w2).write32 (base + 12#64) w3)
    [.u32 w0, .u32 w1, .u32 w2, .u32 w3]
    (by simp only [applyFieldWritesAt, VaneFieldWrite.apply, VaneFieldWrite.byteLen, BitVec.add_zero])
    (by simp [fieldWritesBytes, VaneFieldWrite.bytesOf, AsmCore.leBytes32])
    (bs := encodeU32LE (UInt32.ofBitVec w0) ++ (encodeU32LE (UInt32.ofBitVec w1) ++
      (encodeU32LE (UInt32.ofBitVec w2) ++ encodeU32LE (UInt32.ofBitVec w3))))
    (by simp only [fieldWritesBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          VaneFieldWrite.bytesOf, ← leBytes32_eq_encodeU32LE]) (by omega) hcw
  obtain ⟨hb0, hr1⟩ := readBytes_split_head (a := 4) (b := 12) (by simp [encodeU32LE]) hrd
  obtain ⟨hb4, hr2⟩ := readBytes_split_head (a := 4) (b := 8) (by simp [encodeU32LE]) hr1
  obtain ⟨hb8, hb12⟩ := readBytes_split_head (a := 4) (b := 4) (by simp [encodeU32LE]) hr2
  rw [bv64_add_ofNat_eq] at hb8 hb12; rw [bv64_add_ofNat_eq] at hb12
  exact ⟨hf, ⟨read32_of_encodeU32LE hb0, read32_of_encodeU32LE hb4,
    read32_of_encodeU32LE hb8, read32_of_encodeU32LE hb12⟩, hout⟩

/-- 2-store 8-byte `u32/u32` outside-range `read8` framing helper. -/
theorem pack2xU32_out (m : Arm64.Memory) (base : BitVec 64) (w0 w1 : BitVec 32)
    (hcw : m.canWrite base 8 = true) :
    ∀ a : BitVec 64, (∀ j < 8, a ≠ base + BitVec.ofNat 64 j) →
      ((m.write32 base w0).write32 (base + 4#64) w1).read8 a = m.read8 a :=
  (packFields_core [.u32 w0, .u32 w1]
    (by simp only [applyFieldWritesAt, VaneFieldWrite.apply, VaneFieldWrite.byteLen, BitVec.add_zero])
    (by simp [fieldWritesBytes, VaneFieldWrite.bytesOf, AsmCore.leBytes32]) rfl (by omega) hcw).2.2

/-- Single `u64` store (`write64`) with `MemFramePreserved`, exact `read64`, and outside-8B `read8` framing. -/
theorem packU64_mem (m : Arm64.Memory) (base v : BitVec 64) (hcw : m.canWrite base 8 = true) :
    let m' := m.write64 base v
    MemFramePreserved m m' ∧ m'.read64 base = v ∧
    ∀ a : BitVec 64, (∀ j < 8, a ≠ base + BitVec.ofNat 64 j) → m'.read8 a = m.read8 a := by
  obtain ⟨hf, hrd, hout⟩ := packFields_core (m' := m.write64 base v) [.u64 v]
    (by simp only [applyFieldWritesAt, VaneFieldWrite.apply, BitVec.add_zero])
    (by simp [fieldWritesBytes, VaneFieldWrite.bytesOf, AsmCore.leBytes64])
    (bs := encodeU64LE (UInt64.ofBitVec v))
    (by simp only [fieldWritesBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          VaneFieldWrite.bytesOf, ← leBytes64_eq_encodeU64LE]) (by omega) hcw
  exact ⟨hf, read64_of_encodeU64LE hrd, hout⟩

/-- Single `u32` store (`write32`) with `MemFramePreserved`, exact `read32`, and outside-4B `read8` framing. -/
theorem packU32_mem (m : Arm64.Memory) (base : BitVec 64) (v : BitVec 32) (hcw : m.canWrite base 4 = true) :
    let m' := m.write32 base v
    MemFramePreserved m m' ∧ m'.read32 base = v ∧
    ∀ a : BitVec 64, (∀ j < 4, a ≠ base + BitVec.ofNat 64 j) → m'.read8 a = m.read8 a := by
  obtain ⟨hf, hrd, hout⟩ := packFields_core (m' := m.write32 base v) [.u32 v]
    (by simp only [applyFieldWritesAt, VaneFieldWrite.apply, BitVec.add_zero])
    (by simp [fieldWritesBytes, VaneFieldWrite.bytesOf, AsmCore.leBytes32])
    (bs := encodeU32LE (UInt32.ofBitVec v))
    (by simp only [fieldWritesBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          VaneFieldWrite.bytesOf, ← leBytes32_eq_encodeU32LE]) (by omega) hcw
  exact ⟨hf, read32_of_encodeU32LE hrd, hout⟩

private theorem read16_of_leBytes16 {m : Arm64.Memory} {addr : BitVec 64} {v : BitVec 16}
    (h : m.readBytes addr 2 = AsmCore.leBytes16 v) : m.read16 addr = v := by
  simp only [Mem.readBytes, AsmCore.leBytes16, List.cons.injEq, and_true] at h
  unfold Mem.read16; rw [BitVec.add_zero, h.1, h.2]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  split <;> simp_all <;> omega

/-- Single `u16` store (`write16`) with `MemFramePreserved`, exact `read16`, and outside-2B `read8` framing. -/
theorem packU16_mem (m : Arm64.Memory) (base : BitVec 64) (v : BitVec 16) (hcw : m.canWrite base 2 = true) :
    let m' := m.write16 base v
    MemFramePreserved m m' ∧ m'.read16 base = v ∧
    ∀ a : BitVec 64, (∀ j < 2, a ≠ base + BitVec.ofNat 64 j) → m'.read8 a = m.read8 a := by
  obtain ⟨hf, hrd, hout⟩ := packFields_core (m' := m.write16 base v) [.u16 v]
    (by simp only [applyFieldWritesAt, VaneFieldWrite.apply, BitVec.add_zero])
    (by simp [fieldWritesBytes, VaneFieldWrite.bytesOf, AsmCore.leBytes16])
    (bs := AsmCore.leBytes16 v)
    (by simp only [fieldWritesBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          VaneFieldWrite.bytesOf]) (by omega) hcw
  exact ⟨hf, read16_of_leBytes16 hrd, hout⟩

/-- 3-store 8-byte `(u32, u16, u16)` slot (e.g. Top-K accumulator slot) with `MemFramePreserved`,
    exact `read32` / `read16` readbacks, and outside-8B `read8` framing. -/
theorem packU32_2xU16_mem (m : Arm64.Memory) (base : BitVec 64) (w0 : BitVec 32) (h1 h2 : BitVec 16)
    (hcw : m.canWrite base 8 = true) :
    let m' := ((m.write32 base w0).write16 (base + 4#64) h1).write16 (base + 6#64) h2
    MemFramePreserved m m' ∧
    (m'.read32 base = w0 ∧ m'.read16 (base + 4#64) = h1 ∧ m'.read16 (base + 6#64) = h2) ∧
    ∀ a : BitVec 64, (∀ j < 8, a ≠ base + BitVec.ofNat 64 j) → m'.read8 a = m.read8 a := by
  obtain ⟨hf, hrd, hout⟩ := packFields_core
    (m' := ((m.write32 base w0).write16 (base + 4#64) h1).write16 (base + 6#64) h2)
    [.u32 w0, .u16 h1, .u16 h2]
    (by simp only [applyFieldWritesAt, VaneFieldWrite.apply, VaneFieldWrite.byteLen, BitVec.add_zero])
    (by simp [fieldWritesBytes, VaneFieldWrite.bytesOf, AsmCore.leBytes32, AsmCore.leBytes16])
    (bs := encodeU32LE (UInt32.ofBitVec w0) ++ (AsmCore.leBytes16 h1 ++ AsmCore.leBytes16 h2))
    (by simp only [fieldWritesBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          VaneFieldWrite.bytesOf, ← leBytes32_eq_encodeU32LE]) (by omega) hcw
  obtain ⟨hb0, hr1⟩ := readBytes_split_head (a := 4) (b := 4) (by simp [encodeU32LE]) hrd
  obtain ⟨hb4, hb6⟩ := readBytes_split_head (a := 2) (b := 2) (by simp [AsmCore.leBytes16]) hr1
  rw [bv64_add_ofNat_eq] at hb6
  exact ⟨hf, ⟨read32_of_encodeU32LE hb0, read16_of_leBytes16 hb4, read16_of_leBytes16 hb6⟩, hout⟩

end Vane.Proofs.Elf.Core.VaneSep
