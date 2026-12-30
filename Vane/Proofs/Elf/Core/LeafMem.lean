module

public import Vane.Spec.Drivers.AneH17Types
import Vane.Proofs.Elf.Core.Layout
import Vane.Proofs.Elf.Core.StepRules
import Vane.Proofs.Elf.Core.SyscallRules

public section

/-!
# Shared ELF Memory-Frame, 64-Bit Write, & ANE Load-Argument Helpers (`Vane.Proofs.Elf.Core.LeafMem`)

Server-agnostic memory-frame preservation (`MemFramePreserved`), byte/word write preservation
(`memFramePreserved_write8`, `memFramePreserved_write32`, `memFramePreserved_write64`,
`memFramePreserved_writeBytes`, `memFramePreserved_writeLoadExtInfo`), range-split helpers
(`canRead_split_add`, `canWrite_split_add`), and generic ANE `H16LoadExtArgs` /
`findSectionByKind` readout lemmas shared across `Server/*`, `Llm/*`, and `Core/IoComb`.
-/

namespace Vane.Proofs.Elf.Core.LeafMem

open AsmCore
open Arm64
open Vane.Hwx
open Vane.Verify
open Vane.Sections
open Vane.Spec.Drivers.AneH17
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.SyscallRules

-- ============================================================================
-- 1. `MemFramePreserved` & Primitive Write Framing
-- ============================================================================

/-- Memory frame preservation predicate across any leaf/host/syscall write sequence. -/
abbrev MemFramePreserved (m m' : Arm64.Memory) : Prop :=
  m.KeepsFrozen m' ∧
  (∀ a, m'.perm a = m.perm a) ∧
  (∀ a, m.metaReadable a = true → m'.metaReadable a = true)

theorem MemFramePreserved.refl (m : Arm64.Memory) : MemFramePreserved m m :=
  ⟨keepsFrozen_refl m, fun _ => rfl, fun _ h => h⟩

theorem MemFramePreserved.trans {m1 m2 m3 : Arm64.Memory}
    (h12 : MemFramePreserved m1 m2) (h23 : MemFramePreserved m2 m3) :
    MemFramePreserved m1 m3 :=
  ⟨keepsFrozen_trans h12.1 h23.1, fun a => (h23.2.1 a).trans (h12.2.1 a),
   fun a hm => h23.2.2 a (h12.2.2 a hm)⟩

theorem MemFramePreserved.canRead {m m' : Arm64.Memory} (hf : MemFramePreserved m m')
    {addr : BitVec 64} {n : Nat} (hr : m.canRead addr n = true) :
    m'.canRead addr n = true := by
  induction n generalizing addr with
  | zero => rfl
  | succ k ih =>
    unfold Mem.canRead Mem.allPerm Mem.allMetaReadable at hr ⊢
    simp only [Bool.and_eq_true] at hr ⊢
    have hrec := ih (addr := addr + 1#64) (by unfold Mem.canRead; simp [hr.1.2, hr.2.2])
    unfold Mem.canRead at hrec; simp only [Bool.and_eq_true] at hrec
    exact ⟨⟨by rw [hf.2.1]; exact hr.1.1, hrec.1⟩, ⟨hf.2.2 _ hr.2.1, hrec.2⟩⟩

theorem MemFramePreserved.canWrite {m m' : Arm64.Memory} (hf : MemFramePreserved m m')
    {addr : BitVec 64} {n : Nat} (hw : m.canWrite addr n = true) :
    m'.canWrite addr n = true := by
  induction n generalizing addr with
  | zero => rfl
  | succ k ih =>
    unfold Mem.canWrite Mem.allPerm at hw ⊢
    simp only [Bool.and_eq_true] at hw ⊢
    exact ⟨by rw [hf.2.1]; exact hw.1, ih hw.2⟩

theorem memFramePreserved_write8 {m : Arm64.Memory} {addr : BitVec 64} (b : BitVec 8)
    (hw : m.canWrite addr 1 = true) :
    MemFramePreserved m (m.write8 addr b) :=
  ⟨keepsFrozen_write8_of_canWrite m b hw, fun a => write8_perm m addr b a, fun a hm => by
    rw [write8_metaReadable_linux]; split <;> simp [hm]⟩

theorem memFramePreserved_writeBytes {m : Arm64.Memory} {addr : BitVec 64} (bs : List (BitVec 8))
    (hw : m.canWrite addr bs.length = true) :
    MemFramePreserved m (m.writeBytes addr bs) := by
  induction bs generalizing m addr with
  | nil => exact MemFramePreserved.refl m
  | cons b rest ih =>
    rcases canWrite_split hw with ⟨h0, hrest⟩
    have hf0 := memFramePreserved_write8 b h0
    exact hf0.trans (ih (hf0.canWrite hrest))

private theorem bv64_add_one_add_ofNat (a : BitVec 64) (i : Nat) :
    a + 1#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) := by
  rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      ← BitVec.ofNat_add, Nat.add_comm]

private theorem write32_eq_writeBytes_leBytes32 (m : Arm64.Memory) (dst : BitVec 64) (v : BitVec 32) :
    m.write32 dst v = m.writeBytes dst (AsmCore.leBytes32 v) := by
  unfold Mem.write32 AsmCore.leBytes32
  have h2 : dst + 1#64 + 1#64 = dst + 2#64 := by rw [BitVec.add_assoc]; rfl
  have h3 : dst + 2#64 + 1#64 = dst + 3#64 := by rw [BitVec.add_assoc]; rfl
  simp only [Mem.writeBytes]; rw [BitVec.add_zero, h2, h3]

private theorem write64_eq_writeBytes_leBytes64 (m : Arm64.Memory) (dst v : BitVec 64) :
    m.write64 dst v = m.writeBytes dst (AsmCore.leBytes64 v) := by
  unfold Mem.write64 AsmCore.leBytes64
  have h2 : dst + 1#64 + 1#64 = dst + 2#64 := by rw [BitVec.add_assoc]; rfl
  have h3 : dst + 2#64 + 1#64 = dst + 3#64 := by rw [BitVec.add_assoc]; rfl
  have h4 : dst + 3#64 + 1#64 = dst + 4#64 := by rw [BitVec.add_assoc]; rfl
  have h5 : dst + 4#64 + 1#64 = dst + 5#64 := by rw [BitVec.add_assoc]; rfl
  have h6 : dst + 5#64 + 1#64 = dst + 6#64 := by rw [BitVec.add_assoc]; rfl
  have h7 : dst + 6#64 + 1#64 = dst + 7#64 := by rw [BitVec.add_assoc]; rfl
  simp only [Mem.writeBytes]; rw [BitVec.add_zero, h2, h3, h4, h5, h6, h7]

theorem memFramePreserved_write32 {m : Arm64.Memory} {addr : BitVec 64} (v : BitVec 32)
    (hw : m.canWrite addr 4 = true) :
    MemFramePreserved m (m.write32 addr v) := by
  rw [write32_eq_writeBytes_leBytes32]
  exact memFramePreserved_writeBytes (AsmCore.leBytes32 v) hw

theorem memFramePreserved_write64 {m : Arm64.Memory} {addr : BitVec 64} (v : BitVec 64)
    (hw : m.canWrite addr 8 = true) :
    MemFramePreserved m (m.write64 addr v) := by
  rw [write64_eq_writeBytes_leBytes64]
  exact memFramePreserved_writeBytes (AsmCore.leBytes64 v) hw

-- ============================================================================
-- 2. Address Arithmetic & Range-Split Helpers
-- ============================================================================

theorem bv64_add_ofNat_eq (base : BitVec 64) (a b : Nat) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, bv64_add_ofNat]

theorem bv64_add_ne_of_lt {base : BitVec 64} {a b : Nat}
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    base + BitVec.ofNat 64 a ≠ base + BitVec.ofNat 64 b := by
  intro h
  have hsub := congrArg (fun x => x - base) h
  simp only [BitVec.add_comm base, BitVec.add_sub_cancel] at hsub
  have hnat := congrArg BitVec.toNat hsub
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hnat
  exact hne hnat

theorem canWrite_split_add {m : Arm64.Memory} {addr : BitVec 64} {a b : Nat}
    (hw : m.canWrite addr (a + b) = true) :
    m.canWrite addr a = true ∧ m.canWrite (addr + BitVec.ofNat 64 a) b = true := by
  induction a generalizing addr with
  | zero => rw [Nat.zero_add] at hw; rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact ⟨rfl, hw⟩
  | succ k ih =>
    rw [Nat.succ_add] at hw
    unfold Mem.canWrite Mem.allPerm at hw
    simp only [Bool.and_eq_true] at hw
    have hrest : m.canWrite (addr + 1#64) (k + b) = true := hw.2
    rcases ih hrest with ⟨hka, hkb⟩
    refine ⟨?_, ?_⟩
    · unfold Mem.canWrite Mem.allPerm
      simp only [Bool.and_eq_true]
      exact ⟨hw.1, hka⟩
    · rwa [bv64_add_one_add_ofNat] at hkb

theorem canRead_split_add {m : Arm64.Memory} {addr : BitVec 64} {a b : Nat}
    (hr : m.canRead addr (a + b) = true) :
    m.canRead addr a = true ∧ m.canRead (addr + BitVec.ofNat 64 a) b = true := by
  induction a generalizing addr with
  | zero => rw [Nat.zero_add] at hr; rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact ⟨rfl, hr⟩
  | succ k ih =>
    rw [Nat.succ_add] at hr
    unfold Mem.canRead Mem.allPerm Mem.allMetaReadable at hr
    simp only [Bool.and_eq_true] at hr
    have hrest : m.canRead (addr + 1#64) (k + b) = true := by
      unfold Mem.canRead; simp [hr.1.2, hr.2.2]
    rcases ih hrest with ⟨hka, hkb⟩
    refine ⟨?_, ?_⟩
    · unfold Mem.canRead at hka
      simp only [Bool.and_eq_true] at hka
      unfold Mem.canRead Mem.allPerm Mem.allMetaReadable
      simp only [Bool.and_eq_true]
      exact ⟨⟨hr.1.1, hka.1⟩, ⟨hr.2.1, hka.2⟩⟩
    · rwa [bv64_add_one_add_ofNat] at hkb

-- ============================================================================
-- 3. Generic ANE `writeH16LoadExtSurfaceInfo`, `H16LoadExtArgs`, & Section Readout
-- ============================================================================

private theorem memFramePreserved_writeU32List {m : Arm64.Memory} {base : BitVec 64}
    (ws : List (BitVec 32)) (hw : m.canWrite base (4 * ws.length) = true) :
    MemFramePreserved m (writeU32List m base ws) ∧
    ∀ a, (∀ k < 4 * ws.length, a ≠ base + BitVec.ofNat 64 k) →
      (writeU32List m base ws).read8 a = m.read8 a := by
  induction ws generalizing m base with
  | nil => exact ⟨MemFramePreserved.refl m, fun _ _ => rfl⟩
  | cons w rest ih =>
    have hlen : 4 * (w :: rest).length = 4 + 4 * rest.length := by simp; omega
    have h4 : m.canWrite base 4 = true := by
      simpa using canWrite_subrange (len := 4 * (w :: rest).length) hw (off := 0) (sub := 4) (by simp; omega)
    have hr : m.canWrite (base + 4#64) (4 * rest.length) = true :=
      canWrite_subrange (len := 4 * (w :: rest).length) hw (off := 4) (sub := 4 * rest.length) (by omega)
    have hf1 := memFramePreserved_write32 w h4
    obtain ⟨hf2, hout2⟩ := ih (hf1.canWrite hr)
    refine ⟨hf1.trans hf2, fun a ha => ?_⟩
    unfold writeU32List
    rw [hout2 a fun k hk => by
      rw [BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat]
      exact ha (4 + k) (by omega)]
    exact read8_write32_ne m w fun k hk => ha k (by omega)

private theorem memFramePreserved_writeU64List {m : Arm64.Memory} {base : BitVec 64}
    (ws : List (BitVec 64)) (hw : m.canWrite base (8 * ws.length) = true) :
    MemFramePreserved m (writeU64List m base ws) ∧
    ∀ a, (∀ k < 8 * ws.length, a ≠ base + BitVec.ofNat 64 k) →
      (writeU64List m base ws).read8 a = m.read8 a := by
  induction ws generalizing m base with
  | nil => exact ⟨MemFramePreserved.refl m, fun _ _ => rfl⟩
  | cons w rest ih =>
    have hlen : 8 * (w :: rest).length = 8 + 8 * rest.length := by simp; omega
    have h8 : m.canWrite base 8 = true := by
      simpa using canWrite_subrange (len := 8 * (w :: rest).length) hw (off := 0) (sub := 8) (by simp; omega)
    have hr : m.canWrite (base + 8#64) (8 * rest.length) = true :=
      canWrite_subrange (len := 8 * (w :: rest).length) hw (off := 8) (sub := 8 * rest.length) (by omega)
    have hf1 := memFramePreserved_write64 w h8
    obtain ⟨hf2, hout2⟩ := ih (hf1.canWrite hr)
    refine ⟨hf1.trans hf2, fun a ha => ?_⟩
    unfold writeU64List
    rw [hout2 a fun k hk => by
      rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat]
      exact ha (8 + k) (by omega)]
    exact read8_write64_ne m w fun k hk => ha k (by omega)

theorem memFramePreserved_writeLoadExtInfo {m : Arm64.Memory} {argPtr : BitVec 64}
    (surfaces : Array ValidatedSurface) (hw : m.canWrite argPtr H16_LOAD_EXT_ARGS_SIZE = true) :
    MemFramePreserved m (writeH16LoadExtSurfaceInfo m argPtr surfaces) ∧
    ∀ a, (∀ k < H16_LOAD_EXT_ARGS_SIZE, a ≠ argPtr + BitVec.ofNat 64 k) →
      (writeH16LoadExtSurfaceInfo m argPtr surfaces).read8 a = m.read8 a := by
  unfold writeH16LoadExtSurfaceInfo; dsimp only []
  let p1 := (surfaces.toList.take ANE_MAX_SURFACES).map (fun s => BitVec.ofNat 64 s.span.toNat) ++
    List.replicate (ANE_MAX_SURFACES - ((surfaces.toList.take ANE_MAX_SURFACES).map fun s => BitVec.ofNat 64 s.span.toNat).length) 0#64
  let p2 := (surfaces.toList.take ANE_MAX_SURFACES).map (fun s => BitVec.ofNat 32 s.direction.toUInt32.toNat) ++
    List.replicate (ANE_MAX_SURFACES - ((surfaces.toList.take ANE_MAX_SURFACES).map fun s => BitVec.ofNat 32 s.direction.toUInt32.toNat).length) 0#32
  let p3 := ((surfaces.toList.drop ANE_MAX_SURFACES).take ANE_MAX_SURFACES_EXT).map (fun s => BitVec.ofNat 64 s.span.toNat) ++
    List.replicate (ANE_MAX_SURFACES_EXT - (((surfaces.toList.drop ANE_MAX_SURFACES).take ANE_MAX_SURFACES_EXT).map fun s => BitVec.ofNat 64 s.span.toNat).length) 0#64
  let p4 := ((surfaces.toList.drop ANE_MAX_SURFACES).take ANE_MAX_SURFACES_EXT).map (fun s => BitVec.ofNat 32 s.direction.toUInt32.toNat) ++
    List.replicate (ANE_MAX_SURFACES_EXT - (((surfaces.toList.drop ANE_MAX_SURFACES).take ANE_MAX_SURFACES_EXT).map fun s => BitVec.ofNat 32 s.direction.toUInt32.toNat).length) 0#32
  have hp1Len : 8 * p1.length = 32 := by simp [p1, ANE_MAX_SURFACES]; omega
  have hp2Len : 4 * p2.length = 16 := by simp [p2, ANE_MAX_SURFACES]; omega
  have hp3Len : 8 * p3.length = 96 := by simp [p3, ANE_MAX_SURFACES_EXT]; omega
  have hp4Len : 4 * p4.length = 48 := by simp [p4, ANE_MAX_SURFACES_EXT]; omega
  have hf1 := memFramePreserved_write32 (BitVec.ofNat 32 surfaces.toList.length)
    (canWrite_subrange hw (off := 0x20) (sub := 4) (by decide))
  obtain ⟨hf2, ho2⟩ := memFramePreserved_writeU64List p1
    (hf1.canWrite (by rw [hp1Len]; exact canWrite_subrange hw (off := 0x28) (sub := 32) (by decide)))
  obtain ⟨hf3, ho3⟩ := memFramePreserved_writeU32List p2
    ((hf1.trans hf2).canWrite (by rw [hp2Len]; exact canWrite_subrange hw (off := 0x48) (sub := 16) (by decide)))
  obtain ⟨hf4, ho4⟩ := memFramePreserved_writeU64List p3
    (((hf1.trans hf2).trans hf3).canWrite (by rw [hp3Len]; exact canWrite_subrange hw (off := 0x58) (sub := 96) (by decide)))
  obtain ⟨hf5, ho5⟩ := memFramePreserved_writeU32List p4
    ((((hf1.trans hf2).trans hf3).trans hf4).canWrite (by rw [hp4Len]; exact canWrite_subrange hw (off := 0xb8) (sub := 48) (by decide)))
  refine ⟨(((hf1.trans hf2).trans hf3).trans hf4).trans hf5, fun a ha => ?_⟩
  have hS : ∀ baseOff subLen, baseOff + subLen ≤ H16_LOAD_EXT_ARGS_SIZE →
      ∀ k < subLen, a ≠ argPtr + BitVec.ofNat 64 baseOff + BitVec.ofNat 64 k := by
    intro baseOff subLen hfit k hk
    rw [BitVec.add_assoc, bv64_add_ofNat]; exact ha (baseOff + k) (by omega)
  rw [ho5 a (by rw [hp4Len]; exact hS 0xb8 48 (by decide)),
      ho4 a (by rw [hp3Len]; exact hS 0x58 96 (by decide)),
      ho3 a (by rw [hp2Len]; exact hS 0x48 16 (by decide)),
      ho2 a (by rw [hp1Len]; exact hS 0x28 32 (by decide))]
  exact read8_write32_ne m _ (hS 0x20 4 (by decide))

/-- Generic readout of `readH16LoadExtArgs` after populating the 4 header qwords
    `(hwxPtr, hwxSize, sectionsPtr, 4)` into a zeroed 248-byte buffer at `base`. -/
theorem readH16LoadExtArgs_populated {m : Arm64.Memory} {base : BitVec 64}
    (hzero : ∀ k < 248, m.read8 (base + BitVec.ofNat 64 k) = 0#8)
    (hwxPtr hwxSize sectionsPtr : BitVec 64) :
    let m4 := (((m.write64 base hwxPtr).write64 (base + 8#64) hwxSize).write64
      (base + 16#64) sectionsPtr).write64 (base + 24#64) 4#64
    let args := readH16LoadExtArgs m4 base
    args.hwxPtr = hwxPtr ∧ args.hwxSize = hwxSize ∧ args.sectionsPtr = sectionsPtr ∧
    args.sectionCount = SECTIONS_COUNT ∧ args.flags = 0#32 ∧
    args.bankCount = 0#8 ∧ args.reserved = [0#8, 0#8, 0#8] ∧
    args.externalSurfacesPtr = 0#64 ∧ args.externalSurfaceCount = 0#32 ∧ args.externalPad = 0#32 := by
  intro m4 args
  have hNe : ∀ a b : Nat, a < 248 → b < 248 → a ≠ b →
      base + BitVec.ofNat 64 a ≠ base + BitVec.ofNat 64 b :=
    fun a b ha hb hne => bv64_add_ne_of_lt (by omega) (by omega) hne
  have hRead64Disj : ∀ (m' : Arm64.Memory) (o1 o2 : Nat) (v : BitVec 64),
      o1 + 8 ≤ 248 → o2 + 8 ≤ 248 → (o1 + 8 ≤ o2 ∨ o2 + 8 ≤ o1) →
      (m'.write64 (base + BitVec.ofNat 64 o2) v).read64 (base + BitVec.ofNat 64 o1) =
        m'.read64 (base + BitVec.ofNat 64 o1) := by
    intro m' o1 o2 v h1 h2 hd
    apply read64_eq_of_read8; intro k hk
    rw [bv64_add_ofNat_eq]
    exact read8_write64_ne m' v fun j hj => by
      rw [bv64_add_ofNat_eq]; exact hNe _ _ (by omega) (by omega) (by omega)
  have htail8 : ∀ k, 32 ≤ k → k < 248 → m4.read8 (base + BitVec.ofNat 64 k) = 0#8 := by
    intro k hk1 hk2
    dsimp only [m4]
    rw [read8_write64_ne _ _ (fun j hj => by rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, bv64_add_ofNat_eq]; exact hNe _ _ (by omega) (by omega) (by omega)),
        read8_write64_ne _ _ (fun j hj => by rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, bv64_add_ofNat_eq]; exact hNe _ _ (by omega) (by omega) (by omega)),
        read8_write64_ne _ _ (fun j hj => by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat_eq]; exact hNe _ _ (by omega) (by omega) (by omega)),
        read8_write64_ne _ _ (fun j hj => hNe _ _ (by omega) (by omega) (by omega))]
    exact hzero k hk2
  have hTail64 : ∀ k, 32 ≤ k → k + 8 ≤ 248 → m4.read64 (base + BitVec.ofNat 64 k) = 0#64 := by
    intro k hk1 hk2; unfold Mem.read64
    have ha : ∀ j < 8, base + BitVec.ofNat 64 k + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (k + j) :=
      fun j _ => bv64_add_ofNat_eq base k j
    rw [ha 0 (by omega), ha 1 (by omega), ha 2 (by omega), ha 3 (by omega),
        ha 4 (by omega), ha 5 (by omega), ha 6 (by omega), ha 7 (by omega),
        htail8 (k + 0) (by omega) (by omega), htail8 (k + 1) (by omega) (by omega),
        htail8 (k + 2) (by omega) (by omega), htail8 (k + 3) (by omega) (by omega),
        htail8 (k + 4) (by omega) (by omega), htail8 (k + 5) (by omega) (by omega),
        htail8 (k + 6) (by omega) (by omega), htail8 (k + 7) (by omega) (by omega)]; rfl
  have hTail32 : ∀ k, 32 ≤ k → k + 4 ≤ 248 → m4.read32 (base + BitVec.ofNat 64 k) = 0#32 := by
    intro k hk1 hk2; unfold Mem.read32
    have ha : ∀ j < 4, base + BitVec.ofNat 64 k + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (k + j) :=
      fun j _ => bv64_add_ofNat_eq base k j
    rw [ha 0 (by omega), ha 1 (by omega), ha 2 (by omega), ha 3 (by omega),
        htail8 (k + 0) (by omega) (by omega), htail8 (k + 1) (by omega) (by omega),
        htail8 (k + 2) (by omega) (by omega), htail8 (k + 3) (by omega) (by omega)]; rfl
  have hBase0 : base = base + BitVec.ofNat 64 0 := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [args, readH16LoadExtArgs, m4]
    have h0 := hRead64Disj (((m.write64 base hwxPtr).write64 (base + 8#64) hwxSize).write64 (base + 16#64) sectionsPtr) 0 24 4#64 (by omega) (by omega) (Or.inl (by omega))
    have h1 := hRead64Disj ((m.write64 base hwxPtr).write64 (base + 8#64) hwxSize) 0 16 sectionsPtr (by omega) (by omega) (Or.inl (by omega))
    have h2 := hRead64Disj (m.write64 base hwxPtr) 0 8 hwxSize (by omega) (by omega) (Or.inl (by omega))
    rw [← hBase0] at h0 h1 h2
    rw [h0, h1, h2, read64_write64_self]
  · simp only [args, readH16LoadExtArgs, m4]
    rw [hRead64Disj _ 8 24 _ (by omega) (by omega) (Or.inl (by omega)),
        hRead64Disj _ 8 16 _ (by omega) (by omega) (Or.inl (by omega)), read64_write64_self]
  · simp only [args, readH16LoadExtArgs, m4]
    rw [hRead64Disj _ 16 24 _ (by omega) (by omega) (Or.inl (by omega)), read64_write64_self]
  · simp only [args, readH16LoadExtArgs, m4]; rw [read32_write64_lo]; rfl
  · simp only [args, readH16LoadExtArgs, m4]
    have h28 : base + 28#64 = base + 24#64 + 4#64 := by rw [BitVec.add_assoc]; rfl
    rw [h28, read32_write64_hi]; rfl
  · exact htail8 36 (by omega) (by omega)
  · simp only [args, readH16LoadExtArgs, Mem.readBytes]
    have h38 : base + 37#64 + 1#64 = base + BitVec.ofNat 64 38 := by rw [BitVec.add_assoc]; rfl
    have h39 : base + 37#64 + 1#64 + 1#64 = base + BitVec.ofNat 64 39 := by simp [BitVec.add_assoc]
    rw [h39, h38, htail8 37 (by omega) (by omega), htail8 38 (by omega) (by omega), htail8 39 (by omega) (by omega)]
  · exact hTail64 232 (by omega) (by omega)
  · exact hTail32 240 (by omega) (by omega)
  · exact hTail32 244 (by omega) (by omega)

/-- Generic `findSectionByKind` success lemma from a memory readout `bytesToByteArray (m.readBytes ptr ba.size) = ba`,
    shared between `.rodata`-backed (`Server/LoadLoop`) and weights-mapped (`Llm/StartupShutdownLoad`)
    section loaders. -/
theorem findSectionByKind_of_readBytes {m : Arm64.Memory} {l : List H16Section}
    {ba : ByteArray} {ptr : BitVec 64} {secSz : Nat} {kind : BitVec 32}
    (hsz : secSz = ba.size)
    (hv : minSectionSize ≤ ba.size ∧ ba.size ≤ maxSectionSize ∧ ba.size % 4 = 0)
    (hmax32 : ba.size < 2 ^ 32)
    (hrng : userRangeOk ptr ba.size = true)
    (hcr : m.canRead ptr ba.size = true)
    (hrd : bytesToByteArray (m.readBytes ptr ba.size) = ba)
    (hf : l.find? (fun s => s.kind == kind) = some { kind := kind, size := BitVec.ofNat 32 secSz, dataPtr := ptr }) :
    findSectionByKind m l kind = .ok ba := by
  unfold findSectionByKind; rw [hf]; dsimp only []
  rcases hv with ⟨hmin, hmax, hmod⟩
  have htoNat : (BitVec.ofNat 32 secSz).toNat = ba.size := by rw [hsz, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmax32]
  have hbad : (decide (ba.size < minSectionSize) || decide (ba.size > maxSectionSize) || ba.size % 4 != 0) = false := by
    simp [show ¬(ba.size < minSectionSize) by omega, show ¬(ba.size > maxSectionSize) by omega, hmod]
  simp only [htoNat, hbad, hrng, hcr, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hrd]

end Vane.Proofs.Elf.Core.LeafMem
