module

public import Vane.Proofs.Elf.Core.Plan
import Vane.Proofs.Elf.Core.StepRules
import Vane.Proofs.Elf.Core.StepComb
import Vane.Proofs.Elf.Core.SyscallRules
import Vane.Proofs.Elf.Core.VaneSep.Hoare

public section

/-!
# Shared ELF Memory-Frame, 64-Bit Write, Leaf Loops & ANE Load-Argument Helpers (`Vane.Proofs.Elf.Core.LeafMem`)

Server-agnostic memory-frame preservation (`MemFramePreserved`), byte/word write preservation
(`memFramePreserved_write8`, `memFramePreserved_write32`, `memFramePreserved_write64`,
`memFramePreserved_writeBytes`, `memFramePreserved_writeLoadExtInfo`), range-split helpers
(`canRead_split_add`, `canWrite_split_add`), generic ANE `H16LoadExtArgs` / `findSectionByKind`
readout lemmas, and shared `VaneSep`-backed `fn_memzero8` / `fn_memcpy8` leaf combinators
(`FnMemzero8Fetches`, `fn_memzero8_core`, `FnMemcpy8Fetches`, `fn_memcpy8_core`,
`fn_memcpy8_twoBuf_slice`, `fn_memcpy8_pingpong_out`) reused across `Server/*`, `Spatial/*`,
`Llm/*`, and `Core/IoComb`.
-/

namespace Vane.Proofs.Elf.Core.LeafMem

open AsmCore
open Arm64
open Vane.Hwx
open Vane.Verify
open Vane.Sections
open Vane.Spec
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.Core.StepComb
open Vane.Proofs.Elf.SyscallRules
open Vane.Proofs.Elf.Core.VaneSep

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

-- ============================================================================
-- 4. Shared `VaneSep`-Backed `fn_memzero8` & `fn_memcpy8` Leaf Combinators
-- ============================================================================

private theorem pcAt_add_mul4 (n d : Nat) :
    pcAt n + BitVec.ofNat 64 (4 * d) = pcAt (n + d) := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [show 4 * (k + 1) = 4 * k + 4 by omega, ← bv64_add_ofNat, ← BitVec.add_assoc, ih]
    exact pcAt_add4 (n + k)

private theorem pcAt_back_mul4 (n d : Nat) (off : BitVec 64)
    (h0 : BitVec.ofNat 64 (4 * d) + off = 0#64) :
    pcAt (n + d) + off = pcAt n := by
  rw [← pcAt_add_mul4 n d, BitVec.add_assoc, h0, BitVec.add_zero]

private theorem bv64_ofNat_ne_zero_local {n : Nat} (hpos : 0 < n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n ≠ 0#64 := by
  intro h; have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this; omega

private theorem step_ret_core {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (retPc : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem cpu.mem (pcAt idx) = some (.ret (.gpr 30#5)))
    (hlr : cpu.readReg64 (.gpr 30#5) = retPc)
    (hnext : VaneServerStepReachesTrace target done ⟨cpu.setPC retPc, dev⟩ tr) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr :=
  reaches_det_cpu hrun (hpc ▸ hfetch) (by intro h; cases h) (by rw [exec_ret_eq hlr]; exact hnext)

/-- Instruction fetches for the 6-instruction `fn_memzero8` leaf (`pcBase .. pcBase + 5`),
    shared between `Spatial/Leaf` (`pcBase = 257`) and `Llm/LeafLoopsMem` (`pcBase = 527`). -/
structure FnMemzero8Fetches (m : Arm64.Memory) (pcBase : Nat) : Prop where
  fCbz : baseCpuProgram.fetchMem m (pcAt pcBase) = some (.cbz .W64 false .x1 0x14#64)
  fStr : baseCpuProgram.fetchMem m (pcAt (pcBase + 1)) = some (.str .X64 .xzr (.Offset .x0 0#64))
  fAdd : baseCpuProgram.fetchMem m (pcAt (pcBase + 2)) = some (.addSubImm .W64 .ADD .x0 .x0 8#12 false)
  fSub : baseCpuProgram.fetchMem m (pcAt (pcBase + 3)) = some (.addSubImm .W64 .SUB .x1 .x1 8#12 false)
  fB   : baseCpuProgram.fetchMem m (pcAt (pcBase + 4)) = some (.b 0xfffffffffffffff0#64)
  fRet : baseCpuProgram.fetchMem m (pcAt (pcBase + 5)) = some (.ret (.gpr 30#5))

/-- Shared `VaneSep`-backed specification of `fn_memzero8` (`pcBase .. pcBase + 5`):
    zeroes `8 * q` bytes at `[dst, dst + 8 * q)`, preserving outside memory, `os`, `dev`,
    `MemFramePreserved`, and all registers except `x0, x1`. -/
theorem fn_memzero8_core {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {pcBase : Nat} (q : Nat)
    {s : VaneState} {tr : List VaneEffect} {dst retPc : BitVec 64}
    (hqLt : 8 * q < 2 ^ 64)
    (hrun : s.cpu.status = .Running)
    (hpc : s.cpu.pc = pcAt pcBase)
    (hfetch : ∀ m', s.cpu.mem.KeepsFrozen m' → FnMemzero8Fetches m' pcBase)
    (hx0 : s.cpu.readReg64 .x0 = dst)
    (hx1 : s.cpu.readReg64 .x1 = BitVec.ofNat 64 (8 * q))
    (hlr : s.cpu.readReg64 (.gpr 30#5) = retPc)
    (hcw : s.cpu.mem.canWrite dst (8 * q) = true)
    (hcont : ∀ s',
      s'.cpu.status = .Running →
      s'.cpu.pc = retPc →
      MemFramePreserved s.cpu.mem s'.cpu.mem →
      (∀ j < 8 * q, s'.cpu.mem.read8 (dst + BitVec.ofNat 64 j) = 0#8) →
      (∀ a, (∀ j < 8 * q, a ≠ dst + BitVec.ofNat 64 j) → s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      s'.cpu.os = s.cpu.os →
      s'.dev = s.dev →
      (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  let Pre := fun k dst' (st : VaneState) =>
    st.cpu.status = .Running ∧ st.cpu.pc = pcAt pcBase ∧
    (∀ m', st.cpu.mem.KeepsFrozen m' → FnMemzero8Fetches m' pcBase) ∧
    st.cpu.readReg64 .x0 = dst' ∧
    st.cpu.readReg64 .x1 = BitVec.ofNat 64 (8 * k) ∧
    st.cpu.readReg64 (.gpr 30#5) = retPc
  let Post := fun (s0 s1 : VaneState) =>
    s1.cpu.status = .Running ∧ s1.cpu.pc = retPc ∧ MemFramePreserved s0.cpu.mem s1.cpu.mem ∧
    s1.cpu.os = s0.cpu.os ∧
    (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → s1.cpu.readReg64 (.gpr r) = s0.cpu.readReg64 (.gpr r))
  let StepPost := fun k dst' (s0 s1 : VaneState) =>
    Pre k (dst' + 8#64) s1 ∧ MemFramePreserved s0.cpu.mem s1.cpu.mem ∧
    s1.cpu.os = s0.cpu.os ∧
    (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → s1.cpu.readReg64 (.gpr r) = s0.cpu.readReg64 (.gpr r))
  refine vaneSep_memzero8_raw_loop Pre Post StepPost ?_ ?_ (fun _ _ _ _ _ hsp => hsp.1)
    (fun _ _ _ _ _ _ hsp hp =>
      ⟨hp.1, hp.2.1, hsp.2.1.trans hp.2.2.1, hp.2.2.2.1.trans hsp.2.2.1,
       fun r h0 h1 => (hp.2.2.2.2 r h0 h1).trans (hsp.2.2.2 r h0 h1)⟩)
    hqLt ⟨hrun, hpc, hfetch, hx0, hx1, hlr⟩ hcw ?_
  · intro done' st tr' dst' ⟨hr, hp, hf, _, h1, h30⟩ hnext
    have hf0 := hf st.cpu.mem (keepsFrozen_refl _)
    refine step_cbz_true pcBase (pcBase + 5) .x1 0x14#64 hr hp hf0.fCbz (by simpa using h1) ?_
      (pcAt_add_mul4 pcBase 5)
    refine step_ret_core (pcBase + 5) retPc (by simp [hr]) rfl hf0.fRet (by simp [h30]) ?_
    exact hnext _ ⟨by simp [hr], rfl, MemFramePreserved.refl _, rfl, fun _ _ _ => rfl⟩ rfl rfl
  · intro done' st tr' k dst' hkLt ⟨hr, hp, hf, h0, h1, h30⟩ hcw8 hnext
    have hf0 := hf st.cpu.mem (keepsFrozen_refl _)
    refine step_cbz_false pcBase .x1 0x14#64 hr hp hf0.fCbz
      (by rw [h1]; exact bv64_ofNat_ne_zero_local (by omega) hkLt) ?_
    refine step_str64 (pcBase + 1) .xzr .x0 0#64 dst' 0#64 (by simp [hr]) rfl hf0.fStr
      (by rw [setPC_readReg64, h0, BitVec.add_zero]) rfl hcw8 ?_ rfl
    have hf1 := memFramePreserved_write64 (m := st.cpu.mem) (addr := dst') 0#64 hcw8
    have hfm1 : FnMemzero8Fetches (st.cpu.mem.write64 dst' 0#64) pcBase := hf _ hf1.1
    refine step_addImm (pcBase + 2) .x0 .x0 8#12 false (dst' + 8#64) (by simp [hr]) rfl hfm1.fAdd
      (by simp [h0]) ?_
    refine step_subImm (pcBase + 3) .x1 .x1 8#12 false (BitVec.ofNat 64 (8 * k)) (by simp [hr]) rfl hfm1.fSub
      (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
            show (1#5 == 31#5) = false by decide, show (1#5 == 0#5) = false by decide,
            Bool.false_eq_true, ↓reduceIte, setMem_readReg64, h1,
            show BitVec.zeroExtend 64 8#12 = BitVec.ofNat 64 8 from rfl]
          rw [bv64_sub_ofNat (by omega) hkLt]; congr 1) ?_
    refine step_b (pcBase + 4) pcBase 0xfffffffffffffff0#64 (by simp [hr]) rfl hfm1.fB ?_
      (pcAt_back_mul4 pcBase 4 0xfffffffffffffff0#64 (by decide))
    apply with_state; intro s1 hs1
    refine hnext s1
      ⟨⟨by rw [hs1]; simp [hr], by rw [hs1]; rfl,
        fun m' hkf => hf m' (keepsFrozen_trans hf1.1 (by simpa [hs1] using hkf)),
        by rw [hs1]; simp [readReg64_writeReg64_gpr],
        by rw [hs1]; simp [readReg64_writeReg64_gpr],
        by rw [hs1]; simp [readReg64_writeReg64_gpr, h30]⟩,
       by rw [hs1]; exact hf1, by rw [hs1]; rfl,
       fun r hr0 hr1 => by
         rw [hs1]; by_cases h31 : r = 31#5; · subst h31; rfl
         · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne hr0, beq_false_of_ne hr1]⟩
      (by rw [hs1]; rfl) (by rw [hs1])
  · intro s' ⟨hrun', hpc', hf', hos', hreg'⟩ hdev' hzero' hout'
    exact hcont s' hrun' hpc' hf' hzero' hout' hos' hdev' hreg'

/-- Instruction fetches for the 8-instruction `fn_memcpy8` leaf (`pcBase .. pcBase + 7`)
    parameterized by its scratch register `scratch` (`3#5` in `Spatial`, `9#5` in `Llm`). -/
structure FnMemcpy8Fetches (m : Arm64.Memory) (pcBase : Nat) (scratch : BitVec 5) : Prop where
  fCbz  : baseCpuProgram.fetchMem m (pcAt pcBase) = some (.cbz .W64 false .x2 0x1c#64)
  fLdr  : baseCpuProgram.fetchMem m (pcAt (pcBase + 1)) = some (.ldr .W64 .X64 false (.gpr scratch) (.Offset .x1 0#64))
  fStr  : baseCpuProgram.fetchMem m (pcAt (pcBase + 2)) = some (.str .X64 (.gpr scratch) (.Offset .x0 0#64))
  fAdd0 : baseCpuProgram.fetchMem m (pcAt (pcBase + 3)) = some (.addSubImm .W64 .ADD .x0 .x0 8#12 false)
  fAdd1 : baseCpuProgram.fetchMem m (pcAt (pcBase + 4)) = some (.addSubImm .W64 .ADD .x1 .x1 8#12 false)
  fSub  : baseCpuProgram.fetchMem m (pcAt (pcBase + 5)) = some (.addSubImm .W64 .SUB .x2 .x2 8#12 false)
  fB    : baseCpuProgram.fetchMem m (pcAt (pcBase + 6)) = some (.b 0xffffffffffffffe8#64)
  fRet  : baseCpuProgram.fetchMem m (pcAt (pcBase + 7)) = some (.ret (.gpr 30#5))

private abbrev FnMemcpy8Pre (pcBase : Nat) (scratch : BitVec 5) (retPc : BitVec 64)
    (k : Nat) (dst src : BitVec 64) (s : VaneState) : Prop :=
  s.cpu.status = .Running ∧ s.cpu.pc = pcAt pcBase ∧
  (∀ m', s.cpu.mem.KeepsFrozen m' → FnMemcpy8Fetches m' pcBase scratch) ∧
  s.cpu.readReg64 .x0 = dst ∧ s.cpu.readReg64 .x1 = src ∧
  s.cpu.readReg64 .x2 = BitVec.ofNat 64 (8 * k) ∧ s.cpu.readReg64 (.gpr 30#5) = retPc

private abbrev FnMemcpy8Post (scratch : BitVec 5) (retPc : BitVec 64) (s0 s1 : VaneState) : Prop :=
  s1.cpu.status = .Running ∧ s1.cpu.pc = retPc ∧ MemFramePreserved s0.cpu.mem s1.cpu.mem ∧
  s1.cpu.os = s0.cpu.os ∧
  (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ scratch →
    s1.cpu.readReg64 (.gpr r) = s0.cpu.readReg64 (.gpr r))

private abbrev FnMemcpy8StepPost (pcBase : Nat) (scratch : BitVec 5) (retPc : BitVec 64)
    (k : Nat) (dst src : BitVec 64) (s0 s1 : VaneState) : Prop :=
  FnMemcpy8Pre pcBase scratch retPc k (dst + 8#64) (src + 8#64) s1 ∧
  MemFramePreserved s0.cpu.mem s1.cpu.mem ∧ s1.cpu.os = s0.cpu.os ∧
  (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ scratch →
    s1.cpu.readReg64 (.gpr r) = s0.cpu.readReg64 (.gpr r))

private theorem fn_memcpy8_base {target : TaskStream.Target}
    (pcBase : Nat) (scratch : BitVec 5) (retPc : BitVec 64)
    (done : VaneState → List VaneEffect → Prop) (s : VaneState) (tr : List VaneEffect) (dst src : BitVec 64)
    (hpre : FnMemcpy8Pre pcBase scratch retPc 0 dst src s)
    (hnext : ∀ s', FnMemcpy8Post scratch retPc s s' → s'.cpu.mem = s.cpu.mem → s'.dev = s.dev →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  rcases hpre with ⟨hr, hp, hf, _, _, h2, h30⟩
  have hf0 := hf s.cpu.mem (keepsFrozen_refl _)
  refine step_cbz_true pcBase (pcBase + 7) .x2 0x1c#64 hr hp hf0.fCbz (by simpa using h2) ?_
    (pcAt_add_mul4 pcBase 7)
  refine step_ret_core (pcBase + 7) retPc (by simp [hr]) rfl hf0.fRet (by simp [h30]) ?_
  exact hnext _ ⟨by simp [hr], rfl, MemFramePreserved.refl _, rfl, fun _ _ _ _ _ => rfl⟩ rfl rfl

private theorem fn_memcpy8_iter {target : TaskStream.Target}
    (pcBase : Nat) (scratch : BitVec 5) (retPc : BitVec 64)
    (hscr0 : scratch ≠ 0#5) (hscr1 : scratch ≠ 1#5) (hscr2 : scratch ≠ 2#5)
    (hscr30 : scratch ≠ 30#5) (hscr31 : scratch ≠ 31#5)
    (done : VaneState → List VaneEffect → Prop) (s : VaneState) (tr : List VaneEffect)
    (k : Nat) (dst src : BitVec 64) (hkLt : 8 * (k + 1) < 2 ^ 64)
    (hpre : FnMemcpy8Pre pcBase scratch retPc (k + 1) dst src s)
    (hcr8 : s.cpu.mem.canRead src 8 = true) (hcw8 : s.cpu.mem.canWrite dst 8 = true)
    (hnext : ∀ s1, FnMemcpy8StepPost pcBase scratch retPc k dst src s s1 →
      s1.cpu.mem = s.cpu.mem.write64 dst (s.cpu.mem.read64 src) → s1.dev = s.dev →
      VaneServerStepReachesTrace target done s1 tr) :
    VaneServerStepReachesTrace target done s tr := by
  rcases hpre with ⟨hr, hp, hf, h0, h1, h2, h30⟩
  have hf0 := hf s.cpu.mem (keepsFrozen_refl _)
  refine step_cbz_false pcBase .x2 0x1c#64 hr hp hf0.fCbz
    (by rw [h2]; exact bv64_ofNat_ne_zero_local (by omega) hkLt) ?_
  refine step_ldr64 (pcBase + 1) (.gpr scratch) .x1 0#64 src (s.cpu.mem.read64 src) (by simp [hr]) rfl
    hf0.fLdr (by simp [h1]) hcr8 rfl ?_ rfl
  refine step_str64 (pcBase + 2) (.gpr scratch) .x0 0#64 dst (s.cpu.mem.read64 src) (by simp [hr]) rfl
    hf0.fStr (by simp [readReg64_writeReg64_gpr, beq_false_of_ne hscr0.symm, h0])
    (by simp [readReg64_writeReg64_gpr, beq_false_of_ne hscr31]) hcw8 ?_ rfl
  have hf1 := memFramePreserved_write64 (m := s.cpu.mem) (addr := dst) (s.cpu.mem.read64 src) hcw8
  have hfm1 : FnMemcpy8Fetches (s.cpu.mem.write64 dst (s.cpu.mem.read64 src)) pcBase scratch := hf _ hf1.1
  refine step_addImm (pcBase + 3) .x0 .x0 8#12 false (dst + 8#64) (by simp [hr]) rfl hfm1.fAdd0
    (by simp [readReg64_writeReg64_gpr, beq_false_of_ne hscr0.symm, h0]) ?_
  refine step_addImm (pcBase + 4) .x1 .x1 8#12 false (src + 8#64) (by simp [hr]) rfl hfm1.fAdd1
    (by simp [readReg64_writeReg64_gpr, beq_false_of_ne hscr1.symm, h1]) ?_
  refine step_subImm (pcBase + 5) .x2 .x2 8#12 false (BitVec.ofNat 64 (8 * k)) (by simp [hr]) rfl hfm1.fSub
    (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
          show (2#5 == 31#5) = false by decide, show (2#5 == 1#5) = false by decide,
          show (2#5 == 0#5) = false by decide, beq_false_of_ne hscr2.symm,
          Bool.false_eq_true, ↓reduceIte, setMem_readReg64, h2,
          show BitVec.zeroExtend 64 8#12 = BitVec.ofNat 64 8 from rfl]
        rw [bv64_sub_ofNat (by omega) hkLt]; congr 1) ?_
  refine step_b (pcBase + 6) pcBase 0xffffffffffffffe8#64 (by simp [hr]) rfl hfm1.fB ?_
    (pcAt_back_mul4 pcBase 6 0xffffffffffffffe8#64 (by decide))
  apply with_state; intro s1 hs1
  refine hnext s1
    ⟨⟨by rw [hs1]; simp [hr], by rw [hs1]; rfl,
      fun m' hkf => hf m' (keepsFrozen_trans hf1.1 (by simpa [hs1] using hkf)),
      by rw [hs1]; simp [readReg64_writeReg64_gpr],
      by rw [hs1]; simp [readReg64_writeReg64_gpr],
      by rw [hs1]; simp [readReg64_writeReg64_gpr],
      by rw [hs1]; simp [readReg64_writeReg64_gpr, beq_false_of_ne hscr30.symm, h30]⟩,
     by rw [hs1]; exact hf1, by rw [hs1]; rfl,
     fun r hr0 hr1 hr2 hrS => by
       rw [hs1]; by_cases h31 : r = 31#5; · subst h31; rfl
       · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne hr0,
           beq_false_of_ne hr1, beq_false_of_ne hr2, beq_false_of_ne hrS]⟩
    (by rw [hs1]; rfl) (by rw [hs1])

private theorem fn_memcpy8_post_trans {pcBase : Nat} {scratch : BitVec 5} {retPc : BitVec 64}
    {k : Nat} {dst src : BitVec 64} {s s1 s2 : VaneState}
    (hsp : FnMemcpy8StepPost pcBase scratch retPc k dst src s s1)
    (hp : FnMemcpy8Post scratch retPc s1 s2) :
    FnMemcpy8Post scratch retPc s s2 :=
  ⟨hp.1, hp.2.1, hsp.2.1.trans hp.2.2.1, hp.2.2.2.1.trans hsp.2.2.1,
   fun r h0 h1 h2 hS => (hp.2.2.2.2 r h0 h1 h2 hS).trans (hsp.2.2.2 r h0 h1 h2 hS)⟩

/-- Shared `VaneSep`-backed specification of `fn_memcpy8` (`pcBase .. pcBase + 7`):
    copies `8 * q` bytes from `src` to disjoint `dst`, preserving outside memory, `os`, `dev`,
    `MemFramePreserved`, and all registers except `x0, x1, x2, scratch`. -/
theorem fn_memcpy8_core {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {pcBase : Nat} {scratch : BitVec 5} (q : Nat)
    {s : VaneState} {tr : List VaneEffect} {dst src retPc : BitVec 64}
    (hqLt : 8 * q < 2 ^ 64)
    (hdisj : ∀ i < 8 * q, ∀ j < 8 * q, dst + BitVec.ofNat 64 i ≠ src + BitVec.ofNat 64 j)
    (hrun : s.cpu.status = .Running)
    (hpc : s.cpu.pc = pcAt pcBase)
    (hfetch : ∀ m', s.cpu.mem.KeepsFrozen m' → FnMemcpy8Fetches m' pcBase scratch)
    (hx0 : s.cpu.readReg64 .x0 = dst)
    (hx1 : s.cpu.readReg64 .x1 = src)
    (hx2 : s.cpu.readReg64 .x2 = BitVec.ofNat 64 (8 * q))
    (hlr : s.cpu.readReg64 (.gpr 30#5) = retPc)
    (hcw : s.cpu.mem.canWrite dst (8 * q) = true)
    (hcr : s.cpu.mem.canRead src (8 * q) = true)
    (hcont : ∀ s',
      s'.cpu.status = .Running →
      s'.cpu.pc = retPc →
      MemFramePreserved s.cpu.mem s'.cpu.mem →
      (∀ j < 8 * q, s'.cpu.mem.read8 (dst + BitVec.ofNat 64 j) = s.cpu.mem.read8 (src + BitVec.ofNat 64 j)) →
      (∀ a, (∀ j < 8 * q, a ≠ dst + BitVec.ofNat 64 j) → s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      s'.cpu.os = s.cpu.os →
      s'.dev = s.dev →
      (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ scratch →
        s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace target done s' tr)
    (hscr0 : scratch ≠ 0#5 := by decide) (hscr1 : scratch ≠ 1#5 := by decide)
    (hscr2 : scratch ≠ 2#5 := by decide) (hscr30 : scratch ≠ 30#5 := by decide)
    (hscr31 : scratch ≠ 31#5 := by decide) :
    VaneServerStepReachesTrace target done s tr := by
  refine vaneSep_copy8_raw_loop
    (FnMemcpy8Pre pcBase scratch retPc) (FnMemcpy8Post scratch retPc) (FnMemcpy8StepPost pcBase scratch retPc)
    (fn_memcpy8_base pcBase scratch retPc)
    (fn_memcpy8_iter pcBase scratch retPc hscr0 hscr1 hscr2 hscr30 hscr31)
    (fun _ _ _ _ _ _ hsp => hsp.1) (fun _ _ _ _ _ _ _ hsp hp => fn_memcpy8_post_trans hsp hp)
    hqLt ⟨hrun, hpc, hfetch, hx0, hx1, hx2, hlr⟩ hcw hcr hdisj
    fun s' ⟨hrun', hpc', hf', hos', hreg'⟩ hdev' hcop' hout' =>
      hcont s' hrun' hpc' hf' hcop' hout' hos' hdev' hreg'

/-- Shared `VaneSep`-backed 2-buffer slice copy via `fn_memcpy8` (`vaneSep_copy8_twoBuf_slice`). -/
theorem fn_memcpy8_twoBuf_slice {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {pcBase : Nat} {scratch : BitVec 5} {s : VaneState} {tr : List VaneEffect}
    {base1 base2 retPc : BitVec 64} {n1 n2 dstOff srcOff q : Nat}
    (hva1 : base1.toNat + n1 ≤ USER_VA_LIMIT) (hva2 : base2.toNat + n2 ≤ USER_VA_LIMIT)
    (hr1 : s.cpu.mem.canRead base1 n1 = true) (hw1 : s.cpu.mem.canWrite base1 n1 = true)
    (hr2 : s.cpu.mem.canRead base2 n2 = true) (hw2 : s.cpu.mem.canWrite base2 n2 = true)
    (hdisj : base1.toNat + n1 ≤ base2.toNat ∨ base2.toNat + n2 ≤ base1.toNat)
    (hdstFit : dstOff + 8 * q ≤ n1) (hsrcFit : srcOff + 8 * q ≤ n2)
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt pcBase)
    (hfetch : ∀ m', s.cpu.mem.KeepsFrozen m' → FnMemcpy8Fetches m' pcBase scratch)
    (hx0 : s.cpu.readReg64 .x0 = base1 + BitVec.ofNat 64 dstOff)
    (hx1 : s.cpu.readReg64 .x1 = base2 + BitVec.ofNat 64 srcOff)
    (hx2 : s.cpu.readReg64 .x2 = BitVec.ofNat 64 (8 * q))
    (hlr : s.cpu.readReg64 (.gpr 30#5) = retPc)
    (hcont : ∀ s',
      s'.cpu.status = .Running → s'.cpu.pc = retPc →
      MemFramePreserved s.cpu.mem s'.cpu.mem → s'.cpu.os = s.cpu.os → s'.dev = s.dev →
      (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ scratch →
        s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      s'.cpu.mem.readBytes (base1 + BitVec.ofNat 64 dstOff) (8 * q) =
        s.cpu.mem.readBytes (base2 + BitVec.ofNat 64 srcOff) (8 * q) →
      (∀ off < n1, (off < dstOff ∨ dstOff + 8 * q ≤ off) →
        s'.cpu.mem.read8 (base1 + BitVec.ofNat 64 off) = s.cpu.mem.read8 (base1 + BitVec.ofNat 64 off)) →
      (∀ off < n2, s'.cpu.mem.read8 (base2 + BitVec.ofNat 64 off) = s.cpu.mem.read8 (base2 + BitVec.ofNat 64 off)) →
      VaneServerStepReachesTrace target done s' tr)
    (hscr0 : scratch ≠ 0#5 := by decide) (hscr1 : scratch ≠ 1#5 := by decide)
    (hscr2 : scratch ≠ 2#5 := by decide) (hscr30 : scratch ≠ 30#5 := by decide)
    (hscr31 : scratch ≠ 31#5 := by decide) :
    VaneServerStepReachesTrace target done s tr :=
  vaneSep_copy8_twoBuf_slice
    (FnMemcpy8Pre pcBase scratch retPc) (FnMemcpy8Post scratch retPc) (FnMemcpy8StepPost pcBase scratch retPc)
    (fn_memcpy8_base pcBase scratch retPc)
    (fn_memcpy8_iter pcBase scratch retPc hscr0 hscr1 hscr2 hscr30 hscr31)
    (fun _ _ _ _ _ _ hsp => hsp.1) (fun _ _ _ _ _ _ _ hsp hp => fn_memcpy8_post_trans hsp hp)
    hva1 hva2 hr1 hw1 hr2 hw2 hdisj hdstFit hsrcFit
    ⟨hrun, hpc, hfetch, hx0, hx1, hx2, hlr⟩
    fun s' ⟨hrun', hpc', hf', hos', hreg'⟩ hdev' hInEq h1Out h2Same =>
      hcont s' hrun' hpc' hf' hos' hdev' hreg' hInEq h1Out h2Same

/-- Shared `VaneSep`-backed ping-pong SHM output copy via `fn_memcpy8` (`vaneSep_copy8_pingpong_out`). -/
theorem fn_memcpy8_pingpong_out {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {pcBase : Nat} {scratch : BitVec 5} {s : VaneState} {tr : List VaneEffect}
    {bssBase shmBase retPc : BitVec 64} {bssLen shmLen slotStride srcOff outOff slotIdx q : Nat}
    (hvaBss : bssBase.toNat + bssLen ≤ USER_VA_LIMIT) (hvaShm : shmBase.toNat + shmLen ≤ USER_VA_LIMIT)
    (hrBss : s.cpu.mem.canRead bssBase bssLen = true) (hwBss : s.cpu.mem.canWrite bssBase bssLen = true)
    (hrShm : s.cpu.mem.canRead shmBase shmLen = true) (hwShm : s.cpu.mem.canWrite shmBase shmLen = true)
    (hdisj : bssBase.toNat + bssLen ≤ shmBase.toNat ∨ shmBase.toNat + shmLen ≤ bssBase.toNat)
    (hslot : slotIdx < 2) (htwo : 2 * slotStride ≤ shmLen)
    (hsrcFit : srcOff + 8 * q ≤ bssLen) (houtFit : outOff + 8 * q ≤ slotStride)
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt pcBase)
    (hfetch : ∀ m', s.cpu.mem.KeepsFrozen m' → FnMemcpy8Fetches m' pcBase scratch)
    (hx0 : s.cpu.readReg64 .x0 = shmBase + BitVec.ofNat 64 (slotIdx * slotStride + outOff))
    (hx1 : s.cpu.readReg64 .x1 = bssBase + BitVec.ofNat 64 srcOff)
    (hx2 : s.cpu.readReg64 .x2 = BitVec.ofNat 64 (8 * q))
    (hlr : s.cpu.readReg64 (.gpr 30#5) = retPc)
    (hcont : ∀ s',
      s'.cpu.status = .Running → s'.cpu.pc = retPc →
      MemFramePreserved s.cpu.mem s'.cpu.mem → s'.cpu.os = s.cpu.os → s'.dev = s.dev →
      (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ scratch →
        s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      (∀ off < bssLen, s'.cpu.mem.read8 (bssBase + BitVec.ofNat 64 off) = s.cpu.mem.read8 (bssBase + BitVec.ofNat 64 off)) →
      s'.cpu.mem.readBytes (shmBase + BitVec.ofNat 64 (slotIdx * slotStride + outOff)) (8 * q) =
        s.cpu.mem.readBytes (bssBase + BitVec.ofNat 64 srcOff) (8 * q) →
      s'.cpu.mem.readBytes (shmBase + BitVec.ofNat 64 ((1 - slotIdx) * slotStride)) slotStride =
        s.cpu.mem.readBytes (shmBase + BitVec.ofNat 64 ((1 - slotIdx) * slotStride)) slotStride →
      VaneServerStepReachesTrace target done s' tr)
    (hscr0 : scratch ≠ 0#5 := by decide) (hscr1 : scratch ≠ 1#5 := by decide)
    (hscr2 : scratch ≠ 2#5 := by decide) (hscr30 : scratch ≠ 30#5 := by decide)
    (hscr31 : scratch ≠ 31#5 := by decide) :
    VaneServerStepReachesTrace target done s tr :=
  vaneSep_copy8_pingpong_out
    (FnMemcpy8Pre pcBase scratch retPc) (FnMemcpy8Post scratch retPc) (FnMemcpy8StepPost pcBase scratch retPc)
    (fn_memcpy8_base pcBase scratch retPc)
    (fn_memcpy8_iter pcBase scratch retPc hscr0 hscr1 hscr2 hscr30 hscr31)
    (fun _ _ _ _ _ _ hsp => hsp.1) (fun _ _ _ _ _ _ _ hsp hp => fn_memcpy8_post_trans hsp hp)
    hvaBss hvaShm hrBss hwBss hrShm hwShm hdisj hslot htwo hsrcFit houtFit
    ⟨hrun, hpc, hfetch, hx0, hx1, hx2, hlr⟩
    fun s' ⟨hrun', hpc', hf', hos', hreg'⟩ hdev' hBssSame hOutBytes hOtherBytes =>
      hcont s' hrun' hpc' hf' hos' hdev' hreg' hBssSame hOutBytes hOtherBytes

end Vane.Proofs.Elf.Core.LeafMem
