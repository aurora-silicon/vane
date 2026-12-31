module

import Vane.Proofs.Elf.Server.Rodata
import all Vane.Proofs.Elf.Llm.StepRules
import Vane.Proofs.Elf.Core.LeafMem
import all Vane.Sections
public import Vane.Proofs.Elf.Llm.LeafLoopsMem
public import Vane.Proofs.Elf.Llm.Loader
public import Vane.Proofs.Elf.Llm.PlanRodata
import Vane.Proofs.Elf.Llm.Inv

public section

/-!
# LLM Startup Load-Loop Helpers (`Vane.Proofs.Elf.LlmStartupShutdownLoad`)

Memory-frame helpers, program-table and load-argument readout lemmas, section builders, and the
`LlmPreShmInv` loop invariant for the startup load loop. Submodule of
`Vane.Proofs.Elf.LlmStartupShutdown`.
-/

namespace Vane.Proofs.Elf.LlmStartupShutdown

open AsmCore
open AsmCore.Process
open Arm64
open Vane.Hwx
open Vane.Verify
open Vane.VerifiedHwx
open Vane.Sections
open Vane.Spec
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Elf
open Vane.Proofs.Elf.Decode
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.ServerLoader
open Vane.Proofs.Elf.ServerStepComb
open Vane.Proofs.Elf.ServerRodata
open Vane.Proofs.Elf.LlmStepRules
open Vane.Proofs.Elf.LlmLayout
open Vane.Proofs.Elf.LlmLoader
open Vane.Proofs.Elf.LlmPlan
open Vane.Proofs.Elf.LlmLeafLoops
open Vane.Proofs.Elf.LlmHostPack
open Vane.Proofs.Elf.LlmInv

-- ============================================================================
-- 4. Load-Loop Memory Helpers (`writeH16LoadExtSurfaceInfo`, `progTable`, `secScratch`)
-- ============================================================================

theorem memFramePreserved_writeLoadExtInfo {m : Arm64.Memory} {argPtr : BitVec 64}
    (surfaces : Array ValidatedSurface) (hw : m.canWrite argPtr H16_LOAD_EXT_ARGS_SIZE = true) :
    MemFramePreserved m (writeH16LoadExtSurfaceInfo m argPtr surfaces) ∧
    ∀ a, (∀ k < H16_LOAD_EXT_ARGS_SIZE, a ≠ argPtr + BitVec.ofNat 64 k) →
      (writeH16LoadExtSurfaceInfo m argPtr surfaces).read8 a = m.read8 a :=
  Vane.Proofs.Elf.Core.LeafMem.memFramePreserved_writeLoadExtInfo surfaces hw

theorem llmProgTable_read64 {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {ctx : LlmLoadedCtx L} {m : Arm64.Memory} (hmem : LlmMemOk L ctx m)
    {i : Nat} (hi : i < L.bundle.progs.length) :
    let p := L.bundle.progs[i]'hi
    let base := llmRodataAddr (L.progTableOff + 80 * i)
    (m.read64 (base + 0#64) = BitVec.ofNat 64 p.hwxRelOff ∧ m.canRead (base + 0#64) 8 = true) ∧
    (m.read64 (base + 8#64) = BitVec.ofNat 64 p.hwxSize ∧ m.canRead (base + 8#64) 8 = true) ∧
    (m.read64 (base + 16#64) = BitVec.ofNat 64 p.genRelOff ∧ m.canRead (base + 16#64) 8 = true) ∧
    (m.read64 (base + 24#64) = BitVec.ofNat 64 p.genSize ∧ m.canRead (base + 24#64) 8 = true) ∧
    (m.read64 (base + 32#64) = BitVec.ofNat 64 p.opRelOff ∧ m.canRead (base + 32#64) 8 = true) ∧
    (m.read64 (base + 40#64) = BitVec.ofNat 64 p.opSize ∧ m.canRead (base + 40#64) 8 = true) ∧
    (m.read64 (base + 48#64) = BitVec.ofNat 64 p.procRelOff ∧ m.canRead (base + 48#64) 8 = true) ∧
    (m.read64 (base + 56#64) = BitVec.ofNat 64 p.procSize ∧ m.canRead (base + 56#64) 8 = true) ∧
    (m.read64 (base + 64#64) = BitVec.ofNat 64 p.tpropRelOff ∧ m.canRead (base + 64#64) 8 = true) ∧
    (m.read64 (base + 72#64) = BitVec.ofNat 64 p.tpropSize ∧ m.canRead (base + 72#64) 8 = true) := by
  have hAt := L.progTable_at i hi
  have hField : ∀ (k v : Nat), BytesAt (llmProgEntryBytes (L.bundle.progs[i]'hi)) k (u64BytesLE v) →
      m.read64 (llmRodataAddr (L.progTableOff + 80 * i) + BitVec.ofNat 64 k) = BitVec.ofNat 64 v ∧
      m.canRead (llmRodataAddr (L.progTableOff + 80 * i) + BitVec.ofNat 64 k) 8 = true := by
    intro k v hsub
    rw [llmRodataAddr_add]
    exact llmRodata_read64 hmem (hAt.trans hsub)
  have hU : ∀ (a b c : List (BitVec 8)), BytesAt (a ++ b ++ c) a.length b := fun a b c =>
    (BytesAt.self_right a b).append_left
  let p := L.bundle.progs[i]'hi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hField 0 p.hwxRelOff (by unfold llmProgEntryBytes; simp only [List.append_assoc]; exact (show BytesAt (u64BytesLE p.hwxRelOff) 0 (u64BytesLE p.hwxRelOff) from ⟨by simp, fun _ _ => by simp⟩).append_left)
  · exact hField 8 p.hwxSize (by unfold llmProgEntryBytes; simpa [u64BytesLE, List.append_assoc] using hU (u64BytesLE p.hwxRelOff) (u64BytesLE p.hwxSize) _)
  · exact hField 16 p.genRelOff (by unfold llmProgEntryBytes; simpa [u64BytesLE, List.append_assoc] using hU (u64BytesLE p.hwxRelOff ++ u64BytesLE p.hwxSize) (u64BytesLE p.genRelOff) _)
  · exact hField 24 p.genSize (by unfold llmProgEntryBytes; simpa [u64BytesLE, List.append_assoc] using hU (u64BytesLE p.hwxRelOff ++ u64BytesLE p.hwxSize ++ u64BytesLE p.genRelOff) (u64BytesLE p.genSize) _)
  · exact hField 32 p.opRelOff (by unfold llmProgEntryBytes; simpa [u64BytesLE, List.append_assoc] using hU (u64BytesLE p.hwxRelOff ++ u64BytesLE p.hwxSize ++ u64BytesLE p.genRelOff ++ u64BytesLE p.genSize) (u64BytesLE p.opRelOff) _)
  · exact hField 40 p.opSize (by unfold llmProgEntryBytes; simpa [u64BytesLE, List.append_assoc] using hU (u64BytesLE p.hwxRelOff ++ u64BytesLE p.hwxSize ++ u64BytesLE p.genRelOff ++ u64BytesLE p.genSize ++ u64BytesLE p.opRelOff) (u64BytesLE p.opSize) _)
  · exact hField 48 p.procRelOff (by unfold llmProgEntryBytes; simpa [u64BytesLE, List.append_assoc] using hU (u64BytesLE p.hwxRelOff ++ u64BytesLE p.hwxSize ++ u64BytesLE p.genRelOff ++ u64BytesLE p.genSize ++ u64BytesLE p.opRelOff ++ u64BytesLE p.opSize) (u64BytesLE p.procRelOff) _)
  · exact hField 56 p.procSize (by unfold llmProgEntryBytes; simpa [u64BytesLE, List.append_assoc] using hU (u64BytesLE p.hwxRelOff ++ u64BytesLE p.hwxSize ++ u64BytesLE p.genRelOff ++ u64BytesLE p.genSize ++ u64BytesLE p.opRelOff ++ u64BytesLE p.opSize ++ u64BytesLE p.procRelOff) (u64BytesLE p.procSize) _)
  · exact hField 64 p.tpropRelOff (by unfold llmProgEntryBytes; simpa [u64BytesLE, List.append_assoc] using hU (u64BytesLE p.hwxRelOff ++ u64BytesLE p.hwxSize ++ u64BytesLE p.genRelOff ++ u64BytesLE p.genSize ++ u64BytesLE p.opRelOff ++ u64BytesLE p.opSize ++ u64BytesLE p.procRelOff ++ u64BytesLE p.procSize) (u64BytesLE p.tpropRelOff) _)
  · exact hField 72 p.tpropSize (by
      unfold llmProgEntryBytes
      have := BytesAt.self_right
        (u64BytesLE p.hwxRelOff ++ u64BytesLE p.hwxSize ++ u64BytesLE p.genRelOff ++ u64BytesLE p.genSize ++
         u64BytesLE p.opRelOff ++ u64BytesLE p.opSize ++ u64BytesLE p.procRelOff ++ u64BytesLE p.procSize ++
         u64BytesLE p.tpropRelOff) (u64BytesLE p.tpropSize)
      simpa [u64BytesLE, List.append_assoc] using this)

theorem llmReadH16LoadExtArgs_populated {spec buf srv} (L : CompiledLlmLayout spec buf srv)
    {m : Arm64.Memory} {off : Nat} (hbound : off + 248 ≤ L.seg1MemSz)
    (hzero : ∀ k < 248, m.read8 (llmBssAddr L (off + k)) = 0#8)
    (hwxPtr hwxSize sectionsPtr : BitVec 64) :
    let base := llmBssAddr L off
    let m4 := (((m.write64 base hwxPtr).write64 (base + 8#64) hwxSize).write64
      (base + 16#64) sectionsPtr).write64 (base + 24#64) 4#64
    let args := readH16LoadExtArgs m4 base
    args.hwxPtr = hwxPtr ∧ args.hwxSize = hwxSize ∧ args.sectionsPtr = sectionsPtr ∧
    args.sectionCount = SECTIONS_COUNT ∧ args.flags = 0#32 ∧
    args.bankCount = 0#8 ∧ args.reserved = [0#8, 0#8, 0#8] ∧
    args.externalSurfacesPtr = 0#64 ∧ args.externalSurfaceCount = 0#32 ∧ args.externalPad = 0#32 := by
  have _ := hbound
  exact Vane.Proofs.Elf.Core.LeafMem.readH16LoadExtArgs_populated
    (fun k hk => by rw [llmBssAddr_add]; exact hzero k hk) hwxPtr hwxSize sectionsPtr

theorem llmReadLoadSections_from_weights {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {m : Arm64.Memory} {wBase : BitVec 64} {secBase : BitVec 64}
    (hwm : WeightsMappedOk L m wBase srv.bundleBytes.size)
    {p : LlmProgBundleLayout} {vh : VerifiedHwx}
    (hpb : LlmProgBound srv.bundleBytes p vh)
    (hS0 : readH16Section m secBase = { kind := 1#32, size := BitVec.ofNat 32 p.genSize, dataPtr := wBase + BitVec.ofNat 64 p.genRelOff })
    (hS1 : readH16Section m (secBase + 16#64) = { kind := 2#32, size := BitVec.ofNat 32 p.opSize, dataPtr := wBase + BitVec.ofNat 64 p.opRelOff })
    (hS2 : readH16Section m (secBase + 32#64) = { kind := 3#32, size := BitVec.ofNat 32 p.procSize, dataPtr := wBase + BitVec.ofNat 64 p.procRelOff })
    (hS3 : readH16Section m (secBase + 48#64) = { kind := 4#32, size := BitVec.ofNat 32 p.tpropSize, dataPtr := wBase + BitVec.ofNat 64 p.tpropRelOff }) :
    readLoadSections m (readH16Sections m secBase 4) = .ok vh.sections := by
  have hList : readH16Sections m secBase 4 =
      [ { kind := 1#32, size := BitVec.ofNat 32 p.genSize, dataPtr := wBase + BitVec.ofNat 64 p.genRelOff },
        { kind := 2#32, size := BitVec.ofNat 32 p.opSize, dataPtr := wBase + BitVec.ofNat 64 p.opRelOff },
        { kind := 3#32, size := BitVec.ofNat 32 p.procSize, dataPtr := wBase + BitVec.ofNat 64 p.procRelOff },
        { kind := 4#32, size := BitVec.ofNat 32 p.tpropSize, dataPtr := wBase + BitVec.ofNat 64 p.tpropRelOff } ] := by
    have ha2 : secBase + 16#64 + 16#64 = secBase + 32#64 := by rw [BitVec.add_assoc]; rfl
    have ha3 : secBase + 32#64 + 16#64 = secBase + 48#64 := by rw [BitVec.add_assoc]; rfl
    simp only [readH16Sections, ha2, ha3, hS0, hS1, hS2, hS3]
  have hFind : ∀ (ba : ByteArray) (secOff secSz : Nat) (kind : BitVec 32),
      secSz = ba.size → SectionBytesValid ba → BytesAt (baBytes srv.bundleBytes) secOff (baBytes ba) →
      ∀ (l : List H16Section),
        l.find? (fun s => s.kind == kind) = some { kind := kind, size := BitVec.ofNat 32 secSz, dataPtr := wBase + BitVec.ofNat 64 secOff } →
        findSectionByKind m l kind = .ok ba := by
    intro ba secOff secSz kind hsz hv hat l hf
    obtain ⟨hrd, hcr⟩ := hwm.bytesAt_mem hat
    rw [baBytes_length] at hrd hcr
    have hfit : secOff + ba.size ≤ srv.bundleBytes.size := by
      have := hat.1; rwa [baBytes_length, baBytes_length] at this
    have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
    have hVa := hwm.vaLimit
    have hrng : userRangeOk (wBase + BitVec.ofNat 64 secOff) ba.size = true := by
      unfold userRangeOk
      have htn : (wBase + BitVec.ofNat 64 secOff).toNat = wBase.toNat + secOff := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [htn]; simp; omega
    have hmax32 : ba.size < 2 ^ 32 := by
      have hmax := hv.2.1; unfold maxSectionSize at hmax; omega
    exact Vane.Proofs.Elf.Core.LeafMem.findSectionByKind_of_readBytes hsz hv hmax32 hrng hcr
      (by rw [hrd, bytesToByteArray_baBytes]) hf
  unfold readLoadSections; rw [hList]
  rw [hFind vh.sections.generic p.genRelOff p.genSize SECTION_GENERIC hpb.hGenSz hpb.hGenV hpb.hGenAt _ rfl,
      hFind vh.sections.operation p.opRelOff p.opSize SECTION_OPERATION hpb.hOpSz hpb.hOpV hpb.hOpAt _ rfl,
      hFind vh.sections.procedure p.procRelOff p.procSize SECTION_PROCEDURE hpb.hProcSz hpb.hProcV hpb.hProcAt _ rfl,
      hFind vh.sections.textProperties p.tpropRelOff p.tpropSize SECTION_TEXT_PROPERTIES hpb.hTpropSz hpb.hTpropV hpb.hTpropAt _ rfl]

private theorem llmWriteOneSection_props (m : Arm64.Memory) (secAddr : BitVec 64)
    (kind sz : Nat) (ptr : BitVec 64)
    (hcw : m.canWrite secAddr 16 = true) :
    let m1 := m.write32 secAddr (BitVec.ofNat 32 kind)
    let m2 := m1.write32 (secAddr + 4#64) (BitVec.ofNat 32 sz)
    let m3 := m2.write64 (secAddr + 8#64) ptr
    MemFramePreserved m m3 ∧
    readH16Section m3 secAddr = { kind := BitVec.ofNat 32 kind, size := BitVec.ofNat 32 sz, dataPtr := ptr } ∧
    ∀ a, (∀ k < 16, a ≠ secAddr + BitVec.ofNat 64 k) → m3.read8 a = m.read8 a := by
  have hcw0 : m.canWrite secAddr 4 = true := by simpa using canWrite_subrange hcw (off := 0) (sub := 4) (by omega)
  have hf1 := memFramePreserved_write32 (BitVec.ofNat 32 kind) hcw0
  have hcw4 := hf1.canWrite (canWrite_subrange hcw (off := 4) (sub := 4) (by omega))
  have hf2 := memFramePreserved_write32 (BitVec.ofNat 32 sz) hcw4
  have hcw8 := (hf1.trans hf2).canWrite (canWrite_subrange hcw (off := 8) (sub := 8) (by omega))
  have hf3 := memFramePreserved_write64 ptr hcw8
  have hAddrDisj : ∀ o1 l1 o2 l2, o1 + l1 ≤ 16 → o2 + l2 ≤ 16 → (o1 + l1 ≤ o2 ∨ o2 + l2 ≤ o1) →
      ∀ k1 < l1, ∀ k2 < l2, secAddr + BitVec.ofNat 64 o1 + BitVec.ofNat 64 k1 ≠ secAddr + BitVec.ofNat 64 o2 + BitVec.ofNat 64 k2 := by
    intro o1 l1 o2 l2 h1 h2 hd k1 hk1 k2 hk2 heq
    rw [BitVec.add_assoc, bv64_add_ofNat, BitVec.add_assoc, bv64_add_ofNat] at heq
    have hsub := congrArg (fun x => (x - secAddr).toNat) heq
    simp only [BitVec.add_comm secAddr, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show o1 + k1 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show o2 + k2 < 2 ^ 64 by omega)] at hsub
    rcases hd with h | h <;> omega
  refine ⟨(hf1.trans hf2).trans hf3, ?_, fun a ha => ?_⟩
  · unfold readH16Section
    have r0 : (((m.write32 secAddr (BitVec.ofNat 32 kind)).write32 (secAddr + 4#64) (BitVec.ofNat 32 sz)).write64 (secAddr + 8#64) ptr).read32 secAddr =
        BitVec.ofNat 32 kind := by
      rw [read32_eq_of_read8 (m2 := m.write32 secAddr (BitVec.ofNat 32 kind)) fun k hk => by
        rw [read8_write64_ne _ _ fun j hj => by simpa using hAddrDisj 0 4 8 8 (by omega) (by omega) (Or.inl (by omega)) k hk j hj,
            read8_write32_ne _ _ fun j hj => by simpa using hAddrDisj 0 4 4 4 (by omega) (by omega) (Or.inl (by omega)) k hk j hj]]
      exact read32_write32_self _ _ _
    have r4 : (((m.write32 secAddr (BitVec.ofNat 32 kind)).write32 (secAddr + 4#64) (BitVec.ofNat 32 sz)).write64 (secAddr + 8#64) ptr).read32 (secAddr + 4#64) =
        BitVec.ofNat 32 sz := by
      rw [read32_eq_of_read8 (m2 := (m.write32 secAddr (BitVec.ofNat 32 kind)).write32 (secAddr + 4#64) (BitVec.ofNat 32 sz)) fun k hk =>
        read8_write64_ne _ _ fun j hj => hAddrDisj 4 4 8 8 (by omega) (by omega) (Or.inl (by omega)) k hk j hj]
      exact read32_write32_self _ _ _
    have r8 : (((m.write32 secAddr (BitVec.ofNat 32 kind)).write32 (secAddr + 4#64) (BitVec.ofNat 32 sz)).write64 (secAddr + 8#64) ptr).read64 (secAddr + 8#64) = ptr :=
      read64_write64_self _ _ _
    simp only [r0, r4, r8]
  · rw [read8_write64_ne _ _ fun j hj => by rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat]; exact ha (8 + j) (by omega),
        read8_write32_ne _ _ fun j hj => by rw [BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat]; exact ha (4 + j) (by omega),
        read8_write32_ne _ _ fun j hj => ha j (by omega)]

-- ============================================================================
-- 5. Startup Load Loop (`pcAt 20 → 85`)
-- ============================================================================

/-- Pre-`mmap(fd 3)` startup loop invariant after `loaded` programs (`0 ≤ loaded ≤ numProgs`) have
    been opened and loaded on ANE fds `5 .. 5 + loaded - 1`, with `WEIGHTS_FD` mapped at `wBase`. -/
structure LlmPreShmInv {spec buf srv} (P : CompiledLlmPlan spec buf srv)
    (ctx : LlmLoadedCtx P.L) (s : VaneState) (tr : List VaneEffect)
    (loaded : Nat) (wBase : BitVec 64) (wt : ExternalWeightsState) (shm : ShmSlotState) : Prop where
  running : s.cpu.status = .Running
  memOk : LlmMemOk P.L ctx s.cpu.mem
  wtMapped : WeightsMappedOk P.L s.cpu.mem wBase srv.bundleBytes.size
  permOutW : ∀ a : BitVec 64, (a.toNat < wBase.toNat ∨ wBase.toNat + srv.bundleBytes.size ≤ a.toNat) →
    s.cpu.mem.perm a = ctx.s0.mem.perm a
  loadedLe : loaded ≤ P.L.bundle.numProgs
  x19 : s.cpu.readReg64 (.gpr 19#5) = BitVec.ofNat 64 LLM_CFG_VADDR
  x20 : s.cpu.readReg64 (.gpr 20#5) = llmBssAddr P.L P.L.bundle.bss.slotFdsOff
  x21 : s.cpu.readReg64 (.gpr 21#5) = BitVec.ofNat 64 loaded
  x22 : s.cpu.readReg64 (.gpr 22#5) = wBase
  x23 : s.cpu.readReg64 (.gpr 23#5) = llmBssAddr P.L P.L.bundle.bss.loadArgsOff
  x24 : s.cpu.readReg64 (.gpr 24#5) = BitVec.ofNat 64 P.L.bundle.numProgs
  x25 : s.cpu.readReg64 (.gpr 25#5) = llmRodataAddr (P.L.progTableOff + 80 * loaded)
  x28 : s.cpu.readReg64 (.gpr 28#5) = 0#64
  traceNil : s.cpu.os.trace = []
  stdinPos0 : s.cpu.os.fs.stdinPos = 0
  stdioClosed0 : s.cpu.os.fs.stdioClosed = 0#3
  stdinQueueNil : s.cpu.os.fs.stdinQueue = []
  fd0 : ∃ d0, s.cpu.os.fs.fds 0#64 = some d0 ∧ d0.kind = .stdio ∧ d0.accMode.canRead = true
  fd1 : ∃ d1, s.cpu.os.fs.fds 1#64 = some d1 ∧ d1.kind = .stdio ∧ d1.accMode.canWrite = true
  fd3 : ∃ d3, s.cpu.os.fs.fds 3#64 = some d3 ∧ d3.kind = .custom SHM_SLOT_TAG
  fd4 : ∃ d4, s.cpu.os.fs.fds 4#64 = some d4 ∧ d4.kind = .custom WEIGHTS_FD_TAG
  aneOpen : ∀ j < loaded, isAneFd s.cpu.os (BitVec.ofNat 64 (5 + j)) = true
  fdsFree : ∀ n, 5 + loaded ≤ n → n < AsmCore.FsState.maxOpenFds →
    s.cpu.os.fs.fds (BitVec.ofNat 64 n) = none
  slotFdsMem : ∀ j < loaded,
    s.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * j)) = BitVec.ofNat 64 (5 + j)
  bssAboveReqZero : ∀ off, P.L.bundle.bss.reqBufOff ≤ off → off < P.L.seg1MemSz →
    s.cpu.mem.read8 (llmBssAddr P.L off) = 0#8
  aneSlots : ∀ j (hj : j < loaded),
    let vh := P.progVh j (P.progsLen.symm ▸ Nat.lt_of_lt_of_le hj loadedLe)
    ∃ prog : AneLoadedProg,
      s.dev.ane.slots (BitVec.ofNat 64 (5 + j)) = some (some prog) ∧
      prog.hwx = vh.hwx ∧ prog.info = vh.info ∧ prog.sections = vh.sections ∧
      verifyHwxTasksWithFootprints prog.hwx prog.info true = .ok (prog.summary, prog.fps)
  slotsNoneOut : ∀ fd, (∀ j < loaded, fd ≠ BitVec.ofNat 64 (5 + j)) → s.dev.ane.slots fd = none
  dmabufsNone : s.dev.ane.dmabufs = (fun _ => none)
  fencesNone : s.dev.ane.fences = (fun _ => none)
  shmEq : s.dev.ane.shm = some shm
  wtEq : s.dev.ane.weights = some { wt with mappedBase := some wBase, mappedLen := srv.bundleBytes.size }
  deviceFaultNone : s.dev.ane.deviceFault = none
  loadsTotalEq : s.dev.ane.loadsTotal = loaded
  openCnt : aneOpenCount tr = loaded
  loadCnt : aneLoadCount tr = loaded
  closeCnt : aneCloseCount tr = 0
  execCnt : accelExecCount tr = 0

theorem llm_allocFd_next {fs : AsmCore.FsState} {loaded : Nat}
    (hFd3 : ∃ d3, fs.fds 3#64 = some d3)
    (hFd4 : ∃ d4, fs.fds 4#64 = some d4)
    (hOpen : ∀ j < loaded, (fs.fds (BitVec.ofNat 64 (5 + j))).isSome = true)
    (hFree : fs.fds (BitVec.ofNat 64 (5 + loaded)) = none)
    (hLt : 5 + loaded < AsmCore.FsState.maxOpenFds) :
    fs.allocFd = some (BitVec.ofNat 64 (5 + loaded)) := by
  rw [show (5 + loaded : Nat) = 3 + (loaded + 2) by omega]
  apply allocFd_eq_of_prefix (by omega)
  · intro j hj hnone
    match j with
    | 0 => rcases hFd3 with ⟨d3, hd3⟩; simp [hd3] at hnone
    | 1 => rcases hFd4 with ⟨d4, hd4⟩; simp [hd4] at hnone
    | j' + 2 =>
      have h := hOpen j' (by omega)
      rw [show 3 + (j' + 2) = 5 + j' by omega] at hnone
      simp [hnone] at h
  · rw [show 3 + (loaded + 2) = 5 + loaded by omega]; exact hFree

/-- Isolated 7-instruction helper writing one `H16Section` entry (`kind, sz, wBase + rel`) at
    `secAddr + 16 * slot` (used 4× by `llm_build_4_sections`). -/
private theorem llm_build_one_section {target : TaskStream.Target} {spec buf srv}
    {P : CompiledLlmPlan spec buf srv} {ctx : LlmLoadedCtx P.L}
    {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect} {wBase secAddr : BitVec 64}
    {idx0 kind sz rel loaded slot : Nat} {szOff relOff : BitVec 64}
    {immKind : BitVec 16}
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt idx0)
    (hmem : LlmMemOk P.L ctx s.cpu.mem)
    (hx9 : s.cpu.readReg64 .x9 = secAddr)
    (hx22 : s.cpu.readReg64 (.gpr 22#5) = wBase)
    (hx25 : s.cpu.readReg64 (.gpr 25#5) = llmRodataAddr (P.L.progTableOff + 80 * loaded))
    (hcw : s.cpu.mem.canWrite (secAddr + BitVec.ofNat 64 (16 * slot)) 16 = true)
    (hSzFr : FrozenRead64 s.cpu.mem (llmRodataAddr (P.L.progTableOff + 80 * loaded) + szOff) (BitVec.ofNat 64 sz))
    (hRelFr : FrozenRead64 s.cpu.mem (llmRodataAddr (P.L.progTableOff + 80 * loaded) + relOff) (BitVec.ofNat 64 rel))
    (hImmK : immKind.zeroExtend 64 <<< 0 = BitVec.ofNat 64 kind)
    (h0lt : idx0 < LLM_START_INSTR_COUNT) (h0e : asmInstrToArm64 (llmServerStartInstrAt idx0) = .moveWide .W64 .MOVZ .x10 immKind 0)
    (h1lt : idx0 + 1 < LLM_START_INSTR_COUNT) (h1e : asmInstrToArm64 (llmServerStartInstrAt (idx0 + 1)) = .str .W32 .x10 (.Offset .x9 (BitVec.ofNat 64 (16 * slot))))
    (h2lt : idx0 + 2 < LLM_START_INSTR_COUNT) (h2e : asmInstrToArm64 (llmServerStartInstrAt (idx0 + 2)) = .ldr .W64 .X64 false .x10 (.Offset (.gpr 25#5) szOff))
    (h3lt : idx0 + 3 < LLM_START_INSTR_COUNT) (h3e : asmInstrToArm64 (llmServerStartInstrAt (idx0 + 3)) = .str .W32 .x10 (.Offset .x9 (BitVec.ofNat 64 (16 * slot) + 4#64)))
    (h4lt : idx0 + 4 < LLM_START_INSTR_COUNT) (h4e : asmInstrToArm64 (llmServerStartInstrAt (idx0 + 4)) = .ldr .W64 .X64 false .x10 (.Offset (.gpr 25#5) relOff))
    (h5lt : idx0 + 5 < LLM_START_INSTR_COUNT) (h5e : asmInstrToArm64 (llmServerStartInstrAt (idx0 + 5)) = .addSubShift .W64 .ADD .x10 .x10 (.gpr 22#5) .LSL 0)
    (h6lt : idx0 + 6 < LLM_START_INSTR_COUNT) (h6e : asmInstrToArm64 (llmServerStartInstrAt (idx0 + 6)) = .str .X64 .x10 (.Offset .x9 (BitVec.ofNat 64 (16 * slot) + 8#64)))
    (hcont : ∀ s',
      s'.cpu.status = .Running →
      s'.cpu.pc = pcAt (idx0 + 7) →
      MemFramePreserved s.cpu.mem s'.cpu.mem →
      s'.cpu.os = s.cpu.os →
      s'.dev = s.dev →
      s'.cpu.readReg64 .x9 = secAddr →
      (∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 → s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      readH16Section s'.cpu.mem (secAddr + BitVec.ofNat 64 (16 * slot)) =
        { kind := BitVec.ofNat 32 kind, size := BitVec.ofNat 32 sz, dataPtr := wBase + BitVec.ofNat 64 rel } →
      (∀ a, (∀ k < 16, a ≠ secAddr + BitVec.ofNat 64 (16 * slot) + BitVec.ofNat 64 k) →
        s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  let dst := secAddr + BitVec.ofNat 64 (16 * slot)
  have hcode := hmem.codeLoaded
  have hTrunc : ∀ n : Nat, (BitVec.ofNat 64 n).truncate 32 = BitVec.ofNat 32 n := fun n => by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
  obtain ⟨hfAll, hRead, hOut⟩ := llmWriteOneSection_props s.cpu.mem dst kind sz (wBase + BitVec.ofNat 64 rel) hcw
  have hcw0 : s.cpu.mem.canWrite dst 4 = true := by simpa using canWrite_subrange hcw (off := 0) (sub := 4) (by omega)
  refine ls_movz idx0 .x10 immKind 0 (BitVec.ofNat 64 kind) hrun hpc hcode ?_ h0lt h0e hImmK
  refine ls_str32 (idx0 + 1) .x10 .x9 (BitVec.ofNat 64 (16 * slot)) dst (BitVec.ofNat 32 kind)
    (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx9, dst])
    (by simp [readReg64_writeReg64_gpr, hTrunc]) hcw0 ?_ h1lt h1e
  have hfA := memFramePreserved_write32 (m := s.cpu.mem) (addr := dst) (BitVec.ofNat 32 kind) hcw0
  have hSzA := hSzFr.of_frame hfA
  refine ls_ldr64 (idx0 + 2) .x10 (.gpr 25#5) szOff _ (BitVec.ofNat 64 sz) (by simp [hrun]) rfl (hfA.codeLoaded hcode)
    (by simp [readReg64_writeReg64_gpr, hx25]) hSzA.1 hSzA.2.1 ?_ h2lt h2e
  have hcw4 := hfA.canWrite (canWrite_subrange hcw (off := 4) (sub := 4) (by omega))
  refine ls_str32 (idx0 + 3) .x10 .x9 (BitVec.ofNat 64 (16 * slot) + 4#64) (dst + 4#64) (BitVec.ofNat 32 sz)
    (by simp [hrun]) rfl (hfA.codeLoaded hcode)
    (by simp [readReg64_writeReg64_gpr, hx9, dst, BitVec.add_assoc])
    (by simp [readReg64_writeReg64_gpr, hTrunc]) hcw4 ?_ h3lt h3e
  have hfB := hfA.trans (memFramePreserved_write32 (BitVec.ofNat 32 sz) hcw4)
  have hRelB := hRelFr.of_frame hfB
  refine ls_ldr64 (idx0 + 4) .x10 (.gpr 25#5) relOff _ (BitVec.ofNat 64 rel) (by simp [hrun]) rfl (hfB.codeLoaded hcode)
    (by simp [readReg64_writeReg64_gpr, hx25]) hRelB.1 hRelB.2.1 ?_ h4lt h4e
  refine ls_addRegLsl (idx0 + 5) .x10 .x10 (.gpr 22#5) 0 (wBase + BitVec.ofNat 64 rel)
    (by simp [hrun]) rfl (hfB.codeLoaded hcode) (by simp [readReg64_writeReg64_gpr, hx22, BitVec.add_comm]) ?_ h5lt h5e
  have hcw8 := hfB.canWrite (canWrite_subrange hcw (off := 8) (sub := 8) (by omega))
  refine ls_str64 (idx0 + 6) .x10 .x9 (BitVec.ofNat 64 (16 * slot) + 8#64) (dst + 8#64) (wBase + BitVec.ofNat 64 rel)
    (by simp [hrun]) rfl (hfB.codeLoaded hcode)
    (by simp [readReg64_writeReg64_gpr, hx9, dst, BitVec.add_assoc])
    (by simp [readReg64_writeReg64_gpr]) hcw8 ?_ h6lt h6e
  refine hcont _ (by simp [hrun]) (by simp [Nat.add_assoc]) hfAll rfl rfl
    (by simp [readReg64_writeReg64_gpr, hx9]) ?_ hRead hOut
  intro r hr1 hr2
  have hne10 : r ≠ 10#5 := fun h => by subst h; simp at hr1
  have hne31 : r ≠ 31#5 := fun h => by subst h; simp at hr2
  simp [readReg64_writeReg64_gpr, beq_false_of_ne hne10, beq_false_of_ne hne31]

theorem readH16Section_eq_of_read8 {m1 m2 : Arm64.Memory} {a : BitVec 64}
    (heq : ∀ k < 16, m1.read8 (a + BitVec.ofNat 64 k) = m2.read8 (a + BitVec.ofNat 64 k)) :
    readH16Section m1 a = readH16Section m2 a := by
  unfold readH16Section
  congr 1
  · exact read32_eq_of_read8 fun k hk => heq k (by omega)
  · exact read32_eq_of_read8 fun k hk => by
      rw [BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat]
      exact heq (4 + k) (by omega)
  · exact read64_eq_of_read8 fun k hk => by
      rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat]
      exact heq (8 + k) (by omega)

/-- Isolated helper for instructions `38..66`: populates all 4 `H16Section` descriptors at
    `secAddr = loadArgs + 256` from `progTable[loaded]` and `wBase`, returning at `pcAt 67`. -/
theorem llm_build_4_sections {target : TaskStream.Target} {spec buf srv}
    {P : CompiledLlmPlan spec buf srv} {ctx : LlmLoadedCtx P.L}
    {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect} {wBase : BitVec 64} {loaded : Nat}
    (hltProgs : loaded < P.L.bundle.progs.length)
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt 38)
    (hmem : LlmMemOk P.L ctx s.cpu.mem)
    (hx22 : s.cpu.readReg64 (.gpr 22#5) = wBase)
    (hx23 : s.cpu.readReg64 (.gpr 23#5) = llmBssAddr P.L P.L.bundle.bss.loadArgsOff)
    (hx25 : s.cpu.readReg64 (.gpr 25#5) = llmRodataAddr (P.L.progTableOff + 80 * loaded))
    (hcont : ∀ s',
      s'.cpu.status = .Running →
      s'.cpu.pc = pcAt 67 →
      MemFramePreserved s.cpu.mem s'.cpu.mem →
      s'.cpu.os = s.cpu.os →
      s'.dev = s.dev →
      s'.cpu.readReg64 .x9 = llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 256) →
      (∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 → s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      readH16Section s'.cpu.mem (llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 256)) =
        { kind := 1#32, size := BitVec.ofNat 32 (P.L.bundle.progs[loaded]'hltProgs).genSize,
          dataPtr := wBase + BitVec.ofNat 64 (P.L.bundle.progs[loaded]'hltProgs).genRelOff } →
      readH16Section s'.cpu.mem (llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 256) + 16#64) =
        { kind := 2#32, size := BitVec.ofNat 32 (P.L.bundle.progs[loaded]'hltProgs).opSize,
          dataPtr := wBase + BitVec.ofNat 64 (P.L.bundle.progs[loaded]'hltProgs).opRelOff } →
      readH16Section s'.cpu.mem (llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 256) + 32#64) =
        { kind := 3#32, size := BitVec.ofNat 32 (P.L.bundle.progs[loaded]'hltProgs).procSize,
          dataPtr := wBase + BitVec.ofNat 64 (P.L.bundle.progs[loaded]'hltProgs).procRelOff } →
      readH16Section s'.cpu.mem (llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 256) + 48#64) =
        { kind := 4#32, size := BitVec.ofNat 32 (P.L.bundle.progs[loaded]'hltProgs).tpropSize,
          dataPtr := wBase + BitVec.ofNat 64 (P.L.bundle.progs[loaded]'hltProgs).tpropRelOff } →
      (∀ a, (∀ k < 64, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 256) + BitVec.ofNat 64 k) →
        s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  let p := P.L.bundle.progs[loaded]'hltProgs
  let secAddr : BitVec 64 := llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 256)
  have hB := P.L.bssBounds
  have hTotLe := llmBss_total_le_seg1MemSz P.L
  have hLoadArgsEnd : P.L.bundle.bss.loadArgsOff + 448 ≤ P.L.seg1MemSz := by
    have h1 := hB.region_le_total .loadArgsBlock; dsimp only [LlmBssBounds.regionRange] at h1; omega
  have hSecAdd : llmBssAddr P.L P.L.bundle.bss.loadArgsOff + 256#64 = secAddr := llmBssAddr_add P.L _ 256
  have hSecOff : ∀ k : Nat, secAddr + BitVec.ofNat 64 k = llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 256 + k) :=
    fun k => llmBssAddr_add P.L _ k
  have hcwSec : s.cpu.mem.canWrite secAddr 64 = true := hmem.canWrite_bss (by omega)
  have hSeg0Len : srv.elfBytes.length = P.L.seg0Len := by rw [P.L.elfBytes_eq, baBytes_length, P.L.buf_size]
  have hPtEnd : P.L.progTableOff + 80 * loaded + 80 ≤ P.L.seg0Len := by
    have h := (P.L.progTable_at loaded hltProgs).1
    rw [hSeg0Len, llmProgEntryBytes_length] at h; exact h
  have hPtFr : ∀ (off : Nat) (v : Nat), off + 8 ≤ 80 →
      (s.cpu.mem.read64 (llmRodataAddr (P.L.progTableOff + 80 * loaded) + BitVec.ofNat 64 off) = BitVec.ofNat 64 v ∧
       s.cpu.mem.canRead (llmRodataAddr (P.L.progTableOff + 80 * loaded) + BitVec.ofNat 64 off) 8 = true) →
      FrozenRead64 s.cpu.mem (llmRodataAddr (P.L.progTableOff + 80 * loaded) + BitVec.ofNat 64 off) (BitVec.ofNat 64 v) := by
    intro off v hfit hrc
    refine ⟨hrc.2, hrc.1, fun k hk => ?_⟩
    rw [BitVec.add_assoc, bv64_add_ofNat, llmRodataAddr_add]
    exact llmSeg0_frozen_at hmem (by omega)
  have hpt := llmProgTable_read64 hmem hltProgs
  have hFr16 := hPtFr 16 p.genRelOff (by omega) hpt.2.2.1
  have hFr24 := hPtFr 24 p.genSize (by omega) hpt.2.2.2.1
  have hFr32 := hPtFr 32 p.opRelOff (by omega) hpt.2.2.2.2.1
  have hFr40 := hPtFr 40 p.opSize (by omega) hpt.2.2.2.2.2.1
  have hFr48 := hPtFr 48 p.procRelOff (by omega) hpt.2.2.2.2.2.2.1
  have hFr56 := hPtFr 56 p.procSize (by omega) hpt.2.2.2.2.2.2.2.1
  have hFr64 := hPtFr 64 p.tpropRelOff (by omega) hpt.2.2.2.2.2.2.2.2.1
  have hFr72 := hPtFr 72 p.tpropSize (by omega) hpt.2.2.2.2.2.2.2.2.2
  have hcode := hmem.codeLoaded
  refine ls_addImm 38 .x9 (.gpr 23#5) 256#12 false secAddr hrun hpc hcode (by simp [hx23, hSecAdd]) ?_
  -- Section 0 (39..45)
  refine llm_build_one_section (wBase := wBase) (secAddr := secAddr)
    (idx0 := 39) (kind := 1) (sz := p.genSize) (rel := p.genRelOff)
    (loaded := loaded) (slot := 0) (szOff := 24#64) (relOff := 16#64) (immKind := 1#16)
    (by simp [hrun]) rfl hmem (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr, hx22]) (by simp [readReg64_writeReg64_gpr, hx25])
    (canWrite_subrange hcwSec (off := 0) (sub := 16) (by omega)) hFr24 hFr16
    (by decide)
    (by decide) rfl (by decide) rfl (by decide) rfl (by decide) rfl (by decide) rfl (by decide) rfl (by decide) rfl ?_
  intro s0 h0_run h0_pc hf0 h0_os h0_dev h0_x9 h0_reg h0_r0 h0_out
  have h0_mem := llmMemOk_of_frame hmem hf0
  have h0_x22 : s0.cpu.readReg64 (.gpr 22#5) = wBase := by rw [h0_reg 22#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr, hx22]
  have h0_x25 : s0.cpu.readReg64 (.gpr 25#5) = llmRodataAddr (P.L.progTableOff + 80 * loaded) := by rw [h0_reg 25#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr, hx25]
  -- Section 1 (46..52)
  refine llm_build_one_section (wBase := wBase) (secAddr := secAddr)
    (idx0 := 46) (kind := 2) (sz := p.opSize) (rel := p.opRelOff)
    (loaded := loaded) (slot := 1) (szOff := 40#64) (relOff := 32#64) (immKind := 2#16)
    h0_run h0_pc h0_mem h0_x9 h0_x22 h0_x25
    (hf0.canWrite (canWrite_subrange hcwSec (off := 16) (sub := 16) (by omega)))
    (hFr40.of_frame hf0) (hFr32.of_frame hf0)
    (by decide)
    (by decide) rfl (by decide) rfl (by decide) rfl (by decide) rfl (by decide) rfl (by decide) rfl (by decide) rfl ?_
  intro s1 h1_run h1_pc hf1 h1_os h1_dev h1_x9 h1_reg h1_r1 h1_out
  have hf01 := hf0.trans hf1
  have h1_mem := llmMemOk_of_frame hmem hf01
  have h1_x22 : s1.cpu.readReg64 (.gpr 22#5) = wBase := by rw [h1_reg 22#5 (by decide) (by decide), h0_x22]
  have h1_x25 : s1.cpu.readReg64 (.gpr 25#5) = llmRodataAddr (P.L.progTableOff + 80 * loaded) := by rw [h1_reg 25#5 (by decide) (by decide), h0_x25]
  -- Section 2 (53..59)
  refine llm_build_one_section (wBase := wBase) (secAddr := secAddr)
    (idx0 := 53) (kind := 3) (sz := p.procSize) (rel := p.procRelOff)
    (loaded := loaded) (slot := 2) (szOff := 56#64) (relOff := 48#64) (immKind := 3#16)
    h1_run h1_pc h1_mem h1_x9 h1_x22 h1_x25
    (hf01.canWrite (canWrite_subrange hcwSec (off := 32) (sub := 16) (by omega)))
    (hFr56.of_frame hf01) (hFr48.of_frame hf01)
    (by decide)
    (by decide) rfl (by decide) rfl (by decide) rfl (by decide) rfl (by decide) rfl (by decide) rfl (by decide) rfl ?_
  intro s2 h2_run h2_pc hf2 h2_os h2_dev h2_x9 h2_reg h2_r2 h2_out
  have hf02 := hf01.trans hf2
  have h2_mem := llmMemOk_of_frame hmem hf02
  have h2_x22 : s2.cpu.readReg64 (.gpr 22#5) = wBase := by rw [h2_reg 22#5 (by decide) (by decide), h1_x22]
  have h2_x25 : s2.cpu.readReg64 (.gpr 25#5) = llmRodataAddr (P.L.progTableOff + 80 * loaded) := by rw [h2_reg 25#5 (by decide) (by decide), h1_x25]
  -- Section 3 (60..66)
  refine llm_build_one_section (wBase := wBase) (secAddr := secAddr)
    (idx0 := 60) (kind := 4) (sz := p.tpropSize) (rel := p.tpropRelOff)
    (loaded := loaded) (slot := 3) (szOff := 72#64) (relOff := 64#64) (immKind := 4#16)
    h2_run h2_pc h2_mem h2_x9 h2_x22 h2_x25
    (hf02.canWrite (canWrite_subrange hcwSec (off := 48) (sub := 16) (by omega)))
    (hFr72.of_frame hf02) (hFr64.of_frame hf02)
    (by decide)
    (by decide) rfl (by decide) rfl (by decide) rfl (by decide) rfl (by decide) rfl (by decide) rfl (by decide) rfl ?_
  intro s3 h3_run h3_pc hf3 h3_os h3_dev h3_x9 h3_reg h3_r3 h3_out
  have hNeSec : ∀ i1 i2, i1 < 4 → i2 < 4 → i1 ≠ i2 → ∀ k1 < 16, ∀ k2 < 16,
      secAddr + BitVec.ofNat 64 (16 * i1) + BitVec.ofNat 64 k1 ≠ secAddr + BitVec.ofNat 64 (16 * i2) + BitVec.ofNat 64 k2 := by
    intro i1 i2 hi1 hi2 hne k1 hk1 k2 hk2
    rw [BitVec.add_assoc, bv64_add_ofNat, hSecOff, BitVec.add_assoc, bv64_add_ofNat, hSecOff]
    have hd : BssRangesDisjoint (P.L.bundle.bss.loadArgsOff + 256 + 16 * i1) 16 (P.L.bundle.bss.loadArgsOff + 256 + 16 * i2) 16 := by
      unfold BssRangesDisjoint
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hEq1 : P.L.bundle.bss.loadArgsOff + 256 + (16 * i1 + k1) = (P.L.bundle.bss.loadArgsOff + 256 + 16 * i1) + k1 := by omega
    have hEq2 : P.L.bundle.bss.loadArgsOff + 256 + (16 * i2 + k2) = (P.L.bundle.bss.loadArgsOff + 256 + 16 * i2) + k2 := by omega
    rw [hEq1, hEq2]
    exact llmBss_addr_ne_of_disj P.L (by omega) (by omega) hd hk1 hk2
  refine hcont s3 h3_run h3_pc (hf02.trans hf3)
    (h3_os.trans (h2_os.trans (h1_os.trans h0_os)))
    (h3_dev.trans (h2_dev.trans (h1_dev.trans h0_dev)))
    h3_x9 ?_ ?_ ?_ ?_ h3_r3 ?_
  · intro r hr1 hr2
    rw [h3_reg r hr1 hr2, h2_reg r hr1 hr2, h1_reg r hr1 hr2, h0_reg r hr1 hr2]
    have hne9 : r ≠ 9#5 := fun h => by subst h; simp at hr1
    have hne31 : r ≠ 31#5 := fun h => by subst h; simp at hr2
    simp [readReg64_writeReg64_gpr, beq_false_of_ne hne9, beq_false_of_ne hne31]
  · rw [readH16Section_eq_of_read8 (m2 := s0.cpu.mem) fun k hk => by
      rw [h3_out _ fun j hj => by simpa using hNeSec 0 3 (by omega) (by omega) (by omega) k hk j hj,
          h2_out _ fun j hj => by simpa using hNeSec 0 2 (by omega) (by omega) (by omega) k hk j hj,
          h1_out _ fun j hj => by simpa using hNeSec 0 1 (by omega) (by omega) (by omega) k hk j hj]]
    simpa using h0_r0
  · rw [readH16Section_eq_of_read8 (m2 := s1.cpu.mem) fun k hk => by
      rw [h3_out _ fun j hj => hNeSec 1 3 (by omega) (by omega) (by omega) k hk j hj,
          h2_out _ fun j hj => hNeSec 1 2 (by omega) (by omega) (by omega) k hk j hj]]
    exact h1_r1
  · rw [readH16Section_eq_of_read8 (m2 := s2.cpu.mem) fun k hk => h3_out _ fun j hj => hNeSec 2 3 (by omega) (by omega) (by omega) k hk j hj]
    exact h2_r2
  · intro a ha
    rw [h3_out a fun k hk => by rw [BitVec.add_assoc, bv64_add_ofNat]; exact ha (48 + k) (by omega),
        h2_out a fun k hk => by rw [BitVec.add_assoc, bv64_add_ofNat]; exact ha (32 + k) (by omega),
        h1_out a fun k hk => by rw [BitVec.add_assoc, bv64_add_ofNat]; exact ha (16 + k) (by omega),
        h0_out a fun k hk => by rw [BitVec.add_assoc, bv64_add_ofNat]; simpa [secAddr] using ha k (by omega)]
    rfl


end Vane.Proofs.Elf.LlmStartupShutdown
