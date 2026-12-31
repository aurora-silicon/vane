module

public import Vane.Proofs.Elf.Llm.Layout
import all Vane.Proofs.Elf.Llm.Layout
public import Vane.Elf.ServerEmit
import all Vane.Proofs.Elf.Server.Loader
import Vane.Proofs.Elf.Core.MemOk
import Vane.Proofs.Elf.Core.StepRules

public section

/-!
# Persistent LLM `VaneServer` Initial Loader, 2-Window `mmap` & Memory Readouts (`Vane.Proofs.Elf.LlmLoader`)

Delegates the shared 2-`PT_LOAD` loader, `mmap`, and memory-frame infrastructure to
`Vane.Proofs.Elf.Core.MemOk` and specializes it to `CompiledLlmLayout`:
1. `LlmLoadedCtx`, `initVaneServerState_llm_valid` (both `fd 3` `SHM_SLOT_TAG` `.rdwr` and `fd 4`
   `WEIGHTS_FD_TAG` `.rdonly`, `fds n = none` for `5 ≤ n < 1024`, zeroed `.bss`), and
   `exists_llmSrvInitValid`.
2. **2-window pigeonhole `ValidMmapAddr16K`** in `[MAX_USER_END, STACK_BASE_MIN)` (`[2^37, 2^38)`):
   - `exists_validMmapAddr16K_weights` (at `2^37`, up to `4 GiB`),
   - `exists_validMmapAddr16K_shm_after_weights` (either `2^37` or `2^37 + 5 GiB` is guaranteed
     unmapped & 16 KiB-aligned for `SHM_SLOT` up to `256 MiB`, regardless of where the `4 GiB`
     weights bundle was mapped!).
3. `LlmMemOk`, `LlmMemOk.codeLoaded` (connecting directly to `LlmCodeLoaded` & `ls_*` step rules),
   `WeightsMappedOk`, `LlmShmMappedOk`, `llmMem_after_mmap_weights`, `llmMem_after_mmap_shm`,
   `llm_bss_zero_init`, `llm_kvSlots_zero_init`, and `.rodata` readouts (`llmRodata_read64`,
   `llmCfg_read64_at`, `llmRodata_readCString_devPath`).
-/

namespace Vane.Proofs.Elf.LlmLoader

open AsmCore
open AsmCore.Process
open Arm64
open Arm64.Process
open Vane.Elf
open Vane.Elf.AArch64
open Vane.Spec
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Proofs.Elf.Decode
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Loader
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.Core.LeafMem
open Vane.Proofs.Elf.Core.MemOk
open Vane.Proofs.Elf.LlmStepRules
open Vane.Proofs.Elf.LlmLayout

-- ============================================================================
-- 1. `LlmLoadedCtx`, `initVaneServerState_llm_valid`, & `srvInitValid` Witness
-- ============================================================================

/-- Loaded initial CPU & stack context for a `CompiledLlmLayout`. -/
structure LlmLoadedCtx {spec buf srv} (L : CompiledLlmLayout spec buf srv) where
  s0 : Arm64.State
  stackRegion : Snapshot.Region
  stackBase : BitVec 64
  stackSize : Nat
  stackTop : Nat
  hStackBaseVal : stackBase = BitVec.ofNat 64 (stackTop - stackSize)
  hStackSizeLe : stackSize ≤ stackTop
  hStackTopLt : stackTop ≤ USER_VA_LIMIT
  hStackBaseFloor : STACK_BASE_MIN ≤ stackTop - stackSize
  hStackRegStart : stackTop - stackSize ≤ stackRegion.start.toNat
  hStackRegEnd : stackRegion.start.toNat + stackRegion.bytes.length = stackTop
  hmem : s0.mem = (⟨Snapshot.loadCellAt [llmSeg0Region L, llmSeg1Region L, stackRegion]⟩ : Arm64.Memory).mapZero stackBase stackSize

private def LlmLoadedCtx.toCore {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    (c : LlmLoadedCtx L) : TwoSegLoadedCtx srv.elfBytes L.seg0Len L.seg1Vaddr L.seg1MemSz :=
  ⟨c.s0, c.stackRegion, c.stackBase, c.stackSize, c.stackTop, c.hStackBaseVal, c.hStackSizeLe,
    c.hStackTopLt, c.hStackBaseFloor, c.hStackRegStart, c.hStackRegEnd, c.hmem⟩

private def LlmLoadedCtx.ofCore {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    (c : TwoSegLoadedCtx srv.elfBytes L.seg0Len L.seg1Vaddr L.seg1MemSz) : LlmLoadedCtx L :=
  ⟨c.s0, c.stackRegion, c.stackBase, c.stackSize, c.stackTop, c.hStackBaseVal, c.hStackSizeLe,
    c.hStackTopLt, c.hStackBaseFloor, c.hStackRegStart, c.hStackRegEnd, c.hmem⟩

/-- Universal `initVaneServerState` success theorem for any compiled LLM server ELF, valid Linux
    inputs, matching `SHM_SLOT` on `fd 3`, and matching `WEIGHTS_FD` on `fd 4`. -/
theorem initVaneServerState_llm_valid {spec buf srv} (L : CompiledLlmLayout spec buf srv)
    {img : ElfImage} {inputs : ProcessInputs} {srvInit : VaneServerInit}
    {shm : ShmSlotState} {wt : ExternalWeightsState}
    (hParse : Arm64.Process.ElfImage.parse srv.elfBytes = .ok img)
    (hVal : ProcessInputs.Valid inputs)
    (hShm : srvInit.shm = some shm)
    (hShmMatch : shmSlotMatchesLayout shm srv.shmSlotLayout)
    (hWt : srvInit.weights = some wt)
    (hWtFd : wt.fd = 4#64) :
    ∃ (s0 : VaneState) (ctx : LlmLoadedCtx L),
      initVaneServerState img inputs srvInit = .ok s0 ∧
      s0.cpu.pc = BitVec.ofNat 64 ENTRY_VADDR ∧
      s0.cpu.status = .Running ∧
      s0.cpu.mem = ctx.s0.mem ∧
      s0.cpu.os.trace = [] ∧
      s0.cpu.os.stdoutBytes = [] ∧
      s0.cpu.os.stderrBytes = [] ∧
      s0.cpu.os.fs.stdinPos = 0 ∧
      s0.cpu.os.fs.stdioClosed = 0#3 ∧
      s0.cpu.os.fs.stdinQueue = [] ∧
      s0.cpu.os.fs.stdin = inputs.stdin ∧
      (∃ d0, s0.cpu.os.fs.fds 0#64 = some d0 ∧ d0.kind = .stdio ∧ d0.accMode.canRead = true) ∧
      (∃ d1, s0.cpu.os.fs.fds 1#64 = some d1 ∧ d1.kind = .stdio ∧ d1.accMode.canWrite = true) ∧
      (∃ d3, s0.cpu.os.fs.fds 3#64 = some d3 ∧ d3.kind = .custom SHM_SLOT_TAG ∧ d3.accMode = .rdwr) ∧
      (∃ d4, s0.cpu.os.fs.fds 4#64 = some d4 ∧ d4.kind = .custom WEIGHTS_FD_TAG ∧ d4.accMode = .rdonly) ∧
      (∀ n, 5 ≤ n → n < AsmCore.FsState.maxOpenFds → s0.cpu.os.fs.fds (BitVec.ofNat 64 n) = none) ∧
      s0.dev.ane.slots = (fun _ => none) ∧
      s0.dev.ane.dmabufs = (fun _ => none) ∧
      s0.dev.ane.fences = (fun _ => none) ∧
      s0.dev.ane.shm = some shm ∧
      s0.dev.ane.weights = some wt ∧
      s0.dev.ane.deviceFault = srvInit.deviceFault ∧
      s0.dev.ane.loadsTotal = 0 ∧
      s0.dev.eintrBudget = srvInit.eintrBudget := by
  rcases initVaneServerState_twoSeg_shm_weights_valid L.toTwoSeg hParse hVal hShm hShmMatch.1 hWt hWtFd with
    ⟨s0, ctx, h⟩
  exact ⟨s0, LlmLoadedCtx.ofCore ctx, h⟩

/-- The `srvInitValid` precondition of `S_compileLlmToServerElf_e2e_sound` is inhabited with
    `deviceFault = none` for any `CompiledLlmServer`. -/
theorem exists_llmSrvInitValid (srv : CompiledLlmServer) :
    ∃ srvInit : VaneServerInit,
      ((∃ shm, srvInit.shm = some shm ∧ shmSlotMatchesLayout shm srv.shmSlotLayout) ∧
       (∃ wt, srvInit.weights = some wt ∧
         wt.fd = 4#64 ∧
         wt.size = srv.bundleBytes.size ∧
         wt.bytes = byteArrayToBytes srv.bundleBytes ∧
         wt.mappedBase = none ∧
         wt.mappedLen = 0)) ∧
      srvInit.deviceFault = none := by
  let shm : ShmSlotState := {
    fd := 3#64,
    totalSize := srv.shmSlotLayout.totalSize,
    numSlots := srv.shmSlotLayout.numSlots,
    slotStride := srv.shmSlotLayout.slotStride,
    bytes := List.replicate srv.shmSlotLayout.totalSize 0#8,
    mappedBase := none,
    mappedLen := 0
  }
  let wt : ExternalWeightsState := {
    fd := 4#64, size := srv.bundleBytes.size,
    bytes := byteArrayToBytes srv.bundleBytes,
    mappedBase := none, mappedLen := 0
  }
  refine ⟨{ shm := some shm, weights := some wt, deviceFault := none, eintrBudget := 0 },
    ⟨⟨shm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [shm]⟩,
     ⟨wt, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, rfl⟩

-- ============================================================================
-- 2. 2-Window Pigeonhole `ValidMmapAddr16K` in `[2^37, 2^38)`
-- ============================================================================

/-- Every address in `[MAX_USER_END, STACK_BASE_MIN)` (`[2^37, 2^38)`) is unmapped in `ctx.s0.mem`. -/
theorem llmLoaded_unmapped_mid {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    (ctx : LlmLoadedCtx L) {a : BitVec 64}
    (hLo : MAX_USER_END ≤ a.toNat) (hHi : a.toNat < STACK_BASE_MIN) :
    ctx.s0.mem.perm a = none :=
  twoSegLoaded_unmapped_mid L.toTwoSeg ctx.toCore hLo hHi

/-- Window 1 (`ValidMmapAddr16K` at `2^37`): eliminates OOM for the read-only `fd 4` external
    weights bundle mapping (`0 < wSize ≤ 4 GiB`, 16 KiB-aligned). -/
theorem exists_validMmapAddr16K_weights {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    (ctx : LlmLoadedCtx L) {m : Arm64.Memory} (hperm : ∀ a, m.perm a = ctx.s0.mem.perm a)
    {wSize : Nat} (hPos : 0 < wSize) (hLe : wSize ≤ MAX_LLM_BUNDLE_BYTES)
    (hMod : wSize % ANE_PAGE_SIZE_16K = 0) :
    ValidMmapAddr16K m (BitVec.ofNat 64 MAX_USER_END) wSize :=
  exists_validMmapAddr16K_twoSeg_at_maxUserEnd L.toTwoSeg ctx.toCore hperm hPos
    (Nat.le_trans hLe (by decide)) hMod

/-- Window 2 (2-window pigeonhole in `[2^37, 2^38)`): after ANY `ValidMmapAddr16K` mapping of
    `fd 4` weights of size `wSize ≤ 4 GiB` at arbitrary `wBase`, at least one of the two
    16 KiB-aligned windows `2^37` or `2^37 + 5 GiB` is completely unmapped for `SHM_SLOT`
    (`0 < shmSize ≤ 256 MiB`, 16 KiB-aligned), eliminating OOM for the second `mmap`! -/
theorem exists_validMmapAddr16K_shm_after_weights {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    (ctx : LlmLoadedCtx L) {m : Arm64.Memory} {wBase : BitVec 64} {wSize shmSize : Nat}
    (hwLe : wSize ≤ MAX_LLM_BUNDLE_BYTES)
    (hperm : ∀ a : BitVec 64,
      (a.toNat < wBase.toNat ∨ wBase.toNat + wSize ≤ a.toNat) → m.perm a = ctx.s0.mem.perm a)
    (hShmPos : 0 < shmSize) (hShmLe : shmSize ≤ MAX_SHM_BYTES)
    (hShmMod : shmSize % ANE_PAGE_SIZE_16K = 0) :
    ∃ shmBase : BitVec 64, ValidMmapAddr16K m shmBase shmSize := by
  have hMaxVal : MAX_USER_END = 2 ^ 37 := rfl
  have hStkMin : STACK_BASE_MIN = 2 ^ 38 := rfl
  have hBunMax : MAX_LLM_BUNDLE_BYTES = 4 * 1024 * 1024 * 1024 := rfl
  have hShmMax : MAX_SHM_BYTES = 256 * 1024 * 1024 := rfl
  have hUserLim : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hMin16K : MMAP_MIN_ADDR_16K = 65536 := rfl
  have hPage16K : ANE_PAGE_SIZE_16K = 0x4000 := rfl
  let winA : Nat := MAX_USER_END
  let winB : Nat := MAX_USER_END + 5 * 1024 * 1024 * 1024
  by_cases hDisjA : wBase.toNat + wSize ≤ winA ∨ winA + shmSize ≤ wBase.toNat
  · refine ⟨BitVec.ofNat 64 winA, validMmapAddr16K_of_unmapped_interval hShmPos hShmMod
      (by omega) (by dsimp only [winA]; rw [hMaxVal, hPage16K]) (by omega) fun off hoff => ?_⟩
    have hToNat : (BitVec.ofNat 64 (winA + off)).toNat = winA + off := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hperm _ (by rw [hToNat]; omega)]
    exact llmLoaded_unmapped_mid ctx (by rw [hToNat]; omega) (by rw [hToNat]; omega)
  · have hDisjB : wBase.toNat + wSize ≤ winB := by omega
    refine ⟨BitVec.ofNat 64 winB, validMmapAddr16K_of_unmapped_interval hShmPos hShmMod
      (by omega) (by dsimp only [winB]; rw [hMaxVal, hPage16K]) (by omega) fun off hoff => ?_⟩
    have hToNat : (BitVec.ofNat 64 (winB + off)).toNat = winB + off := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hperm _ (by rw [hToNat]; omega)]
    exact llmLoaded_unmapped_mid ctx (by rw [hToNat]; omega) (by rw [hToNat]; omega)

-- ============================================================================
-- 3. `LlmMemOk`, `WeightsMappedOk`, `LlmShmMappedOk`, & Memory Readouts
-- ============================================================================

/-- Memory invariant for persistent LLM `VaneServer`: Segment 0 RX frozen cells are preserved and
    all `.bss` bytes remain RW and meta-readable. -/
structure LlmMemOk {spec buf srv} (L : CompiledLlmLayout spec buf srv)
    (ctx : LlmLoadedCtx L) (m : Arm64.Memory) : Prop where
  keepsFrozen : ctx.s0.mem.KeepsFrozen m
  bssPerm : ∀ off < L.seg1MemSz, m.perm (llmBssAddr L off) = some Perm.rw
  bssMeta : ∀ off < L.seg1MemSz, m.metaReadable (llmBssAddr L off) = true

private theorem LlmMemOk.toCore {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {ctx : LlmLoadedCtx L} {m : Arm64.Memory} (h : LlmMemOk L ctx m) :
    TwoSegMemOk (llmBssAddr L) L.seg1MemSz ctx.s0.mem m :=
  ⟨h.keepsFrozen, h.bssPerm, h.bssMeta⟩

private theorem LlmMemOk.ofCore {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {ctx : LlmLoadedCtx L} {m : Arm64.Memory}
    (h : TwoSegMemOk (llmBssAddr L) L.seg1MemSz ctx.s0.mem m) : LlmMemOk L ctx m :=
  ⟨h.keepsFrozen, h.bssPerm, h.bssMeta⟩

/-- Live read-only external weights mapping invariant once `mmap(fd 4)` has succeeded at `wBase`. -/
structure WeightsMappedOk {spec buf srv} (L : CompiledLlmLayout spec buf srv)
    (m : Arm64.Memory) (wBase : BitVec 64) (wSize : Nat) : Prop where
  sizeEq : wSize = srv.bundleBytes.size
  minAddr : MMAP_MIN_ADDR_16K ≤ wBase.toNat
  aligned16K : wBase.toNat % ANE_PAGE_SIZE_16K = 0
  vaLimit : wBase.toNat + wSize ≤ USER_VA_LIMIT
  wtPerm : ∀ off < wSize, m.perm (wBase + BitVec.ofNat 64 off) = some Perm.ro
  wtMeta : ∀ off < wSize, m.metaReadable (wBase + BitVec.ofNat 64 off) = true
  wtBytes : ∀ off (hoff : off < wSize),
    m.read8 (wBase + BitVec.ofNat 64 off) = (baBytes srv.bundleBytes)[off]'(by rw [baBytes_length, ← sizeEq]; exact hoff)
  disjBss : wBase.toNat + wSize ≤ L.seg1Vaddr ∨ L.seg1Vaddr + L.seg1MemSz ≤ wBase.toNat
  disjSeg0 : wBase.toNat + wSize ≤ SEG0_VADDR ∨ pageAlignUp (SEG0_VADDR + L.seg0Len) ≤ wBase.toNat

/-- Live `SHM_SLOT` mapping invariant once BOTH `mmap(fd 4)` and `mmap(fd 3)` have succeeded. -/
structure LlmShmMappedOk {spec buf srv} (L : CompiledLlmLayout spec buf srv)
    (m : Arm64.Memory) (wBase : BitVec 64) (wSize : Nat) (shmBase : BitVec 64) (shmSize : Nat) : Prop where
  minAddr : MMAP_MIN_ADDR_16K ≤ shmBase.toNat
  aligned16K : shmBase.toNat % ANE_PAGE_SIZE_16K = 0
  vaLimit : shmBase.toNat + shmSize ≤ USER_VA_LIMIT
  shmPerm : ∀ off < shmSize, m.perm (shmBase + BitVec.ofNat 64 off) = some Perm.rw
  shmMeta : ∀ off < shmSize, m.metaReadable (shmBase + BitVec.ofNat 64 off) = true
  disjBss : shmBase.toNat + shmSize ≤ L.seg1Vaddr ∨ L.seg1Vaddr + L.seg1MemSz ≤ shmBase.toNat
  disjSeg0 : shmBase.toNat + shmSize ≤ SEG0_VADDR ∨ pageAlignUp (SEG0_VADDR + L.seg0Len) ≤ shmBase.toNat
  disjWeights : shmBase.toNat + shmSize ≤ wBase.toNat ∨ wBase.toNat + wSize ≤ shmBase.toNat

private theorem llm_seg0_cell {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    (ctx : LlmLoadedCtx L) {off : Nat} (hoff : off < (llmSeg0Region L).bytes.length) :
    let a := BitVec.ofNat 64 (SEG0_VADDR + off)
    ctx.s0.mem.read8 a = (llmSeg0Region L).bytes[off]'hoff ∧
    ctx.s0.mem.perm a = some Perm.rx ∧
    ctx.s0.mem.metaReadable a = true ∧
    ctx.s0.mem.Frozen a :=
  twoSeg_seg0_cell L.toTwoSeg ctx.toCore hoff

theorem llmMemOk_init {spec buf srv} {L : CompiledLlmLayout spec buf srv} (ctx : LlmLoadedCtx L) :
    LlmMemOk L ctx ctx.s0.mem :=
  LlmMemOk.ofCore (twoSegMemOk_init L.toTwoSeg ctx.toCore (fun _ => rfl))

/-- Every `.bss` byte is initialized to `0#8` at startup. -/
theorem llm_bss_zero_init {spec buf srv} {L : CompiledLlmLayout spec buf srv} (ctx : LlmLoadedCtx L)
    {off : Nat} (hoff : off < L.seg1MemSz) :
    ctx.s0.mem.read8 (llmBssAddr L off) = 0#8 :=
  twoSeg_bss_zero_init L.toTwoSeg ctx.toCore hoff

/-- Every persistent KV-cache slot (`0 ≤ slot < spec.maxSlots`) is zero-initialized (`0#8`) at startup. -/
theorem llm_kvSlots_zero_init {spec buf srv} {L : CompiledLlmLayout spec buf srv} (ctx : LlmLoadedCtx L)
    {slot off : Nat} (hslot : slot < spec.maxSlots) (hoff : off < L.bundle.bss.kvSlotStride) :
    ctx.s0.mem.read8 (llmBssAddr L (L.bundle.bss.kvBaseOff + slot * L.bundle.bss.kvSlotStride + off)) = 0#8 := by
  have h1 : L.bundle.bss.kvBaseOff + slot * L.bundle.bss.kvSlotStride + off < L.bundle.bss.totalBssUsed := by
    have hTot := L.bssBounds.totalBssUsed_eq
    have hMul : (slot + 1) * L.bundle.bss.kvSlotStride ≤ spec.maxSlots * L.bundle.bss.kvSlotStride :=
      Nat.mul_le_mul_right _ hslot
    rw [Nat.add_mul, Nat.one_mul] at hMul; omega
  have h2 : L.bundle.bss.totalBssUsed ≤ L.seg1MemSz := by
    rw [L.seg1MemSz_eq]; exact Nat.le_trans (Nat.le_max_right 1 _) (alignUp_ge _ _)
  exact llm_bss_zero_init ctx (by omega)

theorem LlmMemOk.canRead_bss {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {ctx : LlmLoadedCtx L} {m : Arm64.Memory} (hmem : LlmMemOk L ctx m)
    {off len : Nat} (hfit : off + len ≤ L.seg1MemSz) :
    m.canRead (llmBssAddr L off) len = true :=
  hmem.toCore.canRead_bss (fun o => llmBssAddr_add L o 1) hfit

theorem LlmMemOk.canWrite_bss {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {ctx : LlmLoadedCtx L} {m : Arm64.Memory} (hmem : LlmMemOk L ctx m)
    {off len : Nat} (hfit : off + len ≤ L.seg1MemSz) :
    m.canWrite (llmBssAddr L off) len = true :=
  hmem.toCore.canWrite_bss (fun o => llmBssAddr_add L o 1) hfit

theorem LlmMemOk.write8 {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {ctx : LlmLoadedCtx L} {m : Arm64.Memory} (hmem : LlmMemOk L ctx m)
    {addr : BitVec 64} (b : BitVec 8) (hw : m.canWrite addr 1 = true) :
    LlmMemOk L ctx (m.write8 addr b) :=
  LlmMemOk.ofCore (hmem.toCore.of_frame (memFramePreserved_write8 b hw))

theorem LlmMemOk.write16 {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {ctx : LlmLoadedCtx L} {m : Arm64.Memory} (hmem : LlmMemOk L ctx m)
    {addr : BitVec 64} (v : BitVec 16) (hw : m.canWrite addr 2 = true) :
    LlmMemOk L ctx (m.write16 addr v) :=
  LlmMemOk.ofCore (hmem.toCore.of_frame (memFramePreserved_write16 v hw))

theorem LlmMemOk.write32 {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {ctx : LlmLoadedCtx L} {m : Arm64.Memory} (hmem : LlmMemOk L ctx m)
    {addr : BitVec 64} (v : BitVec 32) (hw : m.canWrite addr 4 = true) :
    LlmMemOk L ctx (m.write32 addr v) :=
  LlmMemOk.ofCore (hmem.toCore.of_frame (memFramePreserved_write32 v hw))

theorem LlmMemOk.write64 {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {ctx : LlmLoadedCtx L} {m : Arm64.Memory} (hmem : LlmMemOk L ctx m)
    {addr : BitVec 64} (v : BitVec 64) (hw : m.canWrite addr 8 = true) :
    LlmMemOk L ctx (m.write64 addr v) :=
  LlmMemOk.ofCore (hmem.toCore.of_frame (memFramePreserved_write64 v hw))

theorem LlmMemOk.writeBytes {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {ctx : LlmLoadedCtx L} {m : Arm64.Memory} (hmem : LlmMemOk L ctx m)
    {addr : BitVec 64} (bs : List (BitVec 8)) (hw : m.canWrite addr bs.length = true) :
    LlmMemOk L ctx (m.writeBytes addr bs) :=
  LlmMemOk.ofCore (hmem.toCore.of_frame (memFramePreserved_writeBytes bs hw))

private theorem WeightsMappedOk.of_frame_priv {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {m m' : Arm64.Memory} {wBase : BitVec 64} {wSize : Nat}
    (hwm : WeightsMappedOk L m wBase wSize) (hf : MemFramePreserved m m') :
    WeightsMappedOk L m' wBase wSize where
  sizeEq := hwm.sizeEq
  minAddr := hwm.minAddr
  aligned16K := hwm.aligned16K
  vaLimit := hwm.vaLimit
  wtPerm := fun off hoff => by rw [hf.2.1]; exact hwm.wtPerm off hoff
  wtMeta := fun off hoff => hf.2.2 _ (hwm.wtMeta off hoff)
  wtBytes := fun off hoff => by
    have hfr : m.Frozen (wBase + BitVec.ofNat 64 off) := by
      unfold Mem.Frozen; rw [hwm.wtPerm off hoff]; rfl
    rw [(hf.1 _ hfr).1]; exact hwm.wtBytes off hoff
  disjBss := hwm.disjBss
  disjSeg0 := hwm.disjSeg0

/-- Any `canWrite`-checked write preserves `WeightsMappedOk` because weights are mapped `Perm.ro`. -/
theorem WeightsMappedOk.write8 {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {m : Arm64.Memory} {wBase : BitVec 64} {wSize : Nat} (hwm : WeightsMappedOk L m wBase wSize)
    {addr : BitVec 64} (b : BitVec 8) (hcw : m.canWrite addr 1 = true) :
    WeightsMappedOk L (m.write8 addr b) wBase wSize :=
  hwm.of_frame_priv (memFramePreserved_write8 b hcw)

theorem WeightsMappedOk.write16 {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {m : Arm64.Memory} {wBase : BitVec 64} {wSize : Nat} (hwm : WeightsMappedOk L m wBase wSize)
    {addr : BitVec 64} (v : BitVec 16) (hcw : m.canWrite addr 2 = true) :
    WeightsMappedOk L (m.write16 addr v) wBase wSize :=
  hwm.of_frame_priv (memFramePreserved_write16 v hcw)

theorem WeightsMappedOk.write32 {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {m : Arm64.Memory} {wBase : BitVec 64} {wSize : Nat} (hwm : WeightsMappedOk L m wBase wSize)
    {addr : BitVec 64} (v : BitVec 32) (hcw : m.canWrite addr 4 = true) :
    WeightsMappedOk L (m.write32 addr v) wBase wSize :=
  hwm.of_frame_priv (memFramePreserved_write32 v hcw)

theorem WeightsMappedOk.write64 {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {m : Arm64.Memory} {wBase : BitVec 64} {wSize : Nat} (hwm : WeightsMappedOk L m wBase wSize)
    {addr : BitVec 64} (v : BitVec 64) (hcw : m.canWrite addr 8 = true) :
    WeightsMappedOk L (m.write64 addr v) wBase wSize :=
  hwm.of_frame_priv (memFramePreserved_write64 v hcw)

theorem WeightsMappedOk.writeBytes {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {m : Arm64.Memory} {wBase : BitVec 64} {wSize : Nat} (hwm : WeightsMappedOk L m wBase wSize)
    {addr : BitVec 64} (bs : List (BitVec 8)) (hcw : m.canWrite addr bs.length = true) :
    WeightsMappedOk L (m.writeBytes addr bs) wBase wSize :=
  hwm.of_frame_priv (memFramePreserved_writeBytes bs hcw)

private theorem bv64_base_add_step (base : BitVec 64) (o : Nat) :
    base + BitVec.ofNat 64 o + 1#64 = base + BitVec.ofNat 64 (o + 1) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp

theorem WeightsMappedOk.canRead {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {m : Arm64.Memory} {wBase : BitVec 64} {wSize : Nat} (hwm : WeightsMappedOk L m wBase wSize)
    {off len : Nat} (hfit : off + len ≤ wSize) :
    m.canRead (wBase + BitVec.ofNat 64 off) len = true :=
  canRead_of_perm_meta (bv64_base_add_step wBase)
    (fun o ho => by simp [hwm.wtPerm o ho, Perm.ro])
    (fun o ho => hwm.wtMeta o ho) hfit

/-- Any `BytesAt (baBytes srv.bundleBytes) off sub` reads back identically from mapped weights memory. -/
theorem WeightsMappedOk.bytesAt_mem {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {m : Arm64.Memory} {wBase : BitVec 64} {wSize : Nat} (hwm : WeightsMappedOk L m wBase wSize)
    {off : Nat} {sub : List (BitVec 8)} (h : BytesAt (baBytes srv.bundleBytes) off sub) :
    m.readBytes (wBase + BitVec.ofNat 64 off) sub.length = sub ∧
    m.canRead (wBase + BitVec.ofNat 64 off) sub.length = true := by
  rcases h with ⟨hlen, hget⟩
  rw [baBytes_length, ← hwm.sizeEq] at hlen
  refine ⟨?_, hwm.canRead hlen⟩
  apply List.ext_getElem (readBytes_len _ _ _)
  intro k hk1 hk2
  rw [readBytes_getElem _ _ _ k hk2]
  have hadd : wBase + BitVec.ofNat 64 off + BitVec.ofNat 64 k = wBase + BitVec.ofNat 64 (off + k) := by
    rw [BitVec.add_assoc, bv64_add_ofNat]
  rw [hadd, hwm.wtBytes (off + k) (by omega)]
  exact hget k hk2

private theorem LlmShmMappedOk.of_perm_meta_priv {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {m m' : Arm64.Memory} {wBase : BitVec 64} {wSize : Nat} {shmBase : BitVec 64} {shmSize : Nat}
    (hs : LlmShmMappedOk L m wBase wSize shmBase shmSize) (hpm : PermMetaPreserved m m') :
    LlmShmMappedOk L m' wBase wSize shmBase shmSize where
  minAddr := hs.minAddr
  aligned16K := hs.aligned16K
  vaLimit := hs.vaLimit
  shmPerm := fun off hoff => by rw [hpm.1]; exact hs.shmPerm off hoff
  shmMeta := fun off hoff => hpm.2 _ (hs.shmMeta off hoff)
  disjBss := hs.disjBss
  disjSeg0 := hs.disjSeg0
  disjWeights := hs.disjWeights

theorem LlmShmMappedOk.canRead_shm {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {m : Arm64.Memory} {wBase : BitVec 64} {wSize : Nat} {shmBase : BitVec 64} {shmSize : Nat}
    (hs : LlmShmMappedOk L m wBase wSize shmBase shmSize)
    {off len : Nat} (hfit : off + len ≤ shmSize) :
    m.canRead (shmBase + BitVec.ofNat 64 off) len = true :=
  canRead_of_perm_meta (bv64_base_add_step shmBase)
    (fun o ho => by simp [hs.shmPerm o ho, Perm.rw])
    (fun o ho => hs.shmMeta o ho) hfit

theorem LlmShmMappedOk.canWrite_shm {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {m : Arm64.Memory} {wBase : BitVec 64} {wSize : Nat} {shmBase : BitVec 64} {shmSize : Nat}
    (hs : LlmShmMappedOk L m wBase wSize shmBase shmSize)
    {off len : Nat} (hfit : off + len ≤ shmSize) :
    m.canWrite (shmBase + BitVec.ofNat 64 off) len = true :=
  canWrite_of_perm (bv64_base_add_step shmBase) hs.shmPerm hfit

theorem LlmShmMappedOk.write8 {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {m : Arm64.Memory} {wBase : BitVec 64} {wSize : Nat} {shmBase : BitVec 64} {shmSize : Nat}
    (hs : LlmShmMappedOk L m wBase wSize shmBase shmSize) {addr : BitVec 64} (b : BitVec 8) :
    LlmShmMappedOk L (m.write8 addr b) wBase wSize shmBase shmSize :=
  hs.of_perm_meta_priv (permMetaPreserved_write8 m addr b)

theorem LlmShmMappedOk.write16 {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {m : Arm64.Memory} {wBase : BitVec 64} {wSize : Nat} {shmBase : BitVec 64} {shmSize : Nat}
    (hs : LlmShmMappedOk L m wBase wSize shmBase shmSize) {addr : BitVec 64} (v : BitVec 16) :
    LlmShmMappedOk L (m.write16 addr v) wBase wSize shmBase shmSize :=
  hs.of_perm_meta_priv (permMetaPreserved_write16 m addr v)

theorem LlmShmMappedOk.write32 {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {m : Arm64.Memory} {wBase : BitVec 64} {wSize : Nat} {shmBase : BitVec 64} {shmSize : Nat}
    (hs : LlmShmMappedOk L m wBase wSize shmBase shmSize) {addr : BitVec 64} (v : BitVec 32) :
    LlmShmMappedOk L (m.write32 addr v) wBase wSize shmBase shmSize :=
  hs.of_perm_meta_priv (permMetaPreserved_write32 m addr v)

theorem LlmShmMappedOk.write64 {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {m : Arm64.Memory} {wBase : BitVec 64} {wSize : Nat} {shmBase : BitVec 64} {shmSize : Nat}
    (hs : LlmShmMappedOk L m wBase wSize shmBase shmSize) {addr : BitVec 64} (v : BitVec 64) :
    LlmShmMappedOk L (m.write64 addr v) wBase wSize shmBase shmSize :=
  hs.of_perm_meta_priv (permMetaPreserved_write64 m addr v)

theorem LlmShmMappedOk.writeBytes {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {m : Arm64.Memory} {wBase : BitVec 64} {wSize : Nat} {shmBase : BitVec 64} {shmSize : Nat}
    (hs : LlmShmMappedOk L m wBase wSize shmBase shmSize) {addr : BitVec 64} (bs : List (BitVec 8)) :
    LlmShmMappedOk L (m.writeBytes addr bs) wBase wSize shmBase shmSize :=
  hs.of_perm_meta_priv (permMetaPreserved_writeBytes m addr bs)

-- ============================================================================
-- 4. Segment 0 Readouts (`LlmCodeLoaded`, `llmCfg_read64_at`, `devPath`)
-- ============================================================================

theorem llm_seg0_bytesAt_mem {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {ctx : LlmLoadedCtx L} {m : Arm64.Memory} (hmem : LlmMemOk L ctx m)
    {off : Nat} {sub : List (BitVec 8)} (h : BytesAt srv.elfBytes off sub) :
    let addr := BitVec.ofNat 64 (SEG0_VADDR + off)
    m.readBytes addr sub.length = sub ∧ m.canRead addr sub.length = true ∧ m.canExec addr sub.length = true :=
  twoSeg_seg0_bytesAt_mem L.toTwoSeg (ctx := ctx.toCore) hmem.toCore h

/-- Every `LlmMemOk` state satisfies `LlmCodeLoaded m` (connecting directly to `LlmStepRules`). -/
theorem LlmMemOk.codeLoaded {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {ctx : LlmLoadedCtx L} {m : Arm64.Memory} (hmem : LlmMemOk L ctx m) :
    LlmCodeLoaded m where
  fetch idx hidx := by
    have hidx' : idx < llmServerStartInstrs.length := llmServerStartInstrs_length ▸ hidx
    have h := twoSeg_fetch_encoded_instr_eq L.toTwoSeg (ctx := ctx.toCore) hmem.toCore llmServerStartInstrs L.text_at hidx'
    rwa [llmServerStartInstrs_getElem_eq_at idx hidx] at h
  frozen off hoff := by
    have hHdr := L.seg0Len_ge_hdr
    refine twoSeg_seg0_frozen_entry L.toTwoSeg (ctx := ctx.toCore) hmem.toCore ?_
    change ENTRY_OFFSET + off < L.seg0Len
    have : ENTRY_OFFSET = 256 := rfl
    have : LLM_START_INSTR_COUNT = 1103 := rfl
    have : LLM_CFG_OFFSET = 0x4000 := rfl
    omega

/-- Segment 0 virtual address for file offset `off`. -/
def llmRodataAddr (off : Nat) : BitVec 64 := BitVec.ofNat 64 (SEG0_VADDR + off)

theorem llmRodataAddr_add (off k : Nat) :
    llmRodataAddr off + BitVec.ofNat 64 k = llmRodataAddr (off + k) := by
  unfold llmRodataAddr; rw [bv64_add_ofNat, Nat.add_assoc]

/-- General Segment 0 64-bit LE readout under `LlmMemOk`. -/
theorem llmRodata_read64 {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {ctx : LlmLoadedCtx L} {m : Arm64.Memory} (hmem : LlmMemOk L ctx m)
    {off v : Nat} (h : BytesAt srv.elfBytes off (u64BytesLE v)) :
    m.read64 (llmRodataAddr off) = BitVec.ofNat 64 v ∧ m.canRead (llmRodataAddr off) 8 = true :=
  twoSegRodata_read64 L.toTwoSeg (ctx := ctx.toCore) hmem.toCore h

/-- Read any of the 63 `LlmConfigHeader` 64-bit fields at `LLM_CFG_VADDR + 8 * k`. -/
theorem llmCfg_read64_at {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {ctx : LlmLoadedCtx L} {m : Arm64.Memory} (hmem : LlmMemOk L ctx m) (k : Nat)
    (hk : k < LLM_CFG_U64_COUNT) :
    m.read64 (BitVec.ofNat 64 (LLM_CFG_VADDR + 8 * k)) =
      BitVec.ofNat 64 (L.cfg_fields[k]'(L.cfg_fields_len ▸ hk)) ∧
    m.canRead (BitVec.ofNat 64 (LLM_CFG_VADDR + 8 * k)) 8 = true := by
  have hkLen : k < L.cfg_fields.length := L.cfg_fields_len ▸ hk
  have h := llmRodata_read64 hmem (L.cfg_at k hkLen)
  simpa [llmRodataAddr, LLM_CFG_VADDR, Nat.add_assoc] using h

/-- Reading `"/dev/accel/accel0\0"` via `readCString` succeeds under `LlmMemOk`. -/
theorem llmRodata_readCString_devPath {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {ctx : LlmLoadedCtx L} {m : Arm64.Memory} (hmem : LlmMemOk L ctx m) :
    readCString m (llmRodataAddr L.devPathOff) = .ok ANE_DEV_PATH :=
  twoSegRodata_readCString_devPath L.toTwoSeg (ctx := ctx.toCore) hmem.toCore L.devPath_at

-- ============================================================================
-- 5. Post-`mmap` Memory Transitions (`fd 4` Weights, then `fd 3` SHM)
-- ============================================================================

/-- Mapping `fd 4` (`Perm.ro`, `baBytes srv.bundleBytes`) at any `ValidMmapAddr16K` address
    preserves `LlmMemOk`, establishes `WeightsMappedOk`, preserves all `.bss` bytes, and leaves
    `m.perm` unchanged outside `[wBase, wBase + wSize)`. -/
theorem llmMem_after_mmap_weights {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {ctx : LlmLoadedCtx L} {m : Arm64.Memory} (hmem : LlmMemOk L ctx m)
    {wBase : BitVec 64} {wSize : Nat}
    (hv : ValidMmapAddr16K m wBase wSize) (hSizeEq : wSize = srv.bundleBytes.size) :
    let bs := baBytes srv.bundleBytes
    let m' := mapBytesWithPerm m wBase wSize Perm.ro bs
    LlmMemOk L ctx m' ∧
    WeightsMappedOk L m' wBase wSize ∧
    (∀ a, m.Frozen a → m'.cells a = m.cells a) ∧
    (∀ off < L.seg1MemSz, m'.read8 (llmBssAddr L off) = m.read8 (llmBssAddr L off)) ∧
    (∀ a : BitVec 64, (a.toNat < wBase.toNat ∨ wBase.toNat + wSize ≤ a.toNat) → m'.perm a = m.perm a) := by
  have hbsLen : (baBytes srv.bundleBytes).length = wSize := by rw [baBytes_length, hSizeEq]
  rcases twoSegMem_after_mmap_core L.toTwoSeg (ctx := ctx.toCore) (fun _ => rfl) hmem.toCore Perm.ro hv hbsLen with
    ⟨hMem', hDisjBss, hDisjSeg0, _, hFrCells, hBssRead, hWtCell, _, hPermOut⟩
  refine ⟨LlmMemOk.ofCore hMem', ⟨hSizeEq, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, fun off hoff => ?_, fun off hoff => ?_,
    fun off hoff => ?_, hDisjBss, hDisjSeg0⟩, hFrCells, hBssRead, hPermOut⟩
  · unfold Mem.perm; rw [hWtCell off hoff]
  · unfold Mem.metaReadable; rw [hWtCell off hoff]; rfl
  · unfold Mem.read8; rw [hWtCell off hoff]

/-- Mapping `fd 3` (`Perm.rw`, `bs`) at any `ValidMmapAddr16K` address after `fd 4` weights have
    been mapped preserves `LlmMemOk` and `WeightsMappedOk`, establishes `LlmShmMappedOk`
    (disjoint from Seg0, `.bss`, and weights), preserves all `.bss` bytes, and reads back `bs`. -/
theorem llmMem_after_mmap_shm {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {ctx : LlmLoadedCtx L} {m : Arm64.Memory} (hmem : LlmMemOk L ctx m)
    {wBase : BitVec 64} {wSize : Nat} (hwm : WeightsMappedOk L m wBase wSize)
    {shmBase : BitVec 64} {shmSize : Nat} {bs : List (BitVec 8)}
    (hv : ValidMmapAddr16K m shmBase shmSize) (hbsLen : bs.length = shmSize) :
    let m' := mapBytesWithPerm m shmBase shmSize Perm.rw bs
    LlmMemOk L ctx m' ∧
    WeightsMappedOk L m' wBase wSize ∧
    LlmShmMappedOk L m' wBase wSize shmBase shmSize ∧
    (∀ a, m.Frozen a → m'.cells a = m.cells a) ∧
    (∀ off < L.seg1MemSz, m'.read8 (llmBssAddr L off) = m.read8 (llmBssAddr L off)) ∧
    m'.readBytes shmBase shmSize = bs := by
  have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hWtPos : 0 < wSize := by rw [hwm.sizeEq]; exact L.bundleSize_pos
  have hDisjWt : shmBase.toNat + shmSize ≤ wBase.toNat ∨ wBase.toNat + wSize ≤ shmBase.toNat :=
    validMmap_disjoint_of_mapped_core hv hWtPos hwm.vaLimit fun off hoff => by
      have hEq : BitVec.ofNat 64 (wBase.toNat + off) = wBase + BitVec.ofNat 64 off := by
        apply BitVec.eq_of_toNat_eq
        have hVa := hwm.vaLimit
        simp only [BitVec.toNat_ofNat, BitVec.toNat_add,
          Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show wBase.toNat + off < 2 ^ 64 by omega)]
      rw [hEq, hwm.wtPerm off hoff]; simp
  rcases twoSegMem_after_mmap_core L.toTwoSeg (ctx := ctx.toCore) (fun _ => rfl) hmem.toCore Perm.rw hv hbsLen with
    ⟨hMem', hDisjBss, hDisjSeg0, hPresMapped, hFrCells, hBssRead, hShmCell, hReadBytes, _⟩
  refine ⟨LlmMemOk.ofCore hMem', ⟨hwm.sizeEq, hwm.minAddr, hwm.aligned16K, hwm.vaLimit, fun off hoff => ?_,
    fun off hoff => ?_, fun off hoff => ?_, hwm.disjBss, hwm.disjSeg0⟩,
    ⟨hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, fun off hoff => ?_, fun off hoff => ?_,
      hDisjBss, hDisjSeg0, hDisjWt⟩, hFrCells, hBssRead, hReadBytes⟩
  · have hc := hPresMapped (wBase + BitVec.ofNat 64 off) (by rw [hwm.wtPerm off hoff]; rfl)
    unfold Mem.perm; rw [hc]; exact hwm.wtPerm off hoff
  · have hc := hPresMapped (wBase + BitVec.ofNat 64 off) (by rw [hwm.wtPerm off hoff]; rfl)
    unfold Mem.metaReadable; rw [hc]; exact hwm.wtMeta off hoff
  · have hc := hPresMapped (wBase + BitVec.ofNat 64 off) (by rw [hwm.wtPerm off hoff]; rfl)
    unfold Mem.read8; rw [hc]; exact hwm.wtBytes off hoff
  · unfold Mem.perm; rw [hShmCell off hoff]
  · unfold Mem.metaReadable; rw [hShmCell off hoff]; rfl

/-- Embedding table readout directly from mapped weights memory. -/
theorem WeightsMappedOk.embed_at {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {m : Arm64.Memory} {wBase : BitVec 64} {wSize : Nat} (hwm : WeightsMappedOk L m wBase wSize) :
    m.readBytes (wBase + BitVec.ofNat 64 L.bundle.embedRelOff) spec.embedTable.size = baBytes spec.embedTable ∧
    m.canRead (wBase + BitVec.ofNat 64 L.bundle.embedRelOff) spec.embedTable.size = true := by
  have h := hwm.bytesAt_mem L.embed_at
  simpa [baBytes_length] using h

/-- RoPE cos table readout directly from mapped weights memory. -/
theorem WeightsMappedOk.cos_at {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {m : Arm64.Memory} {wBase : BitVec 64} {wSize : Nat} (hwm : WeightsMappedOk L m wBase wSize) :
    m.readBytes (wBase + BitVec.ofNat 64 L.bundle.cosRelOff) spec.cosTable.size = baBytes spec.cosTable ∧
    m.canRead (wBase + BitVec.ofNat 64 L.bundle.cosRelOff) spec.cosTable.size = true := by
  have h := hwm.bytesAt_mem L.cos_at
  simpa [baBytes_length] using h

/-- RoPE sin table readout directly from mapped weights memory. -/
theorem WeightsMappedOk.sin_at {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {m : Arm64.Memory} {wBase : BitVec 64} {wSize : Nat} (hwm : WeightsMappedOk L m wBase wSize) :
    m.readBytes (wBase + BitVec.ofNat 64 L.bundle.sinRelOff) spec.sinTable.size = baBytes spec.sinTable ∧
    m.canRead (wBase + BitVec.ofNat 64 L.bundle.sinRelOff) spec.sinTable.size = true := by
  have h := hwm.bytesAt_mem L.sin_at
  simpa [baBytes_length] using h

end Vane.Proofs.Elf.LlmLoader
