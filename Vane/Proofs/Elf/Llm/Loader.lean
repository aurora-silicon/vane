module

public import Vane.Proofs.Elf.Llm.Layout
import all Vane.Proofs.Elf.Llm.Layout
import all Vane.Elf.LlmServerEmit
import all Vane.Proofs.Elf.Llm.StepRules
public import Vane.Elf.ServerEmit
import all Vane.Proofs.Elf.Server.Loader
import Vane.Proofs.Elf.Core.Loader
import Vane.Proofs.Elf.Core.StepRules

public section

/-!
# Persistent LLM `VaneServer` Initial Loader, 2-Window `mmap` & Memory Readouts (`Vane.Proofs.Elf.LlmLoader`)

Proves:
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
   `llmRodata_read32`, `llmCfg_read64_at`, `llmRodata_readCString_devPath`).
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
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.ServerLoader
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

private theorem initVaneServerState_llm_of_loadState (img : ElfImage) (inputs : ProcessInputs)
    (srvInit : VaneServerInit) (shm : ShmSlotState) (wt : ExternalWeightsState) (cpu0 : Arm64.State)
    (hLoad : Arm64.Process.ElfImage.loadState img inputs = .ok cpu0)
    (hShm : srvInit.shm = some shm) (hWt : srvInit.weights = some wt)
    (hFd3 : shm.fd = 3#64) (hFd4 : wt.fd = 4#64)
    (hFd3None : cpu0.os.fs.fds 3#64 = none) (hFd4None : cpu0.os.fs.fds 4#64 = none) :
    let shmEntry : AsmCore.FdEntry := {
      path := "", accMode := .rdwr, append := false, cloexec := false,
      offset := 0, kind := .custom SHM_SLOT_TAG
    }
    let wtEntry : AsmCore.FdEntry := {
      path := "", accMode := .rdonly, append := false, cloexec := false,
      offset := 0, kind := .custom WEIGHTS_FD_TAG
    }
    let fs1 := cpu0.os.fs.setFd 3#64 (some shmEntry)
    let fs2 := fs1.setFd 4#64 (some wtEntry)
    initVaneServerState img inputs srvInit = .ok {
      cpu := { cpu0 with os := cpu0.os.setFs fs2 }
      dev := { ane := { AneDeviceState.empty with shm := some shm, weights := some wt, deviceFault := srvInit.deviceFault }
               eintrBudget := srvInit.eintrBudget }
    } := by
  have hFs1Fd4 : (cpu0.os.fs.setFd 3#64 (some {
      path := "", accMode := .rdwr, append := false, cloexec := false,
      offset := 0, kind := .custom SHM_SLOT_TAG })).fds 4#64 = none := by
    rw [setFd_fds_eq]; simp [hFd4None]
  unfold initVaneServerState
  simp only [hLoad, hShm, hWt, hFd3, hFd4, hFd3None, hFs1Fd4,
    show (3#64 : BitVec 64).toNat = 3 from rfl,
    show (4#64 : BitVec 64).toNat = 4 from rfl,
    show ¬ (3 < 3) by omega,
    show ¬ (4 < 3) by omega,
    show ¬ (3 ≥ AsmCore.FsState.maxOpenFds) by decide,
    show ¬ (4 ≥ AsmCore.FsState.maxOpenFds) by decide,
    show ((none : Option AsmCore.FdEntry) != none) = false from rfl,
    decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    bind, Except.bind, pure, Except.pure]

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
  have hImgEq : img = llmElfImage L := by
    rw [llmElfImage_parse L] at hParse; cases hParse; rfl
  subst hImgEq
  have hBrk : (llmElfImage L).brkStart.toNat ≤ MAX_USER_END := by
    simp only [llmElfImage, BitVec.toNat_ofNat]
    have := L.userEnd_le; have : MAX_USER_END = 2 ^ 37 := rfl
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  rcases hVal with ⟨hArgs, ⟨hAuxv, hStack, hRlim⟩, hFs⟩
  have hVal' : ProcessInputs.Valid inputs := ⟨hArgs, ⟨hAuxv, hStack, hRlim⟩, hFs⟩
  rcases buildInitialStack_valid (img := llmElfImage L) hBrk hVal' with
    ⟨spB, stackRegB, hBuildB, hSpLo, hSpEnd, hRegStart⟩
  rcases elfImage_loadState_valid (llmElfImage_wellFormed L) hBrk hVal' with
    ⟨cpu0, sp, stackRegion, hLoad, hBuild, hpc, _, hrun, _, _, hfs, htr, hmem⟩
  have hEqB : sp = spB ∧ stackRegion = stackRegB := by
    rw [hBuildB] at hBuild; cases hBuild; exact ⟨rfl, rfl⟩
  rcases hEqB with ⟨rfl, rfl⟩
  have hsegs : (llmElfImage L).segments ++ [stackRegion] =
      [llmSeg0Region L, llmSeg1Region L, stackRegion] := rfl
  rw [hsegs] at hmem
  have hTopLt : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT := by
    have := hStack.top_aligned.2; unfold USER_VA_LIMIT at *; exact this
  let ctx : LlmLoadedCtx L := {
    s0 := cpu0, stackRegion := stackRegion
    stackBase := BitVec.ofNat 64 (inputs.init.stackTop.toNat - inputs.init.stackSize)
    stackSize := inputs.init.stackSize, stackTop := inputs.init.stackTop.toNat
    hStackBaseVal := rfl, hStackSizeLe := hStack.size_aligned.2
    hStackTopLt := hTopLt, hStackBaseFloor := hStack.base_floor
    hStackRegStart := by rw [hRegStart]; exact hSpLo
    hStackRegEnd := by rw [hRegStart]; exact hSpEnd
    hmem := hmem
  }
  have hFsProps := initFsState_server_props inputs
  have hFd3 : shm.fd = 3#64 := hShmMatch.1
  have hFd3None : cpu0.os.fs.fds 3#64 = none := by
    rw [hfs]; exact hFsProps.2.2.2.2.2.2 3 (by omega) (by decide)
  have hFd4None : cpu0.os.fs.fds 4#64 = none := by
    rw [hfs]; exact hFsProps.2.2.2.2.2.2 4 (by omega) (by decide)
  let shmEntry : AsmCore.FdEntry := {
    path := "", accMode := .rdwr, append := false, cloexec := false,
    offset := 0, kind := .custom SHM_SLOT_TAG
  }
  let wtEntry : AsmCore.FdEntry := {
    path := "", accMode := .rdonly, append := false, cloexec := false,
    offset := 0, kind := .custom WEIGHTS_FD_TAG
  }
  let fs1 := cpu0.os.fs.setFd 3#64 (some shmEntry)
  let fs2 := fs1.setFd 4#64 (some wtEntry)
  let s0 : VaneState := {
    cpu := { cpu0 with os := cpu0.os.setFs fs2 }
    dev := { ane := { AneDeviceState.empty with shm := some shm, weights := some wt, deviceFault := srvInit.deviceFault }
             eintrBudget := srvInit.eintrBudget }
  }
  have hInit : initVaneServerState (llmElfImage L) inputs srvInit = .ok s0 :=
    initVaneServerState_llm_of_loadState (llmElfImage L) inputs srvInit shm wt cpu0 hLoad hShm hWt hFd3 hWtFd hFd3None hFd4None
  refine ⟨s0, ctx, hInit, hpc, hrun, rfl, htr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · unfold AsmCore.LinuxOsState.stdoutBytes
    change List.filterMap _ cpu0.os.trace = []; rw [htr]; rfl
  · unfold AsmCore.LinuxOsState.stderrBytes
    change List.filterMap _ cpu0.os.trace = []; rw [htr]; rfl
  · change fs2.stdinPos = 0; simp [fs2, fs1, FsState.setFd, hfs, hFsProps.2.2.2.1]
  · change fs2.stdioClosed = 0#3; simp [fs2, fs1, FsState.setFd, hfs, hFsProps.1]
  · change fs2.stdinQueue = []; simp [fs2, fs1, FsState.setFd, hfs, hFsProps.2.1]
  · change fs2.stdin = inputs.stdin; simp [fs2, fs1, FsState.setFd, hfs, hFsProps.2.2.1]
  · rcases hFsProps.2.2.2.2.1 with ⟨d0, hd0, hk0, hr0⟩
    refine ⟨d0, ?_, hk0, hr0⟩
    change (fs1.setFd 4#64 (some wtEntry)).fds 0#64 = some d0
    rw [setFd_fds_eq]; simp [fs1, setFd_fds_eq, hfs, hd0]
  · rcases hFsProps.2.2.2.2.2.1 with ⟨d1, hd1, hk1, hw1⟩
    refine ⟨d1, ?_, hk1, hw1⟩
    change (fs1.setFd 4#64 (some wtEntry)).fds 1#64 = some d1
    rw [setFd_fds_eq]; simp [fs1, setFd_fds_eq, hfs, hd1]
  · refine ⟨shmEntry, ?_, rfl, rfl⟩
    change (fs1.setFd 4#64 (some wtEntry)).fds 3#64 = some shmEntry
    rw [setFd_fds_eq]; simp [fs1, setFd_fds_eq]
  · refine ⟨wtEntry, ?_, rfl, rfl⟩
    change (fs1.setFd 4#64 (some wtEntry)).fds 4#64 = some wtEntry
    rw [setFd_fds_eq]; simp
  · intro n hn1 hn2
    change (fs1.setFd 4#64 (some wtEntry)).fds (BitVec.ofNat 64 n) = none
    rw [setFd_fds_eq]
    have hMax : AsmCore.FsState.maxOpenFds = 1024 := rfl
    rw [beq_false_of_ne (bss_addr_ne_of_disjoint (a := n) (b := 4) (by omega) (by omega) (by decide))]
    change (cpu0.os.fs.setFd 3#64 (some shmEntry)).fds (BitVec.ofNat 64 n) = none
    rw [setFd_fds_eq]
    rw [beq_false_of_ne (bss_addr_ne_of_disjoint (a := n) (b := 3) (by omega) (by omega) (by decide))]
    rw [hfs]; exact hFsProps.2.2.2.2.2.2 n (by omega) hn2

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
    ctx.s0.mem.perm a = none := by
  have hMaxVal : MAX_USER_END = 2 ^ 37 := rfl
  have hStkMin : STACK_BASE_MIN = 2 ^ 38 := rfl
  have hUserLim : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hSeg0Len := llmSeg0Region_length L
  have hSeg0EndLe : pageAlignUp (SEG0_VADDR + L.seg0Len) ≤ L.seg1Vaddr := by
    rw [L.seg1Vaddr_eq]; exact alignUp_pageAlignUp_le _
  have hUserEnd := L.userEnd_le
  have hSeg0Ge : SEG0_VADDR + L.seg0Len ≤ L.seg1Vaddr := by rw [L.seg1Vaddr_eq]; exact alignUp_ge _ _
  have hSeg0Vaddr : SEG0_VADDR = 0x400000 := rfl
  have hNotSeg0 : ¬ ((a - (llmSeg0Region L).start).toNat < (llmSeg0Region L).bytes.length) := by
    rw [hSeg0Len]
    change ¬ ((a - BitVec.ofNat 64 SEG0_VADDR).toNat < pageAlignUp (SEG0_VADDR + L.seg0Len) - SEG0_VADDR)
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
    rw [hSeg0Vaddr] at hSeg0EndLe hSeg0Ge ⊢; omega
  have hNotSeg1 : ¬ ((a - (llmSeg1Region L).start).toNat < (llmSeg1Region L).bytes.length) := by
    simp only [llmSeg1Region, List.length_replicate]
    rw [BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show L.seg1Vaddr < 2 ^ 64 by omega)]; omega
  have hNotStkReg : ¬ ((a - ctx.stackRegion.start).toNat < ctx.stackRegion.bytes.length) := by
    have h1 := ctx.hStackBaseFloor; have h2 := ctx.hStackRegStart; have h3 := ctx.hStackRegEnd; have h4 := ctx.hStackTopLt
    rw [BitVec.toNat_sub]; omega
  have hBaseNone := loadCellAt_three_none (llmSeg0Region L) (llmSeg1Region L) ctx.stackRegion a hNotSeg0 hNotSeg1 hNotStkReg
  have hNotMapZero : ¬ ((a - ctx.stackBase).toNat < ctx.stackSize) := by
    have h1 := ctx.hStackBaseFloor; have h2 := ctx.hStackSizeLe; have h3 := ctx.hStackTopLt
    rw [ctx.hStackBaseVal, BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show ctx.stackTop - ctx.stackSize < 2 ^ 64 by omega)]; omega
  exact server_loaded_unmapped_props ctx.hmem hBaseNone hNotMapZero

private theorem validMmapAddr16K_of_unmapped_interval {m : Arm64.Memory} {baseNat size : Nat}
    (hPos : 0 < size) (hMod : size % ANE_PAGE_SIZE_16K = 0)
    (hMin : MMAP_MIN_ADDR_16K ≤ baseNat) (hAlign : baseNat % ANE_PAGE_SIZE_16K = 0)
    (hLim : baseNat + size ≤ USER_VA_LIMIT)
    (hUnm : ∀ off < size, m.perm (BitVec.ofNat 64 (baseNat + off)) = none) :
    ValidMmapAddr16K m (BitVec.ofNat 64 baseNat) size := by
  have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hBaseLt : baseNat < 2 ^ 64 := by omega
  refine ⟨hPos, hMod, ?_, ?_, ?_, ?_⟩
  · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBaseLt]; exact hMin
  · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBaseLt]; exact hAlign
  · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBaseLt]; exact hLim
  · have hAll : ∀ (off n : Nat), off + n ≤ size →
        m.canMap (BitVec.ofNat 64 (baseNat + off)) n = true := by
      intro off n
      induction n generalizing off with
      | zero => intro _; rfl
      | succ k ih =>
        intro hfit
        unfold Mem.canMap Mem.allPerm
        simp only [Bool.and_eq_true]
        refine ⟨by simp [hUnm off (by omega)], ?_⟩
        rw [show BitVec.ofNat 64 (baseNat + off) + 1#64 = BitVec.ofNat 64 (baseNat + (off + 1)) by
          rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat, Nat.add_assoc]]
        exact ih (off + 1) (by omega)
    simpa using hAll 0 size (by omega)

/-- Window 1 (`ValidMmapAddr16K` at `2^37`): eliminates OOM for the read-only `fd 4` external
    weights bundle mapping (`0 < wSize ≤ 4 GiB`, 16 KiB-aligned). -/
theorem exists_validMmapAddr16K_weights {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    (ctx : LlmLoadedCtx L) {m : Arm64.Memory} (hperm : ∀ a, m.perm a = ctx.s0.mem.perm a)
    {wSize : Nat} (hPos : 0 < wSize) (hLe : wSize ≤ MAX_LLM_BUNDLE_BYTES)
    (hMod : wSize % ANE_PAGE_SIZE_16K = 0) :
    ValidMmapAddr16K m (BitVec.ofNat 64 MAX_USER_END) wSize := by
  have hMaxVal : MAX_USER_END = 2 ^ 37 := rfl
  have hStkMin : STACK_BASE_MIN = 2 ^ 38 := rfl
  have hBunMax : MAX_LLM_BUNDLE_BYTES = 4 * 1024 * 1024 * 1024 := rfl
  have hUserLim : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hMin16K : MMAP_MIN_ADDR_16K = 65536 := rfl
  have hPage16K : ANE_PAGE_SIZE_16K = 0x4000 := rfl
  refine validMmapAddr16K_of_unmapped_interval hPos hMod (by omega) (by rw [hMaxVal, hPage16K])
    (by omega) fun off hoff => ?_
  rw [hperm]
  exact llmLoaded_unmapped_mid ctx
    (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show MAX_USER_END + off < 2 ^ 64 by omega)]; omega)
    (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show MAX_USER_END + off < 2 ^ 64 by omega)]; omega)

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
  · -- `[wBase, wBase + wSize)` overlaps `[winA, winA + shmSize)`, so `wBase + wSize < winB`!
    have hDisjB : wBase.toNat + wSize ≤ winB := by omega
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

private theorem llm_loadCellAt_seg0 {spec buf srv} (L : CompiledLlmLayout spec buf srv)
    (stackRegion : Snapshot.Region) (off : Nat) (hoff : off < (llmSeg0Region L).bytes.length) :
    let a := BitVec.ofNat 64 (SEG0_VADDR + off)
    Snapshot.loadCellAt [llmSeg0Region L, llmSeg1Region L, stackRegion] a =
      some (some (Perm.rx, { lazyFree := false, anon := false }), (llmSeg0Region L).bytes[off]'hoff) := by
  have hR0Len := llmSeg0Region_length L
  have hEndLe : pageAlignUp (SEG0_VADDR + L.seg0Len) ≤ L.seg1Vaddr := by
    rw [L.seg1Vaddr_eq]; exact alignUp_pageAlignUp_le _
  have hMax := L.userEnd_le; have hMaxVal : MAX_USER_END = 2 ^ 37 := rfl
  have hsub : (BitVec.ofNat 64 (SEG0_VADDR + off) - (llmSeg0Region L).start).toNat = off :=
    bv64_sub_add_toNat (by omega)
  exact loadCellAt_head_rx (llmSeg0Region L) [llmSeg1Region L, stackRegion]
    (BitVec.ofNat 64 (SEG0_VADDR + off)) off hoff hsub rfl hR0Len.symm

private theorem llm_loadCellAt_seg1 {spec buf srv} (L : CompiledLlmLayout spec buf srv)
    (stackRegion : Snapshot.Region) (off : Nat) (hoff : off < L.seg1MemSz) :
    let a := BitVec.ofNat 64 (L.seg1Vaddr + off)
    Snapshot.loadCellAt [llmSeg0Region L, llmSeg1Region L, stackRegion] a =
      some (some (Perm.rw, { lazyFree := false, anon := true }), 0#8) := by
  have hR0Len := llmSeg0Region_length L
  have hEndLe : pageAlignUp (SEG0_VADDR + L.seg0Len) ≤ L.seg1Vaddr := by
    rw [L.seg1Vaddr_eq]; exact alignUp_pageAlignUp_le _
  have hMax := L.userEnd_le; have hMaxVal : MAX_USER_END = 2 ^ 37 := rfl
  have hSeg0Ge : SEG0_VADDR + L.seg0Len ≤ L.seg1Vaddr := by rw [L.seg1Vaddr_eq]; exact alignUp_ge _ _
  have hSeg0V : SEG0_VADDR = 0x400000 := rfl
  have hNot0 : ¬ ((BitVec.ofNat 64 (L.seg1Vaddr + off) - (llmSeg0Region L).start).toNat < (llmSeg0Region L).bytes.length) := by
    change ¬ ((BitVec.ofNat 64 (L.seg1Vaddr + off) - BitVec.ofNat 64 SEG0_VADDR).toNat < (llmSeg0Region L).bytes.length)
    rw [bv64_sub_ge_toNat (by omega) (by omega), hR0Len]; omega
  have hsub1 : (BitVec.ofNat 64 (L.seg1Vaddr + off) - (llmSeg1Region L).start).toNat = off :=
    bv64_sub_add_toNat (by omega)
  exact loadCellAt_second_rw_zero (llmSeg0Region L) (llmSeg1Region L) [stackRegion]
    (BitVec.ofNat 64 (L.seg1Vaddr + off)) off hNot0 (by simp [llmSeg1Region, hoff]) hsub1 rfl rfl
    (by simp [llmSeg1Region])

private theorem llm_seg0_cell {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    (ctx : LlmLoadedCtx L) {off : Nat} (hoff : off < (llmSeg0Region L).bytes.length) :
    let a := BitVec.ofNat 64 (SEG0_VADDR + off)
    ctx.s0.mem.read8 a = (llmSeg0Region L).bytes[off]'hoff ∧
    ctx.s0.mem.perm a = some Perm.rx ∧
    ctx.s0.mem.metaReadable a = true ∧
    ctx.s0.mem.Frozen a := by
  rcases loaded_cell_props ctx.hmem (llm_loadCellAt_seg0 L ctx.stackRegion off hoff) with ⟨hr, hp, hmr⟩
  exact ⟨hr, hp, hmr, by simp [Mem.Frozen, hp, Perm.frozen, Perm.rx]⟩

theorem llmMemOk_init {spec buf srv} {L : CompiledLlmLayout spec buf srv} (ctx : LlmLoadedCtx L) :
    LlmMemOk L ctx ctx.s0.mem := by
  refine ⟨keepsFrozen_refl _, fun off hoff => ?_, fun off hoff => ?_⟩
  · exact (loaded_cell_props ctx.hmem (llm_loadCellAt_seg1 L ctx.stackRegion off hoff)).2.1
  · exact (loaded_cell_props ctx.hmem (llm_loadCellAt_seg1 L ctx.stackRegion off hoff)).2.2

/-- Every `.bss` byte is initialized to `0#8` at startup. -/
theorem llm_bss_zero_init {spec buf srv} {L : CompiledLlmLayout spec buf srv} (ctx : LlmLoadedCtx L)
    {off : Nat} (hoff : off < L.seg1MemSz) :
    ctx.s0.mem.read8 (llmBssAddr L off) = 0#8 :=
  (loaded_cell_props ctx.hmem (llm_loadCellAt_seg1 L ctx.stackRegion off hoff)).1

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
    m.canRead (llmBssAddr L off) len = true := by
  have haux : ∀ k o, o + k ≤ L.seg1MemSz → m.canRead (llmBssAddr L o) k = true := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro o h
      unfold Mem.canRead Mem.allPerm Mem.allMetaReadable
      simp only [Bool.and_eq_true]
      have hp := hmem.bssPerm o (by omega)
      have hm := hmem.bssMeta o (by omega)
      have hrec := ih (o + 1) (by omega)
      unfold Mem.canRead at hrec; simp only [Bool.and_eq_true] at hrec
      rw [show llmBssAddr L o + 1#64 = llmBssAddr L (o + 1) from llmBssAddr_add L o 1]
      exact ⟨⟨by simp [hp, Perm.rw], hrec.1⟩, ⟨hm, hrec.2⟩⟩
  exact haux len off hfit

theorem LlmMemOk.canWrite_bss {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {ctx : LlmLoadedCtx L} {m : Arm64.Memory} (hmem : LlmMemOk L ctx m)
    {off len : Nat} (hfit : off + len ≤ L.seg1MemSz) :
    m.canWrite (llmBssAddr L off) len = true := by
  have haux : ∀ k o, o + k ≤ L.seg1MemSz → m.canWrite (llmBssAddr L o) k = true := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro o h
      unfold Mem.canWrite Mem.allPerm
      simp only [Bool.and_eq_true]
      have hp := hmem.bssPerm o (by omega)
      rw [show llmBssAddr L o + 1#64 = llmBssAddr L (o + 1) from llmBssAddr_add L o 1]
      exact ⟨by simp [hp, Perm.rw], ih (o + 1) (by omega)⟩
  exact haux len off hfit

theorem LlmMemOk.write8 {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {ctx : LlmLoadedCtx L} {m : Arm64.Memory} (hmem : LlmMemOk L ctx m)
    {addr : BitVec 64} (b : BitVec 8) (hw : m.canWrite addr 1 = true) :
    LlmMemOk L ctx (m.write8 addr b) where
  keepsFrozen := keepsFrozen_trans hmem.keepsFrozen (keepsFrozen_write8_of_canWrite m b hw)
  bssPerm := fun off hoff => by rw [write8_perm]; exact hmem.bssPerm off hoff
  bssMeta := fun off hoff => by rw [write8_metaReadable_linux]; simp [hmem.bssMeta off hoff]

theorem LlmMemOk.write16 {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {ctx : LlmLoadedCtx L} {m : Arm64.Memory} (hmem : LlmMemOk L ctx m)
    {addr : BitVec 64} (v : BitVec 16) (hw : m.canWrite addr 2 = true) :
    LlmMemOk L ctx (m.write16 addr v) := by
  unfold Mem.write16
  have h0 := hmem.write8 (addr := addr + 0#64) (v.extractLsb' 0 8) (canWrite_at hw (k := 0) (by omega))
  exact h0.write8 (addr := addr + 1#64) (v.extractLsb' 8 8) (by rw [write8_canWrite]; exact canWrite_at hw (k := 1) (by omega))

theorem LlmMemOk.write32 {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {ctx : LlmLoadedCtx L} {m : Arm64.Memory} (hmem : LlmMemOk L ctx m)
    {addr : BitVec 64} (v : BitVec 32) (hw : m.canWrite addr 4 = true) :
    LlmMemOk L ctx (m.write32 addr v) := by
  unfold Mem.write32
  have h0 := hmem.write8 (addr := addr + 0#64) (v.extractLsb' 0 8) (canWrite_at hw (k := 0) (by omega))
  have h1 := h0.write8 (addr := addr + 1#64) (v.extractLsb' 8 8) (by rw [write8_canWrite]; exact canWrite_at hw (k := 1) (by omega))
  have h2 := h1.write8 (addr := addr + 2#64) (v.extractLsb' 16 8) (by simp only [write8_canWrite]; exact canWrite_at hw (k := 2) (by omega))
  exact h2.write8 (addr := addr + 3#64) (v.extractLsb' 24 8) (by simp only [write8_canWrite]; exact canWrite_at hw (k := 3) (by omega))

theorem LlmMemOk.write64 {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {ctx : LlmLoadedCtx L} {m : Arm64.Memory} (hmem : LlmMemOk L ctx m)
    {addr : BitVec 64} (v : BitVec 64) (hw : m.canWrite addr 8 = true) :
    LlmMemOk L ctx (m.write64 addr v) := by
  unfold Mem.write64
  have h0 := hmem.write8 (addr := addr + 0#64) (v.extractLsb' 0 8) (canWrite_at hw (k := 0) (by omega))
  have h1 := h0.write8 (addr := addr + 1#64) (v.extractLsb' 8 8) (by rw [write8_canWrite]; exact canWrite_at hw (k := 1) (by omega))
  have h2 := h1.write8 (addr := addr + 2#64) (v.extractLsb' 16 8) (by simp only [write8_canWrite]; exact canWrite_at hw (k := 2) (by omega))
  have h3 := h2.write8 (addr := addr + 3#64) (v.extractLsb' 24 8) (by simp only [write8_canWrite]; exact canWrite_at hw (k := 3) (by omega))
  have h4 := h3.write8 (addr := addr + 4#64) (v.extractLsb' 32 8) (by simp only [write8_canWrite]; exact canWrite_at hw (k := 4) (by omega))
  have h5 := h4.write8 (addr := addr + 5#64) (v.extractLsb' 40 8) (by simp only [write8_canWrite]; exact canWrite_at hw (k := 5) (by omega))
  have h6 := h5.write8 (addr := addr + 6#64) (v.extractLsb' 48 8) (by simp only [write8_canWrite]; exact canWrite_at hw (k := 6) (by omega))
  exact h6.write8 (addr := addr + 7#64) (v.extractLsb' 56 8) (by simp only [write8_canWrite]; exact canWrite_at hw (k := 7) (by omega))

theorem LlmMemOk.writeBytes {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {ctx : LlmLoadedCtx L} {m : Arm64.Memory} (hmem : LlmMemOk L ctx m)
    {addr : BitVec 64} (bs : List (BitVec 8)) (hw : m.canWrite addr bs.length = true) :
    LlmMemOk L ctx (m.writeBytes addr bs) := by
  induction bs generalizing m addr with
  | nil => exact hmem
  | cons b rest ih =>
    rcases canWrite_split hw with ⟨h0, hrest⟩
    exact ih (hmem.write8 b h0) (by rw [write8_canWrite]; exact hrest)

/-- Any `canWrite`-checked write preserves `WeightsMappedOk` because weights are mapped `Perm.ro`. -/
theorem WeightsMappedOk.write8 {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {m : Arm64.Memory} {wBase : BitVec 64} {wSize : Nat} (hwm : WeightsMappedOk L m wBase wSize)
    {addr : BitVec 64} (b : BitVec 8) (hcw : m.canWrite addr 1 = true) :
    WeightsMappedOk L (m.write8 addr b) wBase wSize where
  sizeEq := hwm.sizeEq
  minAddr := hwm.minAddr
  aligned16K := hwm.aligned16K
  vaLimit := hwm.vaLimit
  wtPerm := fun off hoff => by rw [write8_perm]; exact hwm.wtPerm off hoff
  wtMeta := fun off hoff => by rw [write8_metaReadable_linux]; simp [hwm.wtMeta off hoff]
  wtBytes := fun off hoff => by
    have hne : wBase + BitVec.ofNat 64 off ≠ addr := by
      intro heq
      have hcw' := hcw
      rw [← heq] at hcw'
      unfold Mem.canWrite Mem.allPerm at hcw'
      simp [hwm.wtPerm off hoff, Perm.ro] at hcw'
    rw [write8_read8_ne m hne b]
    exact hwm.wtBytes off hoff
  disjBss := hwm.disjBss
  disjSeg0 := hwm.disjSeg0

theorem WeightsMappedOk.write16 {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {m : Arm64.Memory} {wBase : BitVec 64} {wSize : Nat} (hwm : WeightsMappedOk L m wBase wSize)
    {addr : BitVec 64} (v : BitVec 16) (hcw : m.canWrite addr 2 = true) :
    WeightsMappedOk L (m.write16 addr v) wBase wSize := by
  unfold Mem.write16
  have h0 := hwm.write8 (addr := addr + 0#64) (v.extractLsb' 0 8) (canWrite_at hcw (k := 0) (by omega))
  exact h0.write8 (addr := addr + 1#64) (v.extractLsb' 8 8) (by rw [write8_canWrite]; exact canWrite_at hcw (k := 1) (by omega))

theorem WeightsMappedOk.write32 {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {m : Arm64.Memory} {wBase : BitVec 64} {wSize : Nat} (hwm : WeightsMappedOk L m wBase wSize)
    {addr : BitVec 64} (v : BitVec 32) (hcw : m.canWrite addr 4 = true) :
    WeightsMappedOk L (m.write32 addr v) wBase wSize := by
  unfold Mem.write32
  have h0 := hwm.write8 (addr := addr + 0#64) (v.extractLsb' 0 8) (canWrite_at hcw (k := 0) (by omega))
  have h1 := h0.write8 (addr := addr + 1#64) (v.extractLsb' 8 8) (by rw [write8_canWrite]; exact canWrite_at hcw (k := 1) (by omega))
  have h2 := h1.write8 (addr := addr + 2#64) (v.extractLsb' 16 8) (by simp only [write8_canWrite]; exact canWrite_at hcw (k := 2) (by omega))
  exact h2.write8 (addr := addr + 3#64) (v.extractLsb' 24 8) (by simp only [write8_canWrite]; exact canWrite_at hcw (k := 3) (by omega))

theorem WeightsMappedOk.write64 {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {m : Arm64.Memory} {wBase : BitVec 64} {wSize : Nat} (hwm : WeightsMappedOk L m wBase wSize)
    {addr : BitVec 64} (v : BitVec 64) (hcw : m.canWrite addr 8 = true) :
    WeightsMappedOk L (m.write64 addr v) wBase wSize := by
  unfold Mem.write64
  have h0 := hwm.write8 (addr := addr + 0#64) (v.extractLsb' 0 8) (canWrite_at hcw (k := 0) (by omega))
  have h1 := h0.write8 (addr := addr + 1#64) (v.extractLsb' 8 8) (by rw [write8_canWrite]; exact canWrite_at hcw (k := 1) (by omega))
  have h2 := h1.write8 (addr := addr + 2#64) (v.extractLsb' 16 8) (by simp only [write8_canWrite]; exact canWrite_at hcw (k := 2) (by omega))
  have h3 := h2.write8 (addr := addr + 3#64) (v.extractLsb' 24 8) (by simp only [write8_canWrite]; exact canWrite_at hcw (k := 3) (by omega))
  have h4 := h3.write8 (addr := addr + 4#64) (v.extractLsb' 32 8) (by simp only [write8_canWrite]; exact canWrite_at hcw (k := 4) (by omega))
  have h5 := h4.write8 (addr := addr + 5#64) (v.extractLsb' 40 8) (by simp only [write8_canWrite]; exact canWrite_at hcw (k := 5) (by omega))
  have h6 := h5.write8 (addr := addr + 6#64) (v.extractLsb' 48 8) (by simp only [write8_canWrite]; exact canWrite_at hcw (k := 6) (by omega))
  exact h6.write8 (addr := addr + 7#64) (v.extractLsb' 56 8) (by simp only [write8_canWrite]; exact canWrite_at hcw (k := 7) (by omega))

theorem WeightsMappedOk.writeBytes {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {m : Arm64.Memory} {wBase : BitVec 64} {wSize : Nat} (hwm : WeightsMappedOk L m wBase wSize)
    {addr : BitVec 64} (bs : List (BitVec 8)) (hcw : m.canWrite addr bs.length = true) :
    WeightsMappedOk L (m.writeBytes addr bs) wBase wSize := by
  induction bs generalizing m addr with
  | nil => exact hwm
  | cons b rest ih =>
    rcases canWrite_split hcw with ⟨h0, hrest⟩
    exact ih (hwm.write8 b h0) (by rw [write8_canWrite]; exact hrest)

theorem WeightsMappedOk.canRead {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {m : Arm64.Memory} {wBase : BitVec 64} {wSize : Nat} (hwm : WeightsMappedOk L m wBase wSize)
    {off len : Nat} (hfit : off + len ≤ wSize) :
    m.canRead (wBase + BitVec.ofNat 64 off) len = true := by
  have haux : ∀ k o, o + k ≤ wSize → m.canRead (wBase + BitVec.ofNat 64 o) k = true := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro o h
      unfold Mem.canRead Mem.allPerm Mem.allMetaReadable
      simp only [Bool.and_eq_true]
      have hp := hwm.wtPerm o (by omega)
      have hm := hwm.wtMeta o (by omega)
      have hrec := ih (o + 1) (by omega)
      unfold Mem.canRead at hrec; simp only [Bool.and_eq_true] at hrec
      have hadd : wBase + BitVec.ofNat 64 o + 1#64 = wBase + BitVec.ofNat 64 (o + 1) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
      rw [hadd]
      exact ⟨⟨by simp [hp, Perm.ro], hrec.1⟩, ⟨hm, hrec.2⟩⟩
  exact haux len off hfit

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

theorem LlmShmMappedOk.canRead_shm {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {m : Arm64.Memory} {wBase : BitVec 64} {wSize : Nat} {shmBase : BitVec 64} {shmSize : Nat}
    (hs : LlmShmMappedOk L m wBase wSize shmBase shmSize)
    {off len : Nat} (hfit : off + len ≤ shmSize) :
    m.canRead (shmBase + BitVec.ofNat 64 off) len = true := by
  have haux : ∀ k o, o + k ≤ shmSize → m.canRead (shmBase + BitVec.ofNat 64 o) k = true := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro o h
      unfold Mem.canRead Mem.allPerm Mem.allMetaReadable
      simp only [Bool.and_eq_true]
      have hp := hs.shmPerm o (by omega)
      have hm := hs.shmMeta o (by omega)
      have hrec := ih (o + 1) (by omega)
      unfold Mem.canRead at hrec; simp only [Bool.and_eq_true] at hrec
      have hadd : shmBase + BitVec.ofNat 64 o + 1#64 = shmBase + BitVec.ofNat 64 (o + 1) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
      rw [hadd]
      exact ⟨⟨by simp [hp, Perm.rw], hrec.1⟩, ⟨hm, hrec.2⟩⟩
  exact haux len off hfit

theorem LlmShmMappedOk.canWrite_shm {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {m : Arm64.Memory} {wBase : BitVec 64} {wSize : Nat} {shmBase : BitVec 64} {shmSize : Nat}
    (hs : LlmShmMappedOk L m wBase wSize shmBase shmSize)
    {off len : Nat} (hfit : off + len ≤ shmSize) :
    m.canWrite (shmBase + BitVec.ofNat 64 off) len = true := by
  have haux : ∀ k o, o + k ≤ shmSize → m.canWrite (shmBase + BitVec.ofNat 64 o) k = true := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro o h
      unfold Mem.canWrite Mem.allPerm
      simp only [Bool.and_eq_true]
      have hp := hs.shmPerm o (by omega)
      have hadd : shmBase + BitVec.ofNat 64 o + 1#64 = shmBase + BitVec.ofNat 64 (o + 1) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
      rw [hadd]
      exact ⟨by simp [hp, Perm.rw], ih (o + 1) (by omega)⟩
  exact haux len off hfit

theorem LlmShmMappedOk.write8 {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {m : Arm64.Memory} {wBase : BitVec 64} {wSize : Nat} {shmBase : BitVec 64} {shmSize : Nat}
    (hs : LlmShmMappedOk L m wBase wSize shmBase shmSize) {addr : BitVec 64} (b : BitVec 8) :
    LlmShmMappedOk L (m.write8 addr b) wBase wSize shmBase shmSize where
  minAddr := hs.minAddr
  aligned16K := hs.aligned16K
  vaLimit := hs.vaLimit
  shmPerm := fun off hoff => by rw [write8_perm]; exact hs.shmPerm off hoff
  shmMeta := fun off hoff => by rw [write8_metaReadable_linux]; simp [hs.shmMeta off hoff]
  disjBss := hs.disjBss
  disjSeg0 := hs.disjSeg0
  disjWeights := hs.disjWeights

theorem LlmShmMappedOk.write16 {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {m : Arm64.Memory} {wBase : BitVec 64} {wSize : Nat} {shmBase : BitVec 64} {shmSize : Nat}
    (hs : LlmShmMappedOk L m wBase wSize shmBase shmSize) {addr : BitVec 64} (v : BitVec 16) :
    LlmShmMappedOk L (m.write16 addr v) wBase wSize shmBase shmSize :=
  (hs.write8 _).write8 _

theorem LlmShmMappedOk.write32 {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {m : Arm64.Memory} {wBase : BitVec 64} {wSize : Nat} {shmBase : BitVec 64} {shmSize : Nat}
    (hs : LlmShmMappedOk L m wBase wSize shmBase shmSize) {addr : BitVec 64} (v : BitVec 32) :
    LlmShmMappedOk L (m.write32 addr v) wBase wSize shmBase shmSize :=
  (((hs.write8 _).write8 _).write8 _).write8 _

theorem LlmShmMappedOk.write64 {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {m : Arm64.Memory} {wBase : BitVec 64} {wSize : Nat} {shmBase : BitVec 64} {shmSize : Nat}
    (hs : LlmShmMappedOk L m wBase wSize shmBase shmSize) {addr : BitVec 64} (v : BitVec 64) :
    LlmShmMappedOk L (m.write64 addr v) wBase wSize shmBase shmSize :=
  (((((((hs.write8 _).write8 _).write8 _).write8 _).write8 _).write8 _).write8 _).write8 _

theorem LlmShmMappedOk.writeBytes {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {m : Arm64.Memory} {wBase : BitVec 64} {wSize : Nat} {shmBase : BitVec 64} {shmSize : Nat}
    (hs : LlmShmMappedOk L m wBase wSize shmBase shmSize) {addr : BitVec 64} (bs : List (BitVec 8)) :
    LlmShmMappedOk L (m.writeBytes addr bs) wBase wSize shmBase shmSize := by
  induction bs generalizing m addr with
  | nil => exact hs
  | cons b rest ih => exact ih (hs.write8 b)

-- ============================================================================
-- 4. Segment 0 Readouts (`LlmCodeLoaded`, `llmCfg_read64_at`, `devPath`)
-- ============================================================================

theorem llm_seg0_bytesAt_mem {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {ctx : LlmLoadedCtx L} {m : Arm64.Memory} (hmem : LlmMemOk L ctx m)
    {off : Nat} {sub : List (BitVec 8)} (h : BytesAt srv.elfBytes off sub) :
    let addr := BitVec.ofNat 64 (SEG0_VADDR + off)
    m.readBytes addr sub.length = sub ∧ m.canRead addr sub.length = true ∧ m.canExec addr sub.length = true := by
  have hseg := llmSeg0Region_bytes_at L h
  rcases hseg with ⟨hrLen, hrGet⟩
  have hpt : ∀ (k : Nat) (hk : k < sub.length),
      m.read8 (BitVec.ofNat 64 (SEG0_VADDR + (off + k))) = sub[k]'hk ∧
      m.perm (BitVec.ofNat 64 (SEG0_VADDR + (off + k))) = some Perm.rx ∧
      m.metaReadable (BitVec.ofNat 64 (SEG0_VADDR + (off + k))) = true := by
    intro k hk
    have hc := llm_seg0_cell ctx (off := off + k) (by omega)
    have hkf' := keepsFrozen_seg0_byte hmem.keepsFrozen hc.1 hc.2.1 hc.2.2.1
    exact ⟨hkf'.1.trans (hrGet k hk), hkf'.2.1, hkf'.2.2.2⟩
  have haux : ∀ (i : Nat) (hi : i ≤ sub.length),
      let addr := BitVec.ofNat 64 (SEG0_VADDR + (off + i))
      m.readBytes addr (sub.length - i) = sub.drop i ∧
      m.canRead addr (sub.length - i) = true ∧ m.canExec addr (sub.length - i) = true := by
    intro i hi
    induction hrem : sub.length - i generalizing i with
    | zero =>
      have heq : i = sub.length := by omega
      subst heq; simp [Mem.readBytes, Mem.canRead, Mem.canExec, Mem.allPerm, Mem.allMetaReadable]
    | succ r ih =>
      have hilt : i < sub.length := by omega
      have h0 := hpt i hilt
      have hrec := ih (i + 1) (by omega) (by omega)
      have hadd : BitVec.ofNat 64 (SEG0_VADDR + (off + i)) + 1#64 =
          BitVec.ofNat 64 (SEG0_VADDR + (off + (i + 1))) := by
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hdrop : sub.drop i = sub[i]'hilt :: sub.drop (i + 1) := List.drop_eq_getElem_cons hilt
      refine ⟨?_, ?_, ?_⟩
      · simp only [Mem.readBytes, hadd, h0.1, hrec.1, hdrop]
      · unfold Mem.canRead Mem.allPerm Mem.allMetaReadable
        simp only [Bool.and_eq_true, hadd, h0.2.1, h0.2.2, Perm.rx]
        have hr := hrec.2.1; unfold Mem.canRead at hr; simp only [Bool.and_eq_true] at hr
        exact ⟨⟨trivial, hr.1⟩, ⟨trivial, hr.2⟩⟩
      · unfold Mem.canExec Mem.allPerm
        simp only [Bool.and_eq_true, hadd, h0.2.1, Perm.rx]
        exact ⟨trivial, hrec.2.2⟩
  simpa using haux 0 (Nat.zero_le _)

private theorem encodeInstrs_bytesAt (insns : List AsmInstr) (idx : Nat) (hidx : idx < insns.length) :
    BytesAt (baBytes (encodeInstrs insns)) (4 * idx) (u32BytesLE (encodeInstr (insns[idx]'hidx))) := by
  refine ⟨by rw [baBytes_length, encodeInstrs_size]; simp [u32BytesLE]; omega, fun k hk => ?_⟩
  have hk4 : k < 4 := by simpa [u32BytesLE] using hk
  simpa [baBytes] using encodeInstrs_byte_at insns idx hidx k hk4

/-- Every `LlmMemOk` state satisfies `LlmCodeLoaded m` (connecting directly to `LlmStepRules`). -/
theorem LlmMemOk.codeLoaded {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {ctx : LlmLoadedCtx L} {m : Arm64.Memory} (hmem : LlmMemOk L ctx m) :
    LlmCodeLoaded m where
  fetch idx hidx := by
    have hidx' : idx < llmServerStartInstrs.length := llmServerStartInstrs_length ▸ hidx
    have hBytes4 := encodeInstrs_bytesAt llmServerStartInstrs idx hidx'
    have hAt := L.text_at.trans hBytes4
    have hAddr : SEG0_VADDR + (ENTRY_OFFSET + 4 * idx) = ENTRY_VADDR + 4 * idx := by
      unfold ENTRY_VADDR; omega
    have hrb := llm_seg0_bytesAt_mem hmem hAt
    rw [hAddr] at hrb
    have hexec : m.canExec (Plan.pcAt idx) 4 = true := by simpa [u32BytesLE, Plan.pcAt] using hrb.2.2
    have hlist := hrb.1
    simp only [u32BytesLE, List.length_cons, List.length_nil, Mem.readBytes, List.cons.injEq] at hlist
    rcases hlist with ⟨b0, b1, b2, b3, _⟩
    have hread32 : m.read32 (Plan.pcAt idx) = encodeInstr (llmServerStartInstrAt idx) := by
      rw [← llmServerStartInstrs_getElem_eq_at idx hidx]
      unfold Mem.read32 Plan.pcAt
      have ha0 : BitVec.ofNat 64 (ENTRY_VADDR + 4 * idx) + 0#64 = BitVec.ofNat 64 (ENTRY_VADDR + 4 * idx) := by simp
      have ha2 : BitVec.ofNat 64 (ENTRY_VADDR + 4 * idx) + 1#64 + 1#64 = BitVec.ofNat 64 (ENTRY_VADDR + 4 * idx) + 2#64 := by
        rw [BitVec.add_assoc]; rfl
      have ha3 : BitVec.ofNat 64 (ENTRY_VADDR + 4 * idx) + 1#64 + 1#64 + 1#64 = BitVec.ofNat 64 (ENTRY_VADDR + 4 * idx) + 3#64 := by
        simp [BitVec.add_assoc]
      rw [ha2] at b2; rw [ha3] at b3; rw [ha0, b0, b1, b2, b3]
      exact u32BytesLE_reconstruct _
    have hMod4 : (Plan.pcAt idx).toNat % 4 = 0 := by
      unfold Plan.pcAt
      have h1 : ENTRY_VADDR = 0x400100 := rfl
      have h2 : LLM_START_INSTR_COUNT = 1103 := rfl
      have hlt : 0x400100 + 4 * idx < 2 ^ 64 := by omega
      rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
    unfold CpuProgram.fetchMem
    simp only [hMod4, ne_eq, not_true_eq_false, ↓reduceIte, hexec, Bool.not_true, Bool.false_eq_true, hread32]
    exact Vane.Proofs.Elf.Decode.decode_encodeInstr (llmServerStartInstrAt idx)
  frozen off hoff := by
    have hHdr := L.seg0Len_ge_hdr
    have hSeg0Le : L.seg0Len ≤ (llmSeg0Region L).bytes.length := by
      rw [llmSeg0Region_length L]
      have hge : SEG0_VADDR + L.seg0Len ≤ pageAlignUp (SEG0_VADDR + L.seg0Len) := by
        unfold pageAlignUp Obj.pageSize; omega
      omega
    have hEntOff : ENTRY_OFFSET + off < (llmSeg0Region L).bytes.length := by
      have h1 : ENTRY_OFFSET = 256 := rfl
      have h2 : LLM_START_INSTR_COUNT = 1103 := rfl
      have h3 : LLM_CFG_OFFSET = 0x4000 := rfl
      omega
    have hc := llm_seg0_cell ctx (off := ENTRY_OFFSET + off) hEntOff
    have hkf' := keepsFrozen_seg0_byte hmem.keepsFrozen hc.1 hc.2.1 hc.2.2.1
    have hAddr : ENTRY_VADDR + off = SEG0_VADDR + (ENTRY_OFFSET + off) := by
      unfold ENTRY_VADDR; omega
    unfold Mem.Frozen
    rw [hAddr, hkf'.2.1]; rfl

/-- Segment 0 virtual address for file offset `off`. -/
def llmRodataAddr (off : Nat) : BitVec 64 := BitVec.ofNat 64 (SEG0_VADDR + off)

theorem llmRodataAddr_add (off k : Nat) :
    llmRodataAddr off + BitVec.ofNat 64 k = llmRodataAddr (off + k) := by
  unfold llmRodataAddr; rw [bv64_add_ofNat, Nat.add_assoc]

/-- General Segment 0 64-bit LE readout under `LlmMemOk`. -/
theorem llmRodata_read64 {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {ctx : LlmLoadedCtx L} {m : Arm64.Memory} (hmem : LlmMemOk L ctx m)
    {off v : Nat} (h : BytesAt srv.elfBytes off (u64BytesLE v)) :
    m.read64 (llmRodataAddr off) = BitVec.ofNat 64 v ∧ m.canRead (llmRodataAddr off) 8 = true := by
  have hrb := llm_seg0_bytesAt_mem hmem h
  have hlist := hrb.1
  simp only [u64BytesLE, List.length_cons, List.length_nil, Mem.readBytes, List.cons.injEq] at hlist
  rcases hlist with ⟨b0, b1, b2, b3, b4, b5, b6, b7, _⟩
  refine ⟨?_, by simpa [u64BytesLE, llmRodataAddr] using hrb.2.1⟩
  unfold Mem.read64 llmRodataAddr
  have ha0 : BitVec.ofNat 64 (SEG0_VADDR + off) + 0#64 = BitVec.ofNat 64 (SEG0_VADDR + off) := by simp
  have ha2 : BitVec.ofNat 64 (SEG0_VADDR + off) + 1#64 + 1#64 = BitVec.ofNat 64 (SEG0_VADDR + off) + 2#64 := by rw [BitVec.add_assoc]; rfl
  have ha3 : BitVec.ofNat 64 (SEG0_VADDR + off) + 1#64 + 1#64 + 1#64 = BitVec.ofNat 64 (SEG0_VADDR + off) + 3#64 := by simp [BitVec.add_assoc]
  have ha4 : BitVec.ofNat 64 (SEG0_VADDR + off) + 1#64 + 1#64 + 1#64 + 1#64 = BitVec.ofNat 64 (SEG0_VADDR + off) + 4#64 := by simp [BitVec.add_assoc]
  have ha5 : BitVec.ofNat 64 (SEG0_VADDR + off) + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 = BitVec.ofNat 64 (SEG0_VADDR + off) + 5#64 := by simp [BitVec.add_assoc]
  have ha6 : BitVec.ofNat 64 (SEG0_VADDR + off) + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 = BitVec.ofNat 64 (SEG0_VADDR + off) + 6#64 := by simp [BitVec.add_assoc]
  have ha7 : BitVec.ofNat 64 (SEG0_VADDR + off) + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 = BitVec.ofNat 64 (SEG0_VADDR + off) + 7#64 := by simp [BitVec.add_assoc]
  rw [ha2] at b2; rw [ha3] at b3; rw [ha4] at b4; rw [ha5] at b5; rw [ha6] at b6; rw [ha7] at b7
  rw [ha0, b0, b1, b2, b3, b4, b5, b6, b7]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
    Nat.testBit_and, Nat.testBit_shiftRight]
  have hff : ∀ j, j < 8 → (0xff : Nat).testBit j = true := fun j hj => by
    match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega
  by_cases h8 : i < 8
  · simp [h8, hff i h8]
  · by_cases h16 : i < 16
    · simp [h8, show i - 8 < 8 by omega, hff (i - 8) (by omega), show 8 + (i - 8) = i by omega]
    · by_cases h24 : i < 24
      · simp [h8, show ¬(i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega,
          hff (i - 8 - 8) (by omega), show 16 + (i - 8 - 8) = i by omega]
      · by_cases h32 : i < 32
        · simp [h8, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
            show i - 8 - 8 - 8 < 8 by omega, hff (i - 8 - 8 - 8) (by omega), show 24 + (i - 8 - 8 - 8) = i by omega]
        · by_cases h40 : i < 40
          · simp [h8, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
              show ¬(i - 8 - 8 - 8 < 8) by omega, show i - 8 - 8 - 8 - 8 < 8 by omega,
              hff (i - 8 - 8 - 8 - 8) (by omega), show 32 + (i - 8 - 8 - 8 - 8) = i by omega]
          · by_cases h48 : i < 48
            · simp [h8, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
                show ¬(i - 8 - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 - 8 < 8) by omega,
                show i - 8 - 8 - 8 - 8 - 8 < 8 by omega, hff (i - 8 - 8 - 8 - 8 - 8) (by omega),
                show 40 + (i - 8 - 8 - 8 - 8 - 8) = i by omega]
            · by_cases h56 : i < 56
              · simp [h8, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
                  show ¬(i - 8 - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 - 8 < 8) by omega,
                  show ¬(i - 8 - 8 - 8 - 8 - 8 < 8) by omega, show i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                  hff (i - 8 - 8 - 8 - 8 - 8 - 8) (by omega), show 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]
              · simp [h8, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
                  show ¬(i - 8 - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 - 8 < 8) by omega,
                  show ¬(i - 8 - 8 - 8 - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 - 8 - 8 - 8 < 8) by omega,
                  show i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                  hff (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) (by omega), show 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]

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
    readCString m (llmRodataAddr L.devPathOff) = .ok ANE_DEV_PATH := by
  have hbytesEq : baBytes ABI_ANE_DEV_PATH.toUTF8 ++ [0#8] =
      ANE_DEV_PATH.toList.map (fun c => BitVec.ofNat 8 c.toNat) ++ [0#8] := by
    have h : ABI_ANE_DEV_PATH.toUTF8 = (ABI_ANE_DEV_PATH.toList).utf8Encode := by
      rw [String.toUTF8_eq_toByteArray, ← String.toByteArray_ofList, String.ofList_toList]
    rw [h]; unfold baBytes ABI_ANE_DEV_PATH ANE_DEV_PATH; decide
  have hAt : BytesAt srv.elfBytes L.devPathOff
      (ANE_DEV_PATH.toList.map (fun c => BitVec.ofNat 8 c.toNat) ++ [0#8]) := by
    rw [← hbytesEq]; exact L.devPath_at
  rcases llmSeg0Region_bytes_at L hAt with ⟨hrLen, hrGet⟩
  have hpt : ∀ i (hi : i < (ANE_DEV_PATH.toList.map (fun c => BitVec.ofNat 8 c.toNat) ++ [0#8]).length),
      m.canRead (llmRodataAddr L.devPathOff + BitVec.ofNat 64 i) 1 = true ∧
      m.read8 (llmRodataAddr L.devPathOff + BitVec.ofNat 64 i) =
        (ANE_DEV_PATH.toList.map (fun c => BitVec.ofNat 8 c.toNat) ++ [0#8])[i]'hi := by
    intro i hi
    rw [llmRodataAddr_add]
    have hc := llm_seg0_cell ctx (off := L.devPathOff + i) (by omega)
    have hkf' := keepsFrozen_seg0_byte hmem.keepsFrozen hc.1 hc.2.1 hc.2.2.1
    refine ⟨?_, hkf'.1.trans (hrGet i hi)⟩
    unfold Mem.canRead Mem.allPerm Mem.allMetaReadable
    simp [llmRodataAddr, hkf'.2.1, hkf'.2.2.2, Perm.rx, Mem.allPerm, Mem.allMetaReadable]
  unfold readCString
  have hres := readCStringAux_of_bytes m (llmRodataAddr L.devPathOff)
    ANE_DEV_PATH.toList PATH_MAX [] (by decide) (by decide)
    (fun i hi => by
      have hp := hpt i (by simp; omega)
      refine ⟨hp.1, hp.2.trans ?_⟩
      rw [List.getElem_append_left (by simp; omega), List.getElem_map])
    (by
      have hp := hpt ANE_DEV_PATH.toList.length (by simp)
      refine ⟨hp.1, hp.2.trans ?_⟩
      rw [List.getElem_append_right (by simp)]; simp)
  simpa [String.ofList_toList] using hres

-- ============================================================================
-- 5. Post-`mmap` Memory Transitions (`fd 4` Weights, then `fd 3` SHM)
-- ============================================================================

private theorem llm_seg0_and_bss_disj_of_validMmap {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {ctx : LlmLoadedCtx L} {m : Arm64.Memory} (hmem : LlmMemOk L ctx m)
    {base : BitVec 64} {size : Nat} (hv : ValidMmapAddr16K m base size) :
    (base.toNat + size ≤ L.seg1Vaddr ∨ L.seg1Vaddr + L.seg1MemSz ≤ base.toNat) ∧
    (base.toNat + size ≤ SEG0_VADDR ∨ pageAlignUp (SEG0_VADDR + L.seg0Len) ≤ base.toNat) := by
  have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hMax := L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hSeg0Len := llmSeg0Region_length L
  have hSeg0EndLe : pageAlignUp (SEG0_VADDR + L.seg0Len) ≤ L.seg1Vaddr := by
    rw [L.seg1Vaddr_eq]; exact alignUp_pageAlignUp_le _
  have hSeg0Ge : LLM_CFG_OFFSET + LLM_CFG_U64_COUNT * 8 ≤ L.seg0Len := L.seg0Len_ge_hdr
  have hSeg0PageGe : SEG0_VADDR + L.seg0Len ≤ pageAlignUp (SEG0_VADDR + L.seg0Len) := by
    unfold pageAlignUp Obj.pageSize; omega
  have hSeg0Pos : 0 < pageAlignUp (SEG0_VADDR + L.seg0Len) - SEG0_VADDR := by
    have : LLM_CFG_OFFSET = 0x4000 := rfl; have : LLM_CFG_U64_COUNT = 63 := rfl; omega
  have hSeg1Pos : 0 < L.seg1MemSz := by
    rw [L.seg1MemSz_eq]; exact alignUp_pos _ _ (Nat.lt_of_lt_of_le (by omega) (Nat.le_max_left 1 _))
  refine ⟨validMmap_disjoint_of_mapped hv hSeg1Pos (by omega)
      (fun off hoff => by rw [show BitVec.ofNat 64 (L.seg1Vaddr + off) = llmBssAddr L off from rfl, hmem.bssPerm off hoff]; simp),
    ?_⟩
  have h := validMmap_disjoint_of_mapped (start := SEG0_VADDR)
    (len := pageAlignUp (SEG0_VADDR + L.seg0Len) - SEG0_VADDR) hv hSeg0Pos (by omega)
    (fun off hoff => by
      have hc := llm_seg0_cell ctx (off := off) (by rw [hSeg0Len]; exact hoff)
      have hfp := (hmem.keepsFrozen _ hc.2.2.2).2.1
      rw [hfp, hc.2.1]; simp)
  have hAdd : SEG0_VADDR + (pageAlignUp (SEG0_VADDR + L.seg0Len) - SEG0_VADDR) = pageAlignUp (SEG0_VADDR + L.seg0Len) := by omega
  rwa [hAdd] at h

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
  have hLim := hv.2.2.2.2.1; have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hbsLen : (baBytes srv.bundleBytes).length = wSize := by rw [baBytes_length, hSizeEq]
  rcases llm_seg0_and_bss_disj_of_validMmap hmem hv with ⟨hDisjBss, hDisjSeg0⟩
  have hPresMapped : ∀ a, (m.perm a).mapped = true →
      (mapBytesWithPerm m wBase wSize Perm.ro (baBytes srv.bundleBytes)).cells a = m.cells a := by
    intro a hm; unfold mapBytesWithPerm; dsimp only []; rw [hm]; simp
  have hFrCells : ∀ a, m.Frozen a →
      (mapBytesWithPerm m wBase wSize Perm.ro (baBytes srv.bundleBytes)).cells a = m.cells a := by
    intro a hfr; apply hPresMapped a
    unfold Mem.Frozen at hfr; cases hp : m.perm a with | none => simp [hp] at hfr | some _ => simp
  have hWtCell : ∀ off (hoff : off < wSize),
      (mapBytesWithPerm m wBase wSize Perm.ro (baBytes srv.bundleBytes)).cells (wBase + BitVec.ofNat 64 off) =
        some (some (Perm.ro, { lazyFree := false, anon := false }),
              (baBytes srv.bundleBytes)[off]'(by rw [hbsLen]; exact hoff)) := by
    intro off hoff
    have hNone := validMmap_perm_none hv hoff
    have hSub : ((wBase + BitVec.ofNat 64 off) - wBase).toNat = off := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    unfold mapBytesWithPerm; dsimp only []
    simp only [hSub, hoff, hNone, Option.mapped, decide_true]
    congr 1
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [hbsLen, hoff]), Option.getD_some]
    simp
  refine ⟨?_, ?_, hFrCells, ?_, ?_⟩
  · refine ⟨keepsFrozen_trans hmem.keepsFrozen (fun a hfr => ?_), fun off hoff => ?_, fun off hoff => ?_⟩
    · have hc := hFrCells a hfr
      exact ⟨by unfold Mem.read8; rw [hc], by unfold Mem.perm; rw [hc], by unfold Mem.vmMeta; rw [hc]⟩
    · have hc := hPresMapped (llmBssAddr L off) (by rw [hmem.bssPerm off hoff]; rfl)
      unfold Mem.perm; rw [hc]; exact hmem.bssPerm off hoff
    · have hc := hPresMapped (llmBssAddr L off) (by rw [hmem.bssPerm off hoff]; rfl)
      unfold Mem.metaReadable; rw [hc]; exact hmem.bssMeta off hoff
  · refine ⟨hSizeEq, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, fun off hoff => ?_, fun off hoff => ?_,
      fun off hoff => ?_, hDisjBss, hDisjSeg0⟩
    · unfold Mem.perm; rw [hWtCell off hoff]
    · unfold Mem.metaReadable; rw [hWtCell off hoff]; rfl
    · unfold Mem.read8; rw [hWtCell off hoff]
  · intro off hoff
    have hc := hPresMapped (llmBssAddr L off) (by rw [hmem.bssPerm off hoff]; rfl)
    unfold Mem.read8; rw [hc]
  · intro a hout
    have hNotIn : ¬ ((a - wBase).toNat < wSize) := by
      rw [BitVec.toNat_sub]; omega
    unfold Mem.perm mapBytesWithPerm
    simp only [hNotIn, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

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
  have hLim := hv.2.2.2.2.1; have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  rcases llm_seg0_and_bss_disj_of_validMmap hmem hv with ⟨hDisjBss, hDisjSeg0⟩
  have hWtPos : 0 < wSize := by rw [hwm.sizeEq]; exact L.bundleSize_pos
  have hDisjWt : shmBase.toNat + shmSize ≤ wBase.toNat ∨ wBase.toNat + wSize ≤ shmBase.toNat :=
    validMmap_disjoint_of_mapped hv hWtPos hwm.vaLimit fun off hoff => by
      have hEq : BitVec.ofNat 64 (wBase.toNat + off) = wBase + BitVec.ofNat 64 off := by
        apply BitVec.eq_of_toNat_eq
        have hVa := hwm.vaLimit
        simp only [BitVec.toNat_ofNat, BitVec.toNat_add,
          Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show wBase.toNat + off < 2 ^ 64 by omega)]
      rw [hEq, hwm.wtPerm off hoff]; simp
  have hPresMapped : ∀ a, (m.perm a).mapped = true →
      (mapBytesWithPerm m shmBase shmSize Perm.rw bs).cells a = m.cells a := by
    intro a hm; unfold mapBytesWithPerm; dsimp only []; rw [hm]; simp
  have hFrCells : ∀ a, m.Frozen a →
      (mapBytesWithPerm m shmBase shmSize Perm.rw bs).cells a = m.cells a := by
    intro a hfr; apply hPresMapped a
    unfold Mem.Frozen at hfr; cases hp : m.perm a with | none => simp [hp] at hfr | some _ => simp
  have hShmCell : ∀ off (hoff : off < shmSize),
      (mapBytesWithPerm m shmBase shmSize Perm.rw bs).cells (shmBase + BitVec.ofNat 64 off) =
        some (some (Perm.rw, { lazyFree := false, anon := false }), bs[off]'(hbsLen.symm ▸ hoff)) := by
    intro off hoff
    have hNone := validMmap_perm_none hv hoff
    have hSub : ((shmBase + BitVec.ofNat 64 off) - shmBase).toNat = off := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    unfold mapBytesWithPerm; dsimp only []
    simp only [hSub, hoff, hNone, Option.mapped, decide_true]
    congr 1
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [hbsLen, hoff]), Option.getD_some]
    simp
  refine ⟨?_, ?_, ?_, hFrCells, ?_, ?_⟩
  · refine ⟨keepsFrozen_trans hmem.keepsFrozen (fun a hfr => ?_), fun off hoff => ?_, fun off hoff => ?_⟩
    · have hc := hFrCells a hfr
      exact ⟨by unfold Mem.read8; rw [hc], by unfold Mem.perm; rw [hc], by unfold Mem.vmMeta; rw [hc]⟩
    · have hc := hPresMapped (llmBssAddr L off) (by rw [hmem.bssPerm off hoff]; rfl)
      unfold Mem.perm; rw [hc]; exact hmem.bssPerm off hoff
    · have hc := hPresMapped (llmBssAddr L off) (by rw [hmem.bssPerm off hoff]; rfl)
      unfold Mem.metaReadable; rw [hc]; exact hmem.bssMeta off hoff
  · refine ⟨hwm.sizeEq, hwm.minAddr, hwm.aligned16K, hwm.vaLimit, fun off hoff => ?_, fun off hoff => ?_,
      fun off hoff => ?_, hwm.disjBss, hwm.disjSeg0⟩
    · have hc := hPresMapped (wBase + BitVec.ofNat 64 off) (by rw [hwm.wtPerm off hoff]; rfl)
      unfold Mem.perm; rw [hc]; exact hwm.wtPerm off hoff
    · have hc := hPresMapped (wBase + BitVec.ofNat 64 off) (by rw [hwm.wtPerm off hoff]; rfl)
      unfold Mem.metaReadable; rw [hc]; exact hwm.wtMeta off hoff
    · have hc := hPresMapped (wBase + BitVec.ofNat 64 off) (by rw [hwm.wtPerm off hoff]; rfl)
      unfold Mem.read8; rw [hc]; exact hwm.wtBytes off hoff
  · refine ⟨hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, fun off hoff => ?_, fun off hoff => ?_,
      hDisjBss, hDisjSeg0, hDisjWt⟩
    · unfold Mem.perm; rw [hShmCell off hoff]
    · unfold Mem.metaReadable; rw [hShmCell off hoff]; rfl
  · intro off hoff
    have hc := hPresMapped (llmBssAddr L off) (by rw [hmem.bssPerm off hoff]; rfl)
    unfold Mem.read8; rw [hc]
  · apply List.ext_getElem (by rw [readBytes_len, hbsLen])
    intro k hk1 hk2
    have hk : k < shmSize := by rw [readBytes_len] at hk1; exact hk1
    rw [readBytes_getElem _ shmBase shmSize k hk]
    unfold Mem.read8; rw [hShmCell k hk]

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
