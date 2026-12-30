module

public import Vane.Proofs.Elf.Server.Layout
public import Vane.Proofs.Elf.Core.Decode
import all Vane.Proofs.Elf.Server.Layout
import Vane.Proofs.Elf.Core.Loader
import all Vane.VerifiedHwx
import all Vane.Verify
import Vane.Proofs.Elf.Core.StepRules

public section

/-!
# Persistent `VaneServer` Initial Loader, `mmap` Witness & Memory Readouts (`Vane.Proofs.Elf.ServerLoader`)

Proves:
1. `ServerLoadedCtx` and `initVaneServerState_server_valid` (proving `initVaneServerState` succeeds
   with exact initial CPU, memory, `fd 0/1/2` stdio, `fd 3` `SHM_SLOT_TAG`, and ANE device state).
2. `exists_validMmapAddr16K_of_perm_eq` (`[2^37, 2^37 + size)` is unmapped and 16 KiB-aligned,
   eliminating `execMmapSharedRel`'s OOM branch) and `validMmap_disjoint_of_mapped`.
3. `ServerMemOk`, `ShmMappedOk`, `serverMem_after_mmap_shm`, and memory readouts
   (`fetch_serverStart_eq`, `srvCfg_read64_at`, `srvRodata_readCString_devPath`, `srvRodata_read64`,
   `srvRodata_read32`).
4. `srvBss_bounds`, `srvStageBounds_mono`, and `SrvPackedGapsZero`.
-/

namespace Vane.Proofs.Elf.ServerLoader

open AsmCore
open AsmCore.Process
open Arm64
open Arm64.Process
open Vane.Hwx
open Vane.Sections
open Vane.Verify
open Vane.Backend.Partition
open Vane.VerifyChain
open Vane.VerifiedHwx
open Vane.UnifiedChain
open Vane.Elf
open Vane.Elf.AArch64
open Vane.Spec
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Proofs.Elf.Decode
open Vane.Proofs.Elf.ServerDecode
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Loader
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.ServerLayout

-- ============================================================================
-- 1. `ServerLoadedCtx`, `initVaneServerState`, & `ValidMmapAddr16K` Witness
-- ============================================================================

/-- Loaded initial CPU & stack context for a `CompiledServerPlan`. -/
structure ServerLoadedCtx {chain buf srv} (P : CompiledServerPlan chain buf srv) where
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
  hmem : s0.mem = (⟨Snapshot.loadCellAt [serverSeg0Region P.L, serverSeg1Region P.L, stackRegion]⟩ : Arm64.Memory).mapZero stackBase stackSize

private theorem initFsState_server_props (inputs : ProcessInputs) :
    let fs := initFsState inputs
    fs.stdioClosed = 0#3 ∧
    fs.stdinQueue = [] ∧
    fs.stdin = inputs.stdin ∧
    fs.stdinPos = 0 ∧
    (∃ d0, fs.fds 0#64 = some d0 ∧ d0.kind = .stdio ∧ d0.accMode.canRead = true) ∧
    (∃ d1, fs.fds 1#64 = some d1 ∧ d1.kind = .stdio ∧ d1.accMode.canWrite = true) ∧
    (∀ n, 3 ≤ n → n < AsmCore.FsState.maxOpenFds → fs.fds (BitVec.ofNat 64 n) = none) := by
  have hfold_fds : ∀ {α : Type} (xs : List α) (f : AsmCore.FsState → α → AsmCore.FsState) (fs0 : AsmCore.FsState),
      (∀ fs x, (f fs x).fds = fs.fds) → (xs.foldl f fs0).fds = fs0.fds := by
    intro α xs f fs0 hf
    induction xs generalizing fs0 with
    | nil => rfl
    | cons x rest ih => simp only [List.foldl_cons, ih, hf]
  have hwithDirs : (List.foldl (fun fs d => List.foldl (fun acc pref => acc.setEntry pref (some .dir)) fs
      (AsmCore.normalizePath d).nonEmptyPrefixes) ({} : AsmCore.FsState) inputs.dirs).fds = ({} : AsmCore.FsState).fds :=
    hfold_fds _ _ _ (fun fs d => hfold_fds _ _ _ (fun _ _ => rfl))
  have hwithFiles : (List.foldl (fun fs (x : String × List (BitVec 8)) =>
      (List.foldl (fun acc pref => acc.setEntry pref (some .dir)) fs
        (AsmCore.normalizePath x.1).nonEmptyPrefixes.dropLast).setFile x.1 (some (.file x.2)))
      (List.foldl (fun fs d => List.foldl (fun acc pref => acc.setEntry pref (some .dir)) fs
        (AsmCore.normalizePath d).nonEmptyPrefixes) ({} : AsmCore.FsState) inputs.dirs) inputs.files).fds =
      ({} : AsmCore.FsState).fds := by
    rw [hfold_fds _ _ _ (fun fs x => by
      change (List.foldl _ fs _).fds = fs.fds
      exact hfold_fds _ _ _ (fun _ _ => rfl)), hwithDirs]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · refine ⟨{ path := "", accMode := .rdonly, kind := .stdio }, ?_, rfl, rfl⟩
    unfold initFsState; simp [setFd_fds_eq]
  · refine ⟨{ path := "", accMode := .wronly, kind := .stdio }, ?_, rfl, rfl⟩
    unfold initFsState; simp [setFd_fds_eq]
  · intro n hn1 hn2
    have hMax : AsmCore.FsState.maxOpenFds = 1024 := rfl
    unfold initFsState
    simp only [setFd_fds_eq,
      beq_false_of_ne (bss_addr_ne_of_disjoint (a := n) (b := 2) (by omega) (by omega) (by decide)),
      beq_false_of_ne (bss_addr_ne_of_disjoint (a := n) (b := 1) (by omega) (by omega) (by decide)),
      beq_false_of_ne (bss_addr_ne_of_disjoint (a := n) (b := 0) (by omega) (by omega) (by decide))]
    rw [hwithFiles]; rfl

private theorem initVaneServerState_of_loadState (img : ElfImage) (inputs : ProcessInputs)
    (srvInit : VaneServerInit) (shm : ShmSlotState) (cpu0 : Arm64.State)
    (hLoad : Arm64.Process.ElfImage.loadState img inputs = .ok cpu0)
    (hShm : srvInit.shm = some shm) (hWt : srvInit.weights = none)
    (hFd3 : shm.fd = 3#64) (hFd3None : cpu0.os.fs.fds 3#64 = none) :
    let shmEntry : AsmCore.FdEntry := {
      path := "", accMode := .rdwr, append := false, cloexec := false,
      offset := 0, kind := .custom SHM_SLOT_TAG
    }
    let fs1 := cpu0.os.fs.setFd 3#64 (some shmEntry)
    initVaneServerState img inputs srvInit = .ok {
      cpu := { cpu0 with os := cpu0.os.setFs fs1 }
      dev := { ane := { AneDeviceState.empty with shm := some shm, weights := none, deviceFault := srvInit.deviceFault }
               eintrBudget := srvInit.eintrBudget }
    } := by
  unfold initVaneServerState
  simp only [hLoad, hShm, hWt, hFd3, hFd3None,
    show (3#64 : BitVec 64).toNat = 3 from rfl,
    show ¬ (3 < 3) by omega,
    show ¬ (3 ≥ AsmCore.FsState.maxOpenFds) by decide,
    show ((none : Option AsmCore.FdEntry) != none) = false from rfl,
    decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    bind, Except.bind, pure, Except.pure]

/-- Universal `initVaneServerState` success theorem for any parsed server ELF, valid Linux inputs,
    `weights = none`, and matching `SHM_SLOT` on `fd 3`. -/
theorem initVaneServerState_server_valid {chain buf srv} (P : CompiledServerPlan chain buf srv)
    {img : ElfImage} {inputs : ProcessInputs} {srvInit : VaneServerInit} {shm : ShmSlotState}
    (hParse : Arm64.Process.ElfImage.parse srv.elfBytes = .ok img)
    (hVal : ProcessInputs.Valid inputs)
    (hWt : srvInit.weights = none)
    (hShm : srvInit.shm = some shm)
    (hShmMatch : shmSlotMatchesLayout shm srv.shmSlotLayout) :
    ∃ (s0 : VaneState) (ctx : ServerLoadedCtx P),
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
      (∃ d3, s0.cpu.os.fs.fds 3#64 = some d3 ∧ d3.kind = .custom SHM_SLOT_TAG) ∧
      (∀ n, 4 ≤ n → n < AsmCore.FsState.maxOpenFds → s0.cpu.os.fs.fds (BitVec.ofNat 64 n) = none) ∧
      s0.dev.ane.slots = (fun _ => none) ∧
      s0.dev.ane.dmabufs = (fun _ => none) ∧
      s0.dev.ane.fences = (fun _ => none) ∧
      s0.dev.ane.shm = some shm ∧
      s0.dev.ane.weights = none ∧
      s0.dev.ane.deviceFault = srvInit.deviceFault ∧
      s0.dev.ane.loadsTotal = 0 ∧
      s0.dev.eintrBudget = srvInit.eintrBudget := by
  have hImgEq : img = serverElfImage P.L := by
    rw [serverElfImage_parse P.L] at hParse; cases hParse; rfl
  subst hImgEq
  have hBrk : (serverElfImage P.L).brkStart.toNat ≤ MAX_USER_END := by
    simp only [serverElfImage, BitVec.toNat_ofNat]
    have := P.L.userEnd_le; have : MAX_USER_END = 2 ^ 37 := rfl
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  rcases hVal with ⟨hArgs, ⟨hAuxv, hStack, hRlim⟩, hFs⟩
  have hVal' : ProcessInputs.Valid inputs := ⟨hArgs, ⟨hAuxv, hStack, hRlim⟩, hFs⟩
  rcases buildInitialStack_valid (img := serverElfImage P.L) hBrk hVal' with
    ⟨spB, stackRegB, hBuildB, hSpLo, hSpEnd, hRegStart⟩
  rcases elfImage_loadState_valid (serverElfImage_wellFormed P.L) hBrk hVal' with
    ⟨cpu0, sp, stackRegion, hLoad, hBuild, hpc, _, hrun, _, _, hfs, htr, hmem⟩
  have hEqB : sp = spB ∧ stackRegion = stackRegB := by
    rw [hBuildB] at hBuild; cases hBuild; exact ⟨rfl, rfl⟩
  rcases hEqB with ⟨rfl, rfl⟩
  have hsegs : (serverElfImage P.L).segments ++ [stackRegion] =
      [serverSeg0Region P.L, serverSeg1Region P.L, stackRegion] := rfl
  rw [hsegs] at hmem
  have hTopLt : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT := by
    have := hStack.top_aligned.2; unfold USER_VA_LIMIT at *; exact this
  let ctx : ServerLoadedCtx P := {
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
  let shmEntry : AsmCore.FdEntry := {
    path := "", accMode := .rdwr, append := false, cloexec := false,
    offset := 0, kind := .custom SHM_SLOT_TAG
  }
  let fs1 := cpu0.os.fs.setFd 3#64 (some shmEntry)
  let s0 : VaneState := {
    cpu := { cpu0 with os := cpu0.os.setFs fs1 }
    dev := { ane := { AneDeviceState.empty with shm := some shm, weights := none, deviceFault := srvInit.deviceFault }
             eintrBudget := srvInit.eintrBudget }
  }
  have hInit : initVaneServerState (serverElfImage P.L) inputs srvInit = .ok s0 :=
    initVaneServerState_of_loadState (serverElfImage P.L) inputs srvInit shm cpu0 hLoad hShm hWt hFd3 hFd3None
  refine ⟨s0, ctx, hInit, hpc, hrun, rfl, htr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · unfold AsmCore.LinuxOsState.stdoutBytes
    change List.filterMap _ cpu0.os.trace = []; rw [htr]; rfl
  · unfold AsmCore.LinuxOsState.stderrBytes
    change List.filterMap _ cpu0.os.trace = []; rw [htr]; rfl
  · change fs1.stdinPos = 0; simp [fs1, FsState.setFd, hfs, hFsProps.2.2.2.1]
  · change fs1.stdioClosed = 0#3; simp [fs1, FsState.setFd, hfs, hFsProps.1]
  · change fs1.stdinQueue = []; simp [fs1, FsState.setFd, hfs, hFsProps.2.1]
  · change fs1.stdin = inputs.stdin; simp [fs1, FsState.setFd, hfs, hFsProps.2.2.1]
  · rcases hFsProps.2.2.2.2.1 with ⟨d0, hd0, hk0, hr0⟩
    refine ⟨d0, ?_, hk0, hr0⟩
    change (cpu0.os.fs.setFd 3#64 (some shmEntry)).fds 0#64 = some d0
    rw [setFd_fds_eq]; simp [hfs, hd0]
  · rcases hFsProps.2.2.2.2.2.1 with ⟨d1, hd1, hk1, hw1⟩
    refine ⟨d1, ?_, hk1, hw1⟩
    change (cpu0.os.fs.setFd 3#64 (some shmEntry)).fds 1#64 = some d1
    rw [setFd_fds_eq]; simp [hfs, hd1]
  · refine ⟨shmEntry, ?_, rfl⟩
    change (cpu0.os.fs.setFd 3#64 (some shmEntry)).fds 3#64 = some shmEntry
    rw [setFd_fds_eq]; simp
  · intro n hn1 hn2
    change (cpu0.os.fs.setFd 3#64 (some shmEntry)).fds (BitVec.ofNat 64 n) = none
    rw [setFd_fds_eq]
    have hMax : AsmCore.FsState.maxOpenFds = 1024 := rfl
    rw [beq_false_of_ne (bss_addr_ne_of_disjoint (a := n) (b := 3) (by omega) (by omega) (by decide))]
    rw [hfs]; exact hFsProps.2.2.2.2.2.2 n (by omega) hn2

private theorem loadCellAt_three_none (r0 r1 r2 : Snapshot.Region) (a : BitVec 64)
    (h0 : ¬ ((a - r0.start).toNat < r0.bytes.length))
    (h1 : ¬ ((a - r1.start).toNat < r1.bytes.length))
    (h2 : ¬ ((a - r2.start).toNat < r2.bytes.length)) :
    Snapshot.loadCellAt [r0, r1, r2] a = none := by
  simp only [Snapshot.loadCellAt, List.findSome?_cons, List.findSome?_nil, h0, h1, h2, ↓reduceDIte]

private theorem server_loaded_unmapped_props {m0 m : Arm64.Memory} {stackBase : BitVec 64} {stackSize : Nat}
    {a : BitVec 64}
    (hmem : m = m0.mapZero stackBase stackSize) (hnone : m0.cells a = none)
    (hNotMapZero : ¬ ((a - stackBase).toNat < stackSize)) :
    m.perm a = none := by
  rw [hmem]
  unfold Mem.perm Mem.mapZero
  simp only [hnone, hNotMapZero, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- Every address in `[MAX_USER_END, STACK_BASE_MIN)` (`[2^37, 2^38)`) is unmapped in `ctx.s0.mem`. -/
theorem serverLoaded_unmapped_mid {chain buf srv} {P : CompiledServerPlan chain buf srv}
    (ctx : ServerLoadedCtx P) {a : BitVec 64}
    (hLo : MAX_USER_END ≤ a.toNat) (hHi : a.toNat < STACK_BASE_MIN) :
    ctx.s0.mem.perm a = none := by
  have hMaxVal : MAX_USER_END = 2 ^ 37 := rfl
  have hStkMin : STACK_BASE_MIN = 2 ^ 38 := rfl
  have hUserLim : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hSeg0Len := serverSeg0Region_length P.L
  have hSeg0EndLe : pageAlignUp (SEG0_VADDR + P.L.seg0Len) ≤ P.L.seg1Vaddr := by
    rw [P.L.seg1Vaddr_eq]; exact alignUp_pageAlignUp_le _
  have hUserEnd := P.L.userEnd_le
  have hSeg0Ge : SEG0_VADDR + P.L.seg0Len ≤ P.L.seg1Vaddr := by rw [P.L.seg1Vaddr_eq]; exact alignUp_ge _ _
  have hSeg0Vaddr : SEG0_VADDR = 0x400000 := rfl
  have hNotSeg0 : ¬ ((a - (serverSeg0Region P.L).start).toNat < (serverSeg0Region P.L).bytes.length) := by
    rw [hSeg0Len]
    change ¬ ((a - BitVec.ofNat 64 SEG0_VADDR).toNat < pageAlignUp (SEG0_VADDR + P.L.seg0Len) - SEG0_VADDR)
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
    rw [hSeg0Vaddr] at hSeg0EndLe hSeg0Ge ⊢; omega
  have hNotSeg1 : ¬ ((a - (serverSeg1Region P.L).start).toNat < (serverSeg1Region P.L).bytes.length) := by
    simp only [serverSeg1Region, List.length_replicate]
    rw [BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show P.L.seg1Vaddr < 2 ^ 64 by omega)]; omega
  have hNotStkReg : ¬ ((a - ctx.stackRegion.start).toNat < ctx.stackRegion.bytes.length) := by
    have h1 := ctx.hStackBaseFloor; have h2 := ctx.hStackRegStart; have h3 := ctx.hStackRegEnd; have h4 := ctx.hStackTopLt
    rw [BitVec.toNat_sub]; omega
  have hBaseNone := loadCellAt_three_none (serverSeg0Region P.L) (serverSeg1Region P.L) ctx.stackRegion a hNotSeg0 hNotSeg1 hNotStkReg
  have hNotMapZero : ¬ ((a - ctx.stackBase).toNat < ctx.stackSize) := by
    have h1 := ctx.hStackBaseFloor; have h2 := ctx.hStackSizeLe; have h3 := ctx.hStackTopLt
    rw [ctx.hStackBaseVal, BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show ctx.stackTop - ctx.stackSize < 2 ^ 64 by omega)]; omega
  exact server_loaded_unmapped_props ctx.hmem hBaseNone hNotMapZero

/-- Concrete `ValidMmapAddr16K` witness at `base = 2^37` (`MAX_USER_END`) eliminating OOM in `mmap`. -/
theorem exists_validMmapAddr16K_of_perm_eq {chain buf srv} {P : CompiledServerPlan chain buf srv}
    (ctx : ServerLoadedCtx P) {m : Arm64.Memory} (hperm : ∀ a, m.perm a = ctx.s0.mem.perm a)
    {size : Nat} (hPos : 0 < size) (hLe : size ≤ MAX_SHM_BYTES) (hMod : size % ANE_PAGE_SIZE_16K = 0) :
    ValidMmapAddr16K m (BitVec.ofNat 64 MAX_USER_END) size := by
  have hMaxVal : MAX_USER_END = 2 ^ 37 := rfl
  have hStkMin : STACK_BASE_MIN = 2 ^ 38 := rfl
  have hShmMax : MAX_SHM_BYTES = 256 * 1024 * 1024 := rfl
  have hUserLim : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hMin16K : MMAP_MIN_ADDR_16K = 65536 := rfl
  have hPage16K : ANE_PAGE_SIZE_16K = 0x4000 := rfl
  refine ⟨hPos, hMod, ?_, ?_, ?_, ?_⟩
  · simp [hMaxVal, hMin16K]
  · simp [hMaxVal, hPage16K]
  · simp [hMaxVal, hUserLim]; omega
  · have hAllUnmapped : ∀ (off n : Nat), off + n ≤ size →
        m.canMap (BitVec.ofNat 64 (MAX_USER_END + off)) n = true := by
      intro off n
      induction n generalizing off with
      | zero => intro _; rfl
      | succ k ih =>
        intro hfit
        unfold Mem.canMap Mem.allPerm
        simp only [Bool.and_eq_true]
        have hUnm : m.perm (BitVec.ofNat 64 (MAX_USER_END + off)) = none := by
          rw [hperm]
          exact serverLoaded_unmapped_mid ctx
            (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show MAX_USER_END + off < 2 ^ 64 by omega)]; omega)
            (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show MAX_USER_END + off < 2 ^ 64 by omega)]; omega)
        refine ⟨by simp [hUnm], ?_⟩
        rw [show BitVec.ofNat 64 (MAX_USER_END + off) + 1#64 = BitVec.ofNat 64 (MAX_USER_END + (off + 1)) by
          rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat, Nat.add_assoc]]
        exact ih (off + 1) (by omega)
    simpa using hAllUnmapped 0 size (by omega)

/-- Any `base` satisfying `ValidMmapAddr16K m base size` is strictly positive and `< 2^63` (non-negative signed). -/
theorem validMmap_bounds {m : Arm64.Memory} {base : BitVec 64} {size : Nat}
    (hv : ValidMmapAddr16K m base size) :
    0 < base.toNat ∧ base.toNat < 2 ^ 63 := by
  rcases hv with ⟨_, _, hmin, _, hlim, _⟩
  have : MMAP_MIN_ADDR_16K = 65536 := rfl
  have : USER_VA_LIMIT = 2 ^ 48 := rfl
  omega

/-- Any `base` satisfying `ValidMmapAddr16K m base size` has `m.perm (base + off) = none` for all `off < size`. -/
theorem validMmap_perm_none {m : Arm64.Memory} {base : BitVec 64} {size : Nat}
    (hv : ValidMmapAddr16K m base size) {off : Nat} (hoff : off < size) :
    m.perm (base + BitVec.ofNat 64 off) = none := by
  have hcm := hv.2.2.2.2.2
  have hAux : ∀ (a : BitVec 64) (n k : Nat), m.canMap a n = true → k < n →
      m.perm (a + BitVec.ofNat 64 k) = none := by
    intro a n
    induction n generalizing a with
    | zero => intro _ _ h; omega
    | succ n ih =>
      intro k h hk
      unfold Mem.canMap Mem.allPerm at h
      simp only [Bool.and_eq_true] at h
      cases k with
      | zero =>
        simp only [BitVec.add_zero]
        cases hp : m.perm a with
        | none => rfl
        | some p => simp [hp] at h
      | succ k' =>
        have h1 := ih (a + 1#64) k' h.2 (by omega)
        have hadd : a + 1#64 + BitVec.ofNat 64 k' = a + BitVec.ofNat 64 (k' + 1) := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
        rwa [hadd] at h1
  exact hAux base size off hcm hoff

/-- Any `[base, base + size)` satisfying `ValidMmapAddr16K` is disjoint from every mapped interval
    `[start, start + len)` (in particular Segment 0 and Segment 1 `.bss`). -/
theorem validMmap_disjoint_of_mapped {m : Arm64.Memory} {base : BitVec 64} {size start len : Nat}
    (hv : ValidMmapAddr16K m base size) (hlen : 0 < len) (hFit : start + len ≤ USER_VA_LIMIT)
    (hmapped : ∀ off < len, m.perm (BitVec.ofNat 64 (start + off)) ≠ none) :
    base.toNat + size ≤ start ∨ start + len ≤ base.toNat := by
  have hSizePos := hv.1
  have hLim := hv.2.2.2.2.1
  have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  by_cases h1 : base.toNat + size ≤ start
  · exact Or.inl h1
  · by_cases h2 : start + len ≤ base.toNat
    · exact Or.inr h2
    · exfalso
      let x := Nat.max base.toNat start
      have hx1 : base.toNat ≤ x := Nat.le_max_left _ _
      have hx2 : start ≤ x := Nat.le_max_right _ _
      have hx3 : x < base.toNat + size := Nat.max_lt.mpr ⟨by omega, by omega⟩
      have hx4 : x < start + len := Nat.max_lt.mpr ⟨by omega, by omega⟩
      have hNone := validMmap_perm_none hv (off := x - base.toNat) (by omega)
      have hSome := hmapped (x - start) (by omega)
      have hAddrEq : base + BitVec.ofNat 64 (x - base.toNat) = BitVec.ofNat 64 (start + (x - start)) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show x - base.toNat < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show base.toNat + (x - base.toNat) < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show start + (x - start) < 2 ^ 64 by omega)]
        omega
      rw [hAddrEq] at hNone
      exact hSome hNone

-- ============================================================================
-- 2. `ServerMemOk`, `ShmMappedOk`, Memory Readouts & BSS Bounds
-- ============================================================================

/-- Memory invariant for `VaneServer`: Segment 0 RX frozen cells are preserved and all `.bss` bytes
    remain RW and meta-readable. -/
structure ServerMemOk {chain buf srv} (P : CompiledServerPlan chain buf srv)
    (ctx : ServerLoadedCtx P) (m : Arm64.Memory) : Prop where
  keepsFrozen : ctx.s0.mem.KeepsFrozen m
  bssPerm : ∀ off < P.L.seg1MemSz, m.perm (srvBssAddr P.L off) = some Perm.rw
  bssMeta : ∀ off < P.L.seg1MemSz, m.metaReadable (srvBssAddr P.L off) = true

/-- Live `SHM_SLOT` mapping invariant once `mmap` has succeeded at `shmBase` with `shmSize`. -/
structure ShmMappedOk {chain buf srv} (P : CompiledServerPlan chain buf srv)
    (m : Arm64.Memory) (shmBase : BitVec 64) (shmSize : Nat) : Prop where
  minAddr : MMAP_MIN_ADDR_16K ≤ shmBase.toNat
  aligned16K : shmBase.toNat % ANE_PAGE_SIZE_16K = 0
  vaLimit : shmBase.toNat + shmSize ≤ USER_VA_LIMIT
  shmPerm : ∀ off < shmSize, m.perm (shmBase + BitVec.ofNat 64 off) = some Perm.rw
  shmMeta : ∀ off < shmSize, m.metaReadable (shmBase + BitVec.ofNat 64 off) = true
  disjBss : shmBase.toNat + shmSize ≤ P.L.seg1Vaddr ∨ P.L.seg1Vaddr + P.L.seg1MemSz ≤ shmBase.toNat
  disjSeg0 : shmBase.toNat + shmSize ≤ SEG0_VADDR ∨ pageAlignUp (SEG0_VADDR + P.L.seg0Len) ≤ shmBase.toNat

private theorem server_loadCellAt_seg0 {chain buf srv} (L : CompiledServerLayout chain buf srv)
    (stackRegion : Snapshot.Region) (off : Nat) (hoff : off < (serverSeg0Region L).bytes.length) :
    let a := BitVec.ofNat 64 (SEG0_VADDR + off)
    Snapshot.loadCellAt [serverSeg0Region L, serverSeg1Region L, stackRegion] a =
      some (some (Perm.rx, { lazyFree := false, anon := false }), (serverSeg0Region L).bytes[off]'hoff) := by
  have hR0Len := serverSeg0Region_length L
  have hEndLe : pageAlignUp (SEG0_VADDR + L.seg0Len) ≤ L.seg1Vaddr := by
    rw [L.seg1Vaddr_eq]; exact alignUp_pageAlignUp_le _
  have hMax := L.userEnd_le; have hMaxVal : MAX_USER_END = 2 ^ 37 := rfl
  have hsub : (BitVec.ofNat 64 (SEG0_VADDR + off) - (serverSeg0Region L).start).toNat = off :=
    bv64_sub_add_toNat (by omega)
  exact loadCellAt_head_rx (serverSeg0Region L) [serverSeg1Region L, stackRegion]
    (BitVec.ofNat 64 (SEG0_VADDR + off)) off hoff hsub rfl hR0Len.symm

private theorem server_loadCellAt_seg1 {chain buf srv} (L : CompiledServerLayout chain buf srv)
    (stackRegion : Snapshot.Region) (off : Nat) (hoff : off < L.seg1MemSz) :
    let a := BitVec.ofNat 64 (L.seg1Vaddr + off)
    Snapshot.loadCellAt [serverSeg0Region L, serverSeg1Region L, stackRegion] a =
      some (some (Perm.rw, { lazyFree := false, anon := true }), 0#8) := by
  have hR0Len := serverSeg0Region_length L
  have hEndLe : pageAlignUp (SEG0_VADDR + L.seg0Len) ≤ L.seg1Vaddr := by
    rw [L.seg1Vaddr_eq]; exact alignUp_pageAlignUp_le _
  have hMax := L.userEnd_le; have hMaxVal : MAX_USER_END = 2 ^ 37 := rfl
  have hSeg0Ge : SEG0_VADDR + L.seg0Len ≤ L.seg1Vaddr := by rw [L.seg1Vaddr_eq]; exact alignUp_ge _ _
  have hSeg0V : SEG0_VADDR = 0x400000 := rfl
  have hNot0 : ¬ ((BitVec.ofNat 64 (L.seg1Vaddr + off) - (serverSeg0Region L).start).toNat < (serverSeg0Region L).bytes.length) := by
    change ¬ ((BitVec.ofNat 64 (L.seg1Vaddr + off) - BitVec.ofNat 64 SEG0_VADDR).toNat < (serverSeg0Region L).bytes.length)
    rw [bv64_sub_ge_toNat (by omega) (by omega), hR0Len]; omega
  have hsub1 : (BitVec.ofNat 64 (L.seg1Vaddr + off) - (serverSeg1Region L).start).toNat = off :=
    bv64_sub_add_toNat (by omega)
  exact loadCellAt_second_rw_zero (serverSeg0Region L) (serverSeg1Region L) [stackRegion]
    (BitVec.ofNat 64 (L.seg1Vaddr + off)) off hNot0 (by simp [serverSeg1Region, hoff]) hsub1 rfl rfl
    (by simp [serverSeg1Region])

private theorem server_seg0_cell {chain buf srv} {P : CompiledServerPlan chain buf srv}
    (ctx : ServerLoadedCtx P) {off : Nat} (hoff : off < (serverSeg0Region P.L).bytes.length) :
    let a := BitVec.ofNat 64 (SEG0_VADDR + off)
    ctx.s0.mem.read8 a = (serverSeg0Region P.L).bytes[off]'hoff ∧
    ctx.s0.mem.perm a = some Perm.rx ∧
    ctx.s0.mem.metaReadable a = true ∧
    ctx.s0.mem.Frozen a := by
  rcases loaded_cell_props ctx.hmem (server_loadCellAt_seg0 P.L ctx.stackRegion off hoff) with ⟨hr, hp, hmr⟩
  exact ⟨hr, hp, hmr, by simp [Mem.Frozen, hp, Perm.frozen, Perm.rx]⟩

theorem serverMemOk_init {chain buf srv} {P : CompiledServerPlan chain buf srv}
    (ctx : ServerLoadedCtx P) :
    ServerMemOk P ctx ctx.s0.mem := by
  refine ⟨keepsFrozen_refl _, fun off hoff => ?_, fun off hoff => ?_⟩
  · exact (loaded_cell_props ctx.hmem (server_loadCellAt_seg1 P.L ctx.stackRegion off hoff)).2.1
  · exact (loaded_cell_props ctx.hmem (server_loadCellAt_seg1 P.L ctx.stackRegion off hoff)).2.2

theorem server_bss_zero_init {chain buf srv} {P : CompiledServerPlan chain buf srv}
    (ctx : ServerLoadedCtx P) {off : Nat} (hoff : off < P.L.seg1MemSz) :
    ctx.s0.mem.read8 (srvBssAddr P.L off) = 0#8 :=
  (loaded_cell_props ctx.hmem (server_loadCellAt_seg1 P.L ctx.stackRegion off hoff)).1

theorem ServerMemOk.canRead_bss {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (hmem : ServerMemOk P ctx m)
    {off len : Nat} (hfit : off + len ≤ P.L.seg1MemSz) :
    m.canRead (srvBssAddr P.L off) len = true := by
  have haux : ∀ k o, o + k ≤ P.L.seg1MemSz → m.canRead (srvBssAddr P.L o) k = true := by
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
      rw [show srvBssAddr P.L o + 1#64 = srvBssAddr P.L (o + 1) from srvBssAddr_add P.L o 1]
      exact ⟨⟨by simp [hp, Perm.rw], hrec.1⟩, ⟨hm, hrec.2⟩⟩
  exact haux len off hfit

theorem ServerMemOk.canWrite_bss {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (hmem : ServerMemOk P ctx m)
    {off len : Nat} (hfit : off + len ≤ P.L.seg1MemSz) :
    m.canWrite (srvBssAddr P.L off) len = true := by
  have haux : ∀ k o, o + k ≤ P.L.seg1MemSz → m.canWrite (srvBssAddr P.L o) k = true := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro o h
      unfold Mem.canWrite Mem.allPerm
      simp only [Bool.and_eq_true]
      have hp := hmem.bssPerm o (by omega)
      rw [show srvBssAddr P.L o + 1#64 = srvBssAddr P.L (o + 1) from srvBssAddr_add P.L o 1]
      exact ⟨by simp [hp, Perm.rw], ih (o + 1) (by omega)⟩
  exact haux len off hfit

theorem ServerMemOk.write8 {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (hmem : ServerMemOk P ctx m)
    {addr : BitVec 64} (b : BitVec 8) (hw : m.canWrite addr 1 = true) :
    ServerMemOk P ctx (m.write8 addr b) where
  keepsFrozen := keepsFrozen_trans hmem.keepsFrozen (keepsFrozen_write8_of_canWrite m b hw)
  bssPerm := fun off hoff => by rw [write8_perm]; exact hmem.bssPerm off hoff
  bssMeta := fun off hoff => by
    rw [write8_metaReadable_linux]
    split
    · rfl
    · exact hmem.bssMeta off hoff

theorem ServerMemOk.write32 {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (hmem : ServerMemOk P ctx m)
    {addr : BitVec 64} (v : BitVec 32) (hw : m.canWrite addr 4 = true) :
    ServerMemOk P ctx (m.write32 addr v) := by
  unfold Mem.write32
  have h0 := hmem.write8 (addr := addr + 0#64) (v.extractLsb' 0 8) (canWrite_at hw (k := 0) (by omega))
  have h1 := h0.write8 (addr := addr + 1#64) (v.extractLsb' 8 8) (by rw [write8_canWrite]; exact canWrite_at hw (k := 1) (by omega))
  have h2 := h1.write8 (addr := addr + 2#64) (v.extractLsb' 16 8) (by simp only [write8_canWrite]; exact canWrite_at hw (k := 2) (by omega))
  exact h2.write8 (addr := addr + 3#64) (v.extractLsb' 24 8) (by simp only [write8_canWrite]; exact canWrite_at hw (k := 3) (by omega))

theorem ServerMemOk.write64 {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (hmem : ServerMemOk P ctx m)
    {addr : BitVec 64} (v : BitVec 64) (hw : m.canWrite addr 8 = true) :
    ServerMemOk P ctx (m.write64 addr v) := by
  unfold Mem.write64
  have h0 := hmem.write8 (addr := addr + 0#64) (v.extractLsb' 0 8) (canWrite_at hw (k := 0) (by omega))
  have h1 := h0.write8 (addr := addr + 1#64) (v.extractLsb' 8 8) (by rw [write8_canWrite]; exact canWrite_at hw (k := 1) (by omega))
  have h2 := h1.write8 (addr := addr + 2#64) (v.extractLsb' 16 8) (by simp only [write8_canWrite]; exact canWrite_at hw (k := 2) (by omega))
  have h3 := h2.write8 (addr := addr + 3#64) (v.extractLsb' 24 8) (by simp only [write8_canWrite]; exact canWrite_at hw (k := 3) (by omega))
  have h4 := h3.write8 (addr := addr + 4#64) (v.extractLsb' 32 8) (by simp only [write8_canWrite]; exact canWrite_at hw (k := 4) (by omega))
  have h5 := h4.write8 (addr := addr + 5#64) (v.extractLsb' 40 8) (by simp only [write8_canWrite]; exact canWrite_at hw (k := 5) (by omega))
  have h6 := h5.write8 (addr := addr + 6#64) (v.extractLsb' 48 8) (by simp only [write8_canWrite]; exact canWrite_at hw (k := 6) (by omega))
  exact h6.write8 (addr := addr + 7#64) (v.extractLsb' 56 8) (by simp only [write8_canWrite]; exact canWrite_at hw (k := 7) (by omega))

theorem ServerMemOk.writeBytes {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (hmem : ServerMemOk P ctx m)
    {addr : BitVec 64} (bs : List (BitVec 8)) (hw : m.canWrite addr bs.length = true) :
    ServerMemOk P ctx (m.writeBytes addr bs) := by
  induction bs generalizing m addr with
  | nil => exact hmem
  | cons b rest ih =>
    rcases canWrite_split hw with ⟨h0, hrest⟩
    exact ih (hmem.write8 b h0) (by rw [write8_canWrite]; exact hrest)

theorem ShmMappedOk.canRead_shm {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {m : Arm64.Memory} {base : BitVec 64} {size : Nat} (hs : ShmMappedOk P m base size)
    {off len : Nat} (hfit : off + len ≤ size) :
    m.canRead (base + BitVec.ofNat 64 off) len = true := by
  have haux : ∀ k o, o + k ≤ size → m.canRead (base + BitVec.ofNat 64 o) k = true := by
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
      have hadd : base + BitVec.ofNat 64 o + 1#64 = base + BitVec.ofNat 64 (o + 1) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
      rw [hadd]
      exact ⟨⟨by simp [hp, Perm.rw], hrec.1⟩, ⟨hm, hrec.2⟩⟩
  exact haux len off hfit

theorem ShmMappedOk.canWrite_shm {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {m : Arm64.Memory} {base : BitVec 64} {size : Nat} (hs : ShmMappedOk P m base size)
    {off len : Nat} (hfit : off + len ≤ size) :
    m.canWrite (base + BitVec.ofNat 64 off) len = true := by
  have haux : ∀ k o, o + k ≤ size → m.canWrite (base + BitVec.ofNat 64 o) k = true := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro o h
      unfold Mem.canWrite Mem.allPerm
      simp only [Bool.and_eq_true]
      have hp := hs.shmPerm o (by omega)
      have hadd : base + BitVec.ofNat 64 o + 1#64 = base + BitVec.ofNat 64 (o + 1) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
      rw [hadd]
      exact ⟨by simp [hp, Perm.rw], ih (o + 1) (by omega)⟩
  exact haux len off hfit

theorem ShmMappedOk.write8 {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {m : Arm64.Memory} {base : BitVec 64} {size : Nat} (hs : ShmMappedOk P m base size)
    {addr : BitVec 64} (b : BitVec 8) :
    ShmMappedOk P (m.write8 addr b) base size where
  minAddr := hs.minAddr
  aligned16K := hs.aligned16K
  vaLimit := hs.vaLimit
  shmPerm := fun off hoff => by rw [write8_perm]; exact hs.shmPerm off hoff
  shmMeta := fun off hoff => by
    rw [write8_metaReadable_linux]
    split
    · rfl
    · exact hs.shmMeta off hoff
  disjBss := hs.disjBss
  disjSeg0 := hs.disjSeg0

theorem ShmMappedOk.write64 {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {m : Arm64.Memory} {base : BitVec 64} {size : Nat} (hs : ShmMappedOk P m base size)
    {addr : BitVec 64} (v : BitVec 64) :
    ShmMappedOk P (m.write64 addr v) base size :=
  (((((((hs.write8 _).write8 _).write8 _).write8 _).write8 _).write8 _).write8 _).write8 _

theorem ShmMappedOk.writeBytes {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {m : Arm64.Memory} {base : BitVec 64} {size : Nat} (hs : ShmMappedOk P m base size)
    {addr : BitVec 64} (bs : List (BitVec 8)) :
    ShmMappedOk P (m.writeBytes addr bs) base size := by
  induction bs generalizing m addr with
  | nil => exact hs
  | cons b rest ih => exact ih (hs.write8 b)

theorem srv_seg0_bytesAt_mem {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (hmem : ServerMemOk P ctx m)
    {off : Nat} {sub : List (BitVec 8)} (h : BytesAt srv.elfBytes off sub) :
    let addr := BitVec.ofNat 64 (SEG0_VADDR + off)
    m.readBytes addr sub.length = sub ∧ m.canRead addr sub.length = true ∧ m.canExec addr sub.length = true := by
  have hseg := serverSeg0Region_bytes_at P.L h
  rcases hseg with ⟨hrLen, hrGet⟩
  have hpt : ∀ (k : Nat) (hk : k < sub.length),
      m.read8 (BitVec.ofNat 64 (SEG0_VADDR + (off + k))) = sub[k]'hk ∧
      m.perm (BitVec.ofNat 64 (SEG0_VADDR + (off + k))) = some Perm.rx ∧
      m.metaReadable (BitVec.ofNat 64 (SEG0_VADDR + (off + k))) = true := by
    intro k hk
    have hc := server_seg0_cell ctx (off := off + k) (by omega)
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

private theorem fetch_encoded_instr_eq {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (hmem : ServerMemOk P ctx m)
    (insns : List AsmInstr) (hText : BytesAt srv.elfBytes ENTRY_OFFSET (baBytes (encodeInstrs insns)))
    {idx : Nat} (hidx : idx < insns.length) :
    baseCpuProgram.fetchMem m (pcAt idx) = some (asmInstrToArm64 (insns[idx]'hidx)) := by
  have hBytes4 : BytesAt (baBytes (encodeInstrs insns)) (4 * idx)
      (u32BytesLE (encodeInstr (insns[idx]'hidx))) := by
    refine ⟨by rw [baBytes_length, encodeInstrs_size]; simp [u32BytesLE]; omega, fun k hk => ?_⟩
    have hk4 : k < 4 := by simpa [u32BytesLE] using hk
    simpa [baBytes] using encodeInstrs_byte_at insns idx hidx k hk4
  have hAt := hText.trans hBytes4
  have hAddr : SEG0_VADDR + (ENTRY_OFFSET + 4 * idx) = ENTRY_VADDR + 4 * idx := by
    unfold ENTRY_VADDR; omega
  have hrb := srv_seg0_bytesAt_mem hmem hAt
  rw [hAddr] at hrb
  have hexec : m.canExec (pcAt idx) 4 = true := by simpa [u32BytesLE, pcAt] using hrb.2.2
  have hlist := hrb.1
  simp only [u32BytesLE, List.length_cons, List.length_nil, Mem.readBytes, List.cons.injEq] at hlist
  rcases hlist with ⟨b0, b1, b2, b3, _⟩
  have hread32 : m.read32 (pcAt idx) = encodeInstr (insns[idx]'hidx) := by
    unfold Mem.read32 pcAt
    have ha0 : BitVec.ofNat 64 (ENTRY_VADDR + 4 * idx) + 0#64 = BitVec.ofNat 64 (ENTRY_VADDR + 4 * idx) := by simp
    have ha2 : BitVec.ofNat 64 (ENTRY_VADDR + 4 * idx) + 1#64 + 1#64 = BitVec.ofNat 64 (ENTRY_VADDR + 4 * idx) + 2#64 := by
      rw [BitVec.add_assoc]; rfl
    have ha3 : BitVec.ofNat 64 (ENTRY_VADDR + 4 * idx) + 1#64 + 1#64 + 1#64 = BitVec.ofNat 64 (ENTRY_VADDR + 4 * idx) + 3#64 := by
      simp [BitVec.add_assoc]
    rw [ha2] at b2; rw [ha3] at b3; rw [ha0, b0, b1, b2, b3]
    exact u32BytesLE_reconstruct _
  unfold CpuProgram.fetchMem
  have hEntryMod : (pcAt idx).toNat % 4 = 0 := by
    unfold pcAt
    have hE : ENTRY_VADDR % 4 = 0 := by decide
    simp only [BitVec.toNat_ofNat]; omega
  rw [hEntryMod, hexec, hread32, decode_encodeInstr]
  simp

/-- Every instruction in `serverStartInstrs` (`idx < 278`) fetches and decodes from `m` under `ServerMemOk`. -/
theorem fetch_serverStart_eq {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (hmem : ServerMemOk P ctx m)
    {idx : Nat} (hidx : idx < 278) {inst : Arm64.Instr}
    (heq : asmInstrToArm64 (serverStartInstrAt idx) = inst) :
    baseCpuProgram.fetchMem m (pcAt idx) = some inst := by
  have h := fetch_encoded_instr_eq hmem serverStartInstrs P.L.text_at (serverStartInstrs_length ▸ hidx)
  rw [serverStartInstrs_getElem_eq_at idx hidx, heq] at h
  exact h

/-- General Segment 0 64-bit LE readout under `ServerMemOk`. -/
theorem srvRodata_read64 {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (hmem : ServerMemOk P ctx m)
    {off v : Nat} (h : BytesAt srv.elfBytes off (u64BytesLE v)) :
    m.read64 (rodataAddr off) = BitVec.ofNat 64 v ∧ m.canRead (rodataAddr off) 8 = true := by
  have hrb := srv_seg0_bytesAt_mem hmem h
  have hlist := hrb.1
  simp only [u64BytesLE, List.length_cons, List.length_nil, Mem.readBytes, List.cons.injEq] at hlist
  rcases hlist with ⟨b0, b1, b2, b3, b4, b5, b6, b7, _⟩
  refine ⟨?_, by simpa [u64BytesLE, rodataAddr] using hrb.2.1⟩
  unfold Mem.read64 rodataAddr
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

/-- Read any of the 19 `ServerConfigHeader` 64-bit fields at `CFG_VADDR + 8 * k`. -/
theorem srvCfg_read64_at {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (hmem : ServerMemOk P ctx m) (k : Nat) (v : Nat)
    (hk : k < 19 := by decide)
    (hv : ([SEG0_VADDR + P.L.devPathOff, P.L.numSlots, SEG0_VADDR + P.L.slotTableOff, P.L.steps.length,
            SEG0_VADDR + P.L.stepTableOff, P.L.seg1Vaddr + P.L.inBaseBssOff, P.L.totalInputBytes,
            P.L.seg1Vaddr + P.L.outBaseBssOff, P.L.totalOutputBytes,
            if P.L.outCopies.isEmpty then 0 else SEG0_VADDR + P.L.outCopyTableOff,
            P.L.outCopies.length, if P.L.reqNonNaN then 1 else 0,
            P.L.seg1Vaddr + P.L.slotFdsBssOff, P.L.seg1Vaddr + P.L.loadArgsBssOff,
            if P.L.reqNeNorm then 1 else 0, P.L.seg1Vaddr + P.L.reqBufBssOff,
            P.L.shmLayout.slotStride, P.L.shmLayout.outOffset, P.L.shmLayout.totalSize][k]'(by simp [hk])) = v := by rfl) :
    m.read64 (BitVec.ofNat 64 (CFG_VADDR + 8 * k)) = BitVec.ofNat 64 v ∧
    m.canRead (BitVec.ofNat 64 (CFG_VADDR + 8 * k)) 8 = true := by
  have hkLen : k < P.L.cfg_fields.length := by rw [P.L.cfg_fields_eq]; simp [hk]
  have h := srvRodata_read64 hmem (P.L.cfg_at k hkLen)
  rw [List.getElem_of_eq P.L.cfg_fields_eq, hv] at h
  simpa [rodataAddr, CFG_VADDR, Nat.add_assoc] using h

/-- Reading `"/dev/accel/accel0\0"` via `readCString` succeeds under `ServerMemOk`. -/
theorem srvRodata_readCString_devPath {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (hmem : ServerMemOk P ctx m) :
    readCString m (rodataAddr P.L.devPathOff) = .ok ANE_DEV_PATH := by
  have hbytesEq : baBytes ABI_ANE_DEV_PATH.toUTF8 ++ [0#8] =
      ANE_DEV_PATH.toList.map (fun c => BitVec.ofNat 8 c.toNat) ++ [0#8] := by
    have h : ABI_ANE_DEV_PATH.toUTF8 = (ABI_ANE_DEV_PATH.toList).utf8Encode := by
      rw [String.toUTF8_eq_toByteArray, ← String.toByteArray_ofList, String.ofList_toList]
    rw [h]; unfold baBytes ABI_ANE_DEV_PATH ANE_DEV_PATH; decide
  have hAt : BytesAt srv.elfBytes P.L.devPathOff
      (ANE_DEV_PATH.toList.map (fun c => BitVec.ofNat 8 c.toNat) ++ [0#8]) := by
    rw [← hbytesEq]; exact P.L.devPath_at
  rcases serverSeg0Region_bytes_at P.L hAt with ⟨hrLen, hrGet⟩
  have hpt : ∀ i (hi : i < (ANE_DEV_PATH.toList.map (fun c => BitVec.ofNat 8 c.toNat) ++ [0#8]).length),
      m.canRead (rodataAddr P.L.devPathOff + BitVec.ofNat 64 i) 1 = true ∧
      m.read8 (rodataAddr P.L.devPathOff + BitVec.ofNat 64 i) =
        (ANE_DEV_PATH.toList.map (fun c => BitVec.ofNat 8 c.toNat) ++ [0#8])[i]'hi := by
    intro i hi
    rw [rodataAddr_add]
    have hc := server_seg0_cell ctx (off := P.L.devPathOff + i) (by omega)
    have hkf' := keepsFrozen_seg0_byte hmem.keepsFrozen hc.1 hc.2.1 hc.2.2.1
    refine ⟨?_, hkf'.1.trans (hrGet i hi)⟩
    unfold Mem.canRead Mem.allPerm Mem.allMetaReadable
    simp [rodataAddr, hkf'.2.1, hkf'.2.2.2, Perm.rx, Mem.allPerm, Mem.allMetaReadable]
  unfold readCString
  have hres := readCStringAux_of_bytes m (rodataAddr P.L.devPathOff)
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

/-- `.bss` region disjointness and bounds for `CompiledServerPlan`. -/
theorem srvBss_bounds {chain buf srv} (P : CompiledServerPlan chain buf srv) :
    P.L.slotFdsBssOff = 0 ∧
    P.L.slotFdsBssOff + 8 * P.L.numSlots ≤ P.L.loadArgsBssOff ∧
    P.L.loadArgsBssOff + 320 ≤ P.L.reqBufBssOff ∧
    P.L.reqBufBssOff + 64 ≤ P.L.inBaseBssOff ∧
    P.L.inBaseBssOff + P.L.totalInputBytes ≤ P.afterStagesBss ∧
    P.afterStagesBss ≤ P.L.totalBssUsed ∧
    P.L.totalBssUsed ≤ P.L.seg1MemSz := by
  have h1 := P.slotFdsBssOff_eq
  have h2 := P.loadArgsBssOff_eq
  have h3 := P.reqBufBssOff_eq
  have h4 := P.inBaseBssOff_eq
  have h5 := alignUp_ge (P.L.numSlots * 8) 64
  have h6 := alignUp_ge (P.L.loadArgsBssOff + 320) 64
  have h7 := alignUp_ge (P.L.reqBufBssOff + 64) 64
  have h8 : P.L.totalBssUsed ≤ P.L.seg1MemSz := by
    rw [P.L.seg1MemSz_eq]; exact Nat.le_trans (Nat.le_max_right 1 _) (alignUp_ge _ _)
  refine ⟨h1, ?_, ?_, ?_, P.afterInputs_le_afterStages, P.afterStages_le_totalBss, h8⟩
  · rw [h1, h2]; omega
  · rw [h3]; omega
  · rw [h4]; omega

/-- All `.bss` padding gaps inside packed physical input buffers remain zero across execution. -/
@[expose] def SrvPackedGapsZero {chain buf srv} (P : CompiledServerPlan chain buf srv) (m : Arm64.Memory) : Prop :=
  ∀ i (hi : i < P.L.numSlots),
    let outOff := (P.stageOutBss[i]'(P.stageOutBss_len ▸ hi)).1
    let outSpan := (P.stageOutBss[i]'(P.stageOutBss_len ▸ hi)).2
    let endOff := P.stageEndBss[i]'(P.stageEndBss_len ▸ hi)
    ∀ off, outOff + outSpan ≤ off → off < endOff →
      (∀ cp ∈ (P.L.steps[i]'(P.steps_len ▸ hi)).copies,
        off < cp.dstBssOff ∨ cp.dstBssOff + cp.byteLen ≤ off) →
      m.read8 (srvBssAddr P.L off) = 0#8

theorem srvStageBounds_mono {chain buf srv} (P : CompiledServerPlan chain buf srv) :
    (∀ i (hi : i < P.L.numSlots),
      P.L.inBaseBssOff + P.L.totalInputBytes ≤ (P.stageOutBss[i]'(P.stageOutBss_len ▸ hi)).1 ∧
      (P.stageOutBss[i]'(P.stageOutBss_len ▸ hi)).1 + (P.stageOutBss[i]'(P.stageOutBss_len ▸ hi)).2 ≤
        P.stageEndBss[i]'(P.stageEndBss_len ▸ hi) ∧
      P.stageEndBss[i]'(P.stageEndBss_len ▸ hi) ≤ P.afterStagesBss) ∧
    (∀ i j (hi : i < P.L.numSlots) (hj : j < P.L.numSlots), i < j →
      P.stageEndBss[i]'(P.stageEndBss_len ▸ hi) ≤ (P.stageOutBss[j]'(P.stageOutBss_len ▸ hj)).1) := by
  have hMono : ∀ k (hk : k < P.L.numSlots),
      P.L.inBaseBssOff + P.L.totalInputBytes ≤ (P.stageOutBss[k]'(P.stageOutBss_len ▸ hk)).1 ∧
      (P.stageOutBss[k]'(P.stageOutBss_len ▸ hk)).1 + (P.stageOutBss[k]'(P.stageOutBss_len ▸ hk)).2 ≤
        P.stageEndBss[k]'(P.stageEndBss_len ▸ hk) ∧
      P.stageEndBss[k]'(P.stageEndBss_len ▸ hk) ≤ P.afterStagesBss ∧
      (∀ i (hi : i < k), P.stageEndBss[i]'(P.stageEndBss_len ▸ Nat.lt_trans hi hk) ≤
        (P.stageOutBss[k]'(P.stageOutBss_len ▸ hk)).1) := by
    intro k
    induction k with
    | zero =>
      intro hk
      rcases P.stage_plan 0 hk with ⟨_, _, _, _, _, _, _, _, hStart, _, _, hOutEnd, hEndAfter, _, _⟩
      simp only [↓reduceIte, List.get_eq_getElem] at hStart hOutEnd hEndAfter
      exact ⟨hStart, hOutEnd, hEndAfter, fun _ hi => by omega⟩
    | succ k' ih =>
      intro hk
      rcases ih (by omega) with ⟨hInK, hOutK, _, hPrevK⟩
      rcases P.stage_plan (k' + 1) hk with ⟨_, _, _, _, _, _, _, _, hStart, _, _, hOutEnd, hEndAfter, _, _⟩
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.get_eq_getElem] at hStart hOutEnd hEndAfter
      refine ⟨by omega, hOutEnd, hEndAfter, fun i hi => ?_⟩
      by_cases heq : i = k'
      · subst heq; exact hStart
      · have hlt : i < k' := by omega
        have := hPrevK i hlt; omega
  exact ⟨fun i hi => ⟨(hMono i hi).1, (hMono i hi).2.1, (hMono i hi).2.2.1⟩,
    fun i j hi hj hij => (hMono j hj).2.2.2 i hij⟩

theorem srvPackedGapsZero_writeBelowInEnd {chain buf srv} (P : CompiledServerPlan chain buf srv)
    {m m' : Arm64.Memory} (hgap : SrvPackedGapsZero P m)
    (hagree : ∀ off, P.L.inBaseBssOff + P.L.totalInputBytes ≤ off → off < P.L.seg1MemSz →
      m'.read8 (srvBssAddr P.L off) = m.read8 (srvBssAddr P.L off)) :
    SrvPackedGapsZero P m' := by
  intro i hi; dsimp only; intro off hlo hhi hnotcp
  have hBnd := (srvStageBounds_mono P).1 i hi
  have hTot := (srvBss_bounds P).2.2.2.2.2
  rw [hagree off (by omega) (by omega)]
  exact hgap i hi off hlo hhi hnotcp

/-- `mapBytesWithPerm` into a `ValidMmapAddr16K` region preserves `ServerMemOk` and establishes `ShmMappedOk`
    while leaving all `.bss` bytes unchanged and initializing `[base, base + size)` with `bs`. -/
theorem serverMem_after_mmap_shm {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (hmem : ServerMemOk P ctx m)
    {base : BitVec 64} {size : Nat} {bs : List (BitVec 8)}
    (hv : ValidMmapAddr16K m base size) (hbsLen : bs.length = size) :
    let m' := mapBytesWithPerm m base size Perm.rw bs
    ServerMemOk P ctx m' ∧
    ShmMappedOk P m' base size ∧
    (∀ a, m.Frozen a → m'.cells a = m.cells a) ∧
    (∀ off < P.L.seg1MemSz, m'.read8 (srvBssAddr P.L off) = m.read8 (srvBssAddr P.L off)) ∧
    m'.readBytes base size = bs := by
  have hLim := hv.2.2.2.2.1
  have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hSeg0Len := serverSeg0Region_length P.L
  have hSeg0EndLe : pageAlignUp (SEG0_VADDR + P.L.seg0Len) ≤ P.L.seg1Vaddr := by
    rw [P.L.seg1Vaddr_eq]; exact alignUp_pageAlignUp_le _
  have hSeg0Ge : CFG_OFFSET + 19 * 8 ≤ P.L.seg0Len := P.L.seg0Len_ge_hdr
  have hSeg0PageGe : SEG0_VADDR + P.L.seg0Len ≤ pageAlignUp (SEG0_VADDR + P.L.seg0Len) := by
    unfold pageAlignUp Obj.pageSize; omega
  have hSeg0Pos : 0 < pageAlignUp (SEG0_VADDR + P.L.seg0Len) - SEG0_VADDR := by
    unfold CFG_OFFSET at hSeg0Ge; omega
  have hSeg1Pos : 0 < P.L.seg1MemSz := by
    rw [P.L.seg1MemSz_eq]; exact alignUp_pos _ _ (Nat.lt_of_lt_of_le (by omega) (Nat.le_max_left 1 _))
  have hDisjBss : base.toNat + size ≤ P.L.seg1Vaddr ∨ P.L.seg1Vaddr + P.L.seg1MemSz ≤ base.toNat :=
    validMmap_disjoint_of_mapped hv hSeg1Pos (by omega)
      (fun off hoff => by rw [show BitVec.ofNat 64 (P.L.seg1Vaddr + off) = srvBssAddr P.L off from rfl, hmem.bssPerm off hoff]; simp)
  have hDisjSeg0 : base.toNat + size ≤ SEG0_VADDR ∨ pageAlignUp (SEG0_VADDR + P.L.seg0Len) ≤ base.toNat := by
    have h := validMmap_disjoint_of_mapped (start := SEG0_VADDR)
      (len := pageAlignUp (SEG0_VADDR + P.L.seg0Len) - SEG0_VADDR) hv hSeg0Pos (by omega)
      (fun off hoff => by
        have hc := server_seg0_cell ctx (off := off) (by rw [hSeg0Len]; exact hoff)
        have hfp := (hmem.keepsFrozen _ hc.2.2.2).2.1
        rw [hfp, hc.2.1]; simp)
    have hAdd : SEG0_VADDR + (pageAlignUp (SEG0_VADDR + P.L.seg0Len) - SEG0_VADDR) = pageAlignUp (SEG0_VADDR + P.L.seg0Len) := by omega
    rwa [hAdd] at h
  have hPresMapped : ∀ a, (m.perm a).mapped = true → (mapBytesWithPerm m base size Perm.rw bs).cells a = m.cells a := by
    intro a hm; unfold mapBytesWithPerm; dsimp only []; rw [hm]; simp
  have hFrCells : ∀ a, m.Frozen a → (mapBytesWithPerm m base size Perm.rw bs).cells a = m.cells a := by
    intro a hfr; apply hPresMapped a
    unfold Mem.Frozen at hfr
    cases hp : m.perm a with
    | none => simp [hp] at hfr
    | some p => simp
  have hShmCell : ∀ off (hoff : off < size),
      (mapBytesWithPerm m base size Perm.rw bs).cells (base + BitVec.ofNat 64 off) =
        some (some (Perm.rw, { lazyFree := false, anon := false }), bs[off]'(hbsLen.symm ▸ hoff)) := by
    intro off hoff
    have hNone := validMmap_perm_none hv hoff
    have hSub : ((base + BitVec.ofNat 64 off) - base).toNat = off := by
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
    · have hc := hPresMapped (srvBssAddr P.L off) (by rw [hmem.bssPerm off hoff]; rfl)
      unfold Mem.perm; rw [hc]; exact hmem.bssPerm off hoff
    · have hc := hPresMapped (srvBssAddr P.L off) (by rw [hmem.bssPerm off hoff]; rfl)
      unfold Mem.metaReadable; rw [hc]; exact hmem.bssMeta off hoff
  · refine ⟨hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, fun off hoff => ?_, fun off hoff => ?_, hDisjBss, hDisjSeg0⟩
    · unfold Mem.perm; rw [hShmCell off hoff]
    · unfold Mem.metaReadable; rw [hShmCell off hoff]; rfl
  · intro off hoff
    have hc := hPresMapped (srvBssAddr P.L off) (by rw [hmem.bssPerm off hoff]; rfl)
    unfold Mem.read8; rw [hc]
  · apply List.ext_getElem (by rw [readBytes_len, hbsLen])
    intro k hk1 hk2
    have hk : k < size := by rw [readBytes_len] at hk1; exact hk1
    rw [readBytes_getElem _ base size k hk]
    unfold Mem.read8; rw [hShmCell k hk]


theorem sealHwxWithTarget_parts {t : Vane.TaskStream.Target} {vh : VerifiedHwx}
    (h : sealHwxWithTarget t vh.hwx vh.sections = .ok vh) :
    validateHwx vh.hwx = .ok vh.info ∧
    (∃ fps, verifyHwxTasksWithFootprints vh.hwx vh.info true = .ok (vh.summary, fps)) ∧
    validateSectionsWithInfo vh.info vh.sections = .ok () := by
  unfold sealHwxWithTarget sealHwx at h
  cases hv : validateHwx vh.hwx with
  | error e => simp [hv, bind, Except.bind] at h
  | ok info =>
    simp only [hv, bind, Except.bind] at h
    cases hf : verifyHwxTasksWithFootprints vh.hwx info true with
    | error e => simp [verifyHwxTasksSummary, hf, Except.map] at h
    | ok pair =>
      rcases pair with ⟨summary, fps⟩
      simp only [verifyHwxTasksSummary, hf, Except.map] at h
      cases hs : validateSectionsWithInfo info vh.sections with
      | error e => simp [hs] at h
      | ok u =>
        simp only [hs, pure, Except.pure] at h
        split at h
        · cases h
        · simp only [Except.ok.injEq] at h
          have hinfo : info = vh.info := congrArg VerifiedHwx.info h
          have hsum : summary = vh.summary := congrArg VerifiedHwx.summary h
          subst hinfo; subst hsum; cases u
          exact ⟨rfl, ⟨fps, hf⟩, hs⟩

end Vane.Proofs.Elf.ServerLoader
