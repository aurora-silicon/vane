module

public import Vane.Proofs.Elf.Core.Loader
public import Vane.Proofs.Elf.Core.LeafMem
public import Vane.Proofs.Elf.Core.Decode
import Vane.Proofs.Elf.Core.StepRules

public section

/-!
# Shared 2-`PT_LOAD` Server Memory-Layout, `mmap` Witness & Frame Library (`Vane.Proofs.Elf.Core.MemOk`)

Provides the server-agnostic 2-segment (`PT_LOAD` RX seg0 + RW `.bss` seg1 + stack + `mmap`ped
SHM) memory-layout and loader-frame library shared across `Server/Loader`, `Spatial/Loader`, and
`Llm/Loader`:
1. `TwoSegLoadedCtx`, `initVaneServerState_twoSeg_shm_valid`, and
   `initVaneServerState_twoSeg_shm_weights_valid` (universal `initVaneServerState` success proofs).
2. `twoSegLoaded_unmapped_mid`, `validMmapAddr16K_of_unmapped_interval`,
   `exists_validMmapAddr16K_twoSeg_at_maxUserEnd`, `validMmap_bounds_core`,
   `validMmap_perm_none_core`, and `validMmap_disjoint_of_mapped_core`.
3. `TwoSegMemOk`, `TwoSegShmMappedOk`, `PermMetaPreserved`, `MemFramePreserved`/`PermMetaPreserved`-backed
   frame & write preservation (`TwoSegMemOk.of_frame`, `TwoSegShmMappedOk.of_perm_meta`,
   `memFramePreserved_write16`, `permMetaPreserved_write8/16/32/64/Bytes`), and `canRead`/`canWrite`
   range helpers (`canRead_of_perm_meta`, `canWrite_of_perm`).
4. Segment 0 readouts (`twoSeg_seg0_cell`, `twoSeg_seg0_bytesAt_mem`,
   `twoSeg_fetch_encoded_instr_eq`, `twoSeg_seg0_frozen_entry`, `twoSegRodata_read64`,
   `twoSegRodata_readCString_devPath`).
5. Post-`mmap` memory transitions (`twoSegMem_after_mmap_core`, `twoSegMem_after_mmap_shm`).
-/

namespace Vane.Proofs.Elf.Core.MemOk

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

-- ============================================================================
-- 1. `TwoSegLoadedCtx` & Universal `initVaneServerState` Proofs
-- ============================================================================

/-- Loaded initial CPU & stack context for any 2-`PT_LOAD` server ELF. -/
structure TwoSegLoadedCtx (elfBytes : List (BitVec 8)) (seg0Len seg1Vaddr seg1MemSz : Nat) where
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
  hmem : s0.mem = (⟨Snapshot.loadCellAt [twoSegSeg0Region elfBytes seg0Len,
    twoSegSeg1Region seg1Vaddr seg1MemSz, stackRegion]⟩ : Arm64.Memory).mapZero stackBase stackSize

private theorem initFsState_stdio_props (inputs : ProcessInputs) :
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

private theorem twoSeg_loadState_ctx {elfBytes : List (BitVec 8)} (L : TwoSegElfLayout elfBytes)
    {img : ElfImage} {inputs : ProcessInputs}
    (hParse : Arm64.Process.ElfImage.parse elfBytes = .ok img)
    (hVal : ProcessInputs.Valid inputs) :
    ∃ (cpu0 : Arm64.State) (ctx : TwoSegLoadedCtx elfBytes L.seg0Len L.seg1Vaddr L.seg1MemSz),
      Arm64.Process.ElfImage.loadState img inputs = .ok cpu0 ∧
      cpu0.pc = BitVec.ofNat 64 ENTRY_VADDR ∧
      cpu0.status = .Running ∧
      cpu0.mem = ctx.s0.mem ∧
      cpu0.os.fs = initFsState inputs ∧
      cpu0.os.trace = [] := by
  have hImgEq : img = twoSegElfImage elfBytes L.seg0Len L.seg1Vaddr L.seg1MemSz := by
    rw [twoSegElfImage_parse L] at hParse; cases hParse; rfl
  subst hImgEq
  have hBrk : (twoSegElfImage elfBytes L.seg0Len L.seg1Vaddr L.seg1MemSz).brkStart.toNat ≤ MAX_USER_END := by
    simp only [BitVec.toNat_ofNat]
    have := L.userEnd_le; have : MAX_USER_END = 2 ^ 37 := rfl
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  rcases hVal with ⟨hArgs, ⟨hAuxv, hStack, hRlim⟩, hFs⟩
  have hVal' : ProcessInputs.Valid inputs := ⟨hArgs, ⟨hAuxv, hStack, hRlim⟩, hFs⟩
  rcases buildInitialStack_valid (img := twoSegElfImage elfBytes L.seg0Len L.seg1Vaddr L.seg1MemSz) hBrk hVal' with
    ⟨spB, stackRegB, hBuildB, hSpLo, hSpEnd, hRegStart⟩
  rcases elfImage_loadState_valid (twoSegElfImage_wellFormed L) hBrk hVal' with
    ⟨cpu0, sp, stackRegion, hLoad, hBuild, hpc, _, hrun, _, _, hfs, htr, hmem⟩
  have hEqB : sp = spB ∧ stackRegion = stackRegB := by
    rw [hBuildB] at hBuild; cases hBuild; exact ⟨rfl, rfl⟩
  rcases hEqB with ⟨rfl, rfl⟩
  have hsegs : (twoSegElfImage elfBytes L.seg0Len L.seg1Vaddr L.seg1MemSz).segments ++ [stackRegion] =
      [twoSegSeg0Region elfBytes L.seg0Len, twoSegSeg1Region L.seg1Vaddr L.seg1MemSz, stackRegion] := rfl
  rw [hsegs] at hmem
  have hTopLt : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT := by
    have := hStack.top_aligned.2; unfold USER_VA_LIMIT at *; exact this
  refine ⟨cpu0, {
    s0 := cpu0, stackRegion := stackRegion
    stackBase := BitVec.ofNat 64 (inputs.init.stackTop.toNat - inputs.init.stackSize)
    stackSize := inputs.init.stackSize, stackTop := inputs.init.stackTop.toNat
    hStackBaseVal := rfl, hStackSizeLe := hStack.size_aligned.2
    hStackTopLt := hTopLt, hStackBaseFloor := hStack.base_floor
    hStackRegStart := by rw [hRegStart]; exact hSpLo
    hStackRegEnd := by rw [hRegStart]; exact hSpEnd
    hmem := hmem
  }, hLoad, hpc, hrun, rfl, hfs, htr⟩

private theorem initFs_setFd_stdio_pres (inputs : ProcessInputs) (fs0 : AsmCore.FsState)
    (hfs : fs0 = initFsState inputs) (fd : BitVec 64) (e : AsmCore.FdEntry)
    (hfd0 : (0#64 == fd) = false) (hfd1 : (1#64 == fd) = false) :
    let fs1 := fs0.setFd fd (some e)
    fs1.stdinPos = 0 ∧ fs1.stdioClosed = 0#3 ∧ fs1.stdinQueue = [] ∧ fs1.stdin = inputs.stdin ∧
    (∃ d0, fs1.fds 0#64 = some d0 ∧ d0.kind = .stdio ∧ d0.accMode.canRead = true) ∧
    (∃ d1, fs1.fds 1#64 = some d1 ∧ d1.kind = .stdio ∧ d1.accMode.canWrite = true) := by
  have hP := initFsState_stdio_props inputs
  refine ⟨by simp [FsState.setFd, hfs, hP.2.2.2.1], by simp [FsState.setFd, hfs, hP.1],
    by simp [FsState.setFd, hfs, hP.2.1], by simp [FsState.setFd, hfs, hP.2.2.1], ?_, ?_⟩
  · rcases hP.2.2.2.2.1 with ⟨d0, hd0, hk0, hr0⟩
    exact ⟨d0, by rw [setFd_fds_eq, hfd0]; simp [hfs, hd0], hk0, hr0⟩
  · rcases hP.2.2.2.2.2.1 with ⟨d1, hd1, hk1, hw1⟩
    exact ⟨d1, by rw [setFd_fds_eq, hfd1]; simp [hfs, hd1], hk1, hw1⟩

/-- Universal `initVaneServerState` success theorem for any 2-`PT_LOAD` server ELF with
    `weights = none` and matching `SHM_SLOT` on `fd 3` (reused by `Server` and `Spatial`). -/
theorem initVaneServerState_twoSeg_shm_valid {elfBytes : List (BitVec 8)} (L : TwoSegElfLayout elfBytes)
    {img : ElfImage} {inputs : ProcessInputs} {srvInit : VaneServerInit} {shm : ShmSlotState}
    (hParse : Arm64.Process.ElfImage.parse elfBytes = .ok img) (hVal : ProcessInputs.Valid inputs)
    (hWt : srvInit.weights = none) (hShm : srvInit.shm = some shm) (hFd3 : shm.fd = 3#64) :
    ∃ (s0 : VaneState) (ctx : TwoSegLoadedCtx elfBytes L.seg0Len L.seg1Vaddr L.seg1MemSz),
      initVaneServerState img inputs srvInit = .ok s0 ∧
      s0.cpu.pc = BitVec.ofNat 64 ENTRY_VADDR ∧ s0.cpu.status = .Running ∧
      s0.cpu.mem = ctx.s0.mem ∧ s0.cpu.os.trace = [] ∧
      s0.cpu.os.stdoutBytes = [] ∧ s0.cpu.os.stderrBytes = [] ∧
      s0.cpu.os.fs.stdinPos = 0 ∧ s0.cpu.os.fs.stdioClosed = 0#3 ∧
      s0.cpu.os.fs.stdinQueue = [] ∧ s0.cpu.os.fs.stdin = inputs.stdin ∧
      (∃ d0, s0.cpu.os.fs.fds 0#64 = some d0 ∧ d0.kind = .stdio ∧ d0.accMode.canRead = true) ∧
      (∃ d1, s0.cpu.os.fs.fds 1#64 = some d1 ∧ d1.kind = .stdio ∧ d1.accMode.canWrite = true) ∧
      (∃ d3, s0.cpu.os.fs.fds 3#64 = some d3 ∧ d3.kind = .custom SHM_SLOT_TAG) ∧
      (∀ n, 4 ≤ n → n < AsmCore.FsState.maxOpenFds → s0.cpu.os.fs.fds (BitVec.ofNat 64 n) = none) ∧
      s0.dev.ane.slots = (fun _ => none) ∧ s0.dev.ane.dmabufs = (fun _ => none) ∧
      s0.dev.ane.fences = (fun _ => none) ∧ s0.dev.ane.shm = some shm ∧
      s0.dev.ane.weights = none ∧ s0.dev.ane.deviceFault = srvInit.deviceFault ∧
      s0.dev.ane.loadsTotal = 0 ∧ s0.dev.eintrBudget = srvInit.eintrBudget := by
  rcases twoSeg_loadState_ctx L hParse hVal with ⟨cpu0, ctx, hLoad, hpc, hrun, hmemEq, hfs, htr⟩
  have hFsProps := initFsState_stdio_props inputs
  have hFd3None : cpu0.os.fs.fds 3#64 = none := by rw [hfs]; exact hFsProps.2.2.2.2.2.2 3 (by omega) (by decide)
  let shmEntry : AsmCore.FdEntry := { path := "", accMode := .rdwr, kind := .custom SHM_SLOT_TAG }
  let fs1 := cpu0.os.fs.setFd 3#64 (some shmEntry)
  let s0 : VaneState := {
    cpu := { cpu0 with os := cpu0.os.setFs fs1 }
    dev := { ane := { AneDeviceState.empty with shm := some shm, weights := none, deviceFault := srvInit.deviceFault }
             eintrBudget := srvInit.eintrBudget }
  }
  have hInit : initVaneServerState img inputs srvInit = .ok s0 := by
    unfold initVaneServerState
    simp only [hLoad, hShm, hWt, hFd3, hFd3None, show (3#64 : BitVec 64).toNat = 3 from rfl,
      show ¬ (3 < 3) by omega, show ¬ (3 ≥ AsmCore.FsState.maxOpenFds) by decide,
      show ((none : Option AsmCore.FdEntry) != none) = false from rfl,
      decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]; rfl
  rcases initFs_setFd_stdio_pres inputs cpu0.os.fs hfs 3#64 shmEntry rfl rfl with ⟨hPos, hCl, hQ, hIn, hD0, hD1⟩
  refine ⟨s0, ctx, hInit, hpc, hrun, hmemEq, htr,
    by unfold AsmCore.LinuxOsState.stdoutBytes; change List.filterMap _ cpu0.os.trace = []; rw [htr]; rfl,
    by unfold AsmCore.LinuxOsState.stderrBytes; change List.filterMap _ cpu0.os.trace = []; rw [htr]; rfl,
    hPos, hCl, hQ, hIn, hD0, hD1,
    ⟨shmEntry, by change fs1.fds 3#64 = some shmEntry; dsimp only [fs1]; rw [setFd_fds_eq]; simp, rfl⟩,
    fun n hn1 hn2 => ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  change fs1.fds (BitVec.ofNat 64 n) = none
  dsimp only [fs1]; rw [setFd_fds_eq]
  have hMax : AsmCore.FsState.maxOpenFds = 1024 := rfl
  rw [beq_false_of_ne (bss_addr_ne_of_disjoint (a := n) (b := 3) (by omega) (by omega) (by decide)), hfs]
  exact hFsProps.2.2.2.2.2.2 n (by omega) hn2

/-- Universal `initVaneServerState` success theorem for any 2-`PT_LOAD` server ELF with
    both `fd 3` `SHM_SLOT` (`.rdwr`) and `fd 4` `WEIGHTS_FD` (`.rdonly`) (used by `Llm`). -/
theorem initVaneServerState_twoSeg_shm_weights_valid {elfBytes : List (BitVec 8)}
    (L : TwoSegElfLayout elfBytes)
    {img : ElfImage} {inputs : ProcessInputs} {srvInit : VaneServerInit}
    {shm : ShmSlotState} {wt : ExternalWeightsState}
    (hParse : Arm64.Process.ElfImage.parse elfBytes = .ok img) (hVal : ProcessInputs.Valid inputs)
    (hShm : srvInit.shm = some shm) (hFd3 : shm.fd = 3#64)
    (hWt : srvInit.weights = some wt) (hFd4 : wt.fd = 4#64) :
    ∃ (s0 : VaneState) (ctx : TwoSegLoadedCtx elfBytes L.seg0Len L.seg1Vaddr L.seg1MemSz),
      initVaneServerState img inputs srvInit = .ok s0 ∧
      s0.cpu.pc = BitVec.ofNat 64 ENTRY_VADDR ∧ s0.cpu.status = .Running ∧
      s0.cpu.mem = ctx.s0.mem ∧ s0.cpu.os.trace = [] ∧
      s0.cpu.os.stdoutBytes = [] ∧ s0.cpu.os.stderrBytes = [] ∧
      s0.cpu.os.fs.stdinPos = 0 ∧ s0.cpu.os.fs.stdioClosed = 0#3 ∧
      s0.cpu.os.fs.stdinQueue = [] ∧ s0.cpu.os.fs.stdin = inputs.stdin ∧
      (∃ d0, s0.cpu.os.fs.fds 0#64 = some d0 ∧ d0.kind = .stdio ∧ d0.accMode.canRead = true) ∧
      (∃ d1, s0.cpu.os.fs.fds 1#64 = some d1 ∧ d1.kind = .stdio ∧ d1.accMode.canWrite = true) ∧
      (∃ d3, s0.cpu.os.fs.fds 3#64 = some d3 ∧ d3.kind = .custom SHM_SLOT_TAG ∧ d3.accMode = .rdwr) ∧
      (∃ d4, s0.cpu.os.fs.fds 4#64 = some d4 ∧ d4.kind = .custom WEIGHTS_FD_TAG ∧ d4.accMode = .rdonly) ∧
      (∀ n, 5 ≤ n → n < AsmCore.FsState.maxOpenFds → s0.cpu.os.fs.fds (BitVec.ofNat 64 n) = none) ∧
      s0.dev.ane.slots = (fun _ => none) ∧ s0.dev.ane.dmabufs = (fun _ => none) ∧
      s0.dev.ane.fences = (fun _ => none) ∧ s0.dev.ane.shm = some shm ∧
      s0.dev.ane.weights = some wt ∧ s0.dev.ane.deviceFault = srvInit.deviceFault ∧
      s0.dev.ane.loadsTotal = 0 ∧ s0.dev.eintrBudget = srvInit.eintrBudget := by
  rcases twoSeg_loadState_ctx L hParse hVal with ⟨cpu0, ctx, hLoad, hpc, hrun, hmemEq, hfs, htr⟩
  have hFsProps := initFsState_stdio_props inputs
  have hFd3None : cpu0.os.fs.fds 3#64 = none := by rw [hfs]; exact hFsProps.2.2.2.2.2.2 3 (by omega) (by decide)
  have hFd4None : cpu0.os.fs.fds 4#64 = none := by rw [hfs]; exact hFsProps.2.2.2.2.2.2 4 (by omega) (by decide)
  let shmEntry : AsmCore.FdEntry := { path := "", accMode := .rdwr, kind := .custom SHM_SLOT_TAG }
  let wtEntry : AsmCore.FdEntry := { path := "", accMode := .rdonly, kind := .custom WEIGHTS_FD_TAG }
  let fs1 := cpu0.os.fs.setFd 3#64 (some shmEntry)
  let fs2 := fs1.setFd 4#64 (some wtEntry)
  let s0 : VaneState := {
    cpu := { cpu0 with os := cpu0.os.setFs fs2 }
    dev := { ane := { AneDeviceState.empty with shm := some shm, weights := some wt, deviceFault := srvInit.deviceFault }
             eintrBudget := srvInit.eintrBudget }
  }
  have hFs1Fd4 : (cpu0.os.fs.setFd 3#64 (some { path := "", accMode := .rdwr, append := false, cloexec := false, offset := 0, kind := .custom SHM_SLOT_TAG })).fds 4#64 = none := by
    rw [setFd_fds_eq]; simp [hFd4None]
  have hInit : initVaneServerState img inputs srvInit = .ok s0 := by
    unfold initVaneServerState
    simp only [hLoad, hShm, hWt, hFd3, hFd4, hFd3None, hFs1Fd4,
      show (3#64 : BitVec 64).toNat = 3 from rfl, show (4#64 : BitVec 64).toNat = 4 from rfl,
      show ¬ (3 < 3) by omega, show ¬ (4 < 3) by omega,
      show ¬ (3 ≥ AsmCore.FsState.maxOpenFds) by decide, show ¬ (4 ≥ AsmCore.FsState.maxOpenFds) by decide,
      show ((none : Option AsmCore.FdEntry) != none) = false from rfl,
      decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]; rfl
  rcases initFs_setFd_stdio_pres inputs cpu0.os.fs hfs 3#64 shmEntry rfl rfl with
    ⟨hPos, hCl, hQ, hIn, ⟨d0, hd0, hk0, hr0⟩, ⟨d1, hd1, hk1, hw1⟩⟩
  refine ⟨s0, ctx, hInit, hpc, hrun, hmemEq, htr,
    by unfold AsmCore.LinuxOsState.stdoutBytes; change List.filterMap _ cpu0.os.trace = []; rw [htr]; rfl,
    by unfold AsmCore.LinuxOsState.stderrBytes; change List.filterMap _ cpu0.os.trace = []; rw [htr]; rfl,
    by change fs2.stdinPos = 0; exact hPos, by change fs2.stdioClosed = 0#3; exact hCl,
    by change fs2.stdinQueue = []; exact hQ, by change fs2.stdin = inputs.stdin; exact hIn,
    ⟨d0, by change (fs1.setFd 4#64 (some wtEntry)).fds 0#64 = some d0; rw [setFd_fds_eq]; exact hd0, hk0, hr0⟩,
    ⟨d1, by change (fs1.setFd 4#64 (some wtEntry)).fds 1#64 = some d1; rw [setFd_fds_eq]; exact hd1, hk1, hw1⟩,
    ⟨shmEntry, by change (fs1.setFd 4#64 (some wtEntry)).fds 3#64 = some shmEntry; rw [setFd_fds_eq]; simp [fs1, setFd_fds_eq], rfl, rfl⟩,
    ⟨wtEntry, by change (fs1.setFd 4#64 (some wtEntry)).fds 4#64 = some wtEntry; rw [setFd_fds_eq]; simp, rfl, rfl⟩,
    fun n hn1 hn2 => ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  change (fs1.setFd 4#64 (some wtEntry)).fds (BitVec.ofNat 64 n) = none
  rw [setFd_fds_eq]
  have hMax : AsmCore.FsState.maxOpenFds = 1024 := rfl
  rw [beq_false_of_ne (bss_addr_ne_of_disjoint (a := n) (b := 4) (by omega) (by omega) (by decide))]
  dsimp only [fs1]; rw [setFd_fds_eq,
    beq_false_of_ne (bss_addr_ne_of_disjoint (a := n) (b := 3) (by omega) (by omega) (by decide)), hfs]
  exact hFsProps.2.2.2.2.2.2 n (by omega) hn2

-- ============================================================================
-- 2. Unmapped Mid-VA Window & `ValidMmapAddr16K` Helpers
-- ============================================================================

private theorem loadCellAt_three_none (r0 r1 r2 : Snapshot.Region) (a : BitVec 64)
    (h0 : ¬ ((a - r0.start).toNat < r0.bytes.length))
    (h1 : ¬ ((a - r1.start).toNat < r1.bytes.length))
    (h2 : ¬ ((a - r2.start).toNat < r2.bytes.length)) :
    Snapshot.loadCellAt [r0, r1, r2] a = none := by
  simp only [Snapshot.loadCellAt, List.findSome?_cons, List.findSome?_nil, h0, h1, h2, ↓reduceDIte]

private theorem loaded_unmapped_props {m0 m : Arm64.Memory} {stackBase : BitVec 64} {stackSize : Nat}
    {a : BitVec 64}
    (hmem : m = m0.mapZero stackBase stackSize) (hnone : m0.cells a = none)
    (hNotMapZero : ¬ ((a - stackBase).toNat < stackSize)) :
    m.perm a = none := by
  rw [hmem]; unfold Mem.perm Mem.mapZero
  simp only [hnone, hNotMapZero, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- Every address in `[MAX_USER_END, STACK_BASE_MIN)` (`[2^37, 2^38)`) is unmapped in `ctx.s0.mem`. -/
theorem twoSegLoaded_unmapped_mid {elfBytes : List (BitVec 8)} (L : TwoSegElfLayout elfBytes)
    (ctx : TwoSegLoadedCtx elfBytes L.seg0Len L.seg1Vaddr L.seg1MemSz) {a : BitVec 64}
    (hLo : MAX_USER_END ≤ a.toNat) (hHi : a.toNat < STACK_BASE_MIN) :
    ctx.s0.mem.perm a = none := by
  have hMaxVal : MAX_USER_END = 2 ^ 37 := rfl
  have hStkMin : STACK_BASE_MIN = 2 ^ 38 := rfl
  have hUserLim : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hSeg0Len := twoSegSeg0Region_length L
  have hSeg0EndLe : pageAlignUp (SEG0_VADDR + L.seg0Len) ≤ L.seg1Vaddr := by
    rw [L.seg1Vaddr_eq]; exact alignUp_pageAlignUp_le _
  have hUserEnd := L.userEnd_le
  have hSeg0Ge : SEG0_VADDR + L.seg0Len ≤ L.seg1Vaddr := by rw [L.seg1Vaddr_eq]; exact alignUp_ge _ _
  have hSeg0Vaddr : SEG0_VADDR = 0x400000 := rfl
  have hNotSeg0 : ¬ ((a - (twoSegSeg0Region elfBytes L.seg0Len).start).toNat <
      (twoSegSeg0Region elfBytes L.seg0Len).bytes.length) := by
    rw [hSeg0Len]
    change ¬ ((a - BitVec.ofNat 64 SEG0_VADDR).toNat < pageAlignUp (SEG0_VADDR + L.seg0Len) - SEG0_VADDR)
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
    rw [hSeg0Vaddr] at hSeg0EndLe hSeg0Ge ⊢; omega
  have hNotSeg1 : ¬ ((a - (twoSegSeg1Region L.seg1Vaddr L.seg1MemSz).start).toNat <
      (twoSegSeg1Region L.seg1Vaddr L.seg1MemSz).bytes.length) := by
    simp only [List.length_replicate]
    rw [BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show L.seg1Vaddr < 2 ^ 64 by omega)]; omega
  have hNotStkReg : ¬ ((a - ctx.stackRegion.start).toNat < ctx.stackRegion.bytes.length) := by
    have h1 := ctx.hStackBaseFloor; have h2 := ctx.hStackRegStart; have h3 := ctx.hStackRegEnd; have h4 := ctx.hStackTopLt
    rw [BitVec.toNat_sub]; omega
  have hBaseNone := loadCellAt_three_none (twoSegSeg0Region elfBytes L.seg0Len)
    (twoSegSeg1Region L.seg1Vaddr L.seg1MemSz) ctx.stackRegion a hNotSeg0 hNotSeg1 hNotStkReg
  have hNotMapZero : ¬ ((a - ctx.stackBase).toNat < ctx.stackSize) := by
    have h1 := ctx.hStackBaseFloor; have h2 := ctx.hStackSizeLe; have h3 := ctx.hStackTopLt
    rw [ctx.hStackBaseVal, BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show ctx.stackTop - ctx.stackSize < 2 ^ 64 by omega)]; omega
  exact loaded_unmapped_props ctx.hmem hBaseNone hNotMapZero

/-- Build a `ValidMmapAddr16K` witness for any 16 KiB-aligned unmapped interval `[baseNat, baseNat + size)`. -/
theorem validMmapAddr16K_of_unmapped_interval {m : Arm64.Memory} {baseNat size : Nat}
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

/-- Concrete `ValidMmapAddr16K` witness at `base = MAX_USER_END` (`2^37`) for any `0 < size ≤ 2^38 - 2^37`. -/
theorem exists_validMmapAddr16K_twoSeg_at_maxUserEnd {elfBytes : List (BitVec 8)}
    (L : TwoSegElfLayout elfBytes)
    (ctx : TwoSegLoadedCtx elfBytes L.seg0Len L.seg1Vaddr L.seg1MemSz)
    {m : Arm64.Memory} (hperm : ∀ a, m.perm a = ctx.s0.mem.perm a)
    {size : Nat} (hPos : 0 < size) (hLe : size ≤ STACK_BASE_MIN - MAX_USER_END)
    (hMod : size % ANE_PAGE_SIZE_16K = 0) :
    ValidMmapAddr16K m (BitVec.ofNat 64 MAX_USER_END) size := by
  have hMaxVal : MAX_USER_END = 2 ^ 37 := rfl
  have hStkMin : STACK_BASE_MIN = 2 ^ 38 := rfl
  have hUserLim : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hMin16K : MMAP_MIN_ADDR_16K = 65536 := rfl
  have hPage16K : ANE_PAGE_SIZE_16K = 0x4000 := rfl
  refine validMmapAddr16K_of_unmapped_interval hPos hMod (by omega) (by rw [hMaxVal, hPage16K])
    (by omega) fun off hoff => ?_
  rw [hperm]
  exact twoSegLoaded_unmapped_mid L ctx
    (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show MAX_USER_END + off < 2 ^ 64 by omega)]; omega)
    (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show MAX_USER_END + off < 2 ^ 64 by omega)]; omega)

/-- Any `base` satisfying `ValidMmapAddr16K m base size` is strictly positive and `< 2^63`. -/
theorem validMmap_bounds_core {m : Arm64.Memory} {base : BitVec 64} {size : Nat}
    (hv : ValidMmapAddr16K m base size) :
    0 < base.toNat ∧ base.toNat < 2 ^ 63 := by
  rcases hv with ⟨_, _, hmin, _, hlim, _⟩
  have : MMAP_MIN_ADDR_16K = 65536 := rfl
  have : USER_VA_LIMIT = 2 ^ 48 := rfl
  omega

/-- Any `base` satisfying `ValidMmapAddr16K m base size` has `m.perm (base + off) = none` for `off < size`. -/
theorem validMmap_perm_none_core {m : Arm64.Memory} {base : BitVec 64} {size : Nat}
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
    `[start, start + len)`. -/
theorem validMmap_disjoint_of_mapped_core {m : Arm64.Memory} {base : BitVec 64} {size start len : Nat}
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
      have hNone := validMmap_perm_none_core hv (off := x - base.toNat) (by omega)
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
-- 3. `TwoSegMemOk`, `TwoSegShmMappedOk`, & `MemFramePreserved` / Perm-Meta Rules
-- ============================================================================

/-- Shared 2-segment memory invariant: Segment 0 RX frozen cells are preserved from `m0`,
    and all `.bss` bytes `[0, seg1MemSz)` under `bssAddr` remain `Perm.rw` and meta-readable. -/
structure TwoSegMemOk (bssAddr : Nat → BitVec 64) (seg1MemSz : Nat)
    (m0 m : Arm64.Memory) : Prop where
  keepsFrozen : m0.KeepsFrozen m
  bssPerm : ∀ off < seg1MemSz, m.perm (bssAddr off) = some Perm.rw
  bssMeta : ∀ off < seg1MemSz, m.metaReadable (bssAddr off) = true

/-- Shared live `SHM_SLOT` mapping invariant once `mmap` has succeeded at `shmBase` with `shmSize`. -/
structure TwoSegShmMappedOk (seg0Len seg1Vaddr seg1MemSz : Nat)
    (m : Arm64.Memory) (shmBase : BitVec 64) (shmSize : Nat) : Prop where
  minAddr : MMAP_MIN_ADDR_16K ≤ shmBase.toNat
  aligned16K : shmBase.toNat % ANE_PAGE_SIZE_16K = 0
  vaLimit : shmBase.toNat + shmSize ≤ USER_VA_LIMIT
  shmPerm : ∀ off < shmSize, m.perm (shmBase + BitVec.ofNat 64 off) = some Perm.rw
  shmMeta : ∀ off < shmSize, m.metaReadable (shmBase + BitVec.ofNat 64 off) = true
  disjBss : shmBase.toNat + shmSize ≤ seg1Vaddr ∨ seg1Vaddr + seg1MemSz ≤ shmBase.toNat
  disjSeg0 : shmBase.toNat + shmSize ≤ SEG0_VADDR ∨ pageAlignUp (SEG0_VADDR + seg0Len) ≤ shmBase.toNat

/-- Unconditional permission & meta-readability preservation across raw byte/word writes. -/
abbrev PermMetaPreserved (m m' : Arm64.Memory) : Prop :=
  (∀ a, m'.perm a = m.perm a) ∧
  (∀ a, m.metaReadable a = true → m'.metaReadable a = true)

private theorem PermMetaPreserved.trans {m1 m2 m3 : Arm64.Memory}
    (h12 : PermMetaPreserved m1 m2) (h23 : PermMetaPreserved m2 m3) :
    PermMetaPreserved m1 m3 :=
  ⟨fun a => (h23.1 a).trans (h12.1 a), fun a hm => h23.2 a (h12.2 a hm)⟩

theorem permMetaPreserved_write8 (m : Arm64.Memory) (addr : BitVec 64) (b : BitVec 8) :
    PermMetaPreserved m (m.write8 addr b) :=
  ⟨fun a => write8_perm m addr b a, fun a hm => by
    rw [write8_metaReadable_linux]; split <;> simp [hm]⟩

theorem permMetaPreserved_write16 (m : Arm64.Memory) (addr : BitVec 64) (v : BitVec 16) :
    PermMetaPreserved m (m.write16 addr v) :=
  (permMetaPreserved_write8 _ _ _).trans (permMetaPreserved_write8 _ _ _)

theorem permMetaPreserved_write32 (m : Arm64.Memory) (addr : BitVec 64) (v : BitVec 32) :
    PermMetaPreserved m (m.write32 addr v) :=
  (((permMetaPreserved_write8 _ _ _).trans (permMetaPreserved_write8 _ _ _)).trans
    (permMetaPreserved_write8 _ _ _)).trans (permMetaPreserved_write8 _ _ _)

theorem permMetaPreserved_write64 (m : Arm64.Memory) (addr v : BitVec 64) :
    PermMetaPreserved m (m.write64 addr v) :=
  (((((((permMetaPreserved_write8 _ _ _).trans (permMetaPreserved_write8 _ _ _)).trans
    (permMetaPreserved_write8 _ _ _)).trans (permMetaPreserved_write8 _ _ _)).trans
    (permMetaPreserved_write8 _ _ _)).trans (permMetaPreserved_write8 _ _ _)).trans
    (permMetaPreserved_write8 _ _ _)).trans (permMetaPreserved_write8 _ _ _)

theorem permMetaPreserved_writeBytes (m : Arm64.Memory) (addr : BitVec 64) (bs : List (BitVec 8)) :
    PermMetaPreserved m (m.writeBytes addr bs) := by
  induction bs generalizing m addr with
  | nil => exact ⟨fun _ => rfl, fun _ h => h⟩
  | cons b rest ih => exact (permMetaPreserved_write8 m addr b).trans (ih _ _)

theorem memFramePreserved_write16 {m : Arm64.Memory} {addr : BitVec 64} (v : BitVec 16)
    (hw : m.canWrite addr 2 = true) :
    MemFramePreserved m (m.write16 addr v) := by
  unfold Mem.write16
  have hf0 := memFramePreserved_write8 (m := m) (addr := addr + 0#64) (v.extractLsb' 0 8)
    (canWrite_at hw (k := 0) (by omega))
  exact hf0.trans (memFramePreserved_write8 (v.extractLsb' 8 8)
    (by rw [write8_canWrite]; exact canWrite_at hw (k := 1) (by omega)))

/-- Generic contiguous `canRead` builder from pointwise readable permissions and `metaReadable`. -/
theorem canRead_of_perm_meta {m : Arm64.Memory} {addr : Nat → BitVec 64} {bound off len : Nat}
    (hStep : ∀ o, addr o + 1#64 = addr (o + 1))
    (hPerm : ∀ o < bound, (m.perm (addr o)).r = true)
    (hMeta : ∀ o < bound, m.metaReadable (addr o) = true)
    (hfit : off + len ≤ bound) :
    m.canRead (addr off) len = true := by
  induction len generalizing off with
  | zero => rfl
  | succ k ih =>
    unfold Mem.canRead Mem.allPerm Mem.allMetaReadable
    simp only [Bool.and_eq_true]
    have hrec := ih (off := off + 1) (by omega)
    unfold Mem.canRead at hrec; simp only [Bool.and_eq_true] at hrec
    rw [hStep off]
    exact ⟨⟨hPerm off (by omega), hrec.1⟩, ⟨hMeta off (by omega), hrec.2⟩⟩

/-- Generic contiguous `canWrite` builder from pointwise `Perm.rw` permissions. -/
theorem canWrite_of_perm {m : Arm64.Memory} {addr : Nat → BitVec 64} {bound off len : Nat}
    (hStep : ∀ o, addr o + 1#64 = addr (o + 1))
    (hPerm : ∀ o < bound, m.perm (addr o) = some Perm.rw)
    (hfit : off + len ≤ bound) :
    m.canWrite (addr off) len = true := by
  induction len generalizing off with
  | zero => rfl
  | succ k ih =>
    unfold Mem.canWrite Mem.allPerm
    simp only [Bool.and_eq_true]
    rw [hStep off]
    exact ⟨by simp [hPerm off (by omega), Perm.rw], ih (off := off + 1) (by omega)⟩

private theorem base_add_step (base : BitVec 64) (o : Nat) :
    base + BitVec.ofNat 64 o + 1#64 = base + BitVec.ofNat 64 (o + 1) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp

private theorem twoSeg_loadCellAt_seg0 {elfBytes : List (BitVec 8)} (L : TwoSegElfLayout elfBytes)
    (stackRegion : Snapshot.Region) (off : Nat)
    (hoff : off < (twoSegSeg0Region elfBytes L.seg0Len).bytes.length) :
    let a := BitVec.ofNat 64 (SEG0_VADDR + off)
    Snapshot.loadCellAt [twoSegSeg0Region elfBytes L.seg0Len,
      twoSegSeg1Region L.seg1Vaddr L.seg1MemSz, stackRegion] a =
      some (some (Perm.rx, { lazyFree := false, anon := false }),
        (twoSegSeg0Region elfBytes L.seg0Len).bytes[off]'hoff) := by
  have hR0Len := twoSegSeg0Region_length L
  have hEndLe : pageAlignUp (SEG0_VADDR + L.seg0Len) ≤ L.seg1Vaddr := by
    rw [L.seg1Vaddr_eq]; exact alignUp_pageAlignUp_le _
  have hMax := L.userEnd_le; have hMaxVal : MAX_USER_END = 2 ^ 37 := rfl
  have hsub : (BitVec.ofNat 64 (SEG0_VADDR + off) - (twoSegSeg0Region elfBytes L.seg0Len).start).toNat = off :=
    bv64_sub_add_toNat (by omega)
  exact loadCellAt_head_rx (twoSegSeg0Region elfBytes L.seg0Len)
    [twoSegSeg1Region L.seg1Vaddr L.seg1MemSz, stackRegion]
    (BitVec.ofNat 64 (SEG0_VADDR + off)) off hoff hsub rfl hR0Len.symm

private theorem twoSeg_loadCellAt_seg1 {elfBytes : List (BitVec 8)} (L : TwoSegElfLayout elfBytes)
    (stackRegion : Snapshot.Region) (off : Nat) (hoff : off < L.seg1MemSz) :
    let a := BitVec.ofNat 64 (L.seg1Vaddr + off)
    Snapshot.loadCellAt [twoSegSeg0Region elfBytes L.seg0Len,
      twoSegSeg1Region L.seg1Vaddr L.seg1MemSz, stackRegion] a =
      some (some (Perm.rw, { lazyFree := false, anon := true }), 0#8) := by
  have hR0Len := twoSegSeg0Region_length L
  have hEndLe : pageAlignUp (SEG0_VADDR + L.seg0Len) ≤ L.seg1Vaddr := by
    rw [L.seg1Vaddr_eq]; exact alignUp_pageAlignUp_le _
  have hMax := L.userEnd_le; have hMaxVal : MAX_USER_END = 2 ^ 37 := rfl
  have hSeg0Ge : SEG0_VADDR + L.seg0Len ≤ L.seg1Vaddr := by rw [L.seg1Vaddr_eq]; exact alignUp_ge _ _
  have hSeg0V : SEG0_VADDR = 0x400000 := rfl
  have hNot0 : ¬ ((BitVec.ofNat 64 (L.seg1Vaddr + off) - (twoSegSeg0Region elfBytes L.seg0Len).start).toNat <
      (twoSegSeg0Region elfBytes L.seg0Len).bytes.length) := by
    change ¬ ((BitVec.ofNat 64 (L.seg1Vaddr + off) - BitVec.ofNat 64 SEG0_VADDR).toNat <
      (twoSegSeg0Region elfBytes L.seg0Len).bytes.length)
    rw [bv64_sub_ge_toNat (by omega) (by omega), hR0Len]; omega
  have hsub1 : (BitVec.ofNat 64 (L.seg1Vaddr + off) - (twoSegSeg1Region L.seg1Vaddr L.seg1MemSz).start).toNat = off :=
    bv64_sub_add_toNat (by omega)
  exact loadCellAt_second_rw_zero (twoSegSeg0Region elfBytes L.seg0Len)
    (twoSegSeg1Region L.seg1Vaddr L.seg1MemSz) [stackRegion]
    (BitVec.ofNat 64 (L.seg1Vaddr + off)) off hNot0 (by simp [hoff]) hsub1 rfl rfl
    (by simp)

/-- Initial Segment 0 RX frozen cell properties in `ctx.s0.mem`. -/
theorem twoSeg_seg0_cell {elfBytes : List (BitVec 8)} (L : TwoSegElfLayout elfBytes)
    (ctx : TwoSegLoadedCtx elfBytes L.seg0Len L.seg1Vaddr L.seg1MemSz)
    {off : Nat} (hoff : off < (twoSegSeg0Region elfBytes L.seg0Len).bytes.length) :
    let a := BitVec.ofNat 64 (SEG0_VADDR + off)
    ctx.s0.mem.read8 a = (twoSegSeg0Region elfBytes L.seg0Len).bytes[off]'hoff ∧
    ctx.s0.mem.perm a = some Perm.rx ∧
    ctx.s0.mem.metaReadable a = true ∧
    ctx.s0.mem.Frozen a := by
  rcases loaded_cell_props ctx.hmem (twoSeg_loadCellAt_seg0 L ctx.stackRegion off hoff) with ⟨hr, hp, hmr⟩
  exact ⟨hr, hp, hmr, by simp [Mem.Frozen, hp, Perm.frozen, Perm.rx]⟩

/-- Initial `TwoSegMemOk` at ELF startup (`ctx.s0.mem`). -/
theorem twoSegMemOk_init {elfBytes : List (BitVec 8)} (L : TwoSegElfLayout elfBytes)
    (ctx : TwoSegLoadedCtx elfBytes L.seg0Len L.seg1Vaddr L.seg1MemSz)
    {bssAddr : Nat → BitVec 64} (hBss : ∀ off, bssAddr off = BitVec.ofNat 64 (L.seg1Vaddr + off)) :
    TwoSegMemOk bssAddr L.seg1MemSz ctx.s0.mem ctx.s0.mem := by
  refine ⟨keepsFrozen_refl _, fun off hoff => ?_, fun off hoff => ?_⟩
  · rw [hBss off]
    exact (loaded_cell_props ctx.hmem (twoSeg_loadCellAt_seg1 L ctx.stackRegion off hoff)).2.1
  · rw [hBss off]
    exact (loaded_cell_props ctx.hmem (twoSeg_loadCellAt_seg1 L ctx.stackRegion off hoff)).2.2

/-- Every `.bss` byte in `ctx.s0.mem` is initialized to `0#8`. -/
theorem twoSeg_bss_zero_init {elfBytes : List (BitVec 8)} (L : TwoSegElfLayout elfBytes)
    (ctx : TwoSegLoadedCtx elfBytes L.seg0Len L.seg1Vaddr L.seg1MemSz)
    {off : Nat} (hoff : off < L.seg1MemSz) :
    ctx.s0.mem.read8 (BitVec.ofNat 64 (L.seg1Vaddr + off)) = 0#8 :=
  (loaded_cell_props ctx.hmem (twoSeg_loadCellAt_seg1 L ctx.stackRegion off hoff)).1

theorem TwoSegMemOk.of_frame {bssAddr : Nat → BitVec 64} {seg1MemSz : Nat} {m0 m m' : Arm64.Memory}
    (hmem : TwoSegMemOk bssAddr seg1MemSz m0 m) (hf : MemFramePreserved m m') :
    TwoSegMemOk bssAddr seg1MemSz m0 m' where
  keepsFrozen := keepsFrozen_trans hmem.keepsFrozen hf.1
  bssPerm := fun off hoff => by rw [hf.2.1]; exact hmem.bssPerm off hoff
  bssMeta := fun off hoff => hf.2.2 _ (hmem.bssMeta off hoff)

theorem TwoSegMemOk.canRead_bss {bssAddr : Nat → BitVec 64} {seg1MemSz : Nat} {m0 m : Arm64.Memory}
    (hmem : TwoSegMemOk bssAddr seg1MemSz m0 m)
    (hStep : ∀ o, bssAddr o + 1#64 = bssAddr (o + 1))
    {off len : Nat} (hfit : off + len ≤ seg1MemSz) :
    m.canRead (bssAddr off) len = true :=
  canRead_of_perm_meta hStep
    (fun o ho => by simp [hmem.bssPerm o ho, Perm.rw])
    (fun o ho => hmem.bssMeta o ho) hfit

theorem TwoSegMemOk.canWrite_bss {bssAddr : Nat → BitVec 64} {seg1MemSz : Nat} {m0 m : Arm64.Memory}
    (hmem : TwoSegMemOk bssAddr seg1MemSz m0 m)
    (hStep : ∀ o, bssAddr o + 1#64 = bssAddr (o + 1))
    {off len : Nat} (hfit : off + len ≤ seg1MemSz) :
    m.canWrite (bssAddr off) len = true :=
  canWrite_of_perm hStep hmem.bssPerm hfit

theorem TwoSegShmMappedOk.of_perm_meta {seg0Len seg1Vaddr seg1MemSz : Nat}
    {m m' : Arm64.Memory} {base : BitVec 64} {size : Nat}
    (hs : TwoSegShmMappedOk seg0Len seg1Vaddr seg1MemSz m base size)
    (hpm : PermMetaPreserved m m') :
    TwoSegShmMappedOk seg0Len seg1Vaddr seg1MemSz m' base size where
  minAddr := hs.minAddr
  aligned16K := hs.aligned16K
  vaLimit := hs.vaLimit
  shmPerm := fun off hoff => by rw [hpm.1]; exact hs.shmPerm off hoff
  shmMeta := fun off hoff => hpm.2 _ (hs.shmMeta off hoff)
  disjBss := hs.disjBss
  disjSeg0 := hs.disjSeg0

theorem TwoSegShmMappedOk.canRead_shm {seg0Len seg1Vaddr seg1MemSz : Nat}
    {m : Arm64.Memory} {base : BitVec 64} {size : Nat}
    (hs : TwoSegShmMappedOk seg0Len seg1Vaddr seg1MemSz m base size)
    {off len : Nat} (hfit : off + len ≤ size) :
    m.canRead (base + BitVec.ofNat 64 off) len = true :=
  canRead_of_perm_meta (base_add_step base)
    (fun o ho => by simp [hs.shmPerm o ho, Perm.rw])
    (fun o ho => hs.shmMeta o ho) hfit

theorem TwoSegShmMappedOk.canWrite_shm {seg0Len seg1Vaddr seg1MemSz : Nat}
    {m : Arm64.Memory} {base : BitVec 64} {size : Nat}
    (hs : TwoSegShmMappedOk seg0Len seg1Vaddr seg1MemSz m base size)
    {off len : Nat} (hfit : off + len ≤ size) :
    m.canWrite (base + BitVec.ofNat 64 off) len = true :=
  canWrite_of_perm (base_add_step base) hs.shmPerm hfit

-- ============================================================================
-- 4. Segment 0 Readouts (`BytesAt`, Instruction Fetch, `read64`, `devPath`)
-- ============================================================================

private theorem canExec_of_perm {m : Arm64.Memory} {addr : Nat → BitVec 64} {bound off len : Nat}
    (hStep : ∀ o, addr o + 1#64 = addr (o + 1))
    (hPerm : ∀ o < bound, m.perm (addr o) = some Perm.rx)
    (hfit : off + len ≤ bound) :
    m.canExec (addr off) len = true := by
  induction len generalizing off with
  | zero => rfl
  | succ k ih =>
    unfold Mem.canExec Mem.allPerm; simp only [Bool.and_eq_true]; rw [hStep off]
    exact ⟨by simp [hPerm off (by omega), Perm.rx], ih (off := off + 1) (by omega)⟩

/-- Lift any `BytesAt elfBytes off sub` into `readBytes`, `canRead`, and `canExec` under `TwoSegMemOk`. -/
theorem twoSeg_seg0_bytesAt_mem {elfBytes : List (BitVec 8)} (L : TwoSegElfLayout elfBytes)
    {ctx : TwoSegLoadedCtx elfBytes L.seg0Len L.seg1Vaddr L.seg1MemSz}
    {bssAddr : Nat → BitVec 64} {m : Arm64.Memory}
    (hmem : TwoSegMemOk bssAddr L.seg1MemSz ctx.s0.mem m)
    {off : Nat} {sub : List (BitVec 8)} (h : BytesAt elfBytes off sub) :
    let addr := BitVec.ofNat 64 (SEG0_VADDR + off)
    m.readBytes addr sub.length = sub ∧ m.canRead addr sub.length = true ∧ m.canExec addr sub.length = true := by
  rcases twoSegSeg0Region_bytes_at (seg0Len := L.seg0Len) h with ⟨hrLen, hrGet⟩
  have hpt : ∀ (k : Nat) (hk : k < sub.length),
      m.read8 (rodataAddr (off + k)) = sub[k]'hk ∧
      m.perm (rodataAddr (off + k)) = some Perm.rx ∧
      m.metaReadable (rodataAddr (off + k)) = true := fun k hk => by
    have hc := twoSeg_seg0_cell L ctx (off := off + k) (by omega)
    have hkf' := keepsFrozen_seg0_byte hmem.keepsFrozen hc.1 hc.2.1 hc.2.2.1
    exact ⟨hkf'.1.trans (hrGet k hk), hkf'.2.1, hkf'.2.2.2⟩
  have hStep : ∀ k, rodataAddr (off + k) + 1#64 = rodataAddr (off + (k + 1)) := fun k => by
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, rodataAddr_add]; exact congrArg rodataAddr (by omega)
  refine ⟨List.ext_getElem (readBytes_len _ _ _) fun k hk1 hk2 => ?_, ?_, ?_⟩
  · rw [readBytes_getElem _ _ _ k hk2]
    have hadd : BitVec.ofNat 64 (SEG0_VADDR + off) + BitVec.ofNat 64 k = rodataAddr (off + k) := by
      simpa [rodataAddr] using rodataAddr_add off k
    rw [hadd]; exact (hpt k hk2).1
  · simpa [rodataAddr] using canRead_of_perm_meta (addr := fun k => rodataAddr (off + k))
      (bound := sub.length) (off := 0) (len := sub.length) hStep
      (fun k hk => by simp [(hpt k hk).2.1, Perm.rx]) (fun k hk => (hpt k hk).2.2) (by omega)
  · simpa [rodataAddr] using canExec_of_perm (addr := fun k => rodataAddr (off + k))
      (bound := sub.length) (off := 0) (len := sub.length) hStep
      (fun k hk => (hpt k hk).2.1) (by omega)

/-- Fetch and decode instruction `insns[idx]` at `pcAt idx` from Segment 0 under `TwoSegMemOk`. -/
theorem twoSeg_fetch_encoded_instr_eq {elfBytes : List (BitVec 8)} (L : TwoSegElfLayout elfBytes)
    {ctx : TwoSegLoadedCtx elfBytes L.seg0Len L.seg1Vaddr L.seg1MemSz}
    {bssAddr : Nat → BitVec 64} {m : Arm64.Memory}
    (hmem : TwoSegMemOk bssAddr L.seg1MemSz ctx.s0.mem m)
    (insns : List AsmInstr) (hText : BytesAt elfBytes ENTRY_OFFSET (baBytes (encodeInstrs insns)))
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
  have hrb := twoSeg_seg0_bytesAt_mem L hmem hAt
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

/-- Every byte at `ENTRY_VADDR + off` with `ENTRY_OFFSET + off < L.seg0Len` is frozen under `TwoSegMemOk`. -/
theorem twoSeg_seg0_frozen_entry {elfBytes : List (BitVec 8)} (L : TwoSegElfLayout elfBytes)
    {ctx : TwoSegLoadedCtx elfBytes L.seg0Len L.seg1Vaddr L.seg1MemSz}
    {bssAddr : Nat → BitVec 64} {m : Arm64.Memory}
    (hmem : TwoSegMemOk bssAddr L.seg1MemSz ctx.s0.mem m)
    {off : Nat} (hoff : ENTRY_OFFSET + off < L.seg0Len) :
    m.Frozen (BitVec.ofNat 64 (ENTRY_VADDR + off)) := by
  have hLen := twoSegSeg0Region_length L
  have hPageGe : SEG0_VADDR + L.seg0Len ≤ pageAlignUp (SEG0_VADDR + L.seg0Len) := by
    unfold pageAlignUp Obj.pageSize; omega
  have hOffLt : ENTRY_OFFSET + off < (twoSegSeg0Region elfBytes L.seg0Len).bytes.length := by
    rw [hLen]; omega
  have hc := twoSeg_seg0_cell L ctx hOffLt
  have hkf := keepsFrozen_seg0_byte hmem.keepsFrozen hc.1 hc.2.1 hc.2.2.1
  have hAddr : ENTRY_VADDR + off = SEG0_VADDR + (ENTRY_OFFSET + off) := by
    unfold ENTRY_VADDR; omega
  unfold Mem.Frozen
  rw [hAddr, hkf.2.1]; rfl

private theorem read64_of_u64BytesLE {m : Arm64.Memory} {addr : BitVec 64} {v : Nat}
    (h : m.readBytes addr 8 = u64BytesLE v) :
    m.read64 addr = BitVec.ofNat 64 v := by
  simp only [u64BytesLE, Mem.readBytes, List.cons.injEq] at h
  rcases h with ⟨b0, b1, b2, b3, b4, b5, b6, b7, _⟩
  rw [show addr + 1#64 + 1#64 = addr + 2#64 by rw [BitVec.add_assoc]; rfl] at b2
  rw [show addr + 1#64 + 1#64 + 1#64 = addr + 3#64 by simp [BitVec.add_assoc]] at b3
  rw [show addr + 1#64 + 1#64 + 1#64 + 1#64 = addr + 4#64 by simp [BitVec.add_assoc]] at b4
  rw [show addr + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 = addr + 5#64 by simp [BitVec.add_assoc]] at b5
  rw [show addr + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 = addr + 6#64 by simp [BitVec.add_assoc]] at b6
  rw [show addr + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 = addr + 7#64 by simp [BitVec.add_assoc]] at b7
  unfold Mem.read64
  rw [BitVec.add_zero, b0, b1, b2, b3, b4, b5, b6, b7]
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
      · simp [h8, show ¬(i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega, hff (i - 8 - 8) (by omega), show 16 + (i - 8 - 8) = i by omega]
      · by_cases h32 : i < 32
        · simp [h8, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega, show i - 8 - 8 - 8 < 8 by omega, hff (i - 8 - 8 - 8) (by omega), show 24 + (i - 8 - 8 - 8) = i by omega]
        · by_cases h40 : i < 40
          · simp [h8, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 < 8) by omega, show i - 8 - 8 - 8 - 8 < 8 by omega, hff (i - 8 - 8 - 8 - 8) (by omega), show 32 + (i - 8 - 8 - 8 - 8) = i by omega]
          · by_cases h48 : i < 48
            · simp [h8, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 - 8 < 8) by omega, show i - 8 - 8 - 8 - 8 - 8 < 8 by omega, hff (i - 8 - 8 - 8 - 8 - 8) (by omega), show 40 + (i - 8 - 8 - 8 - 8 - 8) = i by omega]
            · by_cases h56 : i < 56
              · simp [h8, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 - 8 - 8 < 8) by omega, show i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega, hff (i - 8 - 8 - 8 - 8 - 8 - 8) (by omega), show 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]
              · simp [h8, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 - 8 - 8 - 8 < 8) by omega, show i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega, hff (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) (by omega), show 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]

/-- General Segment 0 64-bit LE readout under `TwoSegMemOk`. -/
theorem twoSegRodata_read64 {elfBytes : List (BitVec 8)} (L : TwoSegElfLayout elfBytes)
    {ctx : TwoSegLoadedCtx elfBytes L.seg0Len L.seg1Vaddr L.seg1MemSz}
    {bssAddr : Nat → BitVec 64} {m : Arm64.Memory}
    (hmem : TwoSegMemOk bssAddr L.seg1MemSz ctx.s0.mem m)
    {off v : Nat} (h : BytesAt elfBytes off (u64BytesLE v)) :
    m.read64 (rodataAddr off) = BitVec.ofNat 64 v ∧ m.canRead (rodataAddr off) 8 = true := by
  have hrb := twoSeg_seg0_bytesAt_mem L hmem h
  exact ⟨read64_of_u64BytesLE (by simpa [u64BytesLE, rodataAddr] using hrb.1),
         by simpa [u64BytesLE, rodataAddr] using hrb.2.1⟩

/-- Reading `"/dev/accel/accel0\0"` via `readCString` succeeds under `TwoSegMemOk`. -/
theorem twoSegRodata_readCString_devPath {elfBytes : List (BitVec 8)} (L : TwoSegElfLayout elfBytes)
    {ctx : TwoSegLoadedCtx elfBytes L.seg0Len L.seg1Vaddr L.seg1MemSz}
    {bssAddr : Nat → BitVec 64} {m : Arm64.Memory}
    (hmem : TwoSegMemOk bssAddr L.seg1MemSz ctx.s0.mem m)
    {devPathOff : Nat} (hDev : BytesAt elfBytes devPathOff (baBytes ABI_ANE_DEV_PATH.toUTF8 ++ [0#8])) :
    readCString m (rodataAddr devPathOff) = .ok ANE_DEV_PATH := by
  have hbytesEq : baBytes ABI_ANE_DEV_PATH.toUTF8 ++ [0#8] =
      ANE_DEV_PATH.toList.map (fun c => BitVec.ofNat 8 c.toNat) ++ [0#8] := by
    have h : ABI_ANE_DEV_PATH.toUTF8 = (ABI_ANE_DEV_PATH.toList).utf8Encode := by
      rw [String.toUTF8_eq_toByteArray, ← String.toByteArray_ofList, String.ofList_toList]
    rw [h]; unfold baBytes ABI_ANE_DEV_PATH ANE_DEV_PATH; decide
  have hrb := twoSeg_seg0_bytesAt_mem L hmem (hbytesEq ▸ hDev)
  have hpt : ∀ i (hi : i < (ANE_DEV_PATH.toList.map (fun c => BitVec.ofNat 8 c.toNat) ++ [0#8]).length),
      m.canRead (rodataAddr devPathOff + BitVec.ofNat 64 i) 1 = true ∧
      m.read8 (rodataAddr devPathOff + BitVec.ofNat 64 i) =
        (ANE_DEV_PATH.toList.map (fun c => BitVec.ofNat 8 c.toNat) ++ [0#8])[i]'hi := fun i hi => by
    let n := (ANE_DEV_PATH.toList.map (fun c => BitVec.ofNat 8 c.toNat) ++ [0#8]).length
    have hcr : m.canRead (rodataAddr devPathOff) (i + (1 + (n - i - 1))) = true := by
      have hlen : i + (1 + (n - i - 1)) = n := by omega
      rw [hlen]; exact hrb.2.1
    refine ⟨(canRead_split_add (canRead_split_add hcr).2).1, ?_⟩
    have hget := congrArg (fun l => l[i]?) hrb.1
    rw [List.getElem?_eq_getElem (by rw [readBytes_len]; exact hi), List.getElem?_eq_getElem hi,
      Option.some.injEq, readBytes_getElem _ _ _ i hi] at hget
    exact hget
  unfold readCString
  simpa [String.ofList_toList] using readCStringAux_of_bytes m (rodataAddr devPathOff)
    ANE_DEV_PATH.toList PATH_MAX [] (by decide) (by decide)
    (fun i hi => by
      have hp := hpt i (by simp; omega)
      exact ⟨hp.1, hp.2.trans (by rw [List.getElem_append_left (by simp; omega), List.getElem_map])⟩)
    (by
      have hp := hpt ANE_DEV_PATH.toList.length (by simp)
      exact ⟨hp.1, hp.2.trans (by rw [List.getElem_append_right (by simp)]; simp)⟩)

-- ============================================================================
-- 5. Post-`mmap` Memory Transitions (`mapBytesWithPerm`)
-- ============================================================================

/-- Core `mapBytesWithPerm` transition lemma for any `Perm` (`Perm.rw` for SHM, `Perm.ro` for weights):
    preserves `TwoSegMemOk`, establishes disjointness from Seg0 and `.bss`, preserves every already-mapped
    and frozen cell, leaves `.bss` bytes unchanged, initializes `[base, base + size)` with `bs`, and leaves
    `m.perm` unchanged outside `[base, base + size)`. -/
theorem twoSegMem_after_mmap_core {elfBytes : List (BitVec 8)} (L : TwoSegElfLayout elfBytes)
    {ctx : TwoSegLoadedCtx elfBytes L.seg0Len L.seg1Vaddr L.seg1MemSz}
    {bssAddr : Nat → BitVec 64} (hBss : ∀ off, bssAddr off = BitVec.ofNat 64 (L.seg1Vaddr + off))
    {m : Arm64.Memory} (hmem : TwoSegMemOk bssAddr L.seg1MemSz ctx.s0.mem m)
    {base : BitVec 64} {size : Nat} (perm : Perm) {bs : List (BitVec 8)}
    (hv : ValidMmapAddr16K m base size) (hbsLen : bs.length = size) :
    let m' := mapBytesWithPerm m base size perm bs
    TwoSegMemOk bssAddr L.seg1MemSz ctx.s0.mem m' ∧
    (base.toNat + size ≤ L.seg1Vaddr ∨ L.seg1Vaddr + L.seg1MemSz ≤ base.toNat) ∧
    (base.toNat + size ≤ SEG0_VADDR ∨ pageAlignUp (SEG0_VADDR + L.seg0Len) ≤ base.toNat) ∧
    (∀ a, (m.perm a).mapped = true → m'.cells a = m.cells a) ∧
    (∀ a, m.Frozen a → m'.cells a = m.cells a) ∧
    (∀ off < L.seg1MemSz, m'.read8 (bssAddr off) = m.read8 (bssAddr off)) ∧
    (∀ off (hoff : off < size), m'.cells (base + BitVec.ofNat 64 off) =
      some (some (perm, { lazyFree := false, anon := false }), bs[off]'(hbsLen.symm ▸ hoff))) ∧
    m'.readBytes base size = bs ∧
    (∀ a : BitVec 64, (a.toNat < base.toNat ∨ base.toNat + size ≤ a.toNat) → m'.perm a = m.perm a) := by
  have hLim := hv.2.2.2.2.1; have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hMax := L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hSeg0Len := twoSegSeg0Region_length L
  have hSeg0EndLe : pageAlignUp (SEG0_VADDR + L.seg0Len) ≤ L.seg1Vaddr := by
    rw [L.seg1Vaddr_eq]; exact alignUp_pageAlignUp_le _
  have hSeg0Ge := L.seg0Len_ge
  have hSeg0PageGe : SEG0_VADDR + L.seg0Len ≤ pageAlignUp (SEG0_VADDR + L.seg0Len) := by
    unfold pageAlignUp Obj.pageSize; omega
  have hSeg0Pos : 0 < pageAlignUp (SEG0_VADDR + L.seg0Len) - SEG0_VADDR := by omega
  have hSeg1Pos : 0 < L.seg1MemSz := by
    rw [L.seg1MemSz_eq]; exact alignUp_pos _ _ (Nat.lt_of_lt_of_le (by omega) (Nat.le_max_left 1 _))
  have hDisjBss : base.toNat + size ≤ L.seg1Vaddr ∨ L.seg1Vaddr + L.seg1MemSz ≤ base.toNat :=
    validMmap_disjoint_of_mapped_core hv hSeg1Pos (by omega)
      (fun off hoff => by rw [← hBss off, hmem.bssPerm off hoff]; simp)
  have hDisjSeg0 : base.toNat + size ≤ SEG0_VADDR ∨ pageAlignUp (SEG0_VADDR + L.seg0Len) ≤ base.toNat := by
    have h := validMmap_disjoint_of_mapped_core (start := SEG0_VADDR)
      (len := pageAlignUp (SEG0_VADDR + L.seg0Len) - SEG0_VADDR) hv hSeg0Pos (by omega)
      (fun off hoff => by
        have hc := twoSeg_seg0_cell L ctx (off := off) (by rw [hSeg0Len]; exact hoff)
        have hfp := (hmem.keepsFrozen _ hc.2.2.2).2.1
        rw [hfp, hc.2.1]; simp)
    have hAdd : SEG0_VADDR + (pageAlignUp (SEG0_VADDR + L.seg0Len) - SEG0_VADDR) =
        pageAlignUp (SEG0_VADDR + L.seg0Len) := by omega
    rwa [hAdd] at h
  have hPresMapped : ∀ a, (m.perm a).mapped = true →
      (mapBytesWithPerm m base size perm bs).cells a = m.cells a := by
    intro a hm; unfold mapBytesWithPerm; dsimp only []; rw [hm]; simp
  have hFrCells : ∀ a, m.Frozen a →
      (mapBytesWithPerm m base size perm bs).cells a = m.cells a := by
    intro a hfr; apply hPresMapped a
    unfold Mem.Frozen at hfr
    cases hp : m.perm a with
    | none => simp [hp] at hfr
    | some _ => simp
  have hNewCell : ∀ off (hoff : off < size),
      (mapBytesWithPerm m base size perm bs).cells (base + BitVec.ofNat 64 off) =
        some (some (perm, { lazyFree := false, anon := false }), bs[off]'(hbsLen.symm ▸ hoff)) := by
    intro off hoff
    have hNone := validMmap_perm_none_core hv hoff
    have hSub : ((base + BitVec.ofNat 64 off) - base).toNat = off := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    unfold mapBytesWithPerm; dsimp only []
    simp only [hSub, hoff, hNone, Option.mapped, decide_true]
    congr 1
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [hbsLen, hoff]), Option.getD_some]
    simp
  refine ⟨?_, hDisjBss, hDisjSeg0, hPresMapped, hFrCells, ?_, hNewCell, ?_, ?_⟩
  · refine ⟨keepsFrozen_trans hmem.keepsFrozen (fun a hfr => ?_), fun off hoff => ?_, fun off hoff => ?_⟩
    · have hc := hFrCells a hfr
      exact ⟨by unfold Mem.read8; rw [hc], by unfold Mem.perm; rw [hc], by unfold Mem.vmMeta; rw [hc]⟩
    · have hc := hPresMapped (bssAddr off) (by rw [hmem.bssPerm off hoff]; rfl)
      unfold Mem.perm; rw [hc]; exact hmem.bssPerm off hoff
    · have hc := hPresMapped (bssAddr off) (by rw [hmem.bssPerm off hoff]; rfl)
      unfold Mem.metaReadable; rw [hc]; exact hmem.bssMeta off hoff
  · intro off hoff
    have hc := hPresMapped (bssAddr off) (by rw [hmem.bssPerm off hoff]; rfl)
    unfold Mem.read8; rw [hc]
  · apply List.ext_getElem (by rw [readBytes_len, hbsLen])
    intro k hk1 hk2
    have hk : k < size := by rw [readBytes_len] at hk1; exact hk1
    rw [readBytes_getElem _ base size k hk]
    unfold Mem.read8; rw [hNewCell k hk]
  · intro a hout
    have hNotIn : ¬ ((a - base).toNat < size) := by
      rw [BitVec.toNat_sub]; omega
    unfold Mem.perm mapBytesWithPerm
    simp only [hNotIn, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- Specialized `Perm.rw` SHM `mmap` transition establishing `TwoSegShmMappedOk` (used by `Server` and `Spatial`). -/
theorem twoSegMem_after_mmap_shm {elfBytes : List (BitVec 8)} (L : TwoSegElfLayout elfBytes)
    {ctx : TwoSegLoadedCtx elfBytes L.seg0Len L.seg1Vaddr L.seg1MemSz}
    {bssAddr : Nat → BitVec 64} (hBss : ∀ off, bssAddr off = BitVec.ofNat 64 (L.seg1Vaddr + off))
    {m : Arm64.Memory} (hmem : TwoSegMemOk bssAddr L.seg1MemSz ctx.s0.mem m)
    {base : BitVec 64} {size : Nat} {bs : List (BitVec 8)}
    (hv : ValidMmapAddr16K m base size) (hbsLen : bs.length = size) :
    let m' := mapBytesWithPerm m base size Perm.rw bs
    TwoSegMemOk bssAddr L.seg1MemSz ctx.s0.mem m' ∧
    TwoSegShmMappedOk L.seg0Len L.seg1Vaddr L.seg1MemSz m' base size ∧
    (∀ a, m.Frozen a → m'.cells a = m.cells a) ∧
    (∀ off < L.seg1MemSz, m'.read8 (bssAddr off) = m.read8 (bssAddr off)) ∧
    m'.readBytes base size = bs := by
  rcases twoSegMem_after_mmap_core L hBss hmem Perm.rw hv hbsLen with
    ⟨hMem', hDisjBss, hDisjSeg0, _, hFrCells, hBssRead, hNewCell, hReadBytes, _⟩
  refine ⟨hMem', ⟨hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, fun off hoff => ?_, fun off hoff => ?_,
    hDisjBss, hDisjSeg0⟩, hFrCells, hBssRead, hReadBytes⟩
  · unfold Mem.perm; rw [hNewCell off hoff]
  · unfold Mem.metaReadable; rw [hNewCell off hoff]; rfl

end Vane.Proofs.Elf.Core.MemOk
