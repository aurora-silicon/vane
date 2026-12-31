module

import Vane.Proofs.Elf.Core.StartupComb
import Vane.Proofs.Elf.ServerStepComb
public import Vane.Proofs.Elf.Llm.Inv
import all Vane.Proofs.Elf.Llm.Inv
import Vane.Proofs.Elf.Llm.StartupShutdownLoadLoop
import Vane.Proofs.Elf.Llm.StartupShutdownSyscalls

public section

/-!
# Persistent LLM `VaneServer` Startup & Shutdown Proofs (`Vane.Proofs.Elf.LlmStartupShutdown`)

Top-level startup clauses: `llm_startup_ok` (healthy device) and `llm_startup_fault`
(`deviceFault` fail-closed), delegating the `mmap(fd=3)` block and `deviceFault` exit path to
`Vane.Proofs.Elf.Core.StartupComb`. Syscall steps, shutdown cleanup, phase 0, and the load loop
live in `Vane.Proofs.Elf.Llm.StartupShutdownSyscalls`, `Vane.Proofs.Elf.Llm.StartupShutdownLoad`,
and `Vane.Proofs.Elf.Llm.StartupShutdownLoadLoop`.
-/

namespace Vane.Proofs.Elf.LlmStartupShutdown

open AsmCore
open AsmCore.Process
open Arm64
open Vane.Spec
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Elf
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.Core.StartupComb
open Vane.Proofs.Elf.ServerLoader
open Vane.Proofs.Elf.ServerStepComb
open Vane.Proofs.Elf.LlmStepRules
open Vane.Proofs.Elf.LlmLayout
open Vane.Proofs.Elf.LlmLoader
open Vane.Proofs.Elf.LlmPlan
open Vane.Proofs.Elf.LlmHostPack
open Vane.Proofs.Elf.LlmInv

private theorem llmMmapShmFetches {m : Arm64.Memory} (hc : LlmCodeLoaded m) :
    ServerMmapShmFetches m 85 0x70#64 0x67c#64 := fun k hk => by
  match k with
  | 0|1|2|3|4|5|6|7|8|9|10 => exact hc.fetch_eq (by decide) rfl
  | _ + 11 => omega

private theorem llmErr3UnmappedFetches {m : Arm64.Memory} (hc : LlmCodeLoaded m) :
    ShutdownErr3UnmappedFetches m 509 24#5 := fun k hk => by
  match k with | 0|1|2|3|4|5|6|7 => exact hc.fetch_eq (by decide) rfl | _ + 8 => omega

-- ============================================================================
-- 6. Clauses (1) & (2): Load-Once Healthy Startup & Fail-Closed `deviceFault`
-- ============================================================================

/-- Phase 1b helper (`pcAt 85 → 96`): maps `fd 3` `SHM_SLOT` via the 2-window pigeonhole
    `exists_validMmapAddr16K_shm_after_weights` and establishes `LlmServerInv P (initLlmServerState spec)`. -/
private theorem llm_mmap_shm_run {spec buf srv} (P : CompiledLlmPlan spec buf srv)
    {ctx : LlmLoadedCtx P.L} {wBase : BitVec 64} {wt : ExternalWeightsState} {shm : ShmSlotState}
    {sM : VaneState} {trM : List VaneEffect}
    (hShmMatch : shmSlotMatchesLayout shm srv.shmSlotLayout)
    (hWtFd : wt.fd = 4#64) (hWtSz : wt.size = srv.bundleBytes.size)
    (hWtBytes : wt.bytes = byteArrayToBytes srv.bundleBytes)
    (hinvM : LlmPreShmInv P ctx sM trM P.L.bundle.numProgs wBase wt shm)
    (hpcM : sM.cpu.pc = pcAt 85) :
    VaneServerStepReachesTrace .h17
      (fun s tr =>
        LlmServerInv P (initLlmServerState spec) s tr ∧
        s.cpu.status = .Running ∧
        aneLoadCount tr = srv.numProgs ∧
        accelExecCount tr = 0 ∧
        s.cpu.os.stdoutBytes = [] ∧
        s.cpu.os.stderrBytes = [] ∧
        s.cpu.os.fs.stdinPos = 0)
      sM trM := by
  have hcfg14 := llmCfg_read64_at hinvM.memOk 14 (by decide)
  have hcfg14V : P.L.cfg_fields[14]'(P.L.cfg_fields_len ▸ (by decide : 14 < LLM_CFG_U64_COUNT)) =
      P.L.bundle.shmLayout.totalSize := by simp [P.L.cfg_fields_eq]
  rw [hcfg14V] at hcfg14
  have hShmMod : P.L.bundle.shmLayout.totalSize % ANE_PAGE_SIZE_16K = 0 :=
    (P.L.shmLayout_eq ▸ P.shmWf).2.2.2.2.2.2.2
  have hShmPos := P.hShmTotalPos
  have hShmLe : P.L.bundle.shmLayout.totalSize ≤ MAX_SHM_BYTES := P.hShmTotalLe
  have hShmMax : MAX_SHM_BYTES = 256 * 1024 * 1024 := rfl
  have hShmMatchL : shmSlotMatchesLayout shm P.L.bundle.shmLayout := P.L.shmLayout_eq ▸ hShmMatch
  have hCfgAddr : BitVec.ofNat 64 LLM_CFG_VADDR + 0x70#64 = BitVec.ofNat 64 (LLM_CFG_VADDR + 8 * 14) := by
    unfold LLM_CFG_VADDR SEG0_VADDR LLM_CFG_OFFSET; decide
  rcases hinvM.fd3 with ⟨d3, hd3, hkd3⟩
  refine serverMmapShm_core (target := .h17) (pcMmap := 85) (shmSize := P.L.bundle.shmLayout.totalSize)
    (cfgBase := BitVec.ofNat 64 LLM_CFG_VADDR) (cfgShmOff := 0x70#64) (offErr := 0x67c#64)
    (desc := d3) (shm := shm) hShmPos hShmMod (by omega) hinvM.running hpcM
    (llmMmapShmFetches hinvM.memOk.codeLoaded)
    (fun shmBase hValid => llmMmapShmFetches
      (llmMem_after_mmap_shm hinvM.memOk hinvM.wtMapped hValid hShmMatchL.2.2.2.2.2.2).1.codeLoaded)
    hinvM.x19 (hCfgAddr ▸ hcfg14) ⟨hd3, hkd3⟩ hinvM.shmEq hShmMatchL.1 hShmMatchL.2.2.2.2.1
    (by rw [hShmMatchL.2.1]; exact Nat.le_refl _)
    (exists_validMmapAddr16K_shm_after_weights ctx P.L.bundleSize_le hinvM.permOutW hShmPos hShmLe hShmMod) ?_
  intro sF shmBase hValidM hF_run hF_pc hF_mem hF_os hF_dev hF_x28 hF_reg
  obtain ⟨hMemAfter, hWtAfter, hShmAfter, _, hBssPres, _⟩ :=
    llmMem_after_mmap_shm hinvM.memOk hinvM.wtMapped hValidM hShmMatchL.2.2.2.2.2.2
  have hB := P.L.bssBounds
  have hTotLe := llmBss_total_le_seg1MemSz P.L
  have hSlotFdsLe : P.L.bundle.bss.slotFdsOff + P.L.bundle.numProgs * 8 ≤ P.L.seg1MemSz := by
    have h1 := hB.region_le_total .slotFds; dsimp only [LlmBssBounds.regionRange] at h1; omega
  have hReqLeSlotPos : P.L.bundle.bss.reqBufOff ≤ P.L.bundle.bss.slotPosOff := by
    have := hB.reqBuf_le_respBuf; have := hB.respBuf_le_seenSlots; have := hB.seenSlots_le_slotPos; omega
  have hReqLeKvBase : P.L.bundle.bss.reqBufOff ≤ P.L.bundle.bss.kvBaseOff := by
    have := hB.reqBuf_le_respBuf; have := hB.respBuf_le_seenSlots; have := hB.seenSlots_le_slotPos
    have := hB.slotPos_le_topKBuf; have := hB.topKBuf_le_xBufA; have := hB.xBufA_le_xBufB
    have := hB.xBufB_le_cosScratch; have := hB.cosScratch_le_sinScratch; have := hB.sinScratch_le_maskScratch
    have := hB.maskScratch_le_kvNewScratch; have := hB.kvNewScratch_le_prefillKv
    have := hB.prefillKv_le_lmOut; have := hB.lmOut_le_stageScratch; have := hB.stageScratch_le_kvBase; omega
  have hF_bssZero : ∀ off, P.L.bundle.bss.reqBufOff ≤ off → off < P.L.seg1MemSz →
      sF.cpu.mem.read8 (llmBssAddr P.L off) = 0#8 := fun off ho1 ho2 => by
    rw [hF_mem]; exact (hBssPres off ho2).trans (hinvM.bssAboveReqZero off ho1 ho2)
  have hF_exec : LlmExecInv P ctx (initLlmServerState spec) sF P.L.bundle.numProgs wBase shmBase := {
    running := hF_run, memOk := hF_mem ▸ hMemAfter, wtMapped := hF_mem ▸ hWtAfter
    wtState := ⟨{ wt with mappedBase := some wBase, mappedLen := srv.bundleBytes.size },
      by rw [hF_dev]; exact hinvM.wtEq, hWtFd, hWtSz, hWtBytes, rfl, rfl⟩
    shmMapped := hF_mem ▸ hShmAfter
    shmState := ⟨{ shm with mappedBase := some shmBase, mappedLen := P.L.bundle.shmLayout.totalSize },
      by rw [hF_dev]; rfl, hShmMatchL.1, hShmMatchL.2.1, hShmMatchL.2.2.1, hShmMatchL.2.2.2.1,
      rfl, rfl, hShmMatchL.2.2.2.2.2.2⟩
    loadedLe := Nat.le_refl _
    x19_eq := by rw [hF_reg 19#5 (by simp), hinvM.x19]
    x20_eq := by rw [hF_reg 20#5 (by simp), hinvM.x20]
    x21_eq := by rw [hF_reg 21#5 (by simp), hinvM.x21]
    x22_eq := by rw [hF_reg 22#5 (by simp), hinvM.x22]
    x23_eq := by rw [hF_reg 23#5 (by simp), hinvM.x23]
    x28_eq := hF_x28
    stdioClosed0 := hF_os ▸ hinvM.stdioClosed0, stdinQueueNil := hF_os ▸ hinvM.stdinQueueNil
    fd0 := hF_os ▸ hinvM.fd0, fd1 := hF_os ▸ hinvM.fd1, fd3 := hF_os ▸ hinvM.fd3, fd4 := hF_os ▸ hinvM.fd4
    aneOpen := fun j hj => by rw [hF_os]; exact hinvM.aneOpen j hj
    fdsFree := fun n h1 h2 => by rw [hF_os]; exact hinvM.fdsFree n h1 h2
    slotFdsMem := fun j hj => by
      have hr64 : sF.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * j)) =
          sM.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * j)) := by
        apply read64_eq_of_read8; intro b hb
        rw [llmBssAddr_add, hF_mem]; exact hBssPres _ (by omega)
      rw [hr64]; exact hinvM.slotFdsMem j hj
    aneSlots := by rw [hF_dev]; exact hinvM.aneSlots
    dmabufsNone := by rw [hF_dev]; exact hinvM.dmabufsNone
    fencesNone := by rw [hF_dev]; exact hinvM.fencesNone
    deviceFaultNone := by rw [hF_dev]; exact hinvM.deviceFaultNone
    loadsTotalEq := by rw [hF_dev]; exact hinvM.loadsTotalEq
    slotsSize := by simp [initLlmServerState]
    slotsMatch := fun slotIdx hs => by
      have hSlotPosEnd : P.L.bundle.bss.slotPosOff + 8 * slotIdx + 8 ≤ P.L.seg1MemSz := by
        have h1 := hB.region_le_total .slotPos; have h2 := hB.slotPos_ge
        dsimp only [LlmBssBounds.regionRange] at h1; omega
      have hPos0 : sF.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * slotIdx)) = 0#64 := by
        unfold Mem.read64
        have h8 : ∀ k < 8, sF.cpu.mem.read8 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * slotIdx) + BitVec.ofNat 64 k) = 0#8 :=
          fun k hk => by rw [llmBssAddr_add]; exact hF_bssZero _ (by omega) (by omega)
        rw [h8 0 (by omega), h8 1 (by omega), h8 2 (by omega), h8 3 (by omega),
            h8 4 (by omega), h8 5 (by omega), h8 6 (by omega), h8 7 (by omega)]; rfl
      have hKv0 : ∀ off < P.L.bundle.bss.kvSlotStride,
          sF.cpu.mem.read8 (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride + off)) = 0#8 := by
        intro off hoff
        have hIn := hB.kvSlot_in_bounds hs
        exact hF_bssZero _ (by omega) (by omega)
      have hInit := llmSlotMatchesMem_init P hs hPos0 hKv0
      simpa [initLlmServerState] using hInit
  }
  apply srv_reaches_refl
  refine ⟨⟨ctx, wBase, shmBase, hF_exec, hF_pc, hinvM.openCnt, hinvM.closeCnt,
      fun fd hf => by rw [hF_dev]; exact hinvM.slotsNoneOut fd hf⟩,
    hF_exec.running, by rw [P.L.numProgs_eq]; exact hinvM.loadCnt, hinvM.execCnt,
    by unfold LinuxOsState.stdoutBytes; rw [hF_os, hinvM.traceNil]; rfl,
    by unfold LinuxOsState.stderrBytes; rw [hF_os, hinvM.traceNil]; rfl,
    by rw [hF_os, hinvM.stdinPos0]⟩

/-- **Clause (1)**: Load-once startup on healthy device (`pcAt 0 → 96`): maps `fd 4` weights once,
    opens and loads all `numProgs` ANE programs once, maps `fd 3` `SHM_SLOT` via the 2-window
    pigeonhole `exists_validMmapAddr16K_shm_after_weights`, and enters `LlmServerInv P (initLlmServerState spec)`. -/
theorem llm_startup_ok {spec buf srv} (P : CompiledLlmPlan spec buf srv)
    {img : ElfImage} {inputs : ProcessInputs} {srvInit : VaneServerInit}
    {shm : ShmSlotState} {wt : ExternalWeightsState}
    (hParse : Arm64.Process.ElfImage.parse srv.elfBytes = .ok img)
    (hVal : inputs.Valid)
    (hShm : srvInit.shm = some shm)
    (hShmMatch : shmSlotMatchesLayout shm srv.shmSlotLayout)
    (hWt : srvInit.weights = some wt)
    (hWtFd : wt.fd = 4#64)
    (hWtSz : wt.size = srv.bundleBytes.size)
    (hWtBytes : wt.bytes = byteArrayToBytes srv.bundleBytes)
    (hWtUnmapped : wt.mappedBase = none)
    (hHealthy : srvInit.deviceFault = none) :
    ∃ s0, initVaneServerState img inputs srvInit = .ok s0 ∧
      VaneServerStepReachesTrace .h17
        (fun s tr =>
          LlmServerInv P (initLlmServerState spec) s tr ∧
          s.cpu.status = .Running ∧
          aneLoadCount tr = srv.numProgs ∧
          accelExecCount tr = 0 ∧
          s.cpu.os.stdoutBytes = [] ∧
          s.cpu.os.stderrBytes = [] ∧
          s.cpu.os.fs.stdinPos = 0)
        s0 [] := by
  obtain ⟨s0, ctx, hInit, hpc0, hrun0, hmem0Eq, htr0, _, _, hpos0, hsc0, hsq0, _,
    hfd0, hfd1, hfd3, hfd4, hfree0, hslots0, hdm0, hfn0, hshm0, hwt0, hflt0, hld0, _⟩ :=
    initVaneServerState_llm_valid P.L hParse hVal hShm hShmMatch hWt hWtFd
  refine ⟨s0, hInit, ?_⟩
  refine llm_startup_open_run (P := P) (ctx := ctx) hrun0 hpc0 hmem0Eq
    (by rcases hfd4 with ⟨d4, h1, h2, _⟩; exact ⟨d4, h1, h2⟩)
    hwt0 hWtFd hWtSz hWtBytes hWtUnmapped ?_
  intro s1 wBase hrun1 hpc1 hmem1 hwt1 hperm1 hbss1 hos1 hdev1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx28
  have hPre0 : LlmPreShmInv P ctx s1 [] 0 wBase wt shm := {
    running := hrun1, memOk := hmem1, wtMapped := hwt1, permOutW := hperm1
    loadedLe := Nat.zero_le _
    x19 := hx19, x20 := hx20, x21 := hx21, x22 := hx22, x23 := hx23, x24 := hx24
    x25 := by simpa using hx25, x28 := hx28
    traceNil := hos1 ▸ htr0, stdinPos0 := hos1 ▸ hpos0
    stdioClosed0 := hos1 ▸ hsc0, stdinQueueNil := hos1 ▸ hsq0
    fd0 := hos1 ▸ hfd0, fd1 := hos1 ▸ hfd1
    fd3 := by rcases (hos1 ▸ hfd3) with ⟨d3, h1, h2, _⟩; exact ⟨d3, h1, h2⟩
    fd4 := by rcases (hos1 ▸ hfd4) with ⟨d4, h1, h2, _⟩; exact ⟨d4, h1, h2⟩
    aneOpen := fun _ hj => by omega
    fdsFree := fun n h1 h2 => hos1 ▸ hfree0 n h1 h2
    slotFdsMem := fun _ hj => by omega
    bssAboveReqZero := fun off _ hhi => hbss1 off hhi
    aneSlots := fun _ hj => by omega
    slotsNoneOut := fun fd _ => by rw [hdev1]; exact congrFun hslots0 fd
    dmabufsNone := by rw [hdev1]; exact hdm0
    fencesNone := by rw [hdev1]; exact hfn0
    shmEq := by rw [hdev1]; exact hshm0
    wtEq := by rw [hdev1]; rfl
    deviceFaultNone := by rw [hdev1]; change s0.dev.ane.deviceFault = none; rw [hflt0, hHealthy]
    loadsTotalEq := by rw [hdev1]; exact hld0
    openCnt := rfl, loadCnt := rfl, closeCnt := rfl, execCnt := rfl
  }
  refine llm_load_loop_run P.L.bundle.numProgs (loaded := 0) (by omega) hpc1 hPre0 ?_
  intro sM trM hinvM hpcM
  exact llm_mmap_shm_run P hShmMatch hWtFd hWtSz hWtBytes hinvM hpcM

/-- **Clause (2)**: Fail-closed startup on `deviceFault = some err` (`1 ≤ err ≤ 4095`):
    `mmap(fd 4)` succeeds, then `openat("/dev/accel/accel0")` fails on slot 0 with `-err`,
    branches to `shutdown_err_3`, skips `munmap` (`x28 = 0`, NEVER unmapping `weightsBase`),
    skips `close_loop` (`x21 = 0`), and exits cleanly with `exitCode = 3`. -/
theorem llm_startup_fault {spec buf srv} (P : CompiledLlmPlan spec buf srv)
    {img : ElfImage} {inputs : ProcessInputs} {srvInit : VaneServerInit}
    {shm : ShmSlotState} {wt : ExternalWeightsState}
    (hParse : Arm64.Process.ElfImage.parse srv.elfBytes = .ok img)
    (hVal : inputs.Valid)
    (hShm : srvInit.shm = some shm)
    (hShmMatch : shmSlotMatchesLayout shm srv.shmSlotLayout)
    (hWt : srvInit.weights = some wt)
    (hWtFd : wt.fd = 4#64)
    (hWtSz : wt.size = srv.bundleBytes.size)
    (hWtBytes : wt.bytes = byteArrayToBytes srv.bundleBytes)
    (hWtUnmapped : wt.mappedBase = none)
    (hFault : ∃ err, srvInit.deviceFault = some err ∧ 1 ≤ err.toNat ∧ err.toNat ≤ LINUX_MAX_ERRNO) :
    ∃ s0, initVaneServerState img inputs srvInit = .ok s0 ∧
      ProcessRunsTo (vaneServerMachine .h17) () s0
        (post := fun out =>
          out.exitCode ≠ 0#64 ∧ out.signal = none ∧ out.stdout = [] ∧ out.stderr = [])
        (tracePost := fun _ tr =>
          accelExecCount tr = 0 ∧ aneOpenCount tr = aneCloseCount tr) := by
  rcases hFault with ⟨err, hErrEq, hErrLo, hErrHi⟩
  obtain ⟨s0, ctx, hInit, hpc0, hrun0, hmem0Eq, htr0, _, _, _, _, _, _, _, _, _, hfd4, _, _, _, _, _, hwt0, hflt0, _, _⟩ :=
    initVaneServerState_llm_valid P.L hParse hVal hShm hShmMatch hWt hWtFd
  refine ⟨s0, hInit, srv_processRunsTo_of_reaches ?_⟩
  have hProgsPos : 0 < P.L.bundle.numProgs := P.L.numProgs_eq ▸ P.L.numProgs_pos
  have hProgsLe : P.L.bundle.numProgs ≤ LLM_MAX_PROGRAM_SLOTS := P.L.numProgs_eq ▸ P.L.numProgs_le
  have hMaxSlotsV : LLM_MAX_PROGRAM_SLOTS = 1019 := rfl
  have hMaxErr : LINUX_MAX_ERRNO = 4095 := rfl
  refine llm_startup_open_run (P := P) (ctx := ctx) hrun0 hpc0 hmem0Eq
    (by rcases hfd4 with ⟨d4, h1, h2, _⟩; exact ⟨d4, h1, h2⟩)
    hwt0 hWtFd hWtSz hWtBytes hWtUnmapped ?_
  intro s1 wBase hrun1 hpc1 hmem1 _ _ _ hos1 hdev1 hx19 _ hx21 _ _ hx24 _ hx28
  have hcfg0 := llmCfg_read64_at hmem1 0 (by decide)
  have hcfg0V : P.L.cfg_fields[0]'(P.L.cfg_fields_len ▸ (by decide : 0 < LLM_CFG_U64_COUNT)) =
      SEG0_VADDR + P.L.devPathOff := by simp [P.L.cfg_fields_eq]
  rw [hcfg0V] at hcfg0
  exact serverStartupFault_core (target := .h17) (pcLoop := 20) (pcErr3 := 509)
    (numSlots := P.L.bundle.numProgs) (fdReg := 26#5) (exitReg := 24#5)
    (offExit := 0x100#64) (offErr := 0x77c#64)
    (cfgBase := BitVec.ofNat 64 LLM_CFG_VADDR) (devPathAddr := llmRodataAddr P.L.devPathOff) (err := err)
    (by decide) hProgsPos (by omega) hErrLo (by omega) hrun1 hpc1
    (llmOpenAneFetches hmem1.codeLoaded) (llmErr3UnmappedFetches hmem1.codeLoaded) (by unfold pcAt; decide)
    hx19 hx21 hx24 hx28 (hos1 ▸ htr0) (by simpa [llmRodataAddr] using hcfg0)
    (llmRodata_readCString_devPath hmem1)
    (by rw [hdev1]; change s0.dev.ane.deviceFault = some err; rw [hflt0, hErrEq])

end Vane.Proofs.Elf.LlmStartupShutdown
