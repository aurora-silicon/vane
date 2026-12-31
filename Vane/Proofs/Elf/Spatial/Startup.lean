module

public import Vane.Proofs.Elf.Spatial.Inv
import Vane.Proofs.Elf.Spatial.Load
import Vane.Proofs.Elf.Spatial.Io
import Vane.Proofs.Elf.Spatial.PayloadIo
import Vane.Proofs.Elf.Core.StartupComb
import Vane.Proofs.Elf.ServerStepComb
import all Vane.Proofs.Elf.Spatial.Decode
import all Vane.Proofs.Elf.Spatial.Inv

public section

/-!
# Spatially Tiled `VaneServer` Startup & Shutdown Proofs (`Vane.Proofs.Elf.SpatialServerStartup`)

Proves Clauses (1), (2), (4), and (5) for the spatially tiled server, delegating `mmap(fd=3)`,
`deviceFault`, mapped cleanup, and ONNX EOF/truncated-frame shutdown framing to
`Vane.Proofs.Elf.Core.StartupComb`.
-/

namespace Vane.Proofs.Elf.SpatialServerStartup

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
open Vane.Proofs.Elf.ServerStepComb
open Vane.Proofs.Elf.ServerLoader
open Vane.Proofs.Elf.SpatialServerDecode
open Vane.Proofs.Elf.SpatialServerLayout
open Vane.Proofs.Elf.SpatialServerLoader
open Vane.Proofs.Elf.SpatialServerInv
open Vane.Proofs.Elf.SpatialServerLoad
open Vane.Proofs.Elf.SpatialServerIo
open Vane.Proofs.Elf.SpatialServerPayloadIo

private theorem spMmapShmFetches {m : Arm64.Memory} (hc : SpCodeLoaded m) :
    ServerMmapShmFetches m 45 0x90#64 0x2e4#64 := fun k hk => by
  match k with | 0|1|2|3|4|5|6|7|8|9|10 => exact hc.fetch _ (by decide) | _ + 11 => omega

private theorem spErr3UnmappedFetches {m : Arm64.Memory} (hc : SpCodeLoaded m) :
    ShutdownErr3UnmappedFetches m 239 22#5 := fun k hk => by
  match k with | 0|1|2|3|4|5|6|7 => exact hc.fetch _ (by decide) | _ + 8 => omega

private theorem spOnnxShutdownFetches {m : Arm64.Memory} (hc : SpCodeLoaded m) :
    OnnxShutdownFetches m 56 78 235 0x20c#64 := fun k hk => by
  match k with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14 => exact hc.fetch _ (by decide) | _ + 15 => omega

-- ============================================================================
-- 1. Clauses (1) & (2): Load-Once Healthy Startup & Fail-Closed `deviceFault`
-- ============================================================================

/-- **Clause (1)**: Load-once startup on healthy device (`pcAt 0 → 56`). -/
theorem sp_startup_ok {target : TaskStream.Target} {chain vt buf srv}
    (P : SpatialServerPlan chain vt buf srv) (hTarget : vt.tiled.target = target)
    {img : ElfImage} {inputs : ProcessInputs} {srvInit : VaneServerInit} {shm : ShmSlotState}
    (hParse : Arm64.Process.ElfImage.parse srv.elfBytes = .ok img)
    (hVal : inputs.Valid) (hWt : srvInit.weights = none)
    (hShm : srvInit.shm = some shm) (hShmMatch : shmSlotMatchesLayout shm srv.shmSlotLayout)
    (hHealthy : srvInit.deviceFault = none) :
    ∃ s0, initVaneServerState img inputs srvInit = .ok s0 ∧
      VaneServerStepReachesTrace target
        (fun s tr =>
          SpatialServerInv P () s tr ∧ s.cpu.status = .Running ∧
          aneLoadCount tr = P.L.numSlots ∧ accelExecCount tr = 0 ∧
          s.cpu.os.stdoutBytes = [] ∧ s.cpu.os.stderrBytes = [] ∧ s.cpu.os.fs.stdinPos = 0)
        s0 [] := by
  obtain ⟨s0, ctx, hInit, hpc0, hrun0, hmem0Eq, htr0, _, _, hpos0, hsc0, hsq0, _,
    hfd0, hfd1, hfd3, hfree0, hslots0, hdm0, hfn0, hshm0, hwt0, hflt0, hld0, _⟩ :=
    initVaneServerState_spatial_valid P hParse hVal hWt hShm hShmMatch
  refine ⟨s0, hInit, ?_⟩
  have hmem0 : SpatialMemOk P ctx s0.cpu.mem := hmem0Eq ▸ spatialMemOk_init ctx
  refine sp_startup_open_run hrun0 hpc0 hmem0 ?_
  intro s1 hrun1 hpc1 hmem1 hos1 hdev1 hx19 hx20 hx21 hx23 hx24 hx25 hx26 hx28
  refine sp_load_loop_run hTarget P.L.numSlots (loaded := 0) (by omega) hpc1 {
    running := hrun1, memOk := hmem1 ▸ hmem0, permEq := fun a => by rw [hmem1, hmem0Eq], loadedLe := Nat.zero_le _
    x19 := hx19, x20 := hx20, x21 := hx21, x23 := hx23, x24 := hx24, x25 := hx25, x26 := by simpa using hx26, x28 := hx28
    traceNil := hos1 ▸ htr0, stdinPos0 := hos1 ▸ hpos0, stdioClosed0 := hos1 ▸ hsc0, stdinQueueNil := hos1 ▸ hsq0
    fd0 := hos1 ▸ hfd0, fd1 := hos1 ▸ hfd1, fd3 := hos1 ▸ hfd3, aneOpen := fun _ hj => by omega
    fdsFree := fun n h1 h2 => hos1 ▸ hfree0 n h1 h2, slotFdsMem := fun _ hj => by omega
    aneSlots := fun _ hj => by omega, slotsNoneOut := fun fd _ => by rw [hdev1, hslots0]
    dmabufsNone := by rw [hdev1, hdm0], fencesNone := by rw [hdev1, hfn0]
    shmEq := by rw [hdev1, hshm0], weightsNone := by rw [hdev1, hwt0]
    deviceFaultNone := by rw [hdev1, hflt0, hHealthy], loadsTotalEq := by rw [hdev1, hld0]
    openCnt := rfl, loadCnt := rfl, closeCnt := rfl, execCnt := rfl } ?_
  intro sM trM hinvM hpcM
  have hShmMod := P.L.shmLayout_wf.2.2.2.2.2.2.2; have hShmPos := P.L.shmTotalSize_pos
  have hShmLe := P.L.shmTotalSize_le; have hShmMax : SPATIAL_MAX_SHM_BYTES = 256 * 1024 * 1024 := rfl
  have hShmMatchL : shmSlotMatchesLayout shm P.L.shmLayout := P.L.shmLayout_eq ▸ hShmMatch
  have hCfgAddr : BitVec.ofNat 64 CFG_VADDR + 0x90#64 = BitVec.ofNat 64 (CFG_VADDR + 8 * 18) := by unfold CFG_VADDR; decide
  rcases hinvM.fd3 with ⟨d3, hd3, hkd3⟩
  refine serverMmapShm_core (pcMmap := 45) (shmSize := P.L.shmLayout.totalSize)
    (cfgBase := BitVec.ofNat 64 CFG_VADDR) (cfgShmOff := 0x90#64) (offErr := 0x2e4#64)
    (desc := d3) (shm := shm) hShmPos hShmMod (by omega) hinvM.running hpcM (spMmapShmFetches hinvM.memOk.codeLoaded)
    (fun shmBase hValid => spMmapShmFetches (spatialMem_after_mmap_shm hinvM.memOk hValid hShmMatchL.2.2.2.2.2.2).1.codeLoaded)
    hinvM.x19 (hCfgAddr ▸ spCfg_read64_at hinvM.memOk 18 P.L.shmLayout.totalSize)
    ⟨hd3, hkd3⟩ hinvM.shmEq hShmMatchL.1 hShmMatchL.2.2.2.2.1 (by rw [hShmMatchL.2.1]; exact Nat.le_refl _)
    ⟨BitVec.ofNat 64 MAX_USER_END, exists_validMmapAddr16K_spatial ctx hinvM.permEq hShmPos hShmLe hShmMod⟩ ?_
  intro sF shmBase hValidM hF_run hF_pc hF_mem hF_os hF_dev hF_x28 hF_reg
  obtain ⟨hMemAfter, hShmAfter, _, hBssPres, _⟩ := spatialMem_after_mmap_shm hinvM.memOk hValidM hShmMatchL.2.2.2.2.2.2
  have hB := spBss_bounds P
  have hF_exec : SpatialExecInv P ctx sF P.L.numSlots shmBase := {
    running := hF_run, memOk := hF_mem ▸ hMemAfter, shmMapped := hF_mem ▸ hShmAfter
    shmState := ⟨{ shm with mappedBase := some shmBase, mappedLen := P.L.shmLayout.totalSize },
      by rw [hF_dev]; rfl, hShmMatchL.1, hShmMatchL.2.1, hShmMatchL.2.2.1, hShmMatchL.2.2.2.1, rfl, rfl, hShmMatchL.2.2.2.2.2.2⟩
    loadedLe := Nat.le_refl _
    x19_eq := by rw [hF_reg 19#5 (by simp), hinvM.x19]
    x20_eq := by rw [hF_reg 20#5 (by simp), hinvM.x20]
    x21_eq := by rw [hF_reg 21#5 (by simp), hinvM.x21]
    x23_eq := by rw [hF_reg 23#5 (by simp), hinvM.x23]
    x24_eq := by rw [hF_reg 24#5 (by simp), hinvM.x24]
    x25_eq := by rw [hF_reg 25#5 (by simp), hinvM.x25]
    x28_eq := hF_x28, stdioClosed0 := hF_os ▸ hinvM.stdioClosed0, stdinQueueNil := hF_os ▸ hinvM.stdinQueueNil
    fd0 := hF_os ▸ hinvM.fd0, fd1 := hF_os ▸ hinvM.fd1, fd3 := hF_os ▸ hinvM.fd3
    aneOpen := fun j hj => by rw [hF_os]; exact hinvM.aneOpen j hj
    fdsFree := fun n h1 h2 => by rw [hF_os]; exact hinvM.fdsFree n h1 h2
    slotFdsMem := fun j hj => (read64_eq_of_read8 fun b hb => by rw [spBssAddr_add, hF_mem]; exact hBssPres _ (by omega)).trans (hinvM.slotFdsMem j hj)
    aneSlots := by rw [hF_dev]; exact hinvM.aneSlots, dmabufsNone := by rw [hF_dev]; exact hinvM.dmabufsNone
    fencesNone := by rw [hF_dev]; exact hinvM.fencesNone, weightsNone := by rw [hF_dev]; exact hinvM.weightsNone
    deviceFaultNone := by rw [hF_dev]; exact hinvM.deviceFaultNone, loadsTotalEq := by rw [hF_dev]; exact hinvM.loadsTotalEq }
  apply srv_reaches_refl
  exact ⟨⟨ctx, shmBase, hF_exec, hF_pc, hinvM.openCnt, hinvM.closeCnt, fun fd hf => by rw [hF_dev]; exact hinvM.slotsNoneOut fd hf⟩,
    hF_exec.running, hinvM.loadCnt, hinvM.execCnt,
    by unfold LinuxOsState.stdoutBytes; rw [hF_os, hinvM.traceNil]; rfl,
    by unfold LinuxOsState.stderrBytes; rw [hF_os, hinvM.traceNil]; rfl, by rw [hF_os, hinvM.stdinPos0]⟩

/-- **Clause (2)**: Fail-closed startup on `deviceFault = some err` (`1 ≤ err ≤ 4095`). -/
theorem sp_startup_fault {target : TaskStream.Target} {chain vt buf srv}
    (P : SpatialServerPlan chain vt buf srv)
    {img : ElfImage} {inputs : ProcessInputs} {srvInit : VaneServerInit} {shm : ShmSlotState}
    (hParse : Arm64.Process.ElfImage.parse srv.elfBytes = .ok img)
    (hVal : inputs.Valid) (hWt : srvInit.weights = none)
    (hShm : srvInit.shm = some shm) (hShmMatch : shmSlotMatchesLayout shm srv.shmSlotLayout)
    (hFault : ∃ err, srvInit.deviceFault = some err ∧ 1 ≤ err.toNat ∧ err.toNat ≤ LINUX_MAX_ERRNO) :
    ∃ s0, initVaneServerState img inputs srvInit = .ok s0 ∧
      ProcessRunsTo (vaneServerMachine target) () s0
        (post := fun out => out.exitCode ≠ 0#64 ∧ out.signal = none ∧ out.stdout = [] ∧ out.stderr = [])
        (tracePost := fun _ tr => accelExecCount tr = 0 ∧ aneOpenCount tr = aneCloseCount tr) := by
  rcases hFault with ⟨err, hErrEq, hErrLo, hErrHi⟩
  obtain ⟨s0, ctx, hInit, hpc0, hrun0, hmem0Eq, htr0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hflt0, _, _⟩ :=
    initVaneServerState_spatial_valid P hParse hVal hWt hShm hShmMatch
  refine ⟨s0, hInit, srv_processRunsTo_of_reaches ?_⟩
  have hmem0 : SpatialMemOk P ctx s0.cpu.mem := hmem0Eq ▸ spatialMemOk_init ctx
  have hSlotsPos := P.L.numSlots_pos; have hSlotsLe := P.L.numSlots_le; unfold SPATIAL_MAX_SERVER_SLOTS at hSlotsLe
  have hMaxErr : LINUX_MAX_ERRNO = 4095 := rfl
  refine sp_startup_open_run hrun0 hpc0 hmem0 ?_
  intro s1 hrun1 hpc1 hmem1 hos1 hdev1 hx19 _ hx21 _ hx24 _ _ hx28
  have hmem1Ok : SpatialMemOk P ctx s1.cpu.mem := hmem1 ▸ hmem0
  exact serverStartupFault_core (pcLoop := 9) (pcErr3 := 239) (numSlots := P.L.numSlots)
    (fdReg := 10#5) (exitReg := 22#5) (offExit := 0x8c#64) (offErr := 0x370#64)
    (cfgBase := BitVec.ofNat 64 CFG_VADDR) (devPathAddr := rodataAddr P.L.devPathOff) (err := err)
    (by decide) hSlotsPos (by omega) hErrLo (by omega) hrun1 hpc1
    (spOpenAneFetches hmem1Ok.codeLoaded) (spErr3UnmappedFetches hmem1Ok.codeLoaded) (by unfold pcAt; decide)
    hx19 hx21 hx24 hx28 (hos1 ▸ htr0)
    (by simpa [rodataAddr] using spCfg_read64_at hmem1Ok 0 (SEG0_VADDR + P.L.devPathOff))
    (spRodata_readCString_devPath hmem1Ok) (by rw [hdev1, hflt0, hErrEq])

-- ============================================================================
-- 2. Shared Mapped Cleanup (`Core.StartupComb`) & Clauses (4) & (5)
-- ============================================================================

private theorem sp_cleanup_mapped_run {target : TaskStream.Target} {chain vt buf srv}
    {P : SpatialServerPlan chain vt buf srv} {ctx : SpatialLoadedCtx P}
    {shmBase exitCode : BitVec 64} {s : VaneState} {tr : List VaneEffect}
    {osBefore : AsmCore.LinuxOsState} {trBefore : List VaneEffect}
    (hCodeMask : (exitCode &&& 0xff#64) = exitCode)
    (hInv : SpatialExecInv P ctx s P.L.numSlots shmBase) (hPc : s.cpu.pc = pcAt 240)
    (hX22 : s.cpu.readReg64 Reg.x22 = exitCode)
    (hOpenCnt : aneOpenCount tr = P.L.numSlots) (hCloseCnt : aneCloseCount tr = 0)
    (hSlotsOut : ∀ fd, (∀ j < P.L.numSlots, fd ≠ BitVec.ofNat 64 (4 + j)) → s.dev.ane.slots fd = none)
    (hTrEq : tr = trBefore)
    (hOsDelta : ∃ ev, s.cpu.os.trace = osBefore.trace ++ ev ∧ stdoutBytesOfTrace ev = [] ∧ stderrBytesOfTrace ev = []) :
    VaneServerStepReachesTrace target (ShutdownPost target osBefore trBefore exitCode) s tr := by
  have hBaseNe0 : shmBase ≠ 0#64 := fun heq => by
    have hMin := hInv.shmMapped.minAddr; have : MMAP_MIN_ADDR_16K = 65536 := rfl
    have := congrArg BitVec.toNat heq; simp at this; omega
  have hB := spBss_bounds P; have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hSlotsLe := P.L.numSlots_le; unfold SPATIAL_MAX_SERVER_SLOTS at hSlotsLe
  have hcfg18 := spCfg_read64_at hInv.memOk 18 P.L.shmLayout.totalSize
  have hCfgAddr : BitVec.ofNat 64 CFG_VADDR + 0x90#64 = BitVec.ofNat 64 (CFG_VADDR + 8 * 18) := by unfold CFG_VADDR; decide
  rcases hInv.shmState with ⟨shm, hshm, _, _, _, _, hmBase, hmLen, hblen⟩
  rcases hInv.shmMapped with ⟨_, _, hShmEnd, _, _, hDisj, _⟩
  refine serverCleanupMapped_core (MemOk := SpatialMemOk P ctx) (pcClean := 240) (fdBase := 4)
    (numSlots := P.L.numSlots) (shmSize := P.L.shmLayout.totalSize) (seg1Vaddr := P.L.seg1Vaddr)
    (slotFdsOff := P.L.slotFdsBssOff) (exitReg := 22#5) (cfgBase := BitVec.ofNat 64 CFG_VADDR) (cfgOff := 0x90#64)
    (shmBase := shmBase) (exitCode := exitCode) (osBefore := osBefore) (trBefore := trBefore)
    (by decide) hCodeMask hBaseNe0 (by omega) (by omega) hShmEnd (by rcases hDisj with hL | hR <;> omega)
    hInv.running hPc hInv.memOk
    (fun m hm => show CleanupMappedFetches m 240 0x90#64 22#5 from fun k hk => by match k with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15 => exact hm.codeLoaded.fetch _ (by decide) | _ + 16 => omega)
    (fun m hm k hk => by rw [show BitVec.ofNat 64 (P.L.seg1Vaddr + P.L.slotFdsBssOff) + BitVec.ofNat 64 (8 * k) = spBssAddr P.L (P.L.slotFdsBssOff + 8 * k) by unfold spBssAddr; rw [bv64_add_ofNat, Nat.add_assoc]]; exact hm.canRead_bss (by omega))
    hInv.x19_eq hInv.x20_eq hInv.x21_eq hInv.x28_eq hX22 (hCfgAddr ▸ hcfg18.2) (hCfgAddr ▸ hcfg18.1)
    (fun _ => by rw [hInv.dmabufsNone]) (fun _ => by rw [hInv.fencesNone])
    hOpenCnt hCloseCnt hSlotsOut hTrEq hOsDelta hInv.slotFdsMem hInv.aneOpen ?_
  intro done sPreU hUrun hUpc hUmem hUos hUdev hUx0 hUx1 hUx8 hUreg hNextU
  refine step_sp_munmap_shm (idx := 244) (shm := shm) (shmBase := shmBase) (shmSize := P.L.shmLayout.totalSize)
    hUrun hUpc (hUpc ▸ (hUmem ▸ hInv.memOk).codeLoaded.fetch 244 (by decide))
    (hUmem ▸ hInv.memOk) (hUmem ▸ hInv.shmMapped) hUx8 hUx0 hUx1
    P.L.shmTotalSize_pos P.L.shmLayout_wf.2.2.2.2.2.2.2 (hUdev ▸ hInv.weightsNone) (hUdev ▸ hshm) hmBase hmLen hblen ?_
  intro sveU _; dsimp only []; intro hMemU
  exact hNextU _ (by simp [hUrun]) rfl hMemU (by simp [hUmem]) (by simp [hUos]) (by rw [hUdev]; rfl) (by rw [hUdev]; rfl) (by rw [hUdev]; rfl)
    fun r h0 h1 h8 => by by_cases h31 : r = 31#5; · subst h31; rfl
                         · simp [syscallRetState_readReg64, beq_false_of_ne h31, beq_false_of_ne h0, hUreg r h0 h1 h8]

/-- **Clause (4)**: Clean `EOF` shutdown (`unreadStdin = []` → `exitCode = 0`). -/
theorem sp_shutdown_eof {target : TaskStream.Target} {chain vt buf srv}
    (P : SpatialServerPlan chain vt buf srv)
    {σ : Unit} {s : VaneState} {tr : List VaneEffect}
    (hInv : SpatialServerInv P σ s tr) (_hRun : s.cpu.status = .Running)
    (hEof : s.cpu.os.fs.unreadStdin = []) :
    VaneServerStepReachesTrace target
      (fun sf trf =>
        ∃ out, ProcessTerminatedOutcome (vaneServerMachine target) sf out ∧
          out.exitCode = 0#64 ∧ out.signal = none ∧
          stdoutDelta s.cpu.os sf.cpu.os = [] ∧ stderrDelta s.cpu.os sf.cpu.os = [] ∧
          aneLoadCount (trf.drop tr.length) = 0 ∧ accelExecCount (trf.drop tr.length) = 0 ∧
          aneOpenCount trf = aneCloseCount trf ∧ allAneFdsClosed sf.dev.ane)
      s tr := by
  rcases hInv with ⟨ctx, shmBase, hExec, hPc, hOpenCnt, hCloseCnt, hSlotsOut⟩
  refine onnxShutdownEof_core (Inv := fun st => SpatialExecInv P ctx st P.L.numSlots shmBase)
    (pcReq := 56) (pcTag := 78) (pcEof := 235) (offBadTag := 0x20c#64) (reqBuf := spBssAddr P.L P.L.reqBufBssOff)
    hExec hExec.running hPc (fun _ h => h.running)
    (fun _ _ h hrun hmem hos hdev hcs => spatialExecInv_of_unchanged h hrun hmem (congrArg LinuxOsState.fs hos) (congrArg VaneDeviceState.ane hdev) hcs)
    (fun _ h => spOnnxShutdownFetches h.memOk.codeLoaded) hExec.x19_eq
    (spCfg_read64_at hExec.memOk 15 (P.L.seg1Vaddr + P.L.reqBufBssOff)) hExec.stdinQueueNil hEof
    (fun sPre hPre hpc hx9 hx10 hx11 hx14 hdrop hcont =>
      sp_read_hdr_loop_eof sPre.dev.eintrBudget (Nat.le_refl _) hPre hpc hx9 hx10 hx11 hx14 hdrop
        (fun sEof hEofI hpcE _ hosE haneE => hcont sEof hEofI hpcE (congrArg LinuxOsState.trace hosE) haneE))
    (fun _ hClean hpcC hx22C haneC hEvC =>
      sp_cleanup_mapped_run (exitCode := 0#64) (osBefore := s.cpu.os) (trBefore := tr)
        (by decide) hClean hpcC hx22C hOpenCnt hCloseCnt (fun fd hf => by rw [haneC]; exact hSlotsOut fd hf) rfl hEvC)

/-- **Clause (5)**: Truncated framing shutdown (`IsTruncatedFrame` → `exitCode = 1`, zero execs). -/
theorem sp_shutdown_trunc {target : TaskStream.Target} {rawOnnx : ByteArray} {opts : CompileOnnxOpts}
    {chain vt buf srv} (P : SpatialServerPlan chain vt buf srv)
    {σ : Unit} {s : VaneState} {tr : List VaneEffect}
    (hInv : SpatialServerInv P σ s tr) (_hRun : s.cpu.status = .Running)
    (hTrunc : IsTruncatedFrame (validOnnxServerReq rawOnnx opts P.L.shmLayout) encodeOnnxServerReq σ s.cpu.os.fs.unreadStdin) :
    VaneServerStepReachesTrace target
      (fun sf trf =>
        ∃ out, ProcessTerminatedOutcome (vaneServerMachine target) sf out ∧
          out.exitCode = 1#64 ∧ out.signal = none ∧
          stdoutDelta s.cpu.os sf.cpu.os = [] ∧ stderrDelta s.cpu.os sf.cpu.os = [] ∧
          aneLoadCount (trf.drop tr.length) = 0 ∧ accelExecCount (trf.drop tr.length) = 0 ∧
          aneOpenCount trf = aneCloseCount trf ∧ allAneFdsClosed sf.dev.ane)
      s tr := by
  rcases hInv with ⟨ctx, shmBase, hExec, hPc, hOpenCnt, hCloseCnt, hSlotsOut⟩
  have hB := spBss_bounds P
  refine onnxShutdownTrunc_core (Inv := fun st => SpatialExecInv P ctx st P.L.numSlots shmBase)
    (pcReq := 56) (pcTag := 78) (pcEof := 235) (offBadTag := 0x20c#64) (reqBuf := spBssAddr P.L P.L.reqBufBssOff)
    hExec hExec.running hPc (fun _ h => h.running)
    (fun _ _ h hrun hmem hos hdev hcs => spatialExecInv_of_unchanged h hrun hmem (congrArg LinuxOsState.fs hos) (congrArg VaneDeviceState.ane hdev) hcs)
    (fun _ h => h.memOk.canRead_bss (by omega)) (fun _ h => spOnnxShutdownFetches h.memOk.codeLoaded) hExec.x19_eq
    (spCfg_read64_at hExec.memOk 15 (P.L.seg1Vaddr + P.L.reqBufBssOff)) hExec.stdinQueueNil hTrunc
    (fun sPre avail hpos hlt hPre hpc hx9 hx10 hx11 hx14 hdrop hcont =>
      sp_read_hdr_loop_trunc (sPre.dev.eintrBudget + avail.length) (got := 0) (rem := 16) (avail := avail)
        (Nat.le_refl _) (by omega) (by omega) hlt hPre hpc hx9 hx10 hx11 hx14 hdrop
        (fun sT hTI hpcT _ haneT hevT => hcont sT hTI hpcT haneT hevT))
    (fun sPre chunk rest hclen hPre hpc hx15 hx9 hx10 hx11 hx14 hdrop hcont =>
      sp_read_hdr_loop_full (sPre.dev.eintrBudget + 16) (got := 0) (rem := 16) (chunk := chunk) (rest := rest)
        (Nat.le_refl _) (by omega) hclen hPre hpc hx15 hx9 hx10 hx11 hx14 hdrop
        (fun sTag hTagI hpcTag hx15T hrbT _ hdropT haneT hevT =>
          hcont sTag hTagI hpcTag hx15T (by simpa [Nat.add_zero] using hrbT) hdropT haneT hevT))
    (fun sP avail hlt hP hpc hx9 hx10 hx14 hdrop hcont =>
      sp_read_payload_loop_trunc (sP.dev.eintrBudget + avail.length) (got := 0) (rem := 4) (avail := avail)
        (Nat.le_refl _) (by omega) hlt hP hpc (by rw [hx9]; exact spBssAddr_add P.L P.L.reqBufBssOff 16) hx10 hx14 hdrop
        (fun sT hTI hpcT _ haneT hevT => hcont sT hTI hpcT haneT hevT))
    (fun _ hClean hpcC hx22C haneC hEvC =>
      sp_cleanup_mapped_run (exitCode := 1#64) (osBefore := s.cpu.os) (trBefore := tr)
        (by decide) hClean hpcC hx22C hOpenCnt hCloseCnt (fun fd hf => by rw [haneC]; exact hSlotsOut fd hf) rfl hEvC)

end Vane.Proofs.Elf.SpatialServerStartup
