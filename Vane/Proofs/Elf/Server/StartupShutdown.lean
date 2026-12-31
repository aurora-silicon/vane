module

public import Vane.Proofs.Elf.Server.Layout
import Vane.Proofs.Elf.Server.LoadLoop
import Vane.Proofs.Elf.Server.IoLoops
import Vane.Proofs.Elf.Server.Syscalls
import Vane.Proofs.Elf.Core.StartupComb
import Vane.Proofs.Elf.ServerStepComb
import all Vane.Proofs.Elf.Server.Loader

public section

/-!
# Persistent `VaneServer` Invariant, Startup, & Shutdown Proofs (`Vane.Proofs.Elf.ServerStartupShutdown`)

Defines the persistent request-loop invariant `ServerInv` at `req_loop` (`pcAt 59`) and proves
Clauses (0), (1), (2), (4), and (5), delegating `mmap(fd=3)`, `deviceFault`, mapped cleanup, and
ONNX EOF/truncated-frame shutdown framing to `Vane.Proofs.Elf.Core.StartupComb`.
-/

namespace Vane.Proofs.Elf.ServerStartupShutdown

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
open Vane.Proofs.Elf.ServerDecode
open Vane.Proofs.Elf.ServerLayout
open Vane.Proofs.Elf.ServerLoader
open Vane.Proofs.Elf.ServerStepComb
open Vane.Proofs.Elf.ServerSyscalls
open Vane.Proofs.Elf.ServerInv
open Vane.Proofs.Elf.ServerLoadLoop
open Vane.Proofs.Elf.ServerIoLoops

private theorem srvMmapShmFetches {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (hmem : ServerMemOk P ctx m) :
    ServerMmapShmFetches m 48 0x90#64 0x32c#64 := fun k hk => by
  match k with | 0|1|2|3|4|5|6|7|8|9|10 => exact fetch_serverStart_eq hmem (by decide) rfl | _ + 11 => omega

private theorem srvErr3UnmappedFetches {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (hmem : ServerMemOk P ctx m) :
    ShutdownErr3UnmappedFetches m 260 22#5 := fun k hk => by
  match k with | 0|1|2|3|4|5|6|7 => exact fetch_serverStart_eq hmem (by decide) rfl | _ + 8 => omega

private theorem srvOnnxShutdownFetches {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (hmem : ServerMemOk P ctx m) :
    OnnxShutdownFetches m 59 81 256 0x254#64 := fun k hk => by
  match k with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14 => exact fetch_serverStart_eq hmem (by decide) rfl | _ + 15 => omega

-- ============================================================================
-- 1. Persistent `ServerInv` Predicate & Host-Environment Closure (Clause 0)
-- ============================================================================

/-- Persistent whole-server invariant at `req_loop` (`pcAt 59`) after all `P.L.numSlots` ANE
    programs are loaded on fds `4 .. 4 + numSlots - 1` and `SHM_SLOT` (`fd 3`) is mapped. -/
def ServerInv {chain buf srv} (P : CompiledServerPlan chain buf srv)
    (_ : Unit) (s : VaneState) (tr : List VaneEffect) : Prop :=
  ∃ (ctx : ServerLoadedCtx P) (shmBase : BitVec 64),
    ServerExecInv P ctx s P.L.numSlots shmBase ∧
    SrvPackedGapsZero P s.cpu.mem ∧
    s.cpu.pc = pcAt 59 ∧
    aneOpenCount tr = P.L.numSlots ∧
    aneCloseCount tr = 0 ∧
    (∀ fd, (∀ j < P.L.numSlots, fd ≠ BitVec.ofNat 64 (4 + j)) → s.dev.ane.slots fd = none)

theorem serverInv_hostAppendStdin {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {σ : Unit} {s : VaneState} {tr : List VaneEffect} (extra : List (BitVec 8))
    (h : ServerInv P σ s tr) :
    ServerInv P σ (hostAppendStdin s extra) tr := by
  rcases h with ⟨ctx, shmBase, hInv, hGap, hPc, hOpen, hClose, hOut⟩
  exact ⟨ctx, shmBase, hInv.hostAppendStdin extra, hGap, hPc, hOpen, hClose, hOut⟩

theorem serverInv_hostSetEintrBudget {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {σ : Unit} {s : VaneState} {tr : List VaneEffect} (budget : Nat)
    (h : ServerInv P σ s tr) :
    ServerInv P σ (hostSetEintrBudget s budget) tr := by
  rcases h with ⟨ctx, shmBase, hInv, hGap, hPc, hOpen, hClose, hOut⟩
  exact ⟨ctx, shmBase, hInv.hostSetEintrBudget budget, hGap, hPc, hOpen, hClose, hOut⟩

theorem serverInv_hostWriteShmRegion {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {σ : Unit} {s s' : VaneState} {tr : List VaneEffect} {off : Nat} {data : List (BitVec 8)}
    (h : ServerInv P σ s tr) (hwr : hostWriteShmRegion s off data = some s') :
    ServerInv P σ s' tr := by
  rcases h with ⟨ctx, shmBase, hInv, hGap, hPc, hOpen, hClose, hOut⟩
  obtain ⟨hInv', hPc', _, _, hBssEq⟩ := hInv.hostWriteShmRegion hwr
  have hGap' : SrvPackedGapsZero P s'.cpu.mem := by
    intro j hj; dsimp only; intro off' hlo hhi hout
    have hB := srvBss_bounds P; have hBnd := (srvStageBounds_mono P).1 j hj
    rw [hBssEq off' (by omega)]; exact hGap j hj off' hlo hhi hout
  have hSlotsEq : s'.dev.ane.slots = s.dev.ane.slots := by
    rcases hInv.shmState with ⟨shm, hshm, _, htot, _, _, hmBase, hmLen, _⟩
    unfold Vane.Spec.hostWriteShmRegion at hwr; rw [hshm] at hwr
    by_cases hgt : off + data.length > shm.totalSize
    · simp [hgt] at hwr
    · have hle : off + data.length ≤ shm.mappedLen := by omega
      have hcw := hInv.shmMapped.canWrite_shm (by omega : off + data.length ≤ P.L.shmLayout.totalSize)
      simp only [hgt, ↓reduceIte, hmBase, hle, hcw, decide_true, Bool.and_self, Option.some.injEq] at hwr
      subst hwr; rfl
  exact ⟨ctx, shmBase, hInv', hGap', hPc'.trans hPc, hOpen, hClose, fun fd hf => by rw [hSlotsEq]; exact hOut fd hf⟩

-- ============================================================================
-- 2. Clauses (1) & (2): Load-Once Healthy Startup & Fail-Closed `deviceFault`
-- ============================================================================

/-- **Clause (1)**: Load-once startup on healthy device (`pcAt 0 → 59`). -/
theorem srv_startup_ok {target : TaskStream.Target} {chain buf srv}
    (P : CompiledServerPlan chain buf srv)
    (hTarget : P.vc.prog.graph.target = target ∧ P.vc.part.target = target)
    {img : ElfImage} {inputs : ProcessInputs} {srvInit : VaneServerInit} {shm : ShmSlotState}
    (hParse : Arm64.Process.ElfImage.parse srv.elfBytes = .ok img)
    (hVal : inputs.Valid) (hWt : srvInit.weights = none)
    (hShm : srvInit.shm = some shm) (hShmMatch : shmSlotMatchesLayout shm srv.shmSlotLayout)
    (hHealthy : srvInit.deviceFault = none) :
    ∃ s0, initVaneServerState img inputs srvInit = .ok s0 ∧
      VaneServerStepReachesTrace target
        (fun s tr =>
          ServerInv P () s tr ∧ s.cpu.status = .Running ∧
          aneLoadCount tr = P.L.numSlots ∧ accelExecCount tr = 0 ∧
          s.cpu.os.stdoutBytes = [] ∧ s.cpu.os.stderrBytes = [] ∧ s.cpu.os.fs.stdinPos = 0)
        s0 [] := by
  obtain ⟨s0, ctx, hInit, hpc0, hrun0, hmem0Eq, htr0, _, _, hpos0, hsc0, hsq0, _,
    hfd0, hfd1, hfd3, hfree0, hslots0, hdm0, hfn0, hshm0, hwt0, hflt0, hld0, _⟩ :=
    initVaneServerState_server_valid P hParse hVal hWt hShm hShmMatch
  refine ⟨s0, hInit, ?_⟩
  have hmem0 : ServerMemOk P ctx s0.cpu.mem := hmem0Eq ▸ serverMemOk_init ctx
  refine srv_startup_open_run hrun0 hpc0 hmem0 ?_
  intro s1 hrun1 hpc1 hmem1 hos1 hdev1 hx19 hx20 hx21 hx23 hx24 hx25 hx26 hx28
  refine srvLoadLoop_run hTarget P.L.numSlots (loaded := 0) (by omega) hpc1 {
    running := hrun1, memOk := hmem1 ▸ hmem0, permEq := fun a => by rw [hmem1, hmem0Eq], loadedLe := Nat.zero_le _
    x19 := hx19, x20 := hx20, x21 := hx21, x23 := hx23, x24 := hx24, x25 := hx25, x26 := by simpa using hx26, x28 := hx28
    traceNil := hos1 ▸ htr0, stdinPos0 := hos1 ▸ hpos0, stdioClosed0 := hos1 ▸ hsc0, stdinQueueNil := hos1 ▸ hsq0
    fd0 := hos1 ▸ hfd0, fd1 := hos1 ▸ hfd1, fd3 := hos1 ▸ hfd3, aneOpen := fun _ hj => by omega
    fdsFree := fun n h1 h2 => hos1 ▸ hfree0 n h1 h2, slotFdsMem := fun _ hj => by omega
    inBssZero := fun off _ hhi => by rw [hmem1, hmem0Eq]; exact server_bss_zero_init ctx (off := off) hhi
    aneSlots := fun _ hj => by omega, slotsNoneOut := fun fd _ => by rw [hdev1, hslots0]
    dmabufsNone := by rw [hdev1, hdm0], fencesNone := by rw [hdev1, hfn0]
    shmEq := by rw [hdev1, hshm0], weightsNone := by rw [hdev1, hwt0]
    deviceFaultNone := by rw [hdev1, hflt0, hHealthy], loadsTotalEq := by rw [hdev1, hld0]
    openCnt := rfl, loadCnt := rfl, closeCnt := rfl, execCnt := rfl } ?_
  intro sM trM hinvM hpcM
  have hShmMod := P.L.shmLayout_wf.2.2.2.2.2.2.2; have hShmPos := P.L.shmTotalSize_pos
  have hShmLe := P.L.shmTotalSize_le; have hShmMax : MAX_SHM_BYTES = 256 * 1024 * 1024 := rfl
  have hShmMatchL : shmSlotMatchesLayout shm P.L.shmLayout := P.L.shmLayout_eq ▸ hShmMatch
  have hCfgAddr : BitVec.ofNat 64 CFG_VADDR + 0x90#64 = BitVec.ofNat 64 (CFG_VADDR + 8 * 18) := by unfold CFG_VADDR; decide
  rcases hinvM.fd3 with ⟨d3, hd3, hkd3⟩
  refine serverMmapShm_core (pcMmap := 48) (shmSize := P.L.shmLayout.totalSize)
    (cfgBase := BitVec.ofNat 64 CFG_VADDR) (cfgShmOff := 0x90#64) (offErr := 0x32c#64)
    (desc := d3) (shm := shm) hShmPos hShmMod (by omega) hinvM.running hpcM (srvMmapShmFetches hinvM.memOk)
    (fun shmBase hValid => srvMmapShmFetches (serverMem_after_mmap_shm hinvM.memOk hValid hShmMatchL.2.2.2.2.2.2).1)
    hinvM.x19 (hCfgAddr ▸ srvCfg_read64_at hinvM.memOk 18 P.L.shmLayout.totalSize)
    ⟨hd3, hkd3⟩ hinvM.shmEq hShmMatchL.1 hShmMatchL.2.2.2.2.1 (by rw [hShmMatchL.2.1]; exact Nat.le_refl _)
    ⟨BitVec.ofNat 64 MAX_USER_END, exists_validMmapAddr16K_of_perm_eq ctx hinvM.permEq hShmPos hShmLe hShmMod⟩ ?_
  intro sF shmBase hValidM hF_run hF_pc hF_mem hF_os hF_dev hF_x28 hF_reg
  obtain ⟨hMemAfter, hShmAfter, _, hBssPres, _⟩ := serverMem_after_mmap_shm hinvM.memOk hValidM hShmMatchL.2.2.2.2.2.2
  have hB := srvBss_bounds P
  have hF_exec : ServerExecInv P ctx sF P.L.numSlots shmBase := {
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
    slotFdsMem := fun j hj => (read64_eq_of_read8 fun b hb => by rw [srvBssAddr_add, hF_mem]; exact hBssPres _ (by omega)).trans (hinvM.slotFdsMem j hj)
    aneSlots := by rw [hF_dev]; exact hinvM.aneSlots, dmabufsNone := by rw [hF_dev]; exact hinvM.dmabufsNone
    fencesNone := by rw [hF_dev]; exact hinvM.fencesNone, weightsNone := by rw [hF_dev]; exact hinvM.weightsNone
    deviceFaultNone := by rw [hF_dev]; exact hinvM.deviceFaultNone, loadsTotalEq := by rw [hF_dev]; exact hinvM.loadsTotalEq }
  have hF_gap : SrvPackedGapsZero P sF.cpu.mem := fun j hj off hlo hhi _ => by
    have hBnd := (srvStageBounds_mono P).1 j hj
    rw [hF_mem, hBssPres off (by omega)]; exact hinvM.inBssZero off (by omega) (by omega)
  apply srv_reaches_refl
  exact ⟨⟨ctx, shmBase, hF_exec, hF_gap, hF_pc, hinvM.openCnt, hinvM.closeCnt, fun fd hf => by rw [hF_dev]; exact hinvM.slotsNoneOut fd hf⟩,
    hF_exec.running, hinvM.loadCnt, hinvM.execCnt,
    by unfold LinuxOsState.stdoutBytes; rw [hF_os, hinvM.traceNil]; rfl,
    by unfold LinuxOsState.stderrBytes; rw [hF_os, hinvM.traceNil]; rfl, by rw [hF_os, hinvM.stdinPos0]⟩

/-- **Clause (2)**: Fail-closed startup on `deviceFault = some err` (`1 ≤ err ≤ 4095`). -/
theorem srv_startup_fault {target : TaskStream.Target} {chain buf srv}
    (P : CompiledServerPlan chain buf srv)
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
    initVaneServerState_server_valid P hParse hVal hWt hShm hShmMatch
  refine ⟨s0, hInit, srv_processRunsTo_of_reaches ?_⟩
  have hmem0 : ServerMemOk P ctx s0.cpu.mem := hmem0Eq ▸ serverMemOk_init ctx
  have hSlotsPos := P.L.numSlots_pos; have hSlotsLe := P.L.numSlots_le; unfold MAX_SERVER_PROGRAM_SLOTS at hSlotsLe
  have hMaxErr : LINUX_MAX_ERRNO = 4095 := rfl
  refine srv_startup_open_run hrun0 hpc0 hmem0 ?_
  intro s1 hrun1 hpc1 hmem1 hos1 hdev1 hx19 _ hx21 _ hx24 _ _ hx28
  have hmem1Ok : ServerMemOk P ctx s1.cpu.mem := hmem1 ▸ hmem0
  exact serverStartupFault_core (pcLoop := 9) (pcErr3 := 260) (numSlots := P.L.numSlots)
    (fdReg := 10#5) (exitReg := 22#5) (offExit := 0x98#64) (offErr := 0x3c4#64)
    (cfgBase := BitVec.ofNat 64 CFG_VADDR) (devPathAddr := rodataAddr P.L.devPathOff) (err := err)
    (by decide) hSlotsPos (by omega) hErrLo (by omega) hrun1 hpc1
    (srvOpenAneFetches hmem1Ok) (srvErr3UnmappedFetches hmem1Ok) (by unfold pcAt; decide)
    hx19 hx21 hx24 hx28 (hos1 ▸ htr0)
    (by simpa [rodataAddr] using srvCfg_read64_at hmem1Ok 0 (SEG0_VADDR + P.L.devPathOff))
    (srvRodata_readCString_devPath hmem1Ok) (by rw [hdev1, hflt0, hErrEq])

-- ============================================================================
-- 3. Shared Mapped Cleanup & Clauses (4) & (5): Clean EOF & Truncated Shutdown
-- ============================================================================

private theorem srv_cleanup_mapped_run {target : TaskStream.Target} {chain buf srv}
    {P : CompiledServerPlan chain buf srv} {ctx : ServerLoadedCtx P}
    {shmBase exitCode : BitVec 64} {s : VaneState} {tr : List VaneEffect}
    {osBefore : AsmCore.LinuxOsState} {trBefore : List VaneEffect}
    (hCodeMask : (exitCode &&& 0xff#64) = exitCode)
    (hInv : ServerExecInv P ctx s P.L.numSlots shmBase) (hPc : s.cpu.pc = pcAt 261)
    (hX22 : s.cpu.readReg64 Reg.x22 = exitCode)
    (hOpenCnt : aneOpenCount tr = P.L.numSlots) (hCloseCnt : aneCloseCount tr = 0)
    (hSlotsOut : ∀ fd, (∀ j < P.L.numSlots, fd ≠ BitVec.ofNat 64 (4 + j)) → s.dev.ane.slots fd = none)
    (hTrEq : tr = trBefore)
    (hOsDelta : ∃ ev, s.cpu.os.trace = osBefore.trace ++ ev ∧ stdoutBytesOfTrace ev = [] ∧ stderrBytesOfTrace ev = []) :
    VaneServerStepReachesTrace target (ShutdownPost target osBefore trBefore exitCode) s tr := by
  have hBaseNe0 : shmBase ≠ 0#64 := fun heq => by
    have hMin := hInv.shmMapped.minAddr; have : MMAP_MIN_ADDR_16K = 65536 := rfl
    have := congrArg BitVec.toNat heq; simp at this; omega
  have hB := srvBss_bounds P; have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hSlotsLe := P.L.numSlots_le; unfold MAX_SERVER_PROGRAM_SLOTS at hSlotsLe
  have hcfg18 := srvCfg_read64_at hInv.memOk 18 P.L.shmLayout.totalSize
  have hCfgAddr : BitVec.ofNat 64 CFG_VADDR + 0x90#64 = BitVec.ofNat 64 (CFG_VADDR + 8 * 18) := by unfold CFG_VADDR; decide
  rcases hInv.shmState with ⟨shm, hshm, _, _, _, _, hmBase, hmLen, hblen⟩
  rcases hInv.shmMapped with ⟨_, _, hShmEnd, _, _, hDisj, _⟩
  refine serverCleanupMapped_core (MemOk := ServerMemOk P ctx) (pcClean := 261) (fdBase := 4)
    (numSlots := P.L.numSlots) (shmSize := P.L.shmLayout.totalSize) (seg1Vaddr := P.L.seg1Vaddr)
    (slotFdsOff := P.L.slotFdsBssOff) (exitReg := 22#5) (cfgBase := BitVec.ofNat 64 CFG_VADDR) (cfgOff := 0x90#64)
    (shmBase := shmBase) (exitCode := exitCode) (osBefore := osBefore) (trBefore := trBefore)
    (by decide) hCodeMask hBaseNe0 (by omega) (by omega) hShmEnd (by rcases hDisj with hL | hR <;> omega)
    hInv.running hPc hInv.memOk
    (fun m hm => show CleanupMappedFetches m 261 0x90#64 22#5 from fun k hk => by match k with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15 => exact fetch_serverStart_eq hm (by decide) rfl | _ + 16 => omega)
    (fun m hm k hk => by rw [show BitVec.ofNat 64 (P.L.seg1Vaddr + P.L.slotFdsBssOff) + BitVec.ofNat 64 (8 * k) = srvBssAddr P.L (P.L.slotFdsBssOff + 8 * k) by unfold srvBssAddr; rw [bv64_add_ofNat, Nat.add_assoc]]; exact hm.canRead_bss (by omega))
    hInv.x19_eq hInv.x20_eq hInv.x21_eq hInv.x28_eq hX22 (hCfgAddr ▸ hcfg18.2) (hCfgAddr ▸ hcfg18.1)
    (fun _ => by rw [hInv.dmabufsNone]) (fun _ => by rw [hInv.fencesNone])
    hOpenCnt hCloseCnt hSlotsOut hTrEq hOsDelta hInv.slotFdsMem hInv.aneOpen ?_
  intro done sPreU hUrun hUpc hUmem hUos hUdev hUx0 hUx1 hUx8 hUreg hNextU
  refine step_srv_munmap_shm (idx := 265) (shm := shm) (shmBase := shmBase) (shmSize := P.L.shmLayout.totalSize)
    hUrun hUpc (hUpc ▸ fetch_serverStart_eq (hUmem ▸ hInv.memOk) (idx := 265) (by decide) rfl)
    (hUmem ▸ hInv.memOk) (hUmem ▸ hInv.shmMapped) hUx8 hUx0 hUx1
    P.L.shmTotalSize_pos P.L.shmLayout_wf.2.2.2.2.2.2.2 (hUdev ▸ hInv.weightsNone) (hUdev ▸ hshm) hmBase hmLen hblen ?_
  intro sveU _; dsimp only []; intro hMemU
  exact hNextU _ (by simp [hUrun]) rfl hMemU (by simp [hUmem]) (by simp [hUos]) (by rw [hUdev]; rfl) (by rw [hUdev]; rfl) (by rw [hUdev]; rfl)
    fun r h0 h1 h8 => by by_cases h31 : r = 31#5; · subst h31; rfl
                         · simp [syscallRetState_readReg64, beq_false_of_ne h31, beq_false_of_ne h0, hUreg r h0 h1 h8]

/-- **Clause (4)**: Clean `EOF` shutdown (`unreadStdin = []` → `exitCode = 0`). -/
theorem srv_shutdown_eof {target : TaskStream.Target} {chain buf srv}
    (P : CompiledServerPlan chain buf srv)
    {σ : Unit} {s : VaneState} {tr : List VaneEffect}
    (hInv : ServerInv P σ s tr) (_hRun : s.cpu.status = .Running)
    (hEof : s.cpu.os.fs.unreadStdin = []) :
    VaneServerStepReachesTrace target
      (fun sf trf =>
        ∃ out, ProcessTerminatedOutcome (vaneServerMachine target) sf out ∧
          out.exitCode = 0#64 ∧ out.signal = none ∧
          stdoutDelta s.cpu.os sf.cpu.os = [] ∧ stderrDelta s.cpu.os sf.cpu.os = [] ∧
          aneLoadCount (trf.drop tr.length) = 0 ∧ accelExecCount (trf.drop tr.length) = 0 ∧
          aneOpenCount trf = aneCloseCount trf ∧ allAneFdsClosed sf.dev.ane)
      s tr := by
  rcases hInv with ⟨ctx, shmBase, hExec, _, hPc, hOpenCnt, hCloseCnt, hSlotsOut⟩
  refine onnxShutdownEof_core (Inv := fun st => ServerExecInv P ctx st P.L.numSlots shmBase)
    (pcReq := 59) (pcTag := 81) (pcEof := 256) (offBadTag := 0x254#64) (reqBuf := srvBssAddr P.L P.L.reqBufBssOff)
    hExec hExec.running hPc (fun _ h => h.running)
    (fun _ _ h hrun hmem hos hdev hcs => serverExecInv_of_unchanged h hrun hmem (congrArg LinuxOsState.fs hos) (congrArg VaneDeviceState.ane hdev) hcs)
    (fun _ h => srvOnnxShutdownFetches h.memOk) hExec.x19_eq
    (srvCfg_read64_at hExec.memOk 15 (P.L.seg1Vaddr + P.L.reqBufBssOff)) hExec.stdinQueueNil hEof
    (fun sPre hPre hpc hx9 hx10 hx11 hx14 hdrop hcont =>
      read_hdr_loop_eof sPre.dev.eintrBudget (Nat.le_refl _) hPre hpc hx9 hx10 hx11 hx14 hdrop
        (fun sEof hEofI hpcE _ hosE haneE => hcont sEof hEofI hpcE (congrArg LinuxOsState.trace hosE) haneE))
    (fun _ hClean hpcC hx22C haneC hEvC =>
      srv_cleanup_mapped_run (exitCode := 0#64) (osBefore := s.cpu.os) (trBefore := tr)
        (by decide) hClean hpcC hx22C hOpenCnt hCloseCnt (fun fd hf => by rw [haneC]; exact hSlotsOut fd hf) rfl hEvC)

theorem encodeU32LE_len (v : UInt32) : (encodeU32LE v).length = 4 := rfl
theorem encodeU64LE_len (v : UInt64) : (encodeU64LE v).length = 8 := rfl
theorem encodePacketHeader_len (h : VanePacketHeader) : (encodePacketHeader h).length = 16 := by
  unfold encodePacketHeader; simp [encodeU32LE_len, encodeU64LE_len]

theorem read32_of_encodeU32LE {m : Arm64.Memory} {base : BitVec 64} {v : UInt32}
    (hr : m.readBytes base 4 = encodeU32LE v) : m.read32 base = v.toBitVec :=
  Vane.Proofs.Elf.Core.OnnxFramingComb.read32_of_encodeU32LE hr

/-- **Clause (5)**: Truncated framing shutdown (`IsTruncatedFrame` → `exitCode = 1`, zero execs). -/
theorem srv_shutdown_trunc {target : TaskStream.Target} {rawOnnx : ByteArray} {opts : CompileOnnxOpts}
    {chain buf srv} (P : CompiledServerPlan chain buf srv)
    {σ : Unit} {s : VaneState} {tr : List VaneEffect}
    (hInv : ServerInv P σ s tr) (_hRun : s.cpu.status = .Running)
    (hTrunc : IsTruncatedFrame (validOnnxServerReq rawOnnx opts P.L.shmLayout) encodeOnnxServerReq σ s.cpu.os.fs.unreadStdin) :
    VaneServerStepReachesTrace target
      (fun sf trf =>
        ∃ out, ProcessTerminatedOutcome (vaneServerMachine target) sf out ∧
          out.exitCode = 1#64 ∧ out.signal = none ∧
          stdoutDelta s.cpu.os sf.cpu.os = [] ∧ stderrDelta s.cpu.os sf.cpu.os = [] ∧
          aneLoadCount (trf.drop tr.length) = 0 ∧ accelExecCount (trf.drop tr.length) = 0 ∧
          aneOpenCount trf = aneCloseCount trf ∧ allAneFdsClosed sf.dev.ane)
      s tr := by
  rcases hInv with ⟨ctx, shmBase, hExec, _, hPc, hOpenCnt, hCloseCnt, hSlotsOut⟩
  have hB := srvBss_bounds P
  refine onnxShutdownTrunc_core (Inv := fun st => ServerExecInv P ctx st P.L.numSlots shmBase)
    (pcReq := 59) (pcTag := 81) (pcEof := 256) (offBadTag := 0x254#64) (reqBuf := srvBssAddr P.L P.L.reqBufBssOff)
    hExec hExec.running hPc (fun _ h => h.running)
    (fun _ _ h hrun hmem hos hdev hcs => serverExecInv_of_unchanged h hrun hmem (congrArg LinuxOsState.fs hos) (congrArg VaneDeviceState.ane hdev) hcs)
    (fun _ h => h.memOk.canRead_bss (by omega)) (fun _ h => srvOnnxShutdownFetches h.memOk) hExec.x19_eq
    (srvCfg_read64_at hExec.memOk 15 (P.L.seg1Vaddr + P.L.reqBufBssOff)) hExec.stdinQueueNil hTrunc
    (fun sPre avail hpos hlt hPre hpc hx9 hx10 hx11 hx14 hdrop hcont =>
      read_hdr_loop_trunc (sPre.dev.eintrBudget + avail.length) (got := 0) (rem := 16) (avail := avail)
        (Nat.le_refl _) (by omega) (by omega) hlt hPre hpc hx9 hx10 hx11 hx14 hdrop
        (fun sT hTI hpcT _ haneT hevT => hcont sT hTI hpcT haneT hevT))
    (fun sPre chunk rest hclen hPre hpc hx15 hx9 hx10 hx11 hx14 hdrop hcont =>
      read_hdr_loop_full (sPre.dev.eintrBudget + 16) (got := 0) (rem := 16) (chunk := chunk) (rest := rest)
        (Nat.le_refl _) (by omega) hclen hPre hpc hx15 hx9 hx10 hx11 hx14 hdrop
        (fun sTag hTagI hpcTag hx15T hrbT _ hdropT haneT hevT =>
          hcont sTag hTagI hpcTag hx15T (by simpa [Nat.add_zero] using hrbT) hdropT haneT hevT))
    (fun sP avail hlt hP hpc hx9 hx10 hx14 hdrop hcont =>
      read_payload_loop_trunc (sP.dev.eintrBudget + avail.length) (got := 0) (rem := 4) (avail := avail)
        (Nat.le_refl _) (by omega) hlt hP hpc (by rw [hx9]; exact srvBssAddr_add P.L P.L.reqBufBssOff 16) hx10 hx14 hdrop
        (fun sT hTI hpcT _ haneT hevT => hcont sT hTI hpcT haneT hevT))
    (fun _ hClean hpcC hx22C haneC hEvC =>
      srv_cleanup_mapped_run (exitCode := 1#64) (osBefore := s.cpu.os) (trBefore := tr)
        (by decide) hClean hpcC hx22C hOpenCnt hCloseCnt (fun fd hf => by rw [haneC]; exact hSlotsOut fd hf) rfl hEvC)

end Vane.Proofs.Elf.ServerStartupShutdown
