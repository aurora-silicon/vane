module

public import Vane.Proofs.Elf.Server.Layout
import Vane.Proofs.Elf.Server.LoadLoop
import Vane.Proofs.Elf.Server.IoLoops
import Vane.Proofs.Elf.Server.CloseLoop
import Vane.Proofs.Elf.Server.Syscalls
import Vane.Proofs.Elf.ServerStepComb
import all Vane.Proofs.Elf.Server.Loader

public section

/-!
# Persistent `VaneServer` Invariant, Startup, & Shutdown Proofs (`Vane.Proofs.Elf.ServerStartupShutdown`)

Defines the persistent request-loop invariant `ServerInv` at `req_loop` (`pcAt 59`) and proves:
1. **Clause (0) — Host-environment closure**: `serverInv_hostAppendStdin`,
   `serverInv_hostSetEintrBudget`, `serverInv_hostWriteShmRegion`.
2. **Clause (1) — Load-once startup on healthy device** (`srv_startup_ok`):
   `pcAt 0 → 59` (`openat` + `H16_LOAD_EXT` loop + `mmap(fd=3)`).
3. **Clause (2) — Fail-closed startup on `deviceFault`** (`srv_startup_fault`):
   `openat` returns `-err` on slot 0 → `shutdown_err_3` → `exit_group(3)`.
4. **Clause (4) — Clean EOF shutdown** (`srv_shutdown_eof`):
   `ServerInv` + `unreadStdin = []` → `munmap` → `close_loop` → `exit_group(0)`.
5. **Clause (5) — Truncated framing shutdown** (`srv_shutdown_trunc`):
   `ServerInv` + `IsTruncatedFrame` → `munmap` → `close_loop` → `exit_group(1)`.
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
open Vane.Proofs.Elf.ServerDecode
open Vane.Proofs.Elf.ServerLayout
open Vane.Proofs.Elf.ServerLoader
open Vane.Proofs.Elf.ServerStepComb
open Vane.Proofs.Elf.ServerSyscalls
open Vane.Proofs.Elf.ServerInv
open Vane.Proofs.Elf.ServerLoadLoop
open Vane.Proofs.Elf.ServerIoLoops
open Vane.Proofs.Elf.ServerCloseLoop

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
    rw [hBssEq off' (by omega)]
    exact hGap j hj off' hlo hhi hout
  have hSlotsEq : s'.dev.ane.slots = s.dev.ane.slots := by
    rcases hInv.shmState with ⟨shm, hshm, _, htot, _, _, hmBase, hmLen, _⟩
    unfold Vane.Spec.hostWriteShmRegion at hwr
    rw [hshm] at hwr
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
          ServerInv P () s tr ∧
          s.cpu.status = .Running ∧
          aneLoadCount tr = P.L.numSlots ∧
          accelExecCount tr = 0 ∧
          s.cpu.os.stdoutBytes = [] ∧
          s.cpu.os.stderrBytes = [] ∧
          s.cpu.os.fs.stdinPos = 0)
        s0 [] := by
  obtain ⟨s0, ctx, hInit, hpc0, hrun0, hmem0Eq, htr0, _, _, hpos0, hsc0, hsq0, _,
    hfd0, hfd1, hfd3, hfree0, hslots0, hdm0, hfn0, hshm0, hwt0, hflt0, hld0, _⟩ :=
    initVaneServerState_server_valid P hParse hVal hWt hShm hShmMatch
  refine ⟨s0, hInit, ?_⟩
  have hmem0 : ServerMemOk P ctx s0.cpu.mem := hmem0Eq ▸ serverMemOk_init ctx
  refine srv_startup_open_run hrun0 hpc0 hmem0 ?_
  intro s1 hrun1 hpc1 hmem1 hos1 hdev1 hx19 hx20 hx21 hx23 hx24 hx25 hx26 hx28
  have hPre0 : PreMmapInv P ctx s1 [] 0 shm := {
    running := hrun1, memOk := hmem1 ▸ hmem0
    permEq := fun a => by rw [hmem1, hmem0Eq]
    loadedLe := Nat.zero_le _
    x19 := hx19, x20 := hx20, x21 := hx21, x23 := hx23, x24 := hx24, x25 := hx25
    x26 := by simpa using hx26, x28 := hx28
    traceNil := hos1 ▸ htr0, stdinPos0 := hos1 ▸ hpos0
    stdioClosed0 := hos1 ▸ hsc0, stdinQueueNil := hos1 ▸ hsq0
    fd0 := hos1 ▸ hfd0, fd1 := hos1 ▸ hfd1, fd3 := hos1 ▸ hfd3
    aneOpen := fun _ hj => by omega
    fdsFree := fun n h1 h2 => hos1 ▸ hfree0 n h1 h2
    slotFdsMem := fun _ hj => by omega
    inBssZero := fun off _ hhi => by rw [hmem1, hmem0Eq]; exact server_bss_zero_init ctx (off := off) hhi
    aneSlots := fun _ hj => by omega
    slotsNoneOut := fun fd _ => by rw [hdev1, hslots0]
    dmabufsNone := by rw [hdev1, hdm0], fencesNone := by rw [hdev1, hfn0]
    shmEq := by rw [hdev1, hshm0], weightsNone := by rw [hdev1, hwt0]
    deviceFaultNone := by rw [hdev1, hflt0, hHealthy], loadsTotalEq := by rw [hdev1, hld0]
    openCnt := rfl, loadCnt := rfl, closeCnt := rfl, execCnt := rfl
  }
  refine srvLoadLoop_run hTarget P.L.numSlots (loaded := 0) (by omega) hpc1 hPre0 ?_
  intro sM trM hinvM hpcM
  have hcfg18 := srvCfg_read64_at hinvM.memOk 18 P.L.shmLayout.totalSize
  refine ss_movz 48 .x0 0#16 0 0#64 hinvM.running hpcM hinvM.memOk ?_
  refine ss_ldr64 49 .x1 .x19 0x90#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 18)) (BitVec.ofNat 64 P.L.shmLayout.totalSize)
    hinvM.running rfl hinvM.memOk (by simp [readReg64_writeReg64_gpr, hinvM.x19]; unfold CFG_VADDR; decide) hcfg18.2 hcfg18.1 ?_
  refine ss_movz 50 .x2 3#16 0 PROT_RW hinvM.running rfl hinvM.memOk ?_
  refine ss_movz 51 .x3 1#16 0 MAP_SHARED hinvM.running rfl hinvM.memOk ?_
  refine ss_movz 52 .x4 3#16 0 3#64 hinvM.running rfl hinvM.memOk ?_
  refine ss_movz 53 .x5 0#16 0 0#64 hinvM.running rfl hinvM.memOk ?_
  refine ss_movz 54 .x8 222#16 0 SYS_MMAP hinvM.running rfl hinvM.memOk ?_
  apply srv_with_state; intro sPreM hsPreM
  have hShmMod := P.L.shmLayout_wf.2.2.2.2.2.2.2
  have hShmPos := P.L.shmTotalSize_pos
  have hShmLe := P.L.shmTotalSize_le; have hShmMax : MAX_SHM_BYTES = 256 * 1024 * 1024 := rfl
  have hShmMatchL : shmSlotMatchesLayout shm P.L.shmLayout := P.L.shmLayout_eq ▸ hShmMatch
  have hLenToNat : (BitVec.ofNat 64 P.L.shmLayout.totalSize).toNat = P.L.shmLayout.totalSize := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hAlignEq : alignUp16K P.L.shmLayout.totalSize = P.L.shmLayout.totalSize := by
    unfold alignUp16K; have hP : ANE_PAGE_SIZE_16K = 0x4000 := rfl; rw [hP] at hShmMod ⊢; omega
  rcases hinvM.fd3 with ⟨d3, hd3, hkd3⟩
  have hExBase : ∃ b, ValidMmapAddr16K sPreM.cpu.mem b P.L.shmLayout.totalSize :=
    ⟨BitVec.ofNat 64 MAX_USER_END,
      exists_validMmapAddr16K_of_perm_eq ctx (by rw [hsPreM]; exact hinvM.permEq) hShmPos hShmLe hShmMod⟩
  refine step_srv_mmap_shm (idx := 55) (desc := d3) (shm := shm) (size := P.L.shmLayout.totalSize)
    (by rw [hsPreM]; exact hinvM.running) (by rw [hsPreM]; rfl)
    (by rw [hsPreM]; exact fetch_serverStart_eq hinvM.memOk (idx := 55) (by decide) rfl)
    (by rw [hsPreM]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreM]; simp [readReg64_writeReg64_gpr, hLenToNat]; exact hShmPos)
    (by rw [hsPreM]; simp [readReg64_writeReg64_gpr, hLenToNat, hAlignEq])
    (by rw [hsPreM]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreM]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreM]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreM]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreM]; exact hd3) hkd3 (by rw [hsPreM]; exact hinvM.shmEq)
    hShmMatchL.1 hShmMatchL.2.2.2.2.1 (by rw [hShmMatchL.2.1]; exact Nat.le_refl _) hExBase ?_
  intro shmBase sveM hValidM _
  obtain ⟨hMemAfter, hShmAfter, _, hBssPres, _⟩ :=
    serverMem_after_mmap_shm (P := P) (ctx := ctx) (m := sPreM.cpu.mem) (bs := shm.bytes)
      (by rw [hsPreM]; exact hinvM.memOk) hValidM hShmMatchL.2.2.2.2.2.2
  have hBaseBounds := validMmap_bounds hValidM
  apply srv_with_state; intro sMp hsMp
  have hMp_run : sMp.cpu.status = .Running := by rw [hsMp]; simp [hsPreM, hinvM.running]
  have hMp_mem : ServerMemOk P ctx sMp.cpu.mem := by rw [hsMp]; exact hMemAfter
  have hMp_x0 : sMp.cpu.readReg64 .x0 = shmBase := by rw [hsMp]; simp [syscallRetState_readReg64]
  have hMp_reg : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 3#5 → r ≠ 4#5 → r ≠ 5#5 → r ≠ 8#5 →
      sMp.cpu.readReg64 (.gpr r) = sM.cpu.readReg64 (.gpr r) := fun r h0 h1 h2 h3 h4 h5 h8 => by
    rw [hsMp, hsPreM]; by_cases h31 : r = 31#5; · subst h31; rfl
    · simp [syscallRetState_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne h31,
        beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3,
        beq_false_of_ne h4, beq_false_of_ne h5, beq_false_of_ne h8]
  refine ss_cmpImm 56 .x0 0#12 false hMp_run (by rw [hsMp]; rfl) hMp_mem ?_
  refine ss_bCond_false 57 .LT 0x32c#64 hMp_run rfl hMp_mem
    (by simpa [hMp_x0] using condHolds_lt_of_lt_2_63 hBaseBounds.2) ?_
  refine ss_movReg 58 .x28 .x0 shmBase hMp_run rfl hMp_mem (by simp [hMp_x0]) ?_
  apply srv_with_state; intro sF hsF
  have hF_mem : sF.cpu.mem = mapBytesWithPerm sM.cpu.mem shmBase P.L.shmLayout.totalSize Perm.rw shm.bytes := by
    rw [hsF, hsMp, hsPreM]; rfl
  have hF_os : sF.cpu.os = sM.cpu.os := by rw [hsF, hsMp, hsPreM]; rfl
  have hF_reg : ∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 23#5 ∨ r = 24#5 ∨ r = 25#5 →
      sF.cpu.readReg64 (.gpr r) = sM.cpu.readReg64 (.gpr r) := fun r hr => by
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hsF, readReg64_writeReg64_gpr, hMp_reg]
  have hF_exec : ServerExecInv P ctx sF P.L.numSlots shmBase := {
    running := by rw [hsF]; exact hMp_run
    memOk := by rw [hF_mem]; simpa [hsPreM] using hMemAfter
    shmMapped := by rw [hF_mem]; simpa [hsPreM] using hShmAfter
    shmState := ⟨{ shm with mappedBase := some shmBase, mappedLen := P.L.shmLayout.totalSize },
      by rw [hsF, hsMp, hsPreM]; rfl, hShmMatchL.1, hShmMatchL.2.1, hShmMatchL.2.2.1, hShmMatchL.2.2.2.1,
      rfl, rfl, hShmMatchL.2.2.2.2.2.2⟩
    loadedLe := Nat.le_refl _
    x19_eq := by rw [hF_reg 19#5 (by simp), hinvM.x19]
    x20_eq := by rw [hF_reg 20#5 (by simp), hinvM.x20]
    x21_eq := by rw [hF_reg 21#5 (by simp), hinvM.x21]
    x23_eq := by rw [hF_reg 23#5 (by simp), hinvM.x23]
    x24_eq := by rw [hF_reg 24#5 (by simp), hinvM.x24]
    x25_eq := by rw [hF_reg 25#5 (by simp), hinvM.x25]
    x28_eq := by rw [hsF]; simp [readReg64_writeReg64_gpr]
    stdioClosed0 := hF_os ▸ hinvM.stdioClosed0
    stdinQueueNil := hF_os ▸ hinvM.stdinQueueNil
    fd0 := hF_os ▸ hinvM.fd0, fd1 := hF_os ▸ hinvM.fd1, fd3 := hF_os ▸ hinvM.fd3
    aneOpen := fun j hj => by rw [hF_os]; exact hinvM.aneOpen j hj
    fdsFree := fun n h1 h2 => by rw [hF_os]; exact hinvM.fdsFree n h1 h2
    slotFdsMem := fun j hj => by
      have hB := srvBss_bounds P
      have hr64 : sF.cpu.mem.read64 (srvBssAddr P.L (P.L.slotFdsBssOff + 8 * j)) =
          sM.cpu.mem.read64 (srvBssAddr P.L (P.L.slotFdsBssOff + 8 * j)) := by
        apply read64_eq_of_read8; intro b hb
        rw [srvBssAddr_add, hF_mem]; simpa [hsPreM] using hBssPres _ (by omega)
      rw [hr64]; exact hinvM.slotFdsMem j hj
    aneSlots := by rw [hsF, hsMp, hsPreM]; exact hinvM.aneSlots
    dmabufsNone := by rw [hsF, hsMp, hsPreM]; exact hinvM.dmabufsNone
    fencesNone := by rw [hsF, hsMp, hsPreM]; exact hinvM.fencesNone
    weightsNone := by rw [hsF, hsMp, hsPreM]; exact hinvM.weightsNone
    deviceFaultNone := by rw [hsF, hsMp, hsPreM]; exact hinvM.deviceFaultNone
    loadsTotalEq := by rw [hsF, hsMp, hsPreM]; exact hinvM.loadsTotalEq
  }
  have hF_gap : SrvPackedGapsZero P sF.cpu.mem := by
    intro j hj; dsimp only; intro off hlo hhi _
    have hB := srvBss_bounds P; have hBnd := (srvStageBounds_mono P).1 j hj
    rw [hF_mem]; rw [show mapBytesWithPerm sM.cpu.mem shmBase P.L.shmLayout.totalSize Perm.rw shm.bytes =
        mapBytesWithPerm sPreM.cpu.mem shmBase P.L.shmLayout.totalSize Perm.rw shm.bytes by rw [hsPreM]; rfl]
    rw [hBssPres off (by omega), hsPreM]; exact hinvM.inBssZero off (by omega) (by omega)
  apply srv_reaches_refl
  refine ⟨⟨ctx, shmBase, hF_exec, hF_gap, by rw [hsF]; rfl, hinvM.openCnt, hinvM.closeCnt,
      fun fd hf => by rw [hsF, hsMp, hsPreM]; exact hinvM.slotsNoneOut fd hf⟩,
    hF_exec.running, hinvM.loadCnt, hinvM.execCnt,
    by unfold LinuxOsState.stdoutBytes; rw [hF_os, hinvM.traceNil]; rfl,
    by unfold LinuxOsState.stderrBytes; rw [hF_os, hinvM.traceNil]; rfl,
    by rw [hF_os, hinvM.stdinPos0]⟩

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
        (post := fun out =>
          out.exitCode ≠ 0#64 ∧ out.signal = none ∧ out.stdout = [] ∧ out.stderr = [])
        (tracePost := fun _ tr =>
          accelExecCount tr = 0 ∧ aneOpenCount tr = aneCloseCount tr) := by
  rcases hFault with ⟨err, hErrEq, hErrLo, hErrHi⟩
  obtain ⟨s0, ctx, hInit, hpc0, hrun0, hmem0Eq, htr0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hflt0, _, _⟩ :=
    initVaneServerState_server_valid P hParse hVal hWt hShm hShmMatch
  refine ⟨s0, hInit, srv_processRunsTo_of_reaches ?_⟩
  have hmem0 : ServerMemOk P ctx s0.cpu.mem := hmem0Eq ▸ serverMemOk_init ctx
  have hSlotsPos := P.L.numSlots_pos; have hSlotsLe := P.L.numSlots_le; unfold MAX_SERVER_PROGRAM_SLOTS at hSlotsLe
  refine srv_startup_open_run hrun0 hpc0 hmem0 ?_
  intro s1 hrun1 hpc1 hmem1 hos1 hdev1 hx19 _ hx21 _ hx24 _ _ hx28
  have hmem1Ok : ServerMemOk P ctx s1.cpu.mem := hmem1 ▸ hmem0
  refine ss_cmpReg 9 .x21 .x24 hrun1 hpc1 hmem1Ok ?_
  have hcsFalse : ConditionHolds .CS (AddWithCarry64 0#64 (~~~BitVec.ofNat 64 P.L.numSlots) true).2 = false := by
    rw [(condHolds_after_cmp64 _ _).2.2.1]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show P.L.numSlots < 2 ^ 64 by omega), decide_eq_false_iff_not]; omega
  refine ss_bCond_false 10 .CS 0x98#64 hrun1 rfl hmem1Ok
    (by simp only [CpuState.setPC, CpuState.setPState, hx21, hx24]; exact hcsFalse) ?_
  have hDevCfg := srvCfg_read64_at hmem1Ok 0 (SEG0_VADDR + P.L.devPathOff)
  refine ss_movn 11 .x0 99#16 0 (~~~99#64) hrun1 rfl hmem1Ok ?_
  refine ss_ldr64 12 .x1 .x19 0#64 (BitVec.ofNat 64 CFG_VADDR) (rodataAddr P.L.devPathOff)
    hrun1 rfl hmem1Ok (by simp [readReg64_writeReg64_gpr, hx19]) hDevCfg.2 hDevCfg.1 ?_
  refine ss_movz 13 .x2 0x0002#16 0 0x0002#64 hrun1 rfl hmem1Ok ?_
  refine ss_movk 14 .x2 0x0008#16 16 0x80002#64 hrun1 rfl hmem1Ok (by simp [readReg64_writeReg64_gpr]) ?_
  refine ss_movz 15 .x3 0#16 0 0#64 hrun1 rfl hmem1Ok ?_
  refine ss_movz 16 .x8 56#16 0 SYS_OPENAT hrun1 rfl hmem1Ok ?_
  apply srv_with_state; intro sPreO hsPreO
  refine step_srv_openat_fault (idx := 17) (err := err)
    (by rw [hsPreO]; exact hrun1) (by rw [hsPreO]; rfl)
    (by rw [hsPreO]; exact fetch_serverStart_eq hmem1Ok (idx := 17) (by decide) rfl)
    (by rw [hsPreO]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreO]; simp [readReg64_writeReg64_gpr]; exact srvRodata_readCString_devPath hmem1Ok)
    (by rw [hsPreO, hdev1, hflt0, hErrEq]) ?_
  intro sve1 _
  apply srv_with_state; intro sF hsF
  have hF_run : sF.cpu.status = .Running := by rw [hsF]; simp [hsPreO, hrun1]
  have hF_mem : ServerMemOk P ctx sF.cpu.mem := by rw [hsF, hsPreO]; exact hmem1Ok
  have hF_os : sF.cpu.os = s0.cpu.os := by rw [hsF, hsPreO]; exact hos1
  have hF_x0 : sF.cpu.readReg64 .x0 = -err := by rw [hsF]; simp [syscallRetState_readReg64]
  have hF_reg : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 3#5 → r ≠ 8#5 →
      sF.cpu.readReg64 (.gpr r) = s1.cpu.readReg64 (.gpr r) := fun r h0 h1 h2 h3 h8 => by
    rw [hsF, hsPreO]; by_cases h31 : r = 31#5; · subst h31; rfl
    · simp [syscallRetState_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne h31,
        beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3, beq_false_of_ne h8]
  refine ss_cmpImm 18 .x0 0#12 false hF_run (by rw [hsF]; rfl) hF_mem ?_
  refine ss_bCond_true 19 260 .LT 0x3c4#64 hF_run rfl hF_mem
    (by simpa [hF_x0] using condHolds_lt_neg_errno hErrLo hErrHi) ?_
  apply srv_with_state; intro s260 hs260
  have h260_run : s260.cpu.status = .Running := by rw [hs260]; exact hF_run
  have h260_mem : ServerMemOk P ctx s260.cpu.mem := by rw [hs260]; exact hF_mem
  have h260_x21 : s260.cpu.readReg64 .x21 = 0#64 := by
    rw [hs260]; simp only [setPC_readReg64, setPState_readReg64]
    rw [hF_reg 21#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx21]
  have h260_x28 : s260.cpu.readReg64 .x28 = 0#64 := by
    rw [hs260]; simp only [setPC_readReg64, setPState_readReg64]
    rw [hF_reg 28#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx28]
  refine ss_movz 260 .x22 3#16 0 3#64 h260_run (by rw [hs260]; rfl) h260_mem ?_
  refine ss_cbz_true 261 266 .x28 0x14#64 h260_run rfl h260_mem (by simp [readReg64_writeReg64_gpr, h260_x28]) ?_
  refine ss_movz 266 .x9 0#16 0 0#64 h260_run rfl h260_mem ?_
  refine ss_cmpReg 267 .x9 .x21 h260_run rfl h260_mem ?_
  refine ss_bCond_true 268 275 .CS 0x1c#64 h260_run rfl h260_mem
    (by simp [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr, h260_x21]; decide) ?_
  refine ss_movReg 275 .x0 .x22 3#64 h260_run rfl h260_mem (by simp [readReg64_writeReg64_gpr]) ?_
  refine ss_movz 276 .x8 94#16 0 SYS_EXIT_GROUP h260_run rfl h260_mem ?_
  apply srv_with_state; intro sPreE hsPreE
  refine step_srv_exit_group (by rw [hsPreE]; exact h260_run)
    (by rw [hsPreE]; exact fetch_serverStart_eq h260_mem (idx := 277) (by decide) rfl)
    (by rw [hsPreE]; simp [readReg64_writeReg64_gpr]) ?_
  intro sveE _
  have hcode : (sPreE.cpu.readReg64 Reg.x0 &&& 0xff#64) = 3#64 := by rw [hsPreE]; simp [readReg64_writeReg64_gpr]
  have hosE : sPreE.cpu.os.trace = [] := by rw [hsPreE]; change s260.cpu.os.trace = []; rw [hs260]; change sF.cpu.os.trace = []; rw [hF_os, htr0]
  have hne0 : (3#64 : BitVec 64) ≠ 0#64 := by decide
  exact ⟨3#64, by simp [hcode], ⟨hne0, rfl, by simp [ProcessOutcome.ofOsState, ProcessOutcome.traceStreamBytes, hosE],
      by simp [ProcessOutcome.ofOsState, ProcessOutcome.traceStreamBytes, hosE]⟩, rfl, rfl⟩

-- ============================================================================
-- 3. Shared Mapped Cleanup & Clauses (4) & (5): Clean EOF & Truncated Shutdown
-- ============================================================================

private theorem closeOnly_counts {extra : List VaneEffect}
    (hall : ∀ e ∈ extra, ∃ fd, e = .ane (.aneClose fd)) :
    aneOpenCount extra = 0 ∧ aneLoadCount extra = 0 ∧ accelExecCount extra = 0 ∧
    aneCloseCount extra = extra.length := by
  induction extra with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons e rest ih =>
    rcases hall e List.mem_cons_self with ⟨fd, rfl⟩
    rcases ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)) with ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, by simp [aneCloseCount, h4]; omega⟩

private theorem srv_cleanup_mapped_run {target : TaskStream.Target} {chain buf srv}
    {P : CompiledServerPlan chain buf srv} {ctx : ServerLoadedCtx P}
    {shmBase exitCode : BitVec 64} {s : VaneState} {tr : List VaneEffect}
    {osBefore : AsmCore.LinuxOsState} {trBefore : List VaneEffect}
    (hCodeMask : (exitCode &&& 0xff#64) = exitCode)
    (hInv : ServerExecInv P ctx s P.L.numSlots shmBase)
    (hPc : s.cpu.pc = pcAt 261)
    (hX22 : s.cpu.readReg64 Reg.x22 = exitCode)
    (hOpenCnt : aneOpenCount tr = P.L.numSlots)
    (hCloseCnt : aneCloseCount tr = 0)
    (hSlotsOut : ∀ fd, (∀ j < P.L.numSlots, fd ≠ BitVec.ofNat 64 (4 + j)) → s.dev.ane.slots fd = none)
    (hTrEq : tr = trBefore)
    (hOsDelta : ∃ ev, s.cpu.os.trace = osBefore.trace ++ ev ∧ stdoutBytesOfTrace ev = [] ∧ stderrBytesOfTrace ev = []) :
    VaneServerStepReachesTrace target
      (fun sf trf =>
        ∃ out, ProcessTerminatedOutcome (vaneServerMachine target) sf out ∧
          out.exitCode = exitCode ∧
          out.signal = none ∧
          stdoutDelta osBefore sf.cpu.os = [] ∧
          stderrDelta osBefore sf.cpu.os = [] ∧
          aneLoadCount (trf.drop trBefore.length) = 0 ∧
          accelExecCount (trf.drop trBefore.length) = 0 ∧
          aneOpenCount trf = aneCloseCount trf ∧
          allAneFdsClosed sf.dev.ane)
      s tr := by
  have hBaseNe0 : shmBase ≠ 0#64 := by
    have hMin := hInv.shmMapped.minAddr; have hMinV : MMAP_MIN_ADDR_16K = 65536 := rfl
    intro heq; have := congrArg BitVec.toNat heq; simp at this; omega
  have hcfg18 := srvCfg_read64_at hInv.memOk 18 P.L.shmLayout.totalSize
  rcases hInv.shmState with ⟨shm, hshm, _, _, _, _, hmBase, hmLen, hblen⟩
  refine ss_cbz_false 261 .x28 0x14#64 hInv.running hPc hInv.memOk (by rw [hInv.x28_eq]; exact hBaseNe0) ?_
  refine ss_movReg 262 .x0 .x28 shmBase hInv.running rfl hInv.memOk (by simp [hInv.x28_eq]) ?_
  refine ss_ldr64 263 .x1 .x19 0x90#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 18)) (BitVec.ofNat 64 P.L.shmLayout.totalSize)
    hInv.running rfl hInv.memOk (by simp [readReg64_writeReg64_gpr, hInv.x19_eq]; unfold CFG_VADDR; decide) hcfg18.2 hcfg18.1 ?_
  refine ss_movz 264 .x8 215#16 0 SYS_MUNMAP hInv.running rfl hInv.memOk ?_
  apply srv_with_state; intro sPreU hsPreU
  refine step_srv_munmap_shm (idx := 265) (shm := shm) (shmBase := shmBase) (shmSize := P.L.shmLayout.totalSize)
    (by rw [hsPreU]; exact hInv.running) (by rw [hsPreU]; rfl)
    (by rw [hsPreU]; exact fetch_serverStart_eq hInv.memOk (idx := 265) (by decide) rfl)
    (by rw [hsPreU]; exact hInv.memOk) (by rw [hsPreU]; exact hInv.shmMapped)
    (by rw [hsPreU]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreU]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreU]; simp [readReg64_writeReg64_gpr])
    P.L.shmTotalSize_pos P.L.shmLayout_wf.2.2.2.2.2.2.2
    (by rw [hsPreU]; exact hInv.weightsNone) (by rw [hsPreU]; exact hshm) hmBase hmLen hblen ?_
  intro sveU _; dsimp only []; intro hMemU
  apply srv_with_state; intro sU hsU
  have hU_run : sU.cpu.status = .Running := by rw [hsU]; simp [hsPreU, hInv.running]
  have hU_os : sU.cpu.os = s.cpu.os := by rw [hsU, hsPreU]; rfl
  have hU_reg : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 8#5 →
      sU.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r h0 h1 h8 => by
    rw [hsU, hsPreU]; by_cases h31 : r = 31#5; · subst h31; rfl
    · simp [syscallRetState_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne h31,
        beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h8]
  have hU_slotFds : ∀ k, 0 ≤ k → k < P.L.numSlots →
      sU.cpu.mem.read64 (srvBssAddr P.L (P.L.slotFdsBssOff + 8 * k)) = BitVec.ofNat 64 (4 + k) := by
    intro k _ hk
    have hB := srvBss_bounds P; have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
    have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
    rcases hInv.shmMapped with ⟨_, _, hShmEnd, _, _, hDisj, _⟩
    have hr64 : sU.cpu.mem.read64 (srvBssAddr P.L (P.L.slotFdsBssOff + 8 * k)) =
        s.cpu.mem.read64 (srvBssAddr P.L (P.L.slotFdsBssOff + 8 * k)) := by
      apply read64_eq_of_read8; intro b hb
      rw [srvBssAddr_add, hsU]; simp only [syscallRetState_mem, hsPreU]
      have hOut : ¬ ((srvBssAddr P.L (P.L.slotFdsBssOff + 8 * k + b) - shmBase).toNat < P.L.shmLayout.totalSize) := by
        have hlt : P.L.seg1Vaddr + (P.L.slotFdsBssOff + 8 * k + b) < 2 ^ 64 := by omega
        unfold srvBssAddr; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        rcases hDisj with hL | hR <;> omega
      unfold Mem.read8 unmapRangeNonFrozen; dsimp only []
      simp only [hOut, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl
    rw [hr64]; exact hInv.slotFdsMem k hk
  refine ss_movz 266 .x9 0#16 0 0#64 hU_run (by rw [hsU]; rfl) (by rw [hsU]; exact hMemU) ?_
  apply srv_with_state; intro sPreC hsPreC
  refine srv_close_fds_loop_run (loaded := P.L.numSlots) (Nat.le_refl _) P.L.numSlots (j := 0) (by omega)
    (exitCode := exitCode) (by rw [hsPreC]; exact hU_run) (by rw [hsPreC]; rfl)
    (by rw [hsPreC, hsU]; exact hMemU) (by rw [hsPreC]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreC]; simp [readReg64_writeReg64_gpr, hU_reg 20#5 (by decide) (by decide) (by decide), hInv.x20_eq])
    (by rw [hsPreC]; simp [readReg64_writeReg64_gpr, hU_reg 21#5 (by decide) (by decide) (by decide), hInv.x21_eq])
    (by rw [hsPreC]; simp [readReg64_writeReg64_gpr, hU_reg 22#5 (by decide) (by decide) (by decide), hX22])
    (by rw [hsPreC]; exact hU_slotFds)
    (fun k _ hk => by rw [hsPreC]; change isAneFd sU.cpu.os _ = true; rw [hU_os]; exact hInv.aneOpen k hk) ?_
  intro sC trC hC_run hC_pc hC_mem hC_x22 hC_tr hC_dm hC_fn _ hC_closed hC_pres hExC
  rcases hExC with ⟨extra, rfl, hExLen, hExAll⟩
  rcases closeOnly_counts hExAll with ⟨hExOpen, hExLoad, hExExec, hExClose⟩
  refine ss_movReg 275 .x0 .x22 exitCode hC_run hC_pc hC_mem hC_x22 ?_
  refine ss_movz 276 .x8 94#16 0 SYS_EXIT_GROUP hC_run rfl hC_mem ?_
  apply srv_with_state; intro sPreE hsPreE
  refine step_srv_exit_group (by rw [hsPreE]; exact hC_run)
    (by rw [hsPreE]; exact fetch_serverStart_eq hC_mem (idx := 277) (by decide) rfl)
    (by rw [hsPreE]; simp [readReg64_writeReg64_gpr]) ?_
  intro sveE _
  have hcode : (sPreE.cpu.readReg64 Reg.x0 &&& 0xff#64) = exitCode := by
    rw [hsPreE]; simp [readReg64_writeReg64_gpr, hCodeMask]
  rcases hOsDelta with ⟨ev, hEvTr, hEvOut, hEvErr⟩
  have hFinalTr : sPreE.cpu.os.trace = osBefore.trace ++ ev := by
    rw [hsPreE]; change sC.cpu.os.trace = _; rw [hC_tr, hsPreC]; change sU.cpu.os.trace = _; rw [hU_os, hEvTr]
  have hDelta := stdoutStderrDelta_of_append (before := osBefore) (after := sPreE.cpu.os) hFinalTr
  refine ⟨ProcessOutcome.ofOsState exitCode sPreE.cpu.os,
    srv_processTerminatedOutcome_exited (by simp [hcode]),
    rfl, rfl, by simpa [hEvOut] using hDelta.1, by simpa [hEvErr] using hDelta.2,
    by rw [hTrEq, List.drop_left]; exact hExLoad,
    by rw [hTrEq, List.drop_left]; exact hExExec,
    by rw [aneOpenCount_append, aneCloseCount_append, hOpenCnt, hCloseCnt, hExOpen, hExClose, hExLen]; omega,
    fun fd => ?_⟩
  have hSlotNone : sC.dev.ane.slots fd = none := by
    by_cases hIn : ∃ k, 0 ≤ k ∧ k < P.L.numSlots ∧ fd = BitVec.ofNat 64 (4 + k)
    · exact hC_closed fd hIn
    · rw [hC_pres fd (fun k hk1 hk2 heq => hIn ⟨k, hk1, hk2, heq⟩), hsPreC, hsU, hsPreU]
      exact hSlotsOut fd (fun k hk heq => hIn ⟨k, Nat.zero_le _, hk, heq⟩)
  have hDmNone : sC.dev.ane.dmabufs fd = none := by
    rw [hC_dm, hsPreC]; change sU.dev.ane.dmabufs fd = none
    rw [hsU]; change sPreU.dev.ane.dmabufs fd = none; rw [hsPreU, hInv.dmabufsNone]
  have hFnNone : sC.dev.ane.fences fd = none := by
    rw [hC_fn, hsPreC]; change sU.dev.ane.fences fd = none
    rw [hsU]; change sPreU.dev.ane.fences fd = none; rw [hsPreU, hInv.fencesNone]
  exact ⟨by rw [hsPreE]; exact hSlotNone, by rw [hsPreE]; exact hDmNone, by rw [hsPreE]; exact hFnNone⟩

/-- **Clause (4)**: Clean `EOF` shutdown (`unreadStdin = []` → `exitCode = 0`). -/
theorem srv_shutdown_eof {target : TaskStream.Target} {chain buf srv}
    (P : CompiledServerPlan chain buf srv)
    {σ : Unit} {s : VaneState} {tr : List VaneEffect}
    (hInv : ServerInv P σ s tr)
    (_hRun : s.cpu.status = .Running)
    (hEof : s.cpu.os.fs.unreadStdin = []) :
    VaneServerStepReachesTrace target
      (fun sf trf =>
        ∃ out, ProcessTerminatedOutcome (vaneServerMachine target) sf out ∧
          out.exitCode = 0#64 ∧
          out.signal = none ∧
          stdoutDelta s.cpu.os sf.cpu.os = [] ∧
          stderrDelta s.cpu.os sf.cpu.os = [] ∧
          aneLoadCount (trf.drop tr.length) = 0 ∧
          accelExecCount (trf.drop tr.length) = 0 ∧
          aneOpenCount trf = aneCloseCount trf ∧
          allAneFdsClosed sf.dev.ane)
      s tr := by
  rcases hInv with ⟨ctx, shmBase, hExec, _, hPc, hOpenCnt, hCloseCnt, hSlotsOut⟩
  have hDrop : s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = [] := by
    rw [← unreadStdin_eq_drop hExec.stdinQueueNil]; exact hEof
  have hcfg15 := srvCfg_read64_at hExec.memOk 15 (P.L.seg1Vaddr + P.L.reqBufBssOff)
  refine ss_ldr64 59 .x15 .x19 0x78#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 15)) (srvBssAddr P.L P.L.reqBufBssOff)
    hExec.running hPc hExec.memOk (by rw [hExec.x19_eq]; unfold CFG_VADDR; decide) hcfg15.2 hcfg15.1 ?_
  refine ss_movReg 60 .x9 .x15 (srvBssAddr P.L P.L.reqBufBssOff) hExec.running rfl hExec.memOk (by simp [readReg64_writeReg64_gpr]) ?_
  refine ss_movz 61 .x10 16#16 0 16#64 hExec.running rfl hExec.memOk ?_
  refine ss_movz 62 .x11 0#16 0 0#64 hExec.running rfl hExec.memOk ?_
  refine ss_movn 63 .x14 3#16 0 (-EINTR) hExec.running rfl hExec.memOk (hv := neg_eintr_eq_movn3.symm) ?_
  apply srv_with_state; intro sPre hsPre
  have hPre_inv : ServerExecInv P ctx sPre P.L.numSlots shmBase :=
    serverExecInv_of_unchanged hExec (by rw [hsPre]; exact hExec.running) (by rw [hsPre]; rfl) (by rw [hsPre]; rfl)
      (by rw [hsPre]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hsPre, readReg64_writeReg64_gpr])
  refine read_hdr_loop_eof sPre.dev.eintrBudget (Nat.le_refl _) hPre_inv (by rw [hsPre]; rfl)
    (by rw [hsPre]; simp [readReg64_writeReg64_gpr]) (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPre]; simp [readReg64_writeReg64_gpr]) (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPre]; exact hDrop) ?_
  intro s256 hInv256 hPc256 _ hOs256 hAne256
  refine ss_movz 256 .x22 0#16 0 0#64 hInv256.running hPc256 hInv256.memOk ?_
  refine ss_b 257 261 0x10#64 hInv256.running rfl hInv256.memOk ?_
  apply srv_with_state; intro s261 hs261
  have h261_inv : ServerExecInv P ctx s261 P.L.numSlots shmBase :=
    serverExecInv_of_unchanged hInv256 (by rw [hs261]; exact hInv256.running) (by rw [hs261]; rfl) (by rw [hs261]; rfl)
      (by rw [hs261]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs261, readReg64_writeReg64_gpr])
  exact srv_cleanup_mapped_run (exitCode := 0#64) (osBefore := s.cpu.os) (trBefore := tr)
    (by decide) h261_inv (by rw [hs261]; rfl) (by rw [hs261]; simp [readReg64_writeReg64_gpr])
    hOpenCnt hCloseCnt (fun fd hf => by rw [hs261, hAne256, hsPre]; exact hSlotsOut fd hf) rfl
    ⟨[], by rw [hs261]; change s256.cpu.os.trace = _; rw [hOs256, hsPre]; simp, rfl, rfl⟩

theorem encodeU32LE_len (v : UInt32) : (encodeU32LE v).length = 4 := rfl
theorem encodeU64LE_len (v : UInt64) : (encodeU64LE v).length = 8 := rfl
theorem encodePacketHeader_len (h : VanePacketHeader) : (encodePacketHeader h).length = 16 := by
  unfold encodePacketHeader; simp [encodeU32LE_len, encodeU64LE_len]

theorem read32_of_encodeU32LE {m : Arm64.Memory} {base : BitVec 64} {v : UInt32}
    (hr : m.readBytes base 4 = encodeU32LE v) :
    m.read32 base = v.toBitVec := by
  have h8 : ∀ k (hk : k < 4), m.read8 (base + BitVec.ofNat 64 k) = (encodeU32LE v)[k]'(by rw [encodeU32LE_len]; exact hk) := by
    intro k hk
    have hget := congrArg (fun l => l[k]?) hr
    rw [List.getElem?_eq_getElem (by rw [readBytes_len]; exact hk),
        List.getElem?_eq_getElem (by rw [encodeU32LE_len]; exact hk), Option.some.injEq] at hget
    rw [← readBytes_getElem m base 4 k hk]; exact hget
  unfold Mem.read32
  rw [h8 0 (by omega), h8 1 (by omega), h8 2 (by omega), h8 3 (by omega)]
  unfold encodeU32LE; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_ofNat, Nat.testBit_and, Nat.testBit_shiftRight]
  have hmask : ∀ j < 8, (0xff : Nat).testBit j = true := fun j hj => by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  by_cases h1 : i < 8
  · simp [h1, hmask i h1, BitVec.getLsbD]
  · by_cases h2 : i < 16
    · have ha : i - 8 < 8 := by omega
      simp [h1, ha, hmask (i - 8) ha, show 8 + (i - 8) = i by omega, BitVec.getLsbD]
    · by_cases h3 : i < 24
      · have ha : ¬(i - 8 < 8) := by omega
        have hb : i - 8 - 8 < 8 := by omega
        simp [h1, ha, hb, hmask (i - 8 - 8) hb, show 16 + (i - 8 - 8) = i by omega, BitVec.getLsbD]
      · have ha : ¬(i - 8 < 8) := by omega
        have hb : ¬(i - 8 - 8 < 8) := by omega
        have hc : i - 8 - 8 - 8 < 8 := by omega
        simp [h1, ha, hb, hc, hmask (i - 8 - 8 - 8) hc, show 24 + (i - 8 - 8 - 8) = i by omega, BitVec.getLsbD]

/-- **Clause (5)**: Truncated framing shutdown (`IsTruncatedFrame` → `exitCode = 1`, zero execs). -/
theorem srv_shutdown_trunc {target : TaskStream.Target} {rawOnnx : ByteArray} {opts : CompileOnnxOpts}
    {chain buf srv} (P : CompiledServerPlan chain buf srv)
    {σ : Unit} {s : VaneState} {tr : List VaneEffect}
    (hInv : ServerInv P σ s tr)
    (_hRun : s.cpu.status = .Running)
    (hTrunc : IsTruncatedFrame (validOnnxServerReq rawOnnx opts P.L.shmLayout) encodeOnnxServerReq σ s.cpu.os.fs.unreadStdin) :
    VaneServerStepReachesTrace target
      (fun sf trf =>
        ∃ out, ProcessTerminatedOutcome (vaneServerMachine target) sf out ∧
          out.exitCode = 1#64 ∧
          out.signal = none ∧
          stdoutDelta s.cpu.os sf.cpu.os = [] ∧
          stderrDelta s.cpu.os sf.cpu.os = [] ∧
          aneLoadCount (trf.drop tr.length) = 0 ∧
          accelExecCount (trf.drop tr.length) = 0 ∧
          aneOpenCount trf = aneCloseCount trf ∧
          allAneFdsClosed sf.dev.ane)
      s tr := by
  rcases hInv with ⟨ctx, shmBase, hExec, _, hPc, hOpenCnt, hCloseCnt, hSlotsOut⟩
  let avail := s.cpu.os.fs.unreadStdin
  have hDrop : s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = avail := by
    rw [← unreadStdin_eq_drop hExec.stdinQueueNil]
  have hAvPos : 0 < avail.length := by
    cases hav : avail with
    | nil => exact absurd hav hTrunc.1
    | cons _ _ => simp
  have hcfg15 := srvCfg_read64_at hExec.memOk 15 (P.L.seg1Vaddr + P.L.reqBufBssOff)
  let doneTrunc : VaneState → List VaneEffect → Prop := fun sf trf =>
    ∃ out, ProcessTerminatedOutcome (vaneServerMachine target) sf out ∧
      out.exitCode = 1#64 ∧ out.signal = none ∧
      stdoutDelta s.cpu.os sf.cpu.os = [] ∧ stderrDelta s.cpu.os sf.cpu.os = [] ∧
      aneLoadCount (trf.drop tr.length) = 0 ∧ accelExecCount (trf.drop tr.length) = 0 ∧
      aneOpenCount trf = aneCloseCount trf ∧ allAneFdsClosed sf.dev.ane
  have hFrom258 : ∀ s258,
      ServerExecInv P ctx s258 P.L.numSlots shmBase →
      s258.cpu.pc = pcAt 258 →
      s258.dev.ane = s.dev.ane →
      (∃ ev, s258.cpu.os.trace = s.cpu.os.trace ++ ev ∧ stdoutBytesOfTrace ev = [] ∧ stderrBytesOfTrace ev = []) →
      VaneServerStepReachesTrace target doneTrunc s258 tr := by
    intro s258 hInv258 hPc258 hAne258 hEv258
    refine ss_movz 258 .x22 1#16 0 1#64 hInv258.running hPc258 hInv258.memOk ?_
    refine ss_b 259 261 0x8#64 hInv258.running rfl hInv258.memOk ?_
    apply srv_with_state; intro s261 hs261
    have h261_inv : ServerExecInv P ctx s261 P.L.numSlots shmBase :=
      serverExecInv_of_unchanged hInv258 (by rw [hs261]; exact hInv258.running) (by rw [hs261]; rfl) (by rw [hs261]; rfl)
        (by rw [hs261]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs261, readReg64_writeReg64_gpr])
    exact srv_cleanup_mapped_run (exitCode := 1#64) (osBefore := s.cpu.os) (trBefore := tr)
      (by decide) h261_inv (by rw [hs261]; rfl) (by rw [hs261]; simp [readReg64_writeReg64_gpr])
      hOpenCnt hCloseCnt (fun fd hf => by rw [hs261, hAne258]; exact hSlotsOut fd hf) rfl
      (by rcases hEv258 with ⟨ev, h1, h2, h3⟩; exact ⟨ev, by rw [hs261]; exact h1, h2, h3⟩)
  refine ss_ldr64 59 .x15 .x19 0x78#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 15)) (srvBssAddr P.L P.L.reqBufBssOff)
    hExec.running hPc hExec.memOk (by rw [hExec.x19_eq]; unfold CFG_VADDR; decide) hcfg15.2 hcfg15.1 ?_
  refine ss_movReg 60 .x9 .x15 (srvBssAddr P.L P.L.reqBufBssOff) hExec.running rfl hExec.memOk (by simp [readReg64_writeReg64_gpr]) ?_
  refine ss_movz 61 .x10 16#16 0 16#64 hExec.running rfl hExec.memOk ?_
  refine ss_movz 62 .x11 0#16 0 0#64 hExec.running rfl hExec.memOk ?_
  refine ss_movn 63 .x14 3#16 0 (-EINTR) hExec.running rfl hExec.memOk (hv := neg_eintr_eq_movn3.symm) ?_
  apply srv_with_state; intro sPre hsPre
  have hPre_inv : ServerExecInv P ctx sPre P.L.numSlots shmBase :=
    serverExecInv_of_unchanged hExec (by rw [hsPre]; exact hExec.running) (by rw [hsPre]; rfl) (by rw [hsPre]; rfl)
      (by rw [hsPre]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hsPre, readReg64_writeReg64_gpr])
  by_cases hLt16 : avail.length < 16
  · refine read_hdr_loop_trunc (sPre.dev.eintrBudget + avail.length) (got := 0) (rem := 16) (avail := avail)
      (Nat.le_refl _) (by omega) (by omega) hLt16 hPre_inv (by rw [hsPre]; rfl)
      (by rw [hsPre]; simp [readReg64_writeReg64_gpr]) (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
      (by rw [hsPre]; simp [readReg64_writeReg64_gpr]) (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
      (by rw [hsPre]; exact hDrop) ?_
    intro s258 hInv258 hPc258 _ hAne258 hEv258
    exact hFrom258 s258 hInv258 hPc258 (hAne258.trans (by rw [hsPre]))
      (by rcases hEv258 with ⟨ev, h1, h2, h3⟩; exact ⟨ev, by rw [h1, hsPre]; rfl, h2, h3⟩)
  · have hAvLen : avail.length = s.cpu.os.fs.unreadStdin.length := rfl
    rcases hTrunc.2 with hShort | ⟨req, _, hLtEnc, hTakeEq⟩
    · unfold VANE_HEADER_SIZE at hShort; omega
    have hTagRun : ∃ reqId, avail.take 16 = encodePacketHeader { tag := TAG_RUN_SLOT, reqId := reqId } ∧
        (avail.drop 16).length < 4 := by
      cases req with
      | badTag hdr =>
        have hlen : (encodeOnnxServerReq (.badTag hdr)).length = 16 := encodePacketHeader_len hdr
        omega
      | runSlot reqId shmSlotIdx frame =>
        have hEnc : encodeOnnxServerReq (.runSlot reqId shmSlotIdx frame) =
            encodePacketHeader { tag := TAG_RUN_SLOT, reqId := reqId } ++ encodeU32LE shmSlotIdx := rfl
        have hlen : (encodeOnnxServerReq (.runSlot reqId shmSlotIdx frame)).length = 20 := by
          rw [hEnc, List.length_append, encodePacketHeader_len, encodeU32LE_len]
        refine ⟨reqId, ?_, by simp; omega⟩
        change s.cpu.os.fs.unreadStdin.take 16 = _
        rw [hTakeEq, List.take_take, Nat.min_eq_left (by omega), hEnc,
            List.take_append_of_le_length (by rw [encodePacketHeader_len]; omega),
            List.take_of_length_le (by rw [encodePacketHeader_len]; omega)]
      | badSlot reqId shmSlotIdx =>
        have hEnc : encodeOnnxServerReq (.badSlot reqId shmSlotIdx) =
            encodePacketHeader { tag := TAG_RUN_SLOT, reqId := reqId } ++ encodeU32LE shmSlotIdx := rfl
        have hlen : (encodeOnnxServerReq (.badSlot reqId shmSlotIdx)).length = 20 := by
          rw [hEnc, List.length_append, encodePacketHeader_len, encodeU32LE_len]
        refine ⟨reqId, ?_, by simp; omega⟩
        change s.cpu.os.fs.unreadStdin.take 16 = _
        rw [hTakeEq, List.take_take, Nat.min_eq_left (by omega), hEnc,
            List.take_append_of_le_length (by rw [encodePacketHeader_len]; omega),
            List.take_of_length_le (by rw [encodePacketHeader_len]; omega)]
    rcases hTagRun with ⟨reqId, hHdrEq, hDropLt4⟩
    have hChunkLen : (avail.take 16).length = 16 := by rw [hHdrEq, encodePacketHeader_len]
    refine read_hdr_loop_full (sPre.dev.eintrBudget + 16) (got := 0) (rem := 16)
      (chunk := avail.take 16) (rest := avail.drop 16)
      (Nat.le_refl _) (by omega) hChunkLen hPre_inv (by rw [hsPre]; rfl)
      (by rw [hsPre]; simp [readReg64_writeReg64_gpr]) (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
      (by rw [hsPre]; simp [readReg64_writeReg64_gpr]) (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
      (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
      (by rw [hsPre]; change s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = _; rw [hDrop, List.take_append_drop]) ?_
    intro s81 hInv81 hPc81 hx15_81 hRb81 _ hDrop81 hAne81 ⟨ev1, hTr81, hOut81, hErr81⟩
    have hTag4 : s81.cpu.mem.readBytes (srvBssAddr P.L P.L.reqBufBssOff) 4 = encodeU32LE TAG_RUN_SLOT := by
      have h := congrArg (List.take 4) hRb81
      have h16 : s81.cpu.mem.readBytes (srvBssAddr P.L (P.L.reqBufBssOff + 0)) 16 =
          s81.cpu.mem.readBytes (srvBssAddr P.L P.L.reqBufBssOff) 4 ++
          s81.cpu.mem.readBytes (srvBssAddr P.L P.L.reqBufBssOff + BitVec.ofNat 64 4) 12 := by
        simpa [Nat.add_zero] using readBytes_append_split s81.cpu.mem (srvBssAddr P.L P.L.reqBufBssOff) 4 12
      rw [h16, List.take_append_of_le_length (by rw [readBytes_len]; omega),
          List.take_of_length_le (by rw [readBytes_len]; omega), hHdrEq, encodePacketHeader,
          List.append_assoc, List.take_append_of_le_length (by rw [encodeU32LE_len]; omega),
          List.take_of_length_le (by rw [encodeU32LE_len]; omega)] at h
      exact h
    have hRdTag : s81.cpu.mem.read32 (srvBssAddr P.L P.L.reqBufBssOff) = 1#32 := by
      simpa [TAG_RUN_SLOT] using read32_of_encodeU32LE hTag4
    have hB := srvBss_bounds P
    refine ss_ldr32 81 .x9 .x15 0#64 (srvBssAddr P.L P.L.reqBufBssOff) 1#32 hInv81.running hPc81 hInv81.memOk
      (by rw [hx15_81, BitVec.add_zero]) (hInv81.memOk.canRead_bss (by omega)) hRdTag ?_
    refine ss_cmpImm 82 .x9 1#12 false hInv81.running rfl hInv81.memOk ?_
    refine ss_bCond_false 83 .NE 0x254#64 hInv81.running rfl hInv81.memOk
      (by simp [readReg64_writeReg64_gpr]; decide) ?_
    refine ss_addImm 84 .x9 .x15 16#12 false (srvBssAddr P.L (P.L.reqBufBssOff + 16)) hInv81.running rfl hInv81.memOk
      (by simp [readReg64_writeReg64_gpr, hx15_81]; exact srvBssAddr_add P.L P.L.reqBufBssOff 16) ?_
    refine ss_movz 85 .x10 4#16 0 4#64 hInv81.running rfl hInv81.memOk ?_
    refine ss_movn 86 .x14 3#16 0 (-EINTR) hInv81.running rfl hInv81.memOk (hv := neg_eintr_eq_movn3.symm) ?_
    apply srv_with_state; intro s87 hs87
    have h87_inv : ServerExecInv P ctx s87 P.L.numSlots shmBase :=
      serverExecInv_of_unchanged hInv81 (by rw [hs87]; exact hInv81.running) (by rw [hs87]; rfl) (by rw [hs87]; rfl)
        (by rw [hs87]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs87, readReg64_writeReg64_gpr])
    refine read_payload_loop_trunc (s87.dev.eintrBudget + (avail.drop 16).length)
      (got := 0) (rem := 4) (avail := avail.drop 16) (Nat.le_refl _) (by omega) hDropLt4 h87_inv
      (by rw [hs87]; rfl) (by rw [hs87]; simp [readReg64_writeReg64_gpr])
      (by rw [hs87]; simp [readReg64_writeReg64_gpr]) (by rw [hs87]; simp [readReg64_writeReg64_gpr])
      (by rw [hs87]; exact hDrop81) ?_
    intro s258 hInv258 hPc258 _ hAne258 ⟨ev2, hTr258, hOut258, hErr258⟩
    exact hFrom258 s258 hInv258 hPc258 (hAne258.trans (by rw [hs87]; exact hAne81.trans (by rw [hsPre])))
      ⟨ev1 ++ ev2, by rw [hTr258, hs87]; change s81.cpu.os.trace ++ ev2 = _; rw [hTr81, hsPre]; simp [List.append_assoc],
       by rw [stdoutBytesOfTrace_append, hOut81, hOut258]; rfl,
       by rw [stderrBytesOfTrace_append, hErr81, hErr258]; rfl⟩

end Vane.Proofs.Elf.ServerStartupShutdown
