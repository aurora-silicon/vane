module

public import Vane.Proofs.Elf.SpatialServerInv
import Vane.Proofs.Elf.SpatialServerLoad
import Vane.Proofs.Elf.SpatialServerIo
import Vane.Proofs.Elf.SpatialServerPayloadIo
import Vane.Proofs.Elf.ServerStepComb
import Vane.Proofs.Elf.ServerSyscalls
import Vane.Proofs.Elf.ServerLoadLoop
import Vane.Proofs.Elf.ServerInv
import Vane.Proofs.Elf.ServerStartupShutdown
import all Vane.Proofs.Elf.SpatialServerLoader
import all Vane.Proofs.Elf.SpatialServerInv
import all Vane.Proofs.Elf.ServerInv

public section

/-!
# Spatially Tiled `VaneServer` Startup & Shutdown Proofs (`Vane.Proofs.Elf.SpatialServerStartup`)

Proves:
1. **Clause (1) — Load-once startup on healthy device** (`sp_startup_ok`):
   `pcAt 0 → 56` (`openat` + `H16_LOAD_EXT` loop + `mmap(fd=3)`).
2. **Clause (2) — Fail-closed startup on `deviceFault`** (`sp_startup_fault`):
   `openat` returns `-err` on slot 0 → `shutdown_err_3` → `exit_group(3)`.
3. **Clause (4) — Clean EOF shutdown** (`sp_shutdown_eof`):
   `SpatialServerInv` + `unreadStdin = []` → `munmap` → `close_loop` → `exit_group(0)`.
4. **Clause (5) — Truncated framing shutdown** (`sp_shutdown_trunc`):
   `SpatialServerInv` + `IsTruncatedFrame` → `munmap` → `close_loop` → `exit_group(1)`.
-/

namespace Vane.Proofs.Elf.SpatialServerStartup

open AsmCore
open AsmCore.Process
open Arm64
open Vane.Spec
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Elf
open Vane.Proofs.Elf.Decode
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.ServerStepComb
open Vane.Proofs.Elf.ServerSyscalls
open Vane.Proofs.Elf.ServerLoadLoop
open Vane.Proofs.Elf.ServerLoader
open Vane.Proofs.Elf.ServerInv
open Vane.Proofs.Elf.ServerStartupShutdown
open Vane.Proofs.Elf.SpatialServerDecode
open Vane.Proofs.Elf.SpatialServerLayout
open Vane.Proofs.Elf.SpatialServerLoader
open Vane.Proofs.Elf.SpatialServerInv
open Vane.Proofs.Elf.SpatialServerLoad
open Vane.Proofs.Elf.SpatialServerIo
open Vane.Proofs.Elf.SpatialServerPayloadIo

-- ============================================================================
-- 1. Clauses (1) & (2): Load-Once Healthy Startup & Fail-Closed `deviceFault`
-- ============================================================================

private theorem alignUp16K_of_mod {n : Nat} (h : n % ANE_PAGE_SIZE_16K = 0) :
    alignUp16K n = n := by
  unfold alignUp16K; unfold ANE_PAGE_SIZE_16K at h ⊢; omega

/-- **Clause (1)**: Load-once startup on healthy device (`pcAt 0 → 56`). -/
theorem sp_startup_ok {target : TaskStream.Target} {chain vt buf srv}
    (P : SpatialServerPlan chain vt buf srv)
    (hTarget : vt.tiled.target = target)
    {img : ElfImage} {inputs : ProcessInputs} {srvInit : VaneServerInit} {shm : ShmSlotState}
    (hParse : Arm64.Process.ElfImage.parse srv.elfBytes = .ok img)
    (hVal : inputs.Valid) (hWt : srvInit.weights = none)
    (hShm : srvInit.shm = some shm) (hShmMatch : shmSlotMatchesLayout shm srv.shmSlotLayout)
    (hHealthy : srvInit.deviceFault = none) :
    ∃ s0, initVaneServerState img inputs srvInit = .ok s0 ∧
      VaneServerStepReachesTrace target
        (fun s tr =>
          SpatialServerInv P () s tr ∧
          s.cpu.status = .Running ∧
          aneLoadCount tr = P.L.numSlots ∧
          accelExecCount tr = 0 ∧
          s.cpu.os.stdoutBytes = [] ∧
          s.cpu.os.stderrBytes = [] ∧
          s.cpu.os.fs.stdinPos = 0)
        s0 [] := by
  obtain ⟨s0, ctx, hInit, hpc0, hrun0, hmem0Eq, htr0, _, _, hpos0, hsc0, hsq0, _,
    hfd0, hfd1, hfd3, hfree0, hslots0, hdm0, hfn0, hshm0, hwt0, hflt0, hld0, _⟩ :=
    initVaneServerState_spatial_valid P hParse hVal hWt hShm hShmMatch
  refine ⟨s0, hInit, ?_⟩
  have hmem0 : SpatialMemOk P ctx s0.cpu.mem := hmem0Eq ▸ spatialMemOk_init ctx
  refine sp_startup_open_run hrun0 hpc0 hmem0 ?_
  intro s1 hrun1 hpc1 hmem1 hos1 hdev1 hx19 hx20 hx21 hx23 hx24 hx25 hx26 hx28
  have hPre0 : SpPreMmapInv P ctx s1 [] 0 shm := {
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
    aneSlots := fun _ hj => by omega
    slotsNoneOut := fun fd _ => by rw [hdev1, hslots0]
    dmabufsNone := by rw [hdev1, hdm0], fencesNone := by rw [hdev1, hfn0]
    shmEq := by rw [hdev1, hshm0], weightsNone := by rw [hdev1, hwt0]
    deviceFaultNone := by rw [hdev1, hflt0, hHealthy], loadsTotalEq := by rw [hdev1, hld0]
    openCnt := rfl, loadCnt := rfl, closeCnt := rfl, execCnt := rfl
  }
  refine sp_load_loop_run hTarget P.L.numSlots (loaded := 0) (by omega) hpc1 hPre0 ?_
  intro sM trM hinvM hpcM
  have hcfg18 := spCfg_read64_at hinvM.memOk 18 P.L.shmLayout.totalSize
  refine sp_movz 45 .x0 0#16 0 0#64 hinvM.running hpcM hinvM.memOk.codeLoaded ?_
  refine sp_ldr64 46 .x1 .x19 0x90#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 18)) (BitVec.ofNat 64 P.L.shmLayout.totalSize)
    hinvM.running rfl hinvM.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr, hinvM.x19]; unfold CFG_VADDR; decide) hcfg18.2 hcfg18.1 ?_
  refine sp_movz 47 .x2 3#16 0 PROT_RW hinvM.running rfl hinvM.memOk.codeLoaded ?_
  refine sp_movz 48 .x3 1#16 0 MAP_SHARED hinvM.running rfl hinvM.memOk.codeLoaded ?_
  refine sp_movz 49 .x4 3#16 0 3#64 hinvM.running rfl hinvM.memOk.codeLoaded ?_
  refine sp_movz 50 .x5 0#16 0 0#64 hinvM.running rfl hinvM.memOk.codeLoaded ?_
  refine sp_movz 51 .x8 222#16 0 SYS_MMAP hinvM.running rfl hinvM.memOk.codeLoaded ?_
  apply srv_with_state; intro sPreM hsPreM
  have hShmMod := P.L.shmLayout_wf.2.2.2.2.2.2.2
  have hShmPos := P.L.shmTotalSize_pos
  have hShmLe := P.L.shmTotalSize_le; have hShmMax : SPATIAL_MAX_SHM_BYTES = 256 * 1024 * 1024 := rfl
  have hShmMatchL : shmSlotMatchesLayout shm P.L.shmLayout := P.L.shmLayout_eq ▸ hShmMatch
  have hLenToNat : (BitVec.ofNat 64 P.L.shmLayout.totalSize).toNat = P.L.shmLayout.totalSize := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hAlignEq : alignUp16K P.L.shmLayout.totalSize = P.L.shmLayout.totalSize := alignUp16K_of_mod hShmMod
  rcases hinvM.fd3 with ⟨d3, hd3, hkd3⟩
  have hExBase : ∃ b, ValidMmapAddr16K sPreM.cpu.mem b P.L.shmLayout.totalSize :=
    ⟨BitVec.ofNat 64 MAX_USER_END,
      exists_validMmapAddr16K_spatial ctx (by rw [hsPreM]; exact hinvM.permEq) hShmPos hShmLe hShmMod⟩
  refine step_srv_mmap_shm (idx := 52) (desc := d3) (shm := shm) (size := P.L.shmLayout.totalSize)
    (by rw [hsPreM]; exact hinvM.running) (by rw [hsPreM]; rfl)
    (by rw [hsPreM]; exact hinvM.memOk.codeLoaded.fetch 52 (by decide))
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
    spatialMem_after_mmap_shm (P := P) (ctx := ctx) (m := sPreM.cpu.mem) (bs := shm.bytes)
      (by rw [hsPreM]; exact hinvM.memOk) hValidM hShmMatchL.2.2.2.2.2.2
  have hBaseBounds := validMmap_bounds hValidM
  apply srv_with_state; intro sMp hsMp
  have hMp_run : sMp.cpu.status = .Running := by rw [hsMp]; simp [hsPreM, hinvM.running]
  have hMp_mem : SpatialMemOk P ctx sMp.cpu.mem := by rw [hsMp]; exact hMemAfter
  have hMp_x0 : sMp.cpu.readReg64 .x0 = shmBase := by rw [hsMp]; simp [syscallRetState_readReg64]
  have hMp_reg : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 3#5 → r ≠ 4#5 → r ≠ 5#5 → r ≠ 8#5 →
      sMp.cpu.readReg64 (.gpr r) = sM.cpu.readReg64 (.gpr r) := fun r h0 h1 h2 h3 h4 h5 h8 => by
    rw [hsMp, hsPreM]; by_cases h31 : r = 31#5; · subst h31; rfl
    · simp [syscallRetState_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne h31,
        beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3,
        beq_false_of_ne h4, beq_false_of_ne h5, beq_false_of_ne h8]
  refine sp_cmpImm 53 .x0 0#12 false hMp_run (by rw [hsMp]; rfl) hMp_mem.codeLoaded ?_
  refine sp_bCond_false 54 .LT 0x2e4#64 hMp_run rfl hMp_mem.codeLoaded
    (by simpa [hMp_x0] using condHolds_lt_of_lt_2_63 hBaseBounds.2) ?_
  refine sp_movReg 55 .x28 .x0 shmBase hMp_run rfl hMp_mem.codeLoaded (by simp [hMp_x0]) ?_
  apply srv_with_state; intro sF hsF
  have hF_mem : sF.cpu.mem = mapBytesWithPerm sM.cpu.mem shmBase P.L.shmLayout.totalSize Perm.rw shm.bytes := by
    rw [hsF, hsMp, hsPreM]; rfl
  have hF_os : sF.cpu.os = sM.cpu.os := by rw [hsF, hsMp, hsPreM]; rfl
  have hF_reg : ∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 23#5 ∨ r = 24#5 ∨ r = 25#5 →
      sF.cpu.readReg64 (.gpr r) = sM.cpu.readReg64 (.gpr r) := fun r hr => by
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hsF, readReg64_writeReg64_gpr, hMp_reg]
  have hF_exec : SpatialExecInv P ctx sF P.L.numSlots shmBase := {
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
      have hB := spBss_bounds P
      have hr64 : sF.cpu.mem.read64 (spBssAddr P.L (P.L.slotFdsBssOff + 8 * j)) =
          sM.cpu.mem.read64 (spBssAddr P.L (P.L.slotFdsBssOff + 8 * j)) := by
        apply read64_eq_of_read8; intro b hb
        rw [spBssAddr_add, hF_mem]; simpa [hsPreM] using hBssPres _ (by omega)
      rw [hr64]; exact hinvM.slotFdsMem j hj
    aneSlots := by rw [hsF, hsMp, hsPreM]; exact hinvM.aneSlots
    dmabufsNone := by rw [hsF, hsMp, hsPreM]; exact hinvM.dmabufsNone
    fencesNone := by rw [hsF, hsMp, hsPreM]; exact hinvM.fencesNone
    weightsNone := by rw [hsF, hsMp, hsPreM]; exact hinvM.weightsNone
    deviceFaultNone := by rw [hsF, hsMp, hsPreM]; exact hinvM.deviceFaultNone
    loadsTotalEq := by rw [hsF, hsMp, hsPreM]; exact hinvM.loadsTotalEq
  }
  apply srv_reaches_refl
  refine ⟨⟨ctx, shmBase, hF_exec, by rw [hsF]; rfl, hinvM.openCnt, hinvM.closeCnt,
      fun fd hf => by rw [hsF, hsMp, hsPreM]; exact hinvM.slotsNoneOut fd hf⟩,
    hF_exec.running, hinvM.loadCnt, hinvM.execCnt,
    by unfold LinuxOsState.stdoutBytes; rw [hF_os, hinvM.traceNil]; rfl,
    by unfold LinuxOsState.stderrBytes; rw [hF_os, hinvM.traceNil]; rfl,
    by rw [hF_os, hinvM.stdinPos0]⟩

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
        (post := fun out =>
          out.exitCode ≠ 0#64 ∧ out.signal = none ∧ out.stdout = [] ∧ out.stderr = [])
        (tracePost := fun _ tr =>
          accelExecCount tr = 0 ∧ aneOpenCount tr = aneCloseCount tr) := by
  rcases hFault with ⟨err, hErrEq, hErrLo, hErrHi⟩
  obtain ⟨s0, ctx, hInit, hpc0, hrun0, hmem0Eq, htr0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hflt0, _, _⟩ :=
    initVaneServerState_spatial_valid P hParse hVal hWt hShm hShmMatch
  refine ⟨s0, hInit, srv_processRunsTo_of_reaches ?_⟩
  have hmem0 : SpatialMemOk P ctx s0.cpu.mem := hmem0Eq ▸ spatialMemOk_init ctx
  have hSlotsPos := P.L.numSlots_pos; have hSlotsLe := P.L.numSlots_le; unfold SPATIAL_MAX_SERVER_SLOTS at hSlotsLe
  refine sp_startup_open_run hrun0 hpc0 hmem0 ?_
  intro s1 hrun1 hpc1 hmem1 hos1 hdev1 hx19 _ hx21 _ hx24 _ _ hx28
  have hmem1Ok : SpatialMemOk P ctx s1.cpu.mem := hmem1 ▸ hmem0
  refine sp_cmpReg 9 .x21 .x24 hrun1 hpc1 hmem1Ok.codeLoaded ?_
  have hcsFalse : ConditionHolds .CS (AddWithCarry64 0#64 (~~~BitVec.ofNat 64 P.L.numSlots) true).2 = false := by
    rw [(condHolds_after_cmp64 _ _).2.2.1]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show P.L.numSlots < 2 ^ 64 by omega), decide_eq_false_iff_not]; omega
  refine sp_bCond_false 10 .CS 0x8c#64 hrun1 rfl hmem1Ok.codeLoaded
    (by simp only [CpuState.setPC, CpuState.setPState, hx21, hx24]; exact hcsFalse) ?_
  have hDevCfg := spCfg_read64_at hmem1Ok 0 (SEG0_VADDR + P.L.devPathOff)
  refine sp_movn 11 .x0 99#16 0 (~~~99#64) hrun1 rfl hmem1Ok.codeLoaded ?_
  refine sp_ldr64 12 .x1 .x19 0#64 (BitVec.ofNat 64 CFG_VADDR) (rodataAddr P.L.devPathOff)
    hrun1 rfl hmem1Ok.codeLoaded (by simp [readReg64_writeReg64_gpr, hx19]) hDevCfg.2 hDevCfg.1 ?_
  refine sp_movz 13 .x2 0x0002#16 0 0x0002#64 hrun1 rfl hmem1Ok.codeLoaded ?_
  refine sp_movk 14 .x2 0x0008#16 16 0x80002#64 hrun1 rfl hmem1Ok.codeLoaded (by simp [readReg64_writeReg64_gpr]) ?_
  refine sp_movz 15 .x3 0#16 0 0#64 hrun1 rfl hmem1Ok.codeLoaded ?_
  refine sp_movz 16 .x8 56#16 0 SYS_OPENAT hrun1 rfl hmem1Ok.codeLoaded ?_
  apply srv_with_state; intro sPreO hsPreO
  refine step_srv_openat_fault (idx := 17) (err := err)
    (by rw [hsPreO]; exact hrun1) (by rw [hsPreO]; rfl)
    (by rw [hsPreO]; exact hmem1Ok.codeLoaded.fetch 17 (by decide))
    (by rw [hsPreO]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreO]; simp [readReg64_writeReg64_gpr]; exact spRodata_readCString_devPath hmem1Ok)
    (by rw [hsPreO, hdev1, hflt0, hErrEq]) ?_
  intro sve1 _
  apply srv_with_state; intro sF hsF
  have hF_run : sF.cpu.status = .Running := by rw [hsF]; simp [hsPreO, hrun1]
  have hF_mem : SpatialMemOk P ctx sF.cpu.mem := by rw [hsF, hsPreO]; exact hmem1Ok
  have hF_os : sF.cpu.os = s0.cpu.os := by rw [hsF, hsPreO]; exact hos1
  have hF_x0 : sF.cpu.readReg64 .x0 = -err := by rw [hsF]; simp [syscallRetState_readReg64]
  have hF_reg : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 3#5 → r ≠ 8#5 →
      sF.cpu.readReg64 (.gpr r) = s1.cpu.readReg64 (.gpr r) := fun r h0 h1 h2 h3 h8 => by
    rw [hsF, hsPreO]; by_cases h31 : r = 31#5; · subst h31; rfl
    · simp [syscallRetState_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne h31,
        beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3, beq_false_of_ne h8]
  refine sp_cmpImm 18 .x0 0#12 false hF_run (by rw [hsF]; rfl) hF_mem.codeLoaded ?_
  refine sp_bCond_true 19 239 .LT 0x370#64 hF_run rfl hF_mem.codeLoaded
    (by simpa [hF_x0] using condHolds_lt_neg_errno hErrLo hErrHi) ?_
  apply srv_with_state; intro s239 hs239
  have h239_run : s239.cpu.status = .Running := by rw [hs239]; exact hF_run
  have h239_mem : SpatialMemOk P ctx s239.cpu.mem := by rw [hs239]; exact hF_mem
  have h239_x21 : s239.cpu.readReg64 .x21 = 0#64 := by
    rw [hs239]; simp only [setPC_readReg64, setPState_readReg64]
    rw [hF_reg 21#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx21]
  have h239_x28 : s239.cpu.readReg64 .x28 = 0#64 := by
    rw [hs239]; simp only [setPC_readReg64, setPState_readReg64]
    rw [hF_reg 28#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx28]
  refine sp_movz 239 .x22 3#16 0 3#64 h239_run (by rw [hs239]; rfl) h239_mem.codeLoaded ?_
  refine sp_cbz_true 240 245 .x28 0x14#64 h239_run rfl h239_mem.codeLoaded (by simp [readReg64_writeReg64_gpr, h239_x28]) ?_
  refine sp_movz 245 .x9 0#16 0 0#64 h239_run rfl h239_mem.codeLoaded ?_
  refine sp_cmpReg 246 .x9 .x21 h239_run rfl h239_mem.codeLoaded ?_
  refine sp_bCond_true 247 254 .CS 0x1c#64 h239_run rfl h239_mem.codeLoaded
    (by simp [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr, h239_x21]; decide) ?_
  refine sp_movReg 254 .x0 .x22 3#64 h239_run rfl h239_mem.codeLoaded (by simp [readReg64_writeReg64_gpr]) ?_
  refine sp_movz 255 .x8 94#16 0 SYS_EXIT_GROUP h239_run rfl h239_mem.codeLoaded ?_
  apply srv_with_state; intro sPreE hsPreE
  refine step_srv_exit_group (by rw [hsPreE]; exact h239_run)
    (by rw [hsPreE]; exact h239_mem.codeLoaded.fetch 256 (by decide))
    (by rw [hsPreE]; simp [readReg64_writeReg64_gpr]) ?_
  intro sveE _
  have hcode : (sPreE.cpu.readReg64 Reg.x0 &&& 0xff#64) = 3#64 := by rw [hsPreE]; simp [readReg64_writeReg64_gpr]
  have hosE : sPreE.cpu.os.trace = [] := by rw [hsPreE]; change s239.cpu.os.trace = []; rw [hs239]; change sF.cpu.os.trace = []; rw [hF_os, htr0]
  have hne0 : (3#64 : BitVec 64) ≠ 0#64 := by decide
  exact ⟨3#64, by simp [hcode], ⟨hne0, rfl, by simp [ProcessOutcome.ofOsState, ProcessOutcome.traceStreamBytes, hosE],
      by simp [ProcessOutcome.ofOsState, ProcessOutcome.traceStreamBytes, hosE]⟩, rfl, rfl⟩

-- ============================================================================
-- 2. Shutdown Close Loop (`close_loop`, `pcAt 246 → 254`), Shared Mapped Cleanup, & Clauses (4) & (5)
-- ============================================================================

/-- Closes `rem` remaining open ANE fds starting at slot index `j` (`j + rem = loaded ≤ numSlots`). -/
private theorem sp_close_fds_loop_run {target : TaskStream.Target} {chain vt buf srv}
    {P : SpatialServerPlan chain vt buf srv} {ctx : SpatialLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop}
    {loaded : Nat} (hloaded : loaded ≤ P.L.numSlots)
    (rem : Nat) {j : Nat} (hsum : j + rem = loaded)
    {s : VaneState} {tr : List VaneEffect} {exitCode : BitVec 64}
    (hrun : s.cpu.status = .Running)
    (hpc : s.cpu.pc = pcAt 246)
    (hmem : SpatialMemOk P ctx s.cpu.mem)
    (hx9 : s.cpu.readReg64 Reg.x9 = BitVec.ofNat 64 j)
    (hx20 : s.cpu.readReg64 Reg.x20 = spBssAddr P.L P.L.slotFdsBssOff)
    (hx21 : s.cpu.readReg64 Reg.x21 = BitVec.ofNat 64 loaded)
    (hx22 : s.cpu.readReg64 Reg.x22 = exitCode)
    (hslotFds : ∀ k, j ≤ k → k < loaded →
      s.cpu.mem.read64 (spBssAddr P.L (P.L.slotFdsBssOff + 8 * k)) = BitVec.ofNat 64 (4 + k))
    (haneOpen : ∀ k, j ≤ k → k < loaded → isAneFd s.cpu.os (BitVec.ofNat 64 (4 + k)) = true)
    (hcont : ∀ s' tr',
      s'.cpu.status = .Running →
      s'.cpu.pc = pcAt 254 →
      SpatialMemOk P ctx s'.cpu.mem →
      s'.cpu.readReg64 Reg.x22 = exitCode →
      s'.cpu.os.trace = s.cpu.os.trace →
      s'.dev.ane.dmabufs = s.dev.ane.dmabufs →
      s'.dev.ane.fences = s.dev.ane.fences →
      s'.dev.ane.shm = s.dev.ane.shm →
      (∀ fd, (∃ k, j ≤ k ∧ k < loaded ∧ fd = BitVec.ofNat 64 (4 + k)) → s'.dev.ane.slots fd = none) →
      (∀ fd, (∀ k, j ≤ k → k < loaded → fd ≠ BitVec.ofNat 64 (4 + k)) → s'.dev.ane.slots fd = s.dev.ane.slots fd) →
      (∃ extra, tr' = tr ++ extra ∧ extra.length = rem ∧ ∀ e ∈ extra, ∃ fd, e = .ane (.aneClose fd)) →
      VaneServerStepReachesTrace target done s' tr') :
    VaneServerStepReachesTrace target done s tr := by
  have hB := spBss_bounds P; have hSlotsLe := P.L.numSlots_le; unfold SPATIAL_MAX_SERVER_SLOTS at hSlotsLe
  induction rem generalizing j s tr with
  | zero =>
    have hjeq : j = loaded := by omega
    subst hjeq
    refine sp_cmpReg 246 .x9 .x21 hrun hpc hmem.codeLoaded ?_
    refine sp_bCond_true 247 254 .CS 0x1c#64 hrun rfl hmem.codeLoaded
      (by simp only [CpuState.setPC, CpuState.setPState, hx9, hx21]; exact conditionHolds_cs_true_self j) ?_
    exact hcont _ tr hrun rfl hmem hx22 rfl rfl rfl rfl (fun _ ⟨_, hk1, hk2, _⟩ => by omega) (fun _ _ => rfl)
      ⟨[], by simp, rfl, fun _ h => by cases h⟩
  | succ rem' ih =>
    have hjlt : j < loaded := by omega
    refine sp_cmpReg 246 .x9 .x21 hrun hpc hmem.codeLoaded ?_
    refine sp_bCond_false 247 .CS 0x1c#64 hrun rfl hmem.codeLoaded
      (by simp only [CpuState.setPC, CpuState.setPState, hx9, hx21]; exact conditionHolds_cs_false hjlt (by omega)) ?_
    refine sp_addRegLsl 248 .x10 .x20 .x9 3 (spBssAddr P.L (P.L.slotFdsBssOff + 8 * j)) hrun rfl hmem.codeLoaded
      (by
        simp only [setPC_readReg64, setPState_readReg64, hx20, hx9]
        have hsh : BitVec.ofNat 64 j <<< (3 % 64) = BitVec.ofNat 64 (8 * j) := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega), Nat.shiftLeft_eq]
          rw [show 2 ^ (3 % 64) = 8 by decide, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [hsh, spBssAddr_add]) ?_
    refine sp_ldr64 249 .x0 .x10 0#64 (spBssAddr P.L (P.L.slotFdsBssOff + 8 * j)) (BitVec.ofNat 64 (4 + j))
      hrun rfl hmem.codeLoaded (by simp [readReg64_writeReg64_gpr]) (hmem.canRead_bss (by omega)) (hslotFds j (Nat.le_refl _) hjlt) ?_
    refine sp_movz 250 .x8 57#16 0 SYS_CLOSE hrun rfl hmem.codeLoaded ?_
    apply srv_with_state; intro sPre hsPre
    have hPre_run : sPre.cpu.status = .Running := by rw [hsPre]; exact hrun
    have hPre_pc : sPre.cpu.pc = pcAt 251 := by rw [hsPre]; rfl
    have hPre_mem : sPre.cpu.mem = s.cpu.mem := by rw [hsPre]; rfl
    have hPre_os : sPre.cpu.os = s.cpu.os := by rw [hsPre]; rfl
    have hPre_dev : sPre.dev = s.dev := by rw [hsPre]
    have hPre_x0 : sPre.cpu.readReg64 Reg.x0 = BitVec.ofNat 64 (4 + j) := by rw [hsPre]; simp [readReg64_writeReg64_gpr]
    have hFdNonneg : ((BitVec.ofNat 64 (4 + j)).truncate 32).slt 0#32 = false := bv64_fd_trunc_nonneg (by omega)
    have hFdZE : ((BitVec.ofNat 64 (4 + j)).truncate 32).zeroExtend 64 = BitVec.ofNat 64 (4 + j) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show 4 + j < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 4 + j < 2 ^ 32 by omega)]
    refine step_srv_close_ane (idx := 251) (fd := BitVec.ofNat 64 (4 + j)) hPre_run hPre_pc
      (hPre_pc ▸ (hPre_mem ▸ hmem).codeLoaded.fetch 251 (by decide))
      (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
      (by rw [hPre_x0]; exact hFdNonneg) (by rw [hPre_x0]; exact hFdZE)
      (hPre_os ▸ haneOpen j (Nat.le_refl _) hjlt) ?_
    intro sve' _
    apply srv_with_state; intro sC hsC
    have hC_run : sC.cpu.status = .Running := by rw [hsC]; simp [hPre_run]
    have hC_mem : sC.cpu.mem = s.cpu.mem := by rw [hsC]; exact hPre_mem
    have hC_reg : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 8#5 → r ≠ 10#5 →
        sC.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r h0 h8 h10 => by
      rw [hsC, hsPre]; by_cases h31 : r = 31#5; · subst h31; rfl
      · simp [syscallRetState_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne h31,
          beq_false_of_ne h0, beq_false_of_ne h8, beq_false_of_ne h10]
    refine sp_addImm 252 .x9 .x9 1#12 false (BitVec.ofNat 64 (j + 1)) hC_run (by rw [hsC]; rfl) (hC_mem ▸ hmem).codeLoaded
      (by rw [hC_reg 9#5 (by decide) (by decide) (by decide), hx9]; apply BitVec.eq_of_toNat_eq; simp) ?_
    refine sp_b 253 246 0xffffffffffffffe4#64 hC_run rfl (hC_mem ▸ hmem).codeLoaded ?_
    apply srv_with_state; intro sNext hsNext
    have hNext_mem : sNext.cpu.mem = s.cpu.mem := by rw [hsNext]; exact hC_mem
    have hNext_os : sNext.cpu.os = s.cpu.os.setFs (s.cpu.os.fs.setFd (BitVec.ofNat 64 (4 + j)) none) := by
      rw [hsNext, hsC]; simp [hPre_os]
    have hNext_dev : sNext.dev = s.dev.setAne (s.dev.ane.setSlot (BitVec.ofNat 64 (4 + j)) none) := by
      rw [hsNext, hsC, hPre_dev]
    refine ih (j := j + 1) (by omega) (by rw [hsNext]; exact hC_run) (by rw [hsNext]; rfl) (hNext_mem ▸ hmem)
      (by rw [hsNext]; simp [readReg64_writeReg64_gpr])
      (by rw [hsNext]; simp [readReg64_writeReg64_gpr, hC_reg 20#5 (by decide) (by decide) (by decide), hx20])
      (by rw [hsNext]; simp [readReg64_writeReg64_gpr, hC_reg 21#5 (by decide) (by decide) (by decide), hx21])
      (by rw [hsNext]; simp [readReg64_writeReg64_gpr, hC_reg 22#5 (by decide) (by decide) (by decide), hx22])
      (fun k hk1 hk2 => by rw [hNext_mem]; exact hslotFds k (by omega) hk2)
      (fun k hk1 hk2 => by
        rw [hNext_os]; unfold isAneFd; simp only [setFs_fs, FsState.setFd]
        have hne : BitVec.ofNat 64 (4 + k) ≠ BitVec.ofNat 64 (4 + j) :=
          bss_addr_ne_of_disjoint (by omega) (by omega) (by omega)
        simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
        exact haneOpen k (by omega) hk2) ?_
    intro s' tr' hrun' hpc' hmem' hx22' htr' hdm' hfn' hsh' hSlClosed' hSlPres' hEx'
    rcases hEx' with ⟨extra, rfl, hExLen, hExAll⟩
    refine hcont s' ((tr ++ [.ane (.aneClose (BitVec.ofNat 64 (4 + j)))]) ++ extra) hrun' hpc' hmem' hx22'
      (by rw [htr', hNext_os]; rfl)
      (by rw [hdm', hNext_dev]; rfl) (by rw [hfn', hNext_dev]; rfl) (by rw [hsh', hNext_dev]; rfl)
      (fun fd ⟨k, hk1, hk2, hfd⟩ => by
        by_cases hkj : k = j
        · subst hkj
          rw [hSlPres' fd (fun k' hk'1 hk'2 => by
            rw [hfd]; exact bss_addr_ne_of_disjoint (by omega) (by omega) (by omega)), hNext_dev]
          simp [VaneDeviceState.setAne, AneDeviceState.setSlot, hfd]
        · exact hSlClosed' fd ⟨k, by omega, hk2, hfd⟩)
      (fun fd hnot => by
        rw [hSlPres' fd (fun k hk1 hk2 => hnot k (by omega) hk2), hNext_dev]
        have hne : fd ≠ BitVec.ofNat 64 (4 + j) := hnot j (Nat.le_refl _) hjlt
        simp [VaneDeviceState.setAne, AneDeviceState.setSlot, hne])
      ⟨.ane (.aneClose (BitVec.ofNat 64 (4 + j))) :: extra, by simp [List.append_assoc], by simp [hExLen], fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | hIn
    · exact ⟨_, rfl⟩
    · exact hExAll e hIn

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

private theorem sp_cleanup_mapped_run {target : TaskStream.Target} {chain vt buf srv}
    {P : SpatialServerPlan chain vt buf srv} {ctx : SpatialLoadedCtx P}
    {shmBase exitCode : BitVec 64} {s : VaneState} {tr : List VaneEffect}
    {osBefore : AsmCore.LinuxOsState} {trBefore : List VaneEffect}
    (hCodeMask : (exitCode &&& 0xff#64) = exitCode)
    (hInv : SpatialExecInv P ctx s P.L.numSlots shmBase)
    (hPc : s.cpu.pc = pcAt 240)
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
  have hcfg18 := spCfg_read64_at hInv.memOk 18 P.L.shmLayout.totalSize
  rcases hInv.shmState with ⟨shm, hshm, _, _, _, _, hmBase, hmLen, hblen⟩
  refine sp_cbz_false 240 .x28 0x14#64 hInv.running hPc hInv.memOk.codeLoaded (by rw [hInv.x28_eq]; exact hBaseNe0) ?_
  refine sp_movReg 241 .x0 .x28 shmBase hInv.running rfl hInv.memOk.codeLoaded (by simp [hInv.x28_eq]) ?_
  refine sp_ldr64 242 .x1 .x19 0x90#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 18)) (BitVec.ofNat 64 P.L.shmLayout.totalSize)
    hInv.running rfl hInv.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr, hInv.x19_eq]; unfold CFG_VADDR; decide) hcfg18.2 hcfg18.1 ?_
  refine sp_movz 243 .x8 215#16 0 SYS_MUNMAP hInv.running rfl hInv.memOk.codeLoaded ?_
  apply srv_with_state; intro sPreU hsPreU
  refine step_sp_munmap_shm (idx := 244) (shm := shm) (shmBase := shmBase) (shmSize := P.L.shmLayout.totalSize)
    (by rw [hsPreU]; exact hInv.running) (by rw [hsPreU]; rfl)
    (by rw [hsPreU]; exact hInv.memOk.codeLoaded.fetch 244 (by decide))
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
      sU.cpu.mem.read64 (spBssAddr P.L (P.L.slotFdsBssOff + 8 * k)) = BitVec.ofNat 64 (4 + k) := by
    intro k _ hk
    have hB := spBss_bounds P; have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
    have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
    rcases hInv.shmMapped with ⟨_, _, hShmEnd, _, _, hDisj, _⟩
    have hr64 : sU.cpu.mem.read64 (spBssAddr P.L (P.L.slotFdsBssOff + 8 * k)) =
        s.cpu.mem.read64 (spBssAddr P.L (P.L.slotFdsBssOff + 8 * k)) := by
      apply read64_eq_of_read8; intro b hb
      rw [spBssAddr_add, hsU]; simp only [syscallRetState_mem, hsPreU]
      have hOut : ¬ ((spBssAddr P.L (P.L.slotFdsBssOff + 8 * k + b) - shmBase).toNat < P.L.shmLayout.totalSize) := by
        have hlt : P.L.seg1Vaddr + (P.L.slotFdsBssOff + 8 * k + b) < 2 ^ 64 := by omega
        unfold spBssAddr; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        rcases hDisj with hL | hR <;> omega
      unfold Mem.read8 unmapRangeNonFrozen; dsimp only []
      simp only [hOut, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl
    rw [hr64]; exact hInv.slotFdsMem k hk
  refine sp_movz 245 .x9 0#16 0 0#64 hU_run (by rw [hsU]; rfl) (by rw [hsU]; exact hMemU.codeLoaded) ?_
  apply srv_with_state; intro sPreC hsPreC
  refine sp_close_fds_loop_run (loaded := P.L.numSlots) (Nat.le_refl _) P.L.numSlots (j := 0) (by omega)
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
  refine sp_movReg 254 .x0 .x22 exitCode hC_run hC_pc hC_mem.codeLoaded hC_x22 ?_
  refine sp_movz 255 .x8 94#16 0 SYS_EXIT_GROUP hC_run rfl hC_mem.codeLoaded ?_
  apply srv_with_state; intro sPreE hsPreE
  refine step_srv_exit_group (by rw [hsPreE]; exact hC_run)
    (by rw [hsPreE]; exact hC_mem.codeLoaded.fetch 256 (by decide))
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
theorem sp_shutdown_eof {target : TaskStream.Target} {chain vt buf srv}
    (P : SpatialServerPlan chain vt buf srv)
    {σ : Unit} {s : VaneState} {tr : List VaneEffect}
    (hInv : SpatialServerInv P σ s tr)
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
  rcases hInv with ⟨ctx, shmBase, hExec, hPc, hOpenCnt, hCloseCnt, hSlotsOut⟩
  have hDrop : s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = [] := by
    rw [← unreadStdin_eq_drop hExec.stdinQueueNil]; exact hEof
  have hcfg15 := spCfg_read64_at hExec.memOk 15 (P.L.seg1Vaddr + P.L.reqBufBssOff)
  refine sp_ldr64 56 .x15 .x19 0x78#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 15)) (spBssAddr P.L P.L.reqBufBssOff)
    hExec.running hPc hExec.memOk.codeLoaded (by rw [hExec.x19_eq]; unfold CFG_VADDR; decide) hcfg15.2 hcfg15.1 ?_
  refine sp_movReg 57 .x9 .x15 (spBssAddr P.L P.L.reqBufBssOff) hExec.running rfl hExec.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr]) ?_
  refine sp_movz 58 .x10 16#16 0 16#64 hExec.running rfl hExec.memOk.codeLoaded ?_
  refine sp_movz 59 .x11 0#16 0 0#64 hExec.running rfl hExec.memOk.codeLoaded ?_
  refine sp_movn 60 .x14 3#16 0 (-EINTR) hExec.running rfl hExec.memOk.codeLoaded (hv := neg_eintr_eq_movn3.symm) ?_
  apply srv_with_state; intro sPre hsPre
  have hPre_inv : SpatialExecInv P ctx sPre P.L.numSlots shmBase :=
    spatialExecInv_of_unchanged hExec (by rw [hsPre]; exact hExec.running) (by rw [hsPre]; rfl) (by rw [hsPre]; rfl)
      (by rw [hsPre]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hsPre, readReg64_writeReg64_gpr])
  refine sp_read_hdr_loop_eof sPre.dev.eintrBudget (Nat.le_refl _) hPre_inv (by rw [hsPre]; rfl)
    (by rw [hsPre]; simp [readReg64_writeReg64_gpr]) (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPre]; simp [readReg64_writeReg64_gpr]) (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPre]; exact hDrop) ?_
  intro s235 hInv235 hPc235 _ hOs235 hAne235
  refine sp_movz 235 .x22 0#16 0 0#64 hInv235.running hPc235 hInv235.memOk.codeLoaded ?_
  refine sp_b 236 240 0x10#64 hInv235.running rfl hInv235.memOk.codeLoaded ?_
  apply srv_with_state; intro s240 hs240
  have h240_inv : SpatialExecInv P ctx s240 P.L.numSlots shmBase :=
    spatialExecInv_of_unchanged hInv235 (by rw [hs240]; exact hInv235.running) (by rw [hs240]; rfl) (by rw [hs240]; rfl)
      (by rw [hs240]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs240, readReg64_writeReg64_gpr])
  exact sp_cleanup_mapped_run (exitCode := 0#64) (osBefore := s.cpu.os) (trBefore := tr)
    (by decide) h240_inv (by rw [hs240]; rfl) (by rw [hs240]; simp [readReg64_writeReg64_gpr])
    hOpenCnt hCloseCnt (fun fd hf => by rw [hs240, hAne235, hsPre]; exact hSlotsOut fd hf) rfl
    ⟨[], by rw [hs240]; change s235.cpu.os.trace = _; rw [hOs235, hsPre]; simp, rfl, rfl⟩

/-- **Clause (5)**: Truncated framing shutdown (`IsTruncatedFrame` → `exitCode = 1`, zero execs). -/
theorem sp_shutdown_trunc {target : TaskStream.Target} {rawOnnx : ByteArray} {opts : CompileOnnxOpts}
    {chain vt buf srv} (P : SpatialServerPlan chain vt buf srv)
    {σ : Unit} {s : VaneState} {tr : List VaneEffect}
    (hInv : SpatialServerInv P σ s tr)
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
  rcases hInv with ⟨ctx, shmBase, hExec, hPc, hOpenCnt, hCloseCnt, hSlotsOut⟩
  let avail := s.cpu.os.fs.unreadStdin
  have hDrop : s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = avail := by
    rw [← unreadStdin_eq_drop hExec.stdinQueueNil]
  have hAvPos : 0 < avail.length := by
    cases hav : avail with
    | nil => exact absurd hav hTrunc.1
    | cons _ _ => simp
  have hcfg15 := spCfg_read64_at hExec.memOk 15 (P.L.seg1Vaddr + P.L.reqBufBssOff)
  let doneTrunc : VaneState → List VaneEffect → Prop := fun sf trf =>
    ∃ out, ProcessTerminatedOutcome (vaneServerMachine target) sf out ∧
      out.exitCode = 1#64 ∧ out.signal = none ∧
      stdoutDelta s.cpu.os sf.cpu.os = [] ∧ stderrDelta s.cpu.os sf.cpu.os = [] ∧
      aneLoadCount (trf.drop tr.length) = 0 ∧ accelExecCount (trf.drop tr.length) = 0 ∧
      aneOpenCount trf = aneCloseCount trf ∧ allAneFdsClosed sf.dev.ane
  have hFrom237 : ∀ s237,
      SpatialExecInv P ctx s237 P.L.numSlots shmBase →
      s237.cpu.pc = pcAt 237 →
      s237.dev.ane = s.dev.ane →
      (∃ ev, s237.cpu.os.trace = s.cpu.os.trace ++ ev ∧ stdoutBytesOfTrace ev = [] ∧ stderrBytesOfTrace ev = []) →
      VaneServerStepReachesTrace target doneTrunc s237 tr := by
    intro s237 hInv237 hPc237 hAne237 hEv237
    refine sp_movz 237 .x22 1#16 0 1#64 hInv237.running hPc237 hInv237.memOk.codeLoaded ?_
    refine sp_b 238 240 0x8#64 hInv237.running rfl hInv237.memOk.codeLoaded ?_
    apply srv_with_state; intro s240 hs240
    have h240_inv : SpatialExecInv P ctx s240 P.L.numSlots shmBase :=
      spatialExecInv_of_unchanged hInv237 (by rw [hs240]; exact hInv237.running) (by rw [hs240]; rfl) (by rw [hs240]; rfl)
        (by rw [hs240]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs240, readReg64_writeReg64_gpr])
    exact sp_cleanup_mapped_run (exitCode := 1#64) (osBefore := s.cpu.os) (trBefore := tr)
      (by decide) h240_inv (by rw [hs240]; rfl) (by rw [hs240]; simp [readReg64_writeReg64_gpr])
      hOpenCnt hCloseCnt (fun fd hf => by rw [hs240, hAne237]; exact hSlotsOut fd hf) rfl
      (by rcases hEv237 with ⟨ev, h1, h2, h3⟩; exact ⟨ev, by rw [hs240]; exact h1, h2, h3⟩)
  refine sp_ldr64 56 .x15 .x19 0x78#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 15)) (spBssAddr P.L P.L.reqBufBssOff)
    hExec.running hPc hExec.memOk.codeLoaded (by rw [hExec.x19_eq]; unfold CFG_VADDR; decide) hcfg15.2 hcfg15.1 ?_
  refine sp_movReg 57 .x9 .x15 (spBssAddr P.L P.L.reqBufBssOff) hExec.running rfl hExec.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr]) ?_
  refine sp_movz 58 .x10 16#16 0 16#64 hExec.running rfl hExec.memOk.codeLoaded ?_
  refine sp_movz 59 .x11 0#16 0 0#64 hExec.running rfl hExec.memOk.codeLoaded ?_
  refine sp_movn 60 .x14 3#16 0 (-EINTR) hExec.running rfl hExec.memOk.codeLoaded (hv := neg_eintr_eq_movn3.symm) ?_
  apply srv_with_state; intro sPre hsPre
  have hPre_inv : SpatialExecInv P ctx sPre P.L.numSlots shmBase :=
    spatialExecInv_of_unchanged hExec (by rw [hsPre]; exact hExec.running) (by rw [hsPre]; rfl) (by rw [hsPre]; rfl)
      (by rw [hsPre]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hsPre, readReg64_writeReg64_gpr])
  by_cases hLt16 : avail.length < 16
  · refine sp_read_hdr_loop_trunc (sPre.dev.eintrBudget + avail.length) (got := 0) (rem := 16) (avail := avail)
      (Nat.le_refl _) (by omega) (by omega) hLt16 hPre_inv (by rw [hsPre]; rfl)
      (by rw [hsPre]; simp [readReg64_writeReg64_gpr]) (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
      (by rw [hsPre]; simp [readReg64_writeReg64_gpr]) (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
      (by rw [hsPre]; exact hDrop) ?_
    intro s237 hInv237 hPc237 _ hAne237 hEv237
    exact hFrom237 s237 hInv237 hPc237 (hAne237.trans (by rw [hsPre]))
      (by rcases hEv237 with ⟨ev, h1, h2, h3⟩; exact ⟨ev, by rw [h1, hsPre]; rfl, h2, h3⟩)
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
    refine sp_read_hdr_loop_full (sPre.dev.eintrBudget + 16) (got := 0) (rem := 16)
      (chunk := avail.take 16) (rest := avail.drop 16)
      (Nat.le_refl _) (by omega) hChunkLen hPre_inv (by rw [hsPre]; rfl)
      (by rw [hsPre]; simp [readReg64_writeReg64_gpr]) (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
      (by rw [hsPre]; simp [readReg64_writeReg64_gpr]) (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
      (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
      (by rw [hsPre]; change s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = _; rw [hDrop, List.take_append_drop]) ?_
    intro s78 hInv78 hPc78 hx15_78 hRb78 _ hDrop78 hAne78 ⟨ev1, hTr78, hOut78, hErr78⟩
    have hTag4 : s78.cpu.mem.readBytes (spBssAddr P.L P.L.reqBufBssOff) 4 = encodeU32LE TAG_RUN_SLOT := by
      have h := congrArg (List.take 4) hRb78
      have h16 : s78.cpu.mem.readBytes (spBssAddr P.L (P.L.reqBufBssOff + 0)) 16 =
          s78.cpu.mem.readBytes (spBssAddr P.L P.L.reqBufBssOff) 4 ++
          s78.cpu.mem.readBytes (spBssAddr P.L P.L.reqBufBssOff + BitVec.ofNat 64 4) 12 := by
        simpa [Nat.add_zero] using readBytes_append_split s78.cpu.mem (spBssAddr P.L P.L.reqBufBssOff) 4 12
      rw [h16, List.take_append_of_le_length (by rw [readBytes_len]; omega),
          List.take_of_length_le (by rw [readBytes_len]; omega), hHdrEq, encodePacketHeader,
          List.append_assoc, List.take_append_of_le_length (by rw [encodeU32LE_len]; omega),
          List.take_of_length_le (by rw [encodeU32LE_len]; omega)] at h
      exact h
    have hRdTag : s78.cpu.mem.read32 (spBssAddr P.L P.L.reqBufBssOff) = 1#32 := by
      simpa [TAG_RUN_SLOT] using read32_of_encodeU32LE hTag4
    have hB := spBss_bounds P
    refine sp_ldr32 78 .x9 .x15 0#64 (spBssAddr P.L P.L.reqBufBssOff) 1#32 hInv78.running hPc78 hInv78.memOk.codeLoaded
      (by rw [hx15_78, BitVec.add_zero]) (hInv78.memOk.canRead_bss (by omega)) hRdTag ?_
    refine sp_cmpImm 79 .x9 1#12 false hInv78.running rfl hInv78.memOk.codeLoaded ?_
    refine sp_bCond_false 80 .NE 0x20c#64 hInv78.running rfl hInv78.memOk.codeLoaded
      (by simp [readReg64_writeReg64_gpr]; decide) ?_
    refine sp_addImm 81 .x9 .x15 16#12 false (spBssAddr P.L (P.L.reqBufBssOff + 16)) hInv78.running rfl hInv78.memOk.codeLoaded
      (by simp [readReg64_writeReg64_gpr, hx15_78]; exact spBssAddr_add P.L P.L.reqBufBssOff 16) ?_
    refine sp_movz 82 .x10 4#16 0 4#64 hInv78.running rfl hInv78.memOk.codeLoaded ?_
    refine sp_movn 83 .x14 3#16 0 (-EINTR) hInv78.running rfl hInv78.memOk.codeLoaded (hv := neg_eintr_eq_movn3.symm) ?_
    apply srv_with_state; intro s84 hs84
    have h84_inv : SpatialExecInv P ctx s84 P.L.numSlots shmBase :=
      spatialExecInv_of_unchanged hInv78 (by rw [hs84]; exact hInv78.running) (by rw [hs84]; rfl) (by rw [hs84]; rfl)
        (by rw [hs84]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs84, readReg64_writeReg64_gpr])
    refine sp_read_payload_loop_trunc (s84.dev.eintrBudget + (avail.drop 16).length)
      (got := 0) (rem := 4) (avail := avail.drop 16) (Nat.le_refl _) (by omega) hDropLt4 h84_inv
      (by rw [hs84]; rfl) (by rw [hs84]; simp [readReg64_writeReg64_gpr])
      (by rw [hs84]; simp [readReg64_writeReg64_gpr]) (by rw [hs84]; simp [readReg64_writeReg64_gpr])
      (by rw [hs84]; exact hDrop78) ?_
    intro s237 hInv237 hPc237 _ hAne237 ⟨ev2, hTr237, hOut237, hErr237⟩
    exact hFrom237 s237 hInv237 hPc237 (hAne237.trans (by rw [hs84]; exact hAne78.trans (by rw [hsPre])))
      ⟨ev1 ++ ev2, by rw [hTr237, hs84]; change s78.cpu.os.trace ++ ev2 = _; rw [hTr78, hsPre]; simp [List.append_assoc],
       by rw [stdoutBytesOfTrace_append, hOut78, hOut237]; rfl,
       by rw [stderrBytesOfTrace_append, hErr78, hErr237]; rfl⟩

end Vane.Proofs.Elf.SpatialServerStartup
