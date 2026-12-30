module

import Vane.Proofs.Elf.Server.Syscalls
import Vane.Proofs.Elf.ServerStepComb
import all Vane.Proofs.Elf.Llm.Loader
import all Vane.Elf.ServerEmit
import all Vane.Proofs.Elf.Llm.StepRules
import Vane.Proofs.Elf.Server.Inv
public import Vane.Proofs.Elf.Llm.Inv
import all Vane.Proofs.Elf.Llm.Inv
import Vane.Proofs.Elf.Llm.StartupShutdownLoadLoop
import Vane.Proofs.Elf.Llm.StartupShutdownSyscalls

public section

/-!
# Persistent LLM `VaneServer` Startup & Shutdown Proofs (`Vane.Proofs.Elf.LlmStartupShutdown`)

Top-level startup clauses: `llm_mmap_shm_run`, `llm_startup_ok` (healthy device) and
`llm_startup_fault` (`deviceFault` fail-closed). Syscall steps, shutdown cleanup, phase 0 and the
load loop live in the `LlmStartupShutdownSyscalls`, `LlmStartupShutdownLoad`, and
`LlmStartupShutdownLoadLoop` submodules, re-exported here.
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
open Vane.Proofs.Elf.ServerSyscalls
open Vane.Proofs.Elf.ServerInv
open Vane.Proofs.Elf.LlmStepRules
open Vane.Proofs.Elf.LlmLayout
open Vane.Proofs.Elf.LlmLoader
open Vane.Proofs.Elf.LlmPlan
open Vane.Proofs.Elf.LlmLeafLoops
open Vane.Proofs.Elf.LlmHostPack
open Vane.Proofs.Elf.LlmInv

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
  have hcodeM := hinvM.memOk.codeLoaded
  have hcfg14 := llmCfg_read64_at hinvM.memOk 14 (by decide)
  have hcfg14V : P.L.cfg_fields[14]'(P.L.cfg_fields_len ▸ (by decide : 14 < LLM_CFG_U64_COUNT)) =
      P.L.bundle.shmLayout.totalSize := by simp [P.L.cfg_fields_eq]
  rw [hcfg14V] at hcfg14
  refine ls_movz 85 .x0 0#16 0 0#64 hinvM.running hpcM hcodeM ?_
  refine ls_ldr64 86 .x1 (.gpr 19#5) 0x70#64 (BitVec.ofNat 64 (LLM_CFG_VADDR + 8 * 14))
    (BitVec.ofNat 64 P.L.bundle.shmLayout.totalSize) (by simp [hinvM.running]) rfl hcodeM
    (by simp [readReg64_writeReg64_gpr, hinvM.x19]; unfold LLM_CFG_VADDR SEG0_VADDR LLM_CFG_OFFSET; decide) hcfg14.2 hcfg14.1 ?_
  refine ls_movz 87 .x2 3#16 0 PROT_RW (by simp [hinvM.running]) rfl hcodeM ?_
  refine ls_movz 88 .x3 1#16 0 MAP_SHARED (by simp [hinvM.running]) rfl hcodeM ?_
  refine ls_movz 89 .x4 3#16 0 3#64 (by simp [hinvM.running]) rfl hcodeM ?_
  refine ls_movz 90 .x5 0#16 0 0#64 (by simp [hinvM.running]) rfl hcodeM ?_
  refine ls_movz 91 .x8 222#16 0 SYS_MMAP (by simp [hinvM.running]) rfl hcodeM ?_
  apply srv_with_state; intro sPreM hsPreM
  have hShmMod : P.L.bundle.shmLayout.totalSize % ANE_PAGE_SIZE_16K = 0 :=
    (P.L.shmLayout_eq ▸ P.shmWf).2.2.2.2.2.2.2
  have hShmPos := P.hShmTotalPos
  have hShmLe : P.L.bundle.shmLayout.totalSize ≤ MAX_SHM_BYTES := P.hShmTotalLe
  have hShmMax : MAX_SHM_BYTES = 256 * 1024 * 1024 := rfl
  have hShmMatchL : shmSlotMatchesLayout shm P.L.bundle.shmLayout := P.L.shmLayout_eq ▸ hShmMatch
  have hLenToNat : (BitVec.ofNat 64 P.L.bundle.shmLayout.totalSize).toNat = P.L.bundle.shmLayout.totalSize := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hAlignEq : alignUp16K P.L.bundle.shmLayout.totalSize = P.L.bundle.shmLayout.totalSize := by
    unfold alignUp16K; have hP : ANE_PAGE_SIZE_16K = 0x4000 := rfl; rw [hP] at hShmMod ⊢; omega
  rcases hinvM.fd3 with ⟨d3, hd3, hkd3⟩
  have hExBase : ∃ b, ValidMmapAddr16K sPreM.cpu.mem b P.L.bundle.shmLayout.totalSize :=
    exists_validMmapAddr16K_shm_after_weights ctx P.L.bundleSize_le
      (by rw [hsPreM]; exact hinvM.permOutW) hShmPos hShmLe hShmMod
  refine step_srv_mmap_shm (idx := 92) (desc := d3) (shm := shm) (size := P.L.bundle.shmLayout.totalSize)
    (by rw [hsPreM]; exact hinvM.running) (by rw [hsPreM]; rfl)
    (by rw [hsPreM]; exact hcodeM.fetch_eq (idx := 92) (by decide) rfl)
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
  obtain ⟨hMemAfter, hWtAfter, hShmAfter, _, hBssPres, _⟩ :=
    llmMem_after_mmap_shm (L := P.L) (ctx := ctx) (m := sPreM.cpu.mem) (bs := shm.bytes)
      (by rw [hsPreM]; exact hinvM.memOk) (by rw [hsPreM]; exact hinvM.wtMapped)
      hValidM hShmMatchL.2.2.2.2.2.2
  have hBaseBounds := validMmap_bounds hValidM
  apply srv_with_state; intro sMp hsMp
  have hMp_run : sMp.cpu.status = .Running := by rw [hsMp]; simp [hsPreM, hinvM.running]
  have hMp_memOk : LlmMemOk P.L ctx sMp.cpu.mem := by rw [hsMp]; exact hMemAfter
  have hMp_code := hMp_memOk.codeLoaded
  have hMp_x0 : sMp.cpu.readReg64 .x0 = shmBase := by rw [hsMp]; simp [syscallRetState_readReg64]
  have hMp_reg : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 3#5 → r ≠ 4#5 → r ≠ 5#5 → r ≠ 8#5 →
      sMp.cpu.readReg64 (.gpr r) = sM.cpu.readReg64 (.gpr r) := fun r h0 h1 h2 h3 h4 h5 h8 => by
    rw [hsMp, hsPreM]; by_cases h31 : r = 31#5; · subst h31; rfl
    · simp [syscallRetState_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne h31,
        beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3,
        beq_false_of_ne h4, beq_false_of_ne h5, beq_false_of_ne h8]
  refine ls_cmpImm 93 .x0 0#12 false hMp_run (by rw [hsMp]; rfl) hMp_code ?_
  refine ls_bCond_false 94 .LT 0x67c#64 (by simp [hMp_run]) rfl hMp_code
    (by simpa [hMp_x0] using condHolds_lt_of_lt_2_63 hBaseBounds.2) ?_
  refine ls_movReg 95 (.gpr 28#5) .x0 shmBase (by simp [hMp_run]) rfl hMp_code (by simp [hMp_x0]) ?_
  apply srv_with_state; intro sF hsF
  have hF_mem : sF.cpu.mem = mapBytesWithPerm sM.cpu.mem shmBase P.L.bundle.shmLayout.totalSize Perm.rw shm.bytes := by
    rw [hsF, hsMp, hsPreM]; rfl
  have hF_os : sF.cpu.os = sM.cpu.os := by rw [hsF, hsMp, hsPreM]; rfl
  have hF_reg : ∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 →
      sF.cpu.readReg64 (.gpr r) = sM.cpu.readReg64 (.gpr r) := fun r hr => by
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      simp [hsF, readReg64_writeReg64_gpr, hMp_reg]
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
      sF.cpu.mem.read8 (llmBssAddr P.L off) = 0#8 := by
    intro off ho1 ho2
    rw [hF_mem]
    have hEq := hBssPres off ho2
    rw [hsPreM] at hEq
    exact hEq.trans (hinvM.bssAboveReqZero off ho1 ho2)
  have hF_exec : LlmExecInv P ctx (initLlmServerState spec) sF P.L.bundle.numProgs wBase shmBase := {
    running := by rw [hsF]; simp [hMp_run]
    memOk := by rw [hF_mem]; simpa [hsPreM] using hMemAfter
    wtMapped := by rw [hF_mem]; simpa [hsPreM] using hWtAfter
    wtState := ⟨{ wt with mappedBase := some wBase, mappedLen := srv.bundleBytes.size },
      by rw [hsF, hsMp, hsPreM]; exact hinvM.wtEq, hWtFd, hWtSz, hWtBytes, rfl, rfl⟩
    shmMapped := by rw [hF_mem]; simpa [hsPreM] using hShmAfter
    shmState := ⟨{ shm with mappedBase := some shmBase, mappedLen := P.L.bundle.shmLayout.totalSize },
      by rw [hsF, hsMp, hsPreM]; rfl, hShmMatchL.1, hShmMatchL.2.1, hShmMatchL.2.2.1, hShmMatchL.2.2.2.1,
      rfl, rfl, hShmMatchL.2.2.2.2.2.2⟩
    loadedLe := Nat.le_refl _
    x19_eq := by rw [hF_reg 19#5 (by simp), hinvM.x19]
    x20_eq := by rw [hF_reg 20#5 (by simp), hinvM.x20]
    x21_eq := by rw [hF_reg 21#5 (by simp), hinvM.x21]
    x22_eq := by rw [hF_reg 22#5 (by simp), hinvM.x22]
    x23_eq := by rw [hF_reg 23#5 (by simp), hinvM.x23]
    x28_eq := by rw [hsF]; simp [readReg64_writeReg64_gpr]
    stdioClosed0 := hF_os ▸ hinvM.stdioClosed0
    stdinQueueNil := hF_os ▸ hinvM.stdinQueueNil
    fd0 := hF_os ▸ hinvM.fd0, fd1 := hF_os ▸ hinvM.fd1, fd3 := hF_os ▸ hinvM.fd3, fd4 := hF_os ▸ hinvM.fd4
    aneOpen := fun j hj => by rw [hF_os]; exact hinvM.aneOpen j hj
    fdsFree := fun n h1 h2 => by rw [hF_os]; exact hinvM.fdsFree n h1 h2
    slotFdsMem := fun j hj => by
      have hr64 : sF.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * j)) =
          sM.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * j)) := by
        apply read64_eq_of_read8; intro b hb
        rw [llmBssAddr_add, hF_mem]; simpa [hsPreM] using hBssPres _ (by omega)
      rw [hr64]; exact hinvM.slotFdsMem j hj
    aneSlots := by rw [hsF, hsMp, hsPreM]; exact hinvM.aneSlots
    dmabufsNone := by rw [hsF, hsMp, hsPreM]; exact hinvM.dmabufsNone
    fencesNone := by rw [hsF, hsMp, hsPreM]; exact hinvM.fencesNone
    deviceFaultNone := by rw [hsF, hsMp, hsPreM]; exact hinvM.deviceFaultNone
    loadsTotalEq := by rw [hsF, hsMp, hsPreM]; exact hinvM.loadsTotalEq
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
  refine ⟨⟨ctx, wBase, shmBase, hF_exec, by rw [hsF]; rfl, hinvM.openCnt, hinvM.closeCnt,
      fun fd hf => by rw [hsF, hsMp, hsPreM]; exact hinvM.slotsNoneOut fd hf⟩,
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
  refine llm_startup_open_run (P := P) (ctx := ctx) hrun0 hpc0 hmem0Eq
    (by rcases hfd4 with ⟨d4, h1, h2, _⟩; exact ⟨d4, h1, h2⟩)
    hwt0 hWtFd hWtSz hWtBytes hWtUnmapped ?_
  intro s1 wBase hrun1 hpc1 hmem1 _ _ _ hos1 hdev1 hx19 _ hx21 _ _ hx24 _ hx28
  have hcode1 := hmem1.codeLoaded
  have hcfg0 := llmCfg_read64_at hmem1 0 (by decide)
  have hcfg0V : P.L.cfg_fields[0]'(P.L.cfg_fields_len ▸ (by decide : 0 < LLM_CFG_U64_COUNT)) =
      SEG0_VADDR + P.L.devPathOff := by simp [P.L.cfg_fields_eq]
  rw [hcfg0V] at hcfg0
  refine ls_cmpReg 20 (.gpr 21#5) (.gpr 24#5) hrun1 hpc1 hcode1 ?_
  have hcsFalse : ConditionHolds .CS (AddWithCarry64 0#64 (~~~BitVec.ofNat 64 P.L.bundle.numProgs) true).2 = false := by
    rw [condHolds_hs_after_cmp64]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show P.L.bundle.numProgs < 2 ^ 64 by omega), decide_eq_false_iff_not]; omega
  refine ls_bCond_false 21 .CS 0x100#64 (by simp [hrun1]) rfl hcode1
    (by simp only [setPC_pstate, setPState_pstate, hx21, hx24]; exact hcsFalse) ?_
  refine ls_movn 22 .x0 99#16 0 (~~~99#64) (by simp [hrun1]) rfl hcode1 ?_
  refine ls_ldr64 23 .x1 (.gpr 19#5) 0#64 (BitVec.ofNat 64 (LLM_CFG_VADDR + 8 * 0)) (llmRodataAddr P.L.devPathOff)
    (by simp [hrun1]) rfl hcode1 (by simp [readReg64_writeReg64_gpr, hx19]) hcfg0.2 hcfg0.1 ?_
  refine ls_movz 24 .x2 0x0002#16 0 0x0002#64 (by simp [hrun1]) rfl hcode1 ?_
  refine ls_movk 25 .x2 0x0008#16 16 0x80002#64 (by simp [hrun1]) rfl hcode1 (by simp [readReg64_writeReg64_gpr]) ?_
  refine ls_movz 26 .x3 0#16 0 0#64 (by simp [hrun1]) rfl hcode1 ?_
  refine ls_movz 27 .x8 56#16 0 SYS_OPENAT (by simp [hrun1]) rfl hcode1 ?_
  apply srv_with_state; intro sPreO hsPreO
  refine step_srv_openat_fault (idx := 28) (err := err)
    (by rw [hsPreO]; exact hrun1) (by rw [hsPreO]; rfl)
    (by rw [hsPreO]; exact hcode1.fetch_eq (idx := 28) (by decide) rfl)
    (by rw [hsPreO]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreO]; simp [readReg64_writeReg64_gpr]; exact llmRodata_readCString_devPath hmem1)
    (by rw [hsPreO, hdev1]; change s0.dev.ane.deviceFault = some err; rw [hflt0, hErrEq]) ?_
  intro sve1 _
  apply srv_with_state; intro sF hsF
  have hF_run : sF.cpu.status = .Running := by rw [hsF]; simp [hsPreO, hrun1]
  have hF_code : LlmCodeLoaded sF.cpu.mem := by rw [hsF, hsPreO]; exact hcode1
  have hF_os : sF.cpu.os = s0.cpu.os := by rw [hsF, hsPreO]; exact hos1
  have hF_x0 : sF.cpu.readReg64 .x0 = -err := by rw [hsF]; simp [syscallRetState_readReg64]
  have hF_reg : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 3#5 → r ≠ 8#5 →
      sF.cpu.readReg64 (.gpr r) = s1.cpu.readReg64 (.gpr r) := fun r h0 h1 h2 h3 h8 => by
    rw [hsF, hsPreO]; by_cases h31 : r = 31#5; · subst h31; rfl
    · simp [syscallRetState_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne h31,
        beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3, beq_false_of_ne h8]
  refine ls_cmpImm 29 .x0 0#12 false hF_run (by rw [hsF]; rfl) hF_code ?_
  refine ls_bCond_true 30 509 .LT 0x77c#64 (by simp [hF_run]) rfl hF_code
    (by simpa [hF_x0] using condHolds_lt_neg_errno hErrLo hErrHi) ?_
  apply srv_with_state; intro s509 hs509
  have h509_run : s509.cpu.status = .Running := by rw [hs509]; simp [hF_run]
  have h509_code : LlmCodeLoaded s509.cpu.mem := by rw [hs509]; exact hF_code
  have h509_x21 : s509.cpu.readReg64 (.gpr 21#5) = 0#64 := by
    rw [hs509]; simp only [setPC_readReg64, setPState_readReg64]
    rw [hF_reg 21#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx21]
  have h509_x28 : s509.cpu.readReg64 (.gpr 28#5) = 0#64 := by
    rw [hs509]; simp only [setPC_readReg64, setPState_readReg64]
    rw [hF_reg 28#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx28]
  refine ls_movz 509 (.gpr 24#5) 3#16 0 3#64 h509_run (by rw [hs509]; rfl) h509_code ?_
  refine ls_cbz_true 510 515 (.gpr 28#5) 0x14#64 (by simp [h509_run]) rfl h509_code
    (by simp [readReg64_writeReg64_gpr, h509_x28]) ?_
  refine ls_movz 515 .x9 0#16 0 0#64 (by simp [h509_run]) rfl h509_code ?_
  refine ls_cmpReg 516 .x9 (.gpr 21#5) (by simp [h509_run]) rfl h509_code ?_
  refine ls_bCond_true 517 524 .CS 0x1c#64 (by simp [h509_run]) rfl h509_code
    (by simp [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr, h509_x21]; decide) ?_
  refine ls_movReg 524 .x0 (.gpr 24#5) 3#64 (by simp [h509_run]) rfl h509_code (by simp [readReg64_writeReg64_gpr]) ?_
  refine ls_movz 525 .x8 94#16 0 SYS_EXIT_GROUP (by simp [h509_run]) rfl h509_code ?_
  apply srv_with_state; intro sPreE hsPreE
  refine step_srv_exit_group (by rw [hsPreE]; simp [h509_run])
    (by rw [hsPreE]; exact h509_code.fetch_eq (idx := 526) (by decide) rfl)
    (by rw [hsPreE]; simp [readReg64_writeReg64_gpr]) ?_
  intro sveE _
  have hcode : (sPreE.cpu.readReg64 Reg.x0 &&& 0xff#64) = 3#64 := by rw [hsPreE]; simp [readReg64_writeReg64_gpr]
  have hosE : sPreE.cpu.os.trace = [] := by
    rw [hsPreE]; change s509.cpu.os.trace = []; rw [hs509]; change sF.cpu.os.trace = []; rw [hF_os, htr0]
  have hne0 : (3#64 : BitVec 64) ≠ 0#64 := by decide
  exact ⟨3#64, by simp [hcode], ⟨hne0, rfl, by simp [ProcessOutcome.ofOsState, ProcessOutcome.traceStreamBytes, hosE],
      by simp [ProcessOutcome.ofOsState, ProcessOutcome.traceStreamBytes, hosE]⟩, rfl, rfl⟩


end Vane.Proofs.Elf.LlmStartupShutdown
