module

public import Vane.Proofs.Elf.Llm.Inv
public import Vane.Proofs.Elf.Core.StepRules
import Vane.Proofs.Elf.Core.SyscallComb
import Vane.Proofs.Elf.ServerStepComb
import all Vane.Proofs.Elf.Llm.Loader
import Vane.Proofs.Elf.Server.Inv

public section

/-!
# LLM Startup Syscall Steps & Shutdown (`Vane.Proofs.Elf.LlmStartupShutdownSyscalls`)

LLM-specific syscall step rules (`mmap` on `fd 4`, `munmap` of `SHM_SLOT` disjoint from weights),
shutdown cleanup (`llm_close_fds_loop_run`, `llm_cleanup_mapped_run`), and startup phase 0
(`llm_startup_open_run`). Submodule of `Vane.Proofs.Elf.LlmStartupShutdown`.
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
open Vane.Proofs.Elf.ServerInv
open Vane.Proofs.Elf.LlmStepRules
open Vane.Proofs.Elf.LlmLayout
open Vane.Proofs.Elf.LlmLoader
open Vane.Proofs.Elf.LlmPlan
open Vane.Proofs.Elf.LlmLeafLoops
open Vane.Proofs.Elf.LlmHostPack
open Vane.Proofs.Elf.LlmInv
open Vane.Proofs.Elf.Core.SyscallComb

-- ============================================================================
-- 1. LLM Syscall Step Rules: `mmap(fd 4)` Weights & `munmap(shmBase)` Disjoint from Weights
-- ============================================================================

/-- `mmap(0, len, PROT_READ, MAP_SHARED, 4, 0)` on `WEIGHTS_FD_TAG` (`Perm.ro`), eliminating OOM
    via a `ValidMmapAddr16K` witness and quantifying universally over all valid 16 KiB-aligned
    placements `wBase`. -/
theorem step_llm_mmap_weights {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect} {idx : Nat}
    {desc : AsmCore.FdEntry} {wt : ExternalWeightsState} {size : Nat}
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem s.cpu.mem s.cpu.pc = some (.system false 0#16))
    (hnr : s.cpu.readReg64 Reg.x8 = SYS_MMAP)
    (hlenPos : 0 < (s.cpu.readReg64 Reg.x1).toNat)
    (hsizeEq : alignUp16K (s.cpu.readReg64 Reg.x1).toNat = size)
    (hprot : s.cpu.readReg64 Reg.x2 = PROT_READ)
    (hflags : s.cpu.readReg64 Reg.x3 = MAP_SHARED)
    (hfd : s.cpu.readReg64 Reg.x4 = 4#64)
    (hoff : s.cpu.readReg64 Reg.x5 = 0#64)
    (hfds : s.cpu.os.fs.fds 4#64 = some desc)
    (hkind : desc.kind = .custom WEIGHTS_FD_TAG)
    (hwt : s.dev.ane.weights = some wt)
    (hwtFd : wt.fd = 4#64)
    (hwtUnmapped : wt.mappedBase = none)
    (hsizeLe : size ≤ alignUp16K wt.size)
    (hExists : ∃ b, ValidMmapAddr16K s.cpu.mem b size)
    (hnext : ∀ (wBase : BitVec 64) (sve' : SveState),
      ValidMmapAddr16K s.cpu.mem wBase size → sve'.vlLen = s.cpu.sve.vlLen →
      let mem' := mapBytesWithPerm s.cpu.mem wBase size Perm.ro wt.bytes
      let wt' := { wt with mappedBase := some wBase, mappedLen := size }
      let dev' := s.dev.setAne (s.dev.ane.setWeights (some wt'))
      VaneServerStepReachesTrace target done
        ⟨syscallRetState s.cpu mem' s.cpu.os wBase sve' (pcAt (idx + 1)), dev'⟩ tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hrel_iff : ∀ sRaw effs, vaneServerSvcRel target s sRaw effs ↔
      effs = [] ∧ ∃ wBase, ValidMmapAddr16K s.cpu.mem wBase size ∧
        let mem' := mapBytesWithPerm s.cpu.mem wBase size Perm.ro wt.bytes
        let wt' := { wt with mappedBase := some wBase, mappedLen := size }
        sRaw.cpu = applySyscallResult s.cpu (AsmCore.SyscallResult.retVal mem' s.cpu.os wBase) ∧
        sRaw.dev = s.dev.setAne (s.dev.ane.setWeights (some wt')) := by
    intro sRaw effs
    unfold vaneServerSvcRel execMmapSharedRel
    simp only [hnr, show (SYS_MMAP == SYS_OPENAT) = false by decide,
      show (SYS_MMAP == SYS_IOCTL) = false by decide,
      show (SYS_MMAP == SYS_CLOSE) = false by decide,
      show (SYS_MMAP == SYS_READ) = false by decide,
      show (SYS_MMAP == SYS_WRITE) = false by decide,
      beq_self_eq_true, hflags, hoff, hprot, hfd, hsizeEq,
      show ((s.cpu.readReg64 Reg.x1).toNat == 0) = false by simp; omega,
      show ((4#64 : BitVec 64).truncate 32).slt 0#32 = false by decide,
      show ((4#64 : BitVec 64).truncate 32).zeroExtend 64 = 4#64 by decide,
      hfds, hkind,
      hwt, hwtFd, hwtUnmapped, Option.isSome_none,
      show (PROT_READ &&& PROT_WRITE) = 0#64 by decide,
      show ¬ (size > alignUp16K wt.size) by omega,
      bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    constructor
    · rintro ⟨aneEffs, ⟨rfl, hbr⟩, rfl⟩
      rcases hbr with hok | ⟨hno, _⟩
      · exact ⟨rfl, hok⟩
      · exact absurd hExists hno
    · rintro ⟨rfl, hok⟩
      exact ⟨[], ⟨rfl, Or.inl hok⟩, rfl⟩
  apply srv_reaches_svc hrun hfetch
  · rcases hExists with ⟨b, hb⟩
    refine ⟨{ cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal (mapBytesWithPerm s.cpu.mem b size Perm.ro wt.bytes) s.cpu.os b)
              dev := s.dev.setAne (s.dev.ane.setWeights (some { wt with mappedBase := some b, mappedLen := size })) },
      [], (hrel_iff _ _).mpr ⟨rfl, b, hb, rfl, rfl⟩⟩
  · intro sRaw sve' effs hrel hvl
    rcases (hrel_iff sRaw effs).mp hrel with ⟨rfl, wBase, hv, hcpu, hdev⟩
    rw [hcpu, hdev, wrapSvcState_eq_ret (mapBytesWithPerm_cells_of_frozen s.cpu.mem wBase size Perm.ro wt.bytes),
      applySyscall_eq_syscallRetState hpc, List.append_nil]
    exact hnext wBase sve' hv hvl

/-- Exact full `munmap(shmBase, shmSize)` on mapped `SHM_SLOT` while `WEIGHTS_FD` remains
    permanently mapped at disjoint `[wBase, wBase + wSize)`. Preserves `LlmMemOk` and leaves
    `WEIGHTS_FD` untouched! -/
theorem step_llm_munmap_shm {target : TaskStream.Target} {spec buf srv}
    {L : CompiledLlmLayout spec buf srv} {ctx : LlmLoadedCtx L}
    {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect} {idx : Nat}
    {wt : ExternalWeightsState} {shm : ShmSlotState}
    {wBase shmBase : BitVec 64} {wSize shmSize : Nat}
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem s.cpu.mem s.cpu.pc = some (.system false 0#16))
    (hmem : LlmMemOk L ctx s.cpu.mem)
    (hshmOk : LlmShmMappedOk L s.cpu.mem wBase wSize shmBase shmSize)
    (hnr : s.cpu.readReg64 Reg.x8 = SYS_MUNMAP)
    (haddr : s.cpu.readReg64 Reg.x0 = shmBase)
    (hlen : s.cpu.readReg64 Reg.x1 = BitVec.ofNat 64 shmSize)
    (hsizePos : 0 < shmSize)
    (hsizeMod : shmSize % ANE_PAGE_SIZE_16K = 0)
    (hwt : s.dev.ane.weights = some wt)
    (hwtBase : wt.mappedBase = some wBase)
    (hwtLen : wt.mappedLen = wSize)
    (hshm : s.dev.ane.shm = some shm)
    (hmBase : shm.mappedBase = some shmBase)
    (hmLen : shm.mappedLen = shmSize)
    (hbytesLen : shm.bytes.length = shmSize)
    (hnext : ∀ (sve' : SveState), sve'.vlLen = s.cpu.sve.vlLen →
      let synced := s.cpu.mem.readBytes shmBase shmSize
      let mem' := unmapRangeNonFrozen s.cpu.mem shmBase shmSize
      let shm' := { shm with bytes := synced, mappedBase := none, mappedLen := 0 }
      let dev' := s.dev.setAne (s.dev.ane.setShm (some shm'))
      LlmMemOk L ctx mem' →
      VaneServerStepReachesTrace target done
        ⟨syscallRetState s.cpu mem' s.cpu.os 0#64 sve' (pcAt (idx + 1)), dev'⟩ tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hWtNotOv : rangesOverlap shmBase.toNat shmSize wBase.toNat wSize = false := by
    unfold rangesOverlap
    rcases hshmOk.disjWeights with h1 | h2 <;> simp <;> omega
  refine step_munmap_shm hrun hpc hfetch hnr haddr hlen hsizePos hsizeMod hshmOk.aligned16K
    hshmOk.vaLimit hshmOk.shmPerm (by simpa using hshmOk.canRead_shm (off := 0) (len := shmSize) (by omega))
    (by simp [hwt, hwtBase, hwtLen, hWtNotOv]) hshm hmBase hmLen hbytesLen fun sve' hvl hFr => ?_
  have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hVa := hshmOk.vaLimit
  have hMem' : LlmMemOk L ctx (unmapRangeNonFrozen s.cpu.mem shmBase shmSize) := by
    have hBssOutside : ∀ off < L.seg1MemSz, ¬ ((llmBssAddr L off - shmBase).toNat < shmSize) := by
      intro off hoff
      have hMax := L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
      have hDisj := hshmOk.disjBss
      have hlt : L.seg1Vaddr + off < 2 ^ 64 := by omega
      unfold llmBssAddr; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      rcases hDisj with hL | hR <;> omega
    refine ⟨keepsFrozen_trans hmem.keepsFrozen (fun a hfr => ?_), fun off hoff => ?_, fun off hoff => ?_⟩
    · have hc := hFr a hfr
      exact ⟨by unfold Mem.read8; rw [hc], by unfold Mem.perm; rw [hc], by unfold Mem.vmMeta; rw [hc]⟩
    · unfold Mem.perm unmapRangeNonFrozen; dsimp only []
      simp only [hBssOutside off hoff, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact hmem.bssPerm off hoff
    · unfold Mem.metaReadable unmapRangeNonFrozen; dsimp only []
      simp only [hBssOutside off hoff, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact hmem.bssMeta off hoff
  exact hnext sve' hvl hMem'

-- ============================================================================
-- 2. Cleanup Close Loop (`pcAt 516 → 524`) & Mapped Cleanup (`pcAt 510 → do_exit`)
-- ============================================================================

/-- Closes `rem` remaining open ANE fds starting at slot index `j` (`j + rem = loaded ≤ numProgs`),
    preserving `x24` (exit code), `mem`, `stdout`/`stderr` trace, `dmabufs`, `fences`, and `shm`,
    and appending `rem` `.aneClose` trace events. -/
theorem llm_close_fds_loop_run {target : TaskStream.Target} {spec buf srv}
    {P : CompiledLlmPlan spec buf srv} {ctx : LlmLoadedCtx P.L}
    {done : VaneState → List VaneEffect → Prop}
    {loaded : Nat} (hloaded : loaded ≤ P.L.bundle.numProgs)
    (rem : Nat) {j : Nat} (hsum : j + rem = loaded)
    {s : VaneState} {tr : List VaneEffect} {exitCode : BitVec 64}
    (hrun : s.cpu.status = .Running)
    (hpc : s.cpu.pc = pcAt 516)
    (hmem : LlmMemOk P.L ctx s.cpu.mem)
    (hx9 : s.cpu.readReg64 Reg.x9 = BitVec.ofNat 64 j)
    (hx20 : s.cpu.readReg64 (.gpr 20#5) = llmBssAddr P.L P.L.bundle.bss.slotFdsOff)
    (hx21 : s.cpu.readReg64 (.gpr 21#5) = BitVec.ofNat 64 loaded)
    (hx24 : s.cpu.readReg64 (.gpr 24#5) = exitCode)
    (hslotFds : ∀ k, j ≤ k → k < loaded →
      s.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * k)) = BitVec.ofNat 64 (5 + k))
    (haneOpen : ∀ k, j ≤ k → k < loaded → isAneFd s.cpu.os (BitVec.ofNat 64 (5 + k)) = true)
    (hcont : ∀ s' tr',
      s'.cpu.status = .Running →
      s'.cpu.pc = pcAt 524 →
      LlmMemOk P.L ctx s'.cpu.mem →
      s'.cpu.readReg64 (.gpr 24#5) = exitCode →
      s'.cpu.os.trace = s.cpu.os.trace →
      s'.dev.ane.dmabufs = s.dev.ane.dmabufs →
      s'.dev.ane.fences = s.dev.ane.fences →
      s'.dev.ane.shm = s.dev.ane.shm →
      (∀ fd, (∃ k, j ≤ k ∧ k < loaded ∧ fd = BitVec.ofNat 64 (5 + k)) → s'.dev.ane.slots fd = none) →
      (∀ fd, (∀ k, j ≤ k → k < loaded → fd ≠ BitVec.ofNat 64 (5 + k)) → s'.dev.ane.slots fd = s.dev.ane.slots fd) →
      (∃ extra, tr' = tr ++ extra ∧ extra.length = rem ∧ ∀ e ∈ extra, ∃ fd, e = .ane (.aneClose fd)) →
      VaneServerStepReachesTrace target done s' tr') :
    VaneServerStepReachesTrace target done s tr := by
  have hProgsLe : P.L.bundle.numProgs ≤ LLM_MAX_PROGRAM_SLOTS := P.L.numProgs_eq ▸ P.L.numProgs_le
  have hMaxSlotsV : LLM_MAX_PROGRAM_SLOTS = 1019 := rfl
  have hSlotFdsLe : P.L.bundle.bss.slotFdsOff + P.L.bundle.numProgs * 8 ≤ P.L.seg1MemSz := by
    have h1 := P.L.bssBounds.region_le_total .slotFds
    have h2 := llmBss_total_le_seg1MemSz P.L
    dsimp only [LlmBssBounds.regionRange] at h1; omega
  have hcode := hmem.codeLoaded
  have hf : CloseLoopFetches s.cpu.mem 516 :=
    { fCmp  := hcode.fetch_eq (idx := 516) (by decide) rfl
      fBcs  := hcode.fetch_eq (idx := 517) (by decide) rfl
      fAdd  := hcode.fetch_eq (idx := 518) (by decide) rfl
      fLdr  := hcode.fetch_eq (idx := 519) (by decide) rfl
      fMovz := hcode.fetch_eq (idx := 520) (by decide) rfl
      fSvc  := hcode.fetch_eq (idx := 521) (by decide) rfl
      fInc  := hcode.fetch_eq (idx := 522) (by decide) rfl
      fBack := hcode.fetch_eq (idx := 523) (by decide) rfl }
  refine close_fds_loop_run (pcLoop := 516) (fdBase := 5) (loaded := loaded)
    (exitReg := 24#5) (slotFdsBase := llmBssAddr P.L P.L.bundle.bss.slotFdsOff) (exitCode := exitCode)
    (by decide) (by omega) rem hsum hrun hpc hf hx9 hx20 hx21 hx24
    (fun k _ hk => by rw [llmBssAddr_add]; exact hmem.canRead_bss (by omega))
    (fun k hk1 hk2 => by rw [llmBssAddr_add]; exact hslotFds k hk1 hk2)
    haneOpen ?_
  intro s' tr' hrun' hpc' hmem' hx24' htr' hdm' hfn' hsh' hSlC hSlP hEx
  exact hcont s' tr' hrun' hpc' (hmem' ▸ hmem) hx24' htr' hdm' hfn' hsh' hSlC hSlP hEx

/-- Shared mapped cleanup (`pcAt 510 → do_exit`): unmaps `SHM_SLOT` (`x28 = shmBase ≠ 0`,
    NEVER unmapping `weightsBase`), closes all `numProgs` ANE fds `5..5+numProgs-1`, and exits
    cleanly with `exitCode` (`x24`), zero deltas, balanced open/close counts, and `allAneFdsClosed`. -/
theorem llm_cleanup_mapped_run {target : TaskStream.Target} {spec buf srv}
    {P : CompiledLlmPlan spec buf srv} {ctx : LlmLoadedCtx P.L} {σ : LlmServerState}
    {wBase shmBase exitCode : BitVec 64} {s : VaneState} {tr : List VaneEffect}
    {osBefore : AsmCore.LinuxOsState} {trBefore : List VaneEffect}
    (hCodeMask : (exitCode &&& 0xff#64) = exitCode)
    (hInv : LlmExecInv P ctx σ s P.L.bundle.numProgs wBase shmBase)
    (hPc : s.cpu.pc = pcAt 510)
    (hX24 : s.cpu.readReg64 (.gpr 24#5) = exitCode)
    (hOpenCnt : aneOpenCount tr = P.L.bundle.numProgs)
    (hCloseCnt : aneCloseCount tr = 0)
    (hSlotsOut : ∀ fd, (∀ j < P.L.bundle.numProgs, fd ≠ BitVec.ofNat 64 (5 + j)) → s.dev.ane.slots fd = none)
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
  have hcfg14 := llmCfg_read64_at hInv.memOk 14 (by decide)
  have hcfg14Val : P.L.cfg_fields[14]'(P.L.cfg_fields_len ▸ (by decide : 14 < LLM_CFG_U64_COUNT)) =
      P.L.bundle.shmLayout.totalSize := by
    simp [P.L.cfg_fields_eq]
  rw [hcfg14Val] at hcfg14
  have hCfgAddr : BitVec.ofNat 64 LLM_CFG_VADDR + 0x70#64 = BitVec.ofNat 64 (LLM_CFG_VADDR + 8 * 14) := by
    unfold LLM_CFG_VADDR; decide
  have hShmMod : P.L.bundle.shmLayout.totalSize % ANE_PAGE_SIZE_16K = 0 :=
    (P.L.shmLayout_eq ▸ P.shmWf).2.2.2.2.2.2.2
  rcases hInv.wtState with ⟨wt, hwt, _, _, _, hwtBase, hwtLen⟩
  rcases hInv.shmState with ⟨shm, hshm, _, _, _, _, hmBase, hmLen, hblen⟩
  have hFetch : ∀ m, LlmMemOk P.L ctx m → CleanupFetches m 510 0x70#64 24#5 := fun m hm =>
    let hc := hm.codeLoaded
    { fCbz := hc.fetch_eq (idx := 510) (by decide) rfl
      fMovShm := hc.fetch_eq (idx := 511) (by decide) rfl
      fLdrSz := hc.fetch_eq (idx := 512) (by decide) rfl
      fMovMun := hc.fetch_eq (idx := 513) (by decide) rfl
      fMovX9 := hc.fetch_eq (idx := 515) (by decide) rfl
      fMovExit := hc.fetch_eq (idx := 524) (by decide) rfl
      fMovSysE := hc.fetch_eq (idx := 525) (by decide) rfl
      fSvcExit := hc.fetch_eq (idx := 526) (by decide) rfl }
  refine cleanup_mapped_run (MemOk := LlmMemOk P.L ctx)
    (pcClean := 510) (fdBase := 5) (numSlots := P.L.bundle.numProgs)
    (shmSize := P.L.bundle.shmLayout.totalSize) (exitReg := 24#5)
    (cfgBase := BitVec.ofNat 64 LLM_CFG_VADDR) (cfgOff := 0x70#64)
    (shmBase := shmBase) (exitCode := exitCode) (osBefore := osBefore) (trBefore := trBefore)
    (by decide) hCodeMask hBaseNe0 hInv.running hPc hInv.memOk hFetch
    hInv.x19_eq hInv.x28_eq hX24 (hCfgAddr ▸ hcfg14.2) (hCfgAddr ▸ hcfg14.1)
    (fun _ => by rw [hInv.dmabufsNone]) (fun _ => by rw [hInv.fencesNone])
    hOpenCnt hCloseCnt hSlotsOut hTrEq hOsDelta ?_ ?_
  · intro done sPreU hUrun hUpc hUmem hUos hUdev hUx0 hUx1 hUx8 hUreg hNextU
    refine step_llm_munmap_shm (idx := 514) (wt := wt) (shm := shm)
      (wBase := wBase) (shmBase := shmBase) (wSize := srv.bundleBytes.size)
      (shmSize := P.L.bundle.shmLayout.totalSize)
      hUrun hUpc (hUpc ▸ (hUmem ▸ hInv.memOk).codeLoaded.fetch_eq (idx := 514) (by decide) rfl)
      (hUmem ▸ hInv.memOk) (hUmem ▸ hInv.shmMapped) hUx8 hUx0 hUx1
      P.hShmTotalPos hShmMod (hUdev ▸ hwt) hwtBase hwtLen (hUdev ▸ hshm) hmBase hmLen hblen ?_
    intro sveU _; dsimp only []; intro hMemU
    exact hNextU _ (by simp [hUrun]) rfl hMemU (by simp [hUmem]) (by simp [hUos])
      (by rw [hUdev]; rfl) (by rw [hUdev]; rfl) (by rw [hUdev]; rfl)
      (fun r h0 h1 h8 => by
        by_cases h31 : r = 31#5; · subst h31; rfl
        · simp [syscallRetState_readReg64, beq_false_of_ne h31, beq_false_of_ne h0, hUreg r h0 h1 h8])
  · intro done sPreC hCrun hCpc hCmemOk hCmemEq hCos hCslots hCdm hCfn hCx9 hCx24 hCreg hNextC
    refine llm_close_fds_loop_run (loaded := P.L.bundle.numProgs) (Nat.le_refl _) P.L.bundle.numProgs
      (j := 0) (by omega) (exitCode := exitCode) hCrun hCpc hCmemOk hCx9
      (by rw [hCreg 20#5 (by decide) (by decide) (by decide) (by decide)]; exact hInv.x20_eq)
      (by rw [hCreg 21#5 (by decide) (by decide) (by decide) (by decide)]; exact hInv.x21_eq)
      hCx24 ?_ (fun k _ hk => by rw [hCos]; exact hInv.aneOpen k hk) ?_
    · intro k _ hk
      have hSlotFdsLe : P.L.bundle.bss.slotFdsOff + P.L.bundle.numProgs * 8 ≤ P.L.seg1MemSz := by
        have h1 := P.L.bssBounds.region_le_total .slotFds
        have h2 := llmBss_total_le_seg1MemSz P.L
        dsimp only [LlmBssBounds.regionRange] at h1; omega
      have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
      have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
      have hShmEnd := hInv.shmMapped.vaLimit
      have hDisj := hInv.shmMapped.disjBss
      rw [hCmemEq]
      have hr64 : (unmapRangeNonFrozen s.cpu.mem shmBase P.L.bundle.shmLayout.totalSize).read64
            (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * k)) =
          s.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * k)) := by
        apply read64_eq_of_read8; intro b hb
        rw [llmBssAddr_add]
        have hOut : ¬ ((llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * k + b) - shmBase).toNat < P.L.bundle.shmLayout.totalSize) := by
          have hlt : P.L.seg1Vaddr + (P.L.bundle.bss.slotFdsOff + 8 * k + b) < 2 ^ 64 := by omega
          unfold llmBssAddr; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
          rcases hDisj with hL | hR <;> omega
        unfold Mem.read8 unmapRangeNonFrozen; dsimp only []
        simp only [hOut, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [hr64]; exact hInv.slotFdsMem k hk
    · intro sC trC h1 h2 h3 h4 h5 h6 h7 _ h9 h10 h11
      exact hNextC sC trC h1 h2 h3 h4 h5 h6 h7 h9 h10 h11

-- ============================================================================
-- 3. Startup Phase 0 (`pcAt 0 → 20`) & Load Loop Helpers
-- ============================================================================

/-- Phase 0 (`pcAt 0 → 20`): loads persistent pointers from `LlmConfigHeader`, maps the inherited
    read-only external weights bundle on `fd 4` via `exists_validMmapAddr16K_weights`, stores
    `x22 = wBase`, and loads `x24 = numProgs`, `x25 = progTableAddr`. -/
theorem llm_startup_open_run {target : TaskStream.Target} {spec buf srv}
    {P : CompiledLlmPlan spec buf srv} {ctx : LlmLoadedCtx P.L}
    {done : VaneState → List VaneEffect → Prop}
    {s0 : VaneState} {tr : List VaneEffect} {wt : ExternalWeightsState}
    (hrun : s0.cpu.status = .Running)
    (hpc : s0.cpu.pc = BitVec.ofNat 64 ENTRY_VADDR)
    (hmemEq : s0.cpu.mem = ctx.s0.mem)
    (hfd4 : ∃ d4, s0.cpu.os.fs.fds 4#64 = some d4 ∧ d4.kind = .custom WEIGHTS_FD_TAG)
    (hwt : s0.dev.ane.weights = some wt)
    (hwtFd : wt.fd = 4#64)
    (hwtSz : wt.size = srv.bundleBytes.size)
    (hwtBytes : wt.bytes = byteArrayToBytes srv.bundleBytes)
    (hwtUnmapped : wt.mappedBase = none)
    (hcont : ∀ s1 (wBase : BitVec 64),
      s1.cpu.status = .Running →
      s1.cpu.pc = pcAt 20 →
      LlmMemOk P.L ctx s1.cpu.mem →
      WeightsMappedOk P.L s1.cpu.mem wBase srv.bundleBytes.size →
      (∀ a : BitVec 64, (a.toNat < wBase.toNat ∨ wBase.toNat + srv.bundleBytes.size ≤ a.toNat) →
        s1.cpu.mem.perm a = ctx.s0.mem.perm a) →
      (∀ off < P.L.seg1MemSz, s1.cpu.mem.read8 (llmBssAddr P.L off) = 0#8) →
      s1.cpu.os = s0.cpu.os →
      s1.dev = s0.dev.setAne (s0.dev.ane.setWeights (some { wt with mappedBase := some wBase, mappedLen := srv.bundleBytes.size })) →
      s1.cpu.readReg64 (.gpr 19#5) = BitVec.ofNat 64 LLM_CFG_VADDR →
      s1.cpu.readReg64 (.gpr 20#5) = llmBssAddr P.L P.L.bundle.bss.slotFdsOff →
      s1.cpu.readReg64 (.gpr 21#5) = 0#64 →
      s1.cpu.readReg64 (.gpr 22#5) = wBase →
      s1.cpu.readReg64 (.gpr 23#5) = llmBssAddr P.L P.L.bundle.bss.loadArgsOff →
      s1.cpu.readReg64 (.gpr 24#5) = BitVec.ofNat 64 P.L.bundle.numProgs →
      s1.cpu.readReg64 (.gpr 25#5) = llmRodataAddr P.L.progTableOff →
      s1.cpu.readReg64 (.gpr 28#5) = 0#64 →
      VaneServerStepReachesTrace target done s1 tr) :
    VaneServerStepReachesTrace target done s0 tr := by
  have hmem0 : LlmMemOk P.L ctx s0.cpu.mem := hmemEq ▸ llmMemOk_init ctx
  have hcode0 := hmem0.codeLoaded
  have hcfg4 := llmCfg_read64_at hmem0 4 (by decide)
  have hcfg4V : P.L.cfg_fields[4]'(P.L.cfg_fields_len ▸ (by decide : 4 < LLM_CFG_U64_COUNT)) =
      P.L.seg1Vaddr + P.L.bundle.bss.slotFdsOff := by simp [P.L.cfg_fields_eq]
  rw [hcfg4V] at hcfg4
  have hcfg5 := llmCfg_read64_at hmem0 5 (by decide)
  have hcfg5V : P.L.cfg_fields[5]'(P.L.cfg_fields_len ▸ (by decide : 5 < LLM_CFG_U64_COUNT)) =
      P.L.seg1Vaddr + P.L.bundle.bss.loadArgsOff := by simp [P.L.cfg_fields_eq]
  rw [hcfg5V] at hcfg5
  have hcfg3 := llmCfg_read64_at hmem0 3 (by decide)
  have hcfg3V : P.L.cfg_fields[3]'(P.L.cfg_fields_len ▸ (by decide : 3 < LLM_CFG_U64_COUNT)) =
      P.L.bundle.bundleBytes.size := by simp [P.L.cfg_fields_eq]
  rw [hcfg3V, ← P.L.bundleBytes_eq] at hcfg3
  have hpc0 : s0.cpu.pc = pcAt 0 := by simpa [pcAt] using hpc
  refine ls_movz 0 (.gpr 19#5) 0x4000#16 0 0x4000#64 hrun hpc0 hcode0 ?_
  refine ls_movk 1 (.gpr 19#5) 0x0040#16 16 (BitVec.ofNat 64 LLM_CFG_VADDR) (by simp [hrun]) rfl hcode0
    (by simp [readReg64_writeReg64_gpr]; unfold LLM_CFG_VADDR SEG0_VADDR LLM_CFG_OFFSET; decide) ?_
  refine ls_ldr64 2 (.gpr 20#5) (.gpr 19#5) 0x20#64 (BitVec.ofNat 64 (LLM_CFG_VADDR + 8 * 4))
    (llmBssAddr P.L P.L.bundle.bss.slotFdsOff) (by simp [hrun]) rfl hcode0
    (by simp [readReg64_writeReg64_gpr]; unfold LLM_CFG_VADDR SEG0_VADDR LLM_CFG_OFFSET; decide) hcfg4.2 hcfg4.1 ?_
  refine ls_movz 3 (.gpr 21#5) 0#16 0 0#64 (by simp [hrun]) rfl hcode0 ?_
  refine ls_movz 4 (.gpr 22#5) 0#16 0 0#64 (by simp [hrun]) rfl hcode0 ?_
  refine ls_ldr64 5 (.gpr 23#5) (.gpr 19#5) 0x28#64 (BitVec.ofNat 64 (LLM_CFG_VADDR + 8 * 5))
    (llmBssAddr P.L P.L.bundle.bss.loadArgsOff) (by simp [hrun]) rfl hcode0
    (by simp [readReg64_writeReg64_gpr]; unfold LLM_CFG_VADDR SEG0_VADDR LLM_CFG_OFFSET; decide) hcfg5.2 hcfg5.1 ?_
  refine ls_movz 6 (.gpr 28#5) 0#16 0 0#64 (by simp [hrun]) rfl hcode0 ?_
  refine ls_movz 7 .x0 0#16 0 0#64 (by simp [hrun]) rfl hcode0 ?_
  refine ls_ldr64 8 .x1 (.gpr 19#5) 0x18#64 (BitVec.ofNat 64 (LLM_CFG_VADDR + 8 * 3))
    (BitVec.ofNat 64 srv.bundleBytes.size) (by simp [hrun]) rfl hcode0
    (by simp [readReg64_writeReg64_gpr]; unfold LLM_CFG_VADDR SEG0_VADDR LLM_CFG_OFFSET; decide) hcfg3.2 hcfg3.1 ?_
  refine ls_movz 9 .x2 1#16 0 PROT_READ (by simp [hrun]) rfl hcode0 ?_
  refine ls_movz 10 .x3 1#16 0 MAP_SHARED (by simp [hrun]) rfl hcode0 ?_
  refine ls_movz 11 .x4 4#16 0 4#64 (by simp [hrun]) rfl hcode0 ?_
  refine ls_movz 12 .x5 0#16 0 0#64 (by simp [hrun]) rfl hcode0 ?_
  refine ls_movz 13 .x8 222#16 0 SYS_MMAP (by simp [hrun]) rfl hcode0 ?_
  apply srv_with_state; intro sPreM hsPreM
  have hBunPos := P.L.bundleSize_pos
  have hBunLe := P.L.bundleSize_le; have hMaxBun : MAX_LLM_BUNDLE_BYTES = 4 * 1024 * 1024 * 1024 := rfl
  have hBunMod := P.L.bundleSize_mod
  have hLenToNat : (BitVec.ofNat 64 srv.bundleBytes.size).toNat = srv.bundleBytes.size := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hAlignEq : alignUp16K srv.bundleBytes.size = srv.bundleBytes.size := by
    unfold alignUp16K; have hP : ANE_PAGE_SIZE_16K = 0x4000 := rfl; rw [hP] at hBunMod ⊢; omega
  rcases hfd4 with ⟨d4, hd4, hkd4⟩
  have hExW : ∃ b, ValidMmapAddr16K sPreM.cpu.mem b srv.bundleBytes.size :=
    ⟨BitVec.ofNat 64 MAX_USER_END,
      exists_validMmapAddr16K_weights ctx (by rw [hsPreM]; intro a; exact congrArg (·.perm a) hmemEq)
        hBunPos hBunLe hBunMod⟩
  refine step_llm_mmap_weights (idx := 14) (desc := d4) (wt := wt) (size := srv.bundleBytes.size)
    (by rw [hsPreM]; exact hrun) (by rw [hsPreM]; rfl)
    (by rw [hsPreM]; exact hcode0.fetch_eq (idx := 14) (by decide) rfl)
    (by rw [hsPreM]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreM]; simp [readReg64_writeReg64_gpr, hLenToNat]; exact hBunPos)
    (by rw [hsPreM]; simp [readReg64_writeReg64_gpr, hLenToNat, hAlignEq])
    (by rw [hsPreM]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreM]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreM]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreM]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreM]; exact hd4) hkd4 (by rw [hsPreM]; exact hwt)
    hwtFd hwtUnmapped (by rw [hwtSz, hAlignEq]; exact Nat.le_refl _) hExW ?_
  intro wBase sveM hValidW _
  have hBytesEq : wt.bytes = baBytes srv.bundleBytes := by
    rw [hwtBytes]; rfl
  obtain ⟨hMemW, hWtW, _, hBssPres, hPermOut⟩ :=
    llmMem_after_mmap_weights (L := P.L) (ctx := ctx) (m := sPreM.cpu.mem)
      (by rw [hsPreM]; exact hmem0) hValidW rfl
  have hBaseBounds := validMmap_bounds hValidW
  apply srv_with_state; intro sMp hsMp
  have hMp_run : sMp.cpu.status = .Running := by rw [hsMp]; simp [hsPreM, hrun]
  have hMp_memEq : sMp.cpu.mem = mapBytesWithPerm sPreM.cpu.mem wBase srv.bundleBytes.size Perm.ro (baBytes srv.bundleBytes) := by
    rw [hsMp, ← hBytesEq]; rfl
  have hMp_memOk : LlmMemOk P.L ctx sMp.cpu.mem := hMp_memEq ▸ hMemW
  have hMp_wtOk : WeightsMappedOk P.L sMp.cpu.mem wBase srv.bundleBytes.size := hMp_memEq ▸ hWtW
  have hMp_code := hMp_memOk.codeLoaded
  have hMp_x0 : sMp.cpu.readReg64 .x0 = wBase := by rw [hsMp]; simp [syscallRetState_readReg64]
  have hMp_reg : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 3#5 → r ≠ 4#5 → r ≠ 5#5 → r ≠ 8#5 →
      sMp.cpu.readReg64 (.gpr r) = sPreM.cpu.readReg64 (.gpr r) := fun r h0 h1 h2 h3 h4 h5 h8 => by
    rw [hsMp]; by_cases h31 : r = 31#5; · subst h31; rfl
    · simp [syscallRetState_readReg64, beq_false_of_ne h31, beq_false_of_ne h0]
  have hcfg1 := llmCfg_read64_at hMp_memOk 1 (by decide)
  have hcfg1V : P.L.cfg_fields[1]'(P.L.cfg_fields_len ▸ (by decide : 1 < LLM_CFG_U64_COUNT)) =
      P.L.bundle.numProgs := by simp [P.L.cfg_fields_eq]
  rw [hcfg1V] at hcfg1
  have hcfg2 := llmCfg_read64_at hMp_memOk 2 (by decide)
  have hcfg2V : P.L.cfg_fields[2]'(P.L.cfg_fields_len ▸ (by decide : 2 < LLM_CFG_U64_COUNT)) =
      SEG0_VADDR + P.L.progTableOff := by simp [P.L.cfg_fields_eq]
  rw [hcfg2V] at hcfg2
  have hMp_x19 : sMp.cpu.readReg64 (.gpr 19#5) = BitVec.ofNat 64 LLM_CFG_VADDR := by
    rw [hMp_reg 19#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsPreM]
    simp [readReg64_writeReg64_gpr]
  refine ls_cmpImm 15 .x0 0#12 false hMp_run (by rw [hsMp]; rfl) hMp_code ?_
  refine ls_bCond_false 16 .LT 0x7b4#64 (by simp [hMp_run]) rfl hMp_code
    (by simpa [hMp_x0] using ServerStepComb.condHolds_lt_of_lt_2_63 hBaseBounds.2) ?_
  refine ls_movReg 17 (.gpr 22#5) .x0 wBase (by simp [hMp_run]) rfl hMp_code (by simp [hMp_x0]) ?_
  refine ls_ldr64 18 (.gpr 24#5) (.gpr 19#5) 0x8#64 (BitVec.ofNat 64 (LLM_CFG_VADDR + 8 * 1))
    (BitVec.ofNat 64 P.L.bundle.numProgs) (by simp [hMp_run]) rfl hMp_code
    (by simp [readReg64_writeReg64_gpr, hMp_x19]; unfold LLM_CFG_VADDR SEG0_VADDR LLM_CFG_OFFSET; decide) hcfg1.2 hcfg1.1 ?_
  refine ls_ldr64 19 (.gpr 25#5) (.gpr 19#5) 0x10#64 (BitVec.ofNat 64 (LLM_CFG_VADDR + 8 * 2))
    (llmRodataAddr P.L.progTableOff) (by simp [hMp_run]) rfl hMp_code
    (by simp [readReg64_writeReg64_gpr, hMp_x19]; unfold LLM_CFG_VADDR SEG0_VADDR LLM_CFG_OFFSET; decide) hcfg2.2 hcfg2.1 ?_
  refine hcont _ wBase (by simp [hMp_run]) rfl hMp_memOk hMp_wtOk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a hout
    change sMp.cpu.mem.perm a = ctx.s0.mem.perm a
    rw [hMp_memEq, hPermOut a hout, hsPreM]; exact congrArg (·.perm a) hmemEq
  · intro off hoff
    change sMp.cpu.mem.read8 (llmBssAddr P.L off) = 0#8
    rw [hMp_memEq, hBssPres off hoff, hsPreM]; change s0.cpu.mem.read8 _ = 0#8; rw [hmemEq]
    exact llm_bss_zero_init ctx hoff
  · change sMp.cpu.os = s0.cpu.os; rw [hsMp, hsPreM]; rfl
  · rw [hsMp, hsPreM]
  · simp [readReg64_writeReg64_gpr, hMp_x19]
  · simp only [setPC_readReg64, readReg64_writeReg64_gpr, show (20#5 == 25#5) = false by decide,
      show (20#5 == 24#5) = false by decide, show (20#5 == 22#5) = false by decide,
      show (20#5 == 31#5) = false by decide, Bool.false_eq_true, ↓reduceIte, setPState_readReg64]
    rw [hMp_reg 20#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsPreM]
    simp [readReg64_writeReg64_gpr]
  · simp only [setPC_readReg64, readReg64_writeReg64_gpr, show (21#5 == 25#5) = false by decide,
      show (21#5 == 24#5) = false by decide, show (21#5 == 22#5) = false by decide,
      show (21#5 == 31#5) = false by decide, Bool.false_eq_true, ↓reduceIte, setPState_readReg64]
    rw [hMp_reg 21#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsPreM]
    simp [readReg64_writeReg64_gpr]
  · simp [readReg64_writeReg64_gpr]
  · simp only [setPC_readReg64, readReg64_writeReg64_gpr, show (23#5 == 25#5) = false by decide,
      show (23#5 == 24#5) = false by decide, show (23#5 == 22#5) = false by decide,
      show (23#5 == 31#5) = false by decide, Bool.false_eq_true, ↓reduceIte, setPState_readReg64]
    rw [hMp_reg 23#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsPreM]
    simp [readReg64_writeReg64_gpr]
  · simp [readReg64_writeReg64_gpr]
  · simp [readReg64_writeReg64_gpr]
  · simp only [setPC_readReg64, readReg64_writeReg64_gpr, show (28#5 == 25#5) = false by decide,
      show (28#5 == 24#5) = false by decide, show (28#5 == 22#5) = false by decide,
      show (28#5 == 31#5) = false by decide, Bool.false_eq_true, ↓reduceIte, setPState_readReg64]
    rw [hMp_reg 28#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hsPreM]
    simp [readReg64_writeReg64_gpr]


end Vane.Proofs.Elf.LlmStartupShutdown
