module

public import Vane.Proofs.Elf.Llm.Inv
public import Vane.Proofs.Elf.Core.StepRules
import Vane.Proofs.Elf.Server.Syscalls
import Vane.Proofs.Elf.ServerStepComb
import Vane.Proofs.Elf.Server.LoadLoop
import all Vane.Proofs.Elf.Llm.Loader
import all Vane.Proofs.Elf.Llm.StepRules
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
open Vane.Proofs.Elf.ServerSyscalls
open Vane.Proofs.Elf.ServerInv
open Vane.Proofs.Elf.ServerLoadLoop
open Vane.Proofs.Elf.LlmStepRules
open Vane.Proofs.Elf.LlmLayout
open Vane.Proofs.Elf.LlmLoader
open Vane.Proofs.Elf.LlmPlan
open Vane.Proofs.Elf.LlmLeafLoops
open Vane.Proofs.Elf.LlmHostPack
open Vane.Proofs.Elf.LlmInv

-- ============================================================================
-- 1. LLM Syscall Step Rules: `mmap(fd 4)` Weights & `munmap(shmBase)` Disjoint from Weights
-- ============================================================================

private theorem wrapSvcState_eq_ret_local {cpu : Arm64.State} {m : Arm64.Memory} {os : AsmCore.LinuxOsState}
    {ret : BitVec 64} (hfr : ∀ a, cpu.mem.Frozen a → m.cells a = cpu.mem.cells a) :
    wrapSvcState cpu (applySyscallResult cpu (AsmCore.SyscallResult.retVal m os ret)) =
      applySyscallResult cpu (AsmCore.SyscallResult.retVal m os ret) := by
  have hm := wrapSvcState_mem_eq cpu (applySyscallResult cpu (AsmCore.SyscallResult.retVal m os ret)) hfr
  cases cpu
  simp only [wrapSvcState, applySyscallResult, AsmCore.SyscallResult.retVal] at hm ⊢
  congr 1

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
    have hFr : ∀ a, s.cpu.mem.Frozen a → (mapBytesWithPerm s.cpu.mem wBase size Perm.ro wt.bytes).cells a = s.cpu.mem.cells a := by
      intro a hfr; unfold mapBytesWithPerm; dsimp only []
      have hm : (s.cpu.mem.perm a).mapped = true := by
        unfold Mem.Frozen at hfr; cases hp : s.cpu.mem.perm a with | none => simp [hp] at hfr | some _ => simp
      simp [hm]
    rw [hcpu, hdev, wrapSvcState_eq_ret_local hFr, applySyscall_eq_syscallRetState hpc, List.append_nil]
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
  have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hVa := hshmOk.vaLimit
  have hBaseLt : shmBase.toNat < USER_VA_LIMIT := by omega
  have hUntag : Arm64.untaggedAddr shmBase = shmBase := untaggedAddr_of_lt_user_va hBaseLt
  have hLenToNat : (BitVec.ofNat 64 shmSize).toNat = shmSize := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hAlign : alignUp16K shmSize = shmSize := by
    unfold alignUp16K; have hP : ANE_PAGE_SIZE_16K = 0x4000 := rfl; rw [hP] at hsizeMod ⊢; omega
  have hWtNotOv : rangesOverlap shmBase.toNat shmSize wBase.toNat wSize = false := by
    unfold rangesOverlap
    rcases hshmOk.disjWeights with h1 | h2 <;> simp <;> omega
  have hNonFr : s.cpu.mem.allPerm (fun p => !p.frozen) shmBase shmSize = true := by
    have haux : ∀ k o, o + k ≤ shmSize → s.cpu.mem.allPerm (fun p => !p.frozen) (shmBase + BitVec.ofNat 64 o) k = true := by
      intro k
      induction k with
      | zero => intro _ _; rfl
      | succ k ih =>
        intro o h; unfold Mem.allPerm; simp only [Bool.and_eq_true]
        refine ⟨by rw [hshmOk.shmPerm o (by omega)]; rfl, ?_⟩
        rw [BitVec.add_assoc, show BitVec.ofNat 64 o + 1#64 = BitVec.ofNat 64 (o + 1) by
          rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat]]
        exact ih (o + 1) (by omega)
    simpa using haux shmSize 0 (by omega)
  have hCanRd : s.cpu.mem.canRead shmBase shmSize = true := by
    simpa using hshmOk.canRead_shm (off := 0) (len := shmSize) (by omega)
  have hOv : rangesOverlap shmBase.toNat shmSize shmBase.toNat shmSize = true := by
    unfold rangesOverlap; simp; omega
  have hOver : overwriteDmabufPrefix shm.bytes (s.cpu.mem.readBytes shmBase shmSize) = s.cpu.mem.readBytes shmBase shmSize := by
    unfold overwriteDmabufPrefix
    rw [readBytes_len, List.drop_eq_nil_of_le (by omega), List.append_nil]
  have hFr : ∀ a, s.cpu.mem.Frozen a → (unmapRangeNonFrozen s.cpu.mem shmBase shmSize).cells a = s.cpu.mem.cells a := by
    intro a hfr; unfold unmapRangeNonFrozen; dsimp only []
    unfold Mem.Frozen at hfr; simp [hfr]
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
  let synced := s.cpu.mem.readBytes shmBase shmSize
  let mem' := unmapRangeNonFrozen s.cpu.mem shmBase shmSize
  let shm' := { shm with bytes := synced, mappedBase := none, mappedLen := 0 }
  let dev' := s.dev.setAne (s.dev.ane.setShm (some shm'))
  let cpu' := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal mem' s.cpu.os 0#64)
  have hrel_iff : ∀ sRaw effs, vaneServerSvcRel target s sRaw effs ↔
      sRaw = { cpu := cpu', dev := dev' } ∧ effs = [] := by
    intro sRaw effs
    unfold vaneServerSvcRel execMunmapShared
    simp only [hnr, show (SYS_MUNMAP == SYS_OPENAT) = false by decide,
      show (SYS_MUNMAP == SYS_IOCTL) = false by decide,
      show (SYS_MUNMAP == SYS_CLOSE) = false by decide,
      show (SYS_MUNMAP == SYS_READ) = false by decide,
      show (SYS_MUNMAP == SYS_WRITE) = false by decide,
      show (SYS_MUNMAP == SYS_MMAP) = false by decide,
      beq_self_eq_true, haddr, hlen, hUntag, hLenToNat, hAlign,
      hshmOk.aligned16K, show (shmSize == 0) = false by simp; omega,
      hVa, hwt, hwtBase, hwtLen, hWtNotOv, hshm, hmBase, hmLen, hOv, hNonFr, hCanRd, hOver,
      bne_self_eq_false, Bool.or_false, Bool.not_true, Bool.false_eq_true, decide_true, ↓reduceIte,
      synced, mem', shm', dev', cpu']
    simp
  apply srv_reaches_svc hrun hfetch ⟨_, _, (hrel_iff _ _).mpr ⟨rfl, rfl⟩⟩
  intro sRaw sve' effs hrel hvl
  rcases (hrel_iff sRaw effs).mp hrel with ⟨rfl, rfl⟩
  rw [wrapSvcState_eq_ret_local hFr, applySyscall_eq_syscallRetState hpc, List.append_nil]
  exact hnext sve' hvl hMem'

-- ============================================================================
-- 2. Cleanup Close Loop (`pcAt 516 → 524`) & Mapped Cleanup (`pcAt 510 → do_exit`)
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
  induction rem generalizing j s tr with
  | zero =>
    have hjeq : j = loaded := by omega
    subst hjeq
    have hcode := hmem.codeLoaded
    refine ls_cmpReg 516 .x9 (.gpr 21#5) hrun hpc hcode ?_
    refine ls_bCond_true 517 524 .CS 0x1c#64 (by simp [hrun]) rfl hcode
      (by simp only [setPC_pstate, setPState_pstate, hx9, hx21]; exact conditionHolds_cs_true_self j) ?_
    exact hcont _ tr (by simp [hrun]) rfl hmem hx24 rfl rfl rfl rfl (fun _ ⟨_, hk1, hk2, _⟩ => by omega) (fun _ _ => rfl)
      ⟨[], by simp, rfl, fun _ h => by cases h⟩
  | succ rem' ih =>
    have hjlt : j < loaded := by omega
    have hcode := hmem.codeLoaded
    refine ls_cmpReg 516 .x9 (.gpr 21#5) hrun hpc hcode ?_
    refine ls_bCond_false 517 .CS 0x1c#64 (by simp [hrun]) rfl hcode
      (by simp only [setPC_pstate, setPState_pstate, hx9, hx21]; exact conditionHolds_cs_false hjlt (by omega)) ?_
    refine ls_addRegLsl 518 .x10 (.gpr 20#5) .x9 3 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * j))
      (by simp [hrun]) rfl hcode
      (by
        simp only [setPC_readReg64, setPState_readReg64, hx20, hx9]
        have hsh : BitVec.ofNat 64 j <<< (3 % 64) = BitVec.ofNat 64 (8 * j) := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega), Nat.shiftLeft_eq]
          rw [show 2 ^ (3 % 64) = 8 by decide, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [hsh, llmBssAddr_add]) ?_
    refine ls_ldr64 519 .x0 .x10 0#64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * j)) (BitVec.ofNat 64 (5 + j))
      (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr])
      (hmem.canRead_bss (by omega)) (hslotFds j (Nat.le_refl _) hjlt) ?_
    refine ls_movz 520 .x8 57#16 0 SYS_CLOSE (by simp [hrun]) rfl hcode ?_
    apply srv_with_state; intro sPre hsPre
    have hPre_run : sPre.cpu.status = .Running := by rw [hsPre]; exact hrun
    have hPre_pc : sPre.cpu.pc = pcAt 521 := by rw [hsPre]; rfl
    have hPre_mem : sPre.cpu.mem = s.cpu.mem := by rw [hsPre]; rfl
    have hPre_os : sPre.cpu.os = s.cpu.os := by rw [hsPre]; rfl
    have hPre_dev : sPre.dev = s.dev := by rw [hsPre]
    have hPre_x0 : sPre.cpu.readReg64 Reg.x0 = BitVec.ofNat 64 (5 + j) := by
      rw [hsPre]; simp [readReg64_writeReg64_gpr]
    have hFdNonneg : ((BitVec.ofNat 64 (5 + j)).truncate 32).slt 0#32 = false := bv64_fd_trunc_nonneg (by omega)
    have hFdZE : ((BitVec.ofNat 64 (5 + j)).truncate 32).zeroExtend 64 = BitVec.ofNat 64 (5 + j) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show 5 + j < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 5 + j < 2 ^ 32 by omega)]
    refine step_srv_close_ane (idx := 521) (fd := BitVec.ofNat 64 (5 + j)) hPre_run hPre_pc
      (hPre_pc ▸ (hPre_mem ▸ hcode).fetch_eq (idx := 521) (by decide) rfl)
      (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
      (by rw [hPre_x0]; exact hFdNonneg)
      (by rw [hPre_x0]; exact hFdZE)
      (hPre_os ▸ haneOpen j (Nat.le_refl _) hjlt) ?_
    intro sve' _
    apply srv_with_state; intro sC hsC
    have hC_run : sC.cpu.status = .Running := by rw [hsC]; simp [hPre_run]
    have hC_mem : sC.cpu.mem = s.cpu.mem := by rw [hsC]; exact hPre_mem
    have hC_code : LlmCodeLoaded sC.cpu.mem := hC_mem ▸ hcode
    have hC_reg : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 8#5 → r ≠ 10#5 →
        sC.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r h0 h8 h10 => by
      rw [hsC, hsPre]; by_cases h31 : r = 31#5; · subst h31; rfl
      · simp [syscallRetState_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne h31,
          beq_false_of_ne h0, beq_false_of_ne h8, beq_false_of_ne h10]
    refine ls_addImm 522 .x9 .x9 1#12 false (BitVec.ofNat 64 (j + 1)) hC_run (by rw [hsC]; rfl) hC_code
      (by rw [hC_reg 9#5 (by decide) (by decide) (by decide), hx9]; apply BitVec.eq_of_toNat_eq; simp) ?_
    refine ls_b 523 516 0xffffffffffffffe4#64 (by simp [hC_run]) rfl hC_code ?_
    apply srv_with_state; intro sNext hsNext
    have hNext_mem : sNext.cpu.mem = s.cpu.mem := by rw [hsNext]; exact hC_mem
    have hNext_os : sNext.cpu.os = s.cpu.os.setFs (s.cpu.os.fs.setFd (BitVec.ofNat 64 (5 + j)) none) := by
      rw [hsNext, hsC]; simp [hPre_os]
    have hNext_dev : sNext.dev = s.dev.setAne (s.dev.ane.setSlot (BitVec.ofNat 64 (5 + j)) none) := by
      rw [hsNext, hsC, hPre_dev]
    refine ih (j := j + 1) (by omega) (by rw [hsNext]; exact hC_run) (by rw [hsNext]; rfl) (hNext_mem ▸ hmem)
      (by rw [hsNext]; simp [readReg64_writeReg64_gpr])
      (by rw [hsNext]; simp [readReg64_writeReg64_gpr, hC_reg 20#5 (by decide) (by decide) (by decide), hx20])
      (by rw [hsNext]; simp [readReg64_writeReg64_gpr, hC_reg 21#5 (by decide) (by decide) (by decide), hx21])
      (by rw [hsNext]; simp [readReg64_writeReg64_gpr, hC_reg 24#5 (by decide) (by decide) (by decide), hx24])
      (fun k hk1 hk2 => by rw [hNext_mem]; exact hslotFds k (by omega) hk2)
      (fun k hk1 hk2 => by
        rw [hNext_os]; unfold isAneFd; simp only [setFs_fs, FsState.setFd]
        have hne : BitVec.ofNat 64 (5 + k) ≠ BitVec.ofNat 64 (5 + j) :=
          bss_addr_ne_of_disjoint (by omega) (by omega) (by omega)
        simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
        exact haneOpen k (by omega) hk2) ?_
    intro s' tr' hrun' hpc' hmem' hx24' htr' hdm' hfn' hsh' hSlClosed' hSlPres' hEx'
    rcases hEx' with ⟨extra, rfl, hExLen, hExAll⟩
    refine hcont s' ((tr ++ [.ane (.aneClose (BitVec.ofNat 64 (5 + j)))]) ++ extra) hrun' hpc' hmem' hx24'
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
        have hne : fd ≠ BitVec.ofNat 64 (5 + j) := hnot j (Nat.le_refl _) hjlt
        simp [VaneDeviceState.setAne, AneDeviceState.setSlot, hne])
      ⟨.ane (.aneClose (BitVec.ofNat 64 (5 + j))) :: extra, by simp [List.append_assoc], by simp [hExLen], fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | hIn
    · exact ⟨_, rfl⟩
    · exact hExAll e hIn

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
  have hShmMod : P.L.bundle.shmLayout.totalSize % ANE_PAGE_SIZE_16K = 0 :=
    (P.L.shmLayout_eq ▸ P.shmWf).2.2.2.2.2.2.2
  have hcode := hInv.memOk.codeLoaded
  rcases hInv.wtState with ⟨wt, hwt, _, _, _, hwtBase, hwtLen⟩
  rcases hInv.shmState with ⟨shm, hshm, _, _, _, _, hmBase, hmLen, hblen⟩
  refine ls_cbz_false 510 (.gpr 28#5) 0x14#64 hInv.running hPc hcode (by rw [hInv.x28_eq]; exact hBaseNe0) ?_
  refine ls_movReg 511 .x0 (.gpr 28#5) shmBase (by simp [hInv.running]) rfl hcode (by simp [hInv.x28_eq]) ?_
  refine ls_ldr64 512 .x1 (.gpr 19#5) 0x70#64 (BitVec.ofNat 64 (LLM_CFG_VADDR + 8 * 14))
    (BitVec.ofNat 64 P.L.bundle.shmLayout.totalSize) (by simp [hInv.running]) rfl hcode
    (by simp [readReg64_writeReg64_gpr, hInv.x19_eq]; unfold LLM_CFG_VADDR; decide) hcfg14.2 hcfg14.1 ?_
  refine ls_movz 513 .x8 215#16 0 SYS_MUNMAP (by simp [hInv.running]) rfl hcode ?_
  apply srv_with_state; intro sPreU hsPreU
  refine step_llm_munmap_shm (idx := 514) (wt := wt) (shm := shm)
    (wBase := wBase) (shmBase := shmBase) (wSize := srv.bundleBytes.size)
    (shmSize := P.L.bundle.shmLayout.totalSize)
    (by rw [hsPreU]; exact hInv.running) (by rw [hsPreU]; rfl)
    (by rw [hsPreU]; exact hcode.fetch_eq (idx := 514) (by decide) rfl)
    (by rw [hsPreU]; exact hInv.memOk) (by rw [hsPreU]; exact hInv.shmMapped)
    (by rw [hsPreU]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreU]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreU]; simp [readReg64_writeReg64_gpr])
    P.hShmTotalPos hShmMod (by rw [hsPreU]; exact hwt) hwtBase hwtLen
    (by rw [hsPreU]; exact hshm) hmBase hmLen hblen ?_
  intro sveU _; dsimp only []; intro hMemU
  apply srv_with_state; intro sU hsU
  have hU_run : sU.cpu.status = .Running := by rw [hsU]; simp [hsPreU, hInv.running]
  have hU_os : sU.cpu.os = s.cpu.os := by rw [hsU, hsPreU]; rfl
  have hU_code : LlmCodeLoaded sU.cpu.mem := by rw [hsU]; exact hMemU.codeLoaded
  have hU_reg : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 8#5 →
      sU.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r h0 h1 h8 => by
    rw [hsU, hsPreU]; by_cases h31 : r = 31#5; · subst h31; rfl
    · simp [syscallRetState_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne h31,
        beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h8]
  have hU_slotFds : ∀ k, 0 ≤ k → k < P.L.bundle.numProgs →
      sU.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * k)) = BitVec.ofNat 64 (5 + k) := by
    intro k _ hk
    have hSlotFdsLe : P.L.bundle.bss.slotFdsOff + P.L.bundle.numProgs * 8 ≤ P.L.seg1MemSz := by
      have h1 := P.L.bssBounds.region_le_total .slotFds
      have h2 := llmBss_total_le_seg1MemSz P.L
      dsimp only [LlmBssBounds.regionRange] at h1; omega
    have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
    have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
    have hShmEnd := hInv.shmMapped.vaLimit
    have hDisj := hInv.shmMapped.disjBss
    have hr64 : sU.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * k)) =
        s.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * k)) := by
      apply read64_eq_of_read8; intro b hb
      rw [llmBssAddr_add, hsU]; simp only [syscallRetState_mem, hsPreU]
      have hOut : ¬ ((llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * k + b) - shmBase).toNat < P.L.bundle.shmLayout.totalSize) := by
        have hlt : P.L.seg1Vaddr + (P.L.bundle.bss.slotFdsOff + 8 * k + b) < 2 ^ 64 := by omega
        unfold llmBssAddr; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        rcases hDisj with hL | hR <;> omega
      unfold Mem.read8 unmapRangeNonFrozen; dsimp only []
      simp only [hOut, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl
    rw [hr64]; exact hInv.slotFdsMem k hk
  refine ls_movz 515 .x9 0#16 0 0#64 hU_run (by rw [hsU]; rfl) hU_code ?_
  apply srv_with_state; intro sPreC hsPreC
  refine llm_close_fds_loop_run (loaded := P.L.bundle.numProgs) (Nat.le_refl _) P.L.bundle.numProgs
    (j := 0) (by omega) (exitCode := exitCode)
    (by rw [hsPreC]; exact hU_run) (by rw [hsPreC]; rfl)
    (by rw [hsPreC, hsU]; exact hMemU) (by rw [hsPreC]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreC]; simp [readReg64_writeReg64_gpr, hU_reg 20#5 (by decide) (by decide) (by decide), hInv.x20_eq])
    (by rw [hsPreC]; simp [readReg64_writeReg64_gpr, hU_reg 21#5 (by decide) (by decide) (by decide), hInv.x21_eq])
    (by rw [hsPreC]; simp [readReg64_writeReg64_gpr, hU_reg 24#5 (by decide) (by decide) (by decide), hX24])
    (by rw [hsPreC]; exact hU_slotFds)
    (fun k _ hk => by rw [hsPreC]; change isAneFd sU.cpu.os _ = true; rw [hU_os]; exact hInv.aneOpen k hk) ?_
  intro sC trC hC_run hC_pc hC_mem hC_x24 hC_tr hC_dm hC_fn _ hC_closed hC_pres hExC
  rcases hExC with ⟨extra, rfl, hExLen, hExAll⟩
  rcases closeOnly_counts hExAll with ⟨hExOpen, hExLoad, hExExec, hExClose⟩
  have hC_code := hC_mem.codeLoaded
  refine ls_movReg 524 .x0 (.gpr 24#5) exitCode hC_run hC_pc hC_code hC_x24 ?_
  refine ls_movz 525 .x8 94#16 0 SYS_EXIT_GROUP (by simp [hC_run]) rfl hC_code ?_
  apply srv_with_state; intro sPreE hsPreE
  refine step_srv_exit_group (by rw [hsPreE]; exact hC_run)
    (by rw [hsPreE]; exact hC_code.fetch_eq (idx := 526) (by decide) rfl)
    (by rw [hsPreE]; simp [readReg64_writeReg64_gpr]) ?_
  intro sveE _
  rcases hOsDelta with ⟨ev, hEvTr, hEvOut, hEvErr⟩
  have hFinalTr : sPreE.cpu.os.trace = osBefore.trace ++ ev := by
    rw [hsPreE]; change sC.cpu.os.trace = _; rw [hC_tr, hsPreC]; change sU.cpu.os.trace = _; rw [hU_os, hEvTr]
  have hSD := stdoutStderrDelta_of_append hFinalTr
  have hExitCodeEq : (sPreE.cpu.readReg64 Reg.x0 &&& 0xff#64) = exitCode := by
    rw [hsPreE]; simp [readReg64_writeReg64_gpr, hCodeMask]
  have hAllClosed : allAneFdsClosed sPreE.dev.ane := by
    intro fd
    have hSlotNone : sPreE.dev.ane.slots fd = none := by
      rw [hsPreE]; change sC.dev.ane.slots fd = none
      by_cases hIn : ∃ k, 0 ≤ k ∧ k < P.L.bundle.numProgs ∧ fd = BitVec.ofNat 64 (5 + k)
      · exact hC_closed fd hIn
      · rw [hC_pres fd (fun k hk1 hk2 heq => hIn ⟨k, hk1, hk2, heq⟩), hsPreC, hsU, hsPreU]
        exact hSlotsOut fd (fun j hj heq => hIn ⟨j, Nat.zero_le _, hj, heq⟩)
    have hDmNone : sPreE.dev.ane.dmabufs fd = none := by
      rw [hsPreE]; change sC.dev.ane.dmabufs fd = none
      rw [hC_dm, hsPreC, hsU, hsPreU]; change s.dev.ane.dmabufs fd = none; rw [hInv.dmabufsNone]
    have hFnNone : sPreE.dev.ane.fences fd = none := by
      rw [hsPreE]; change sC.dev.ane.fences fd = none
      rw [hC_fn, hsPreC, hsU, hsPreU]; change s.dev.ane.fences fd = none; rw [hInv.fencesNone]
    exact ⟨hSlotNone, hDmNone, hFnNone⟩
  refine ⟨ProcessOutcome.ofOsState exitCode sPreE.cpu.os,
    srv_processTerminatedOutcome_exited (by simp [hExitCodeEq]),
    rfl, rfl, hSD.1.trans hEvOut, hSD.2.trans hEvErr,
    by rw [hTrEq, List.drop_left]; exact hExLoad,
    by rw [hTrEq, List.drop_left]; exact hExExec,
    by rw [aneOpenCount_append, aneCloseCount_append, hOpenCnt, hCloseCnt, hExOpen, hExClose, hExLen]; omega,
    hAllClosed⟩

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
    (by simpa [hMp_x0] using condHolds_lt_of_lt_2_63 hBaseBounds.2) ?_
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
