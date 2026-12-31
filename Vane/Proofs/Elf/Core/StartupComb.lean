module

public import Vane.Proofs.Elf.Core.LoadLoopComb
public import Vane.Proofs.Elf.Core.OnnxFramingComb
import Vane.Proofs.Elf.Core.SyscallComb
import Vane.Proofs.Elf.Core.StepComb

public section

/-!
# Shared ELF `mmap_shm`, Fail-Closed `deviceFault` Startup, Cleanup, & ONNX Shutdown Combinators
(`Vane.Proofs.Elf.Core.StartupComb`)

Server-agnostic proofs shared across `Vane.Proofs.Elf.Server.StartupShutdown`,
`Vane.Proofs.Elf.Spatial.Startup`, `Vane.Proofs.Elf.LlmStartupShutdown`,
`Vane.Proofs.Elf.Llm.StartupShutdownSyscalls`, `Vane.Proofs.Elf.Server.Syscalls`, and
`Vane.Proofs.Elf.Spatial.Inv`:
1. Core `step_mmap_shm` single-syscall step rule and `unmapRangeNonFrozen_preserves_bss`.
2. `ServerCommonAsm.serverMmapShmAsm` combinator (`ServerMmapShmFetches`, `serverMmapShm_core`)
   shared across all 3 servers.
3. Fail-closed `deviceFault` startup combinator (`ShutdownErr3UnmappedFetches`,
   `serverStartupFault_core`) shared across all 3 servers.
4. Shared mapped cleanup (`ShutdownPost`, `CleanupMappedFetches`, `serverCleanupMapped_core`) and
   ONNX EOF / truncated-frame shutdown combinators (`OnnxShutdownFetches`, `onnxShutdownEof_core`,
   `onnxShutdownTrunc_core`).
-/

namespace Vane.Proofs.Elf.Core.StartupComb

open AsmCore AsmCore.Process Arm64 Vane.Elf Vane.Spec Vane.Spec.Drivers.AneH17 Vane.Spec.VaneMachine
open Vane.Proofs.Elf.Layout Vane.Proofs.Elf.Plan Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.Core.StepComb Vane.Proofs.Elf.Core.LeafMem
open Vane.Proofs.Elf.Core.SyscallComb Vane.Proofs.Elf.Core.OnnxFramingComb Vane.Proofs.Elf.Core.LoadLoopComb

-- ============================================================================
-- 1. Core `step_mmap_shm` Syscall Step Rule & `unmapRangeNonFrozen` Preservation
-- ============================================================================

private theorem applySyscall_eq_ret_st {cpu : Arm64.State} {idx : Nat} (hpc : cpu.pc = pcAt idx)
    (m : Arm64.Memory) (os : AsmCore.LinuxOsState) (ret : BitVec 64) (sve' : SveState) :
    ({ applySyscallResult cpu (AsmCore.SyscallResult.retVal m os ret) with sve := sve' } : Arm64.State) =
      syscallRetState cpu m os ret sve' (pcAt (idx + 1)) := by
  cases cpu; dsimp only at hpc; simp only [AsmCore.SyscallResult.retVal, syscallRetState, hpc, pcAt_add4, ↓reduceIte]

/-- `mmap(0, len, PROT_RW, MAP_SHARED, 3, 0)` on `SHM_SLOT`, eliminating OOM via a `ValidMmapAddr16K`
    witness and quantifying universally over all valid 16 KiB-aligned placements `base`. -/
theorem step_mmap_shm {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect} {idx : Nat} {desc : AsmCore.FdEntry} {shm : ShmSlotState} {size : Nat}
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem s.cpu.mem s.cpu.pc = some (.system false 0#16))
    (hnr : s.cpu.readReg64 Reg.x8 = SYS_MMAP) (hlenPos : 0 < (s.cpu.readReg64 Reg.x1).toNat)
    (hsizeEq : alignUp16K (s.cpu.readReg64 Reg.x1).toNat = size)
    (hprot : s.cpu.readReg64 Reg.x2 = PROT_RW) (hflags : s.cpu.readReg64 Reg.x3 = MAP_SHARED)
    (hfd : s.cpu.readReg64 Reg.x4 = 3#64) (hoff : s.cpu.readReg64 Reg.x5 = 0#64)
    (hfds : s.cpu.os.fs.fds 3#64 = some desc) (hkind : desc.kind = .custom SHM_SLOT_TAG)
    (hshm : s.dev.ane.shm = some shm) (hshmFd : shm.fd = 3#64) (hshmUnmapped : shm.mappedBase = none)
    (hsizeLe : size ≤ shm.totalSize) (hExists : ∃ b, ValidMmapAddr16K s.cpu.mem b size)
    (hnext : ∀ (base : BitVec 64) (sve' : SveState), ValidMmapAddr16K s.cpu.mem base size → sve'.vlLen = s.cpu.sve.vlLen →
      let mem' := mapBytesWithPerm s.cpu.mem base size Perm.rw shm.bytes
      let shm' := { shm with mappedBase := some base, mappedLen := size }
      VaneServerStepReachesTrace target done
        ⟨syscallRetState s.cpu mem' s.cpu.os base sve' (pcAt (idx + 1)), s.dev.setAne (s.dev.ane.setShm (some shm'))⟩ tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hrel_iff : ∀ sRaw effs, vaneServerSvcRel target s sRaw effs ↔
      effs = [] ∧ ∃ base, ValidMmapAddr16K s.cpu.mem base size ∧
        let mem' := mapBytesWithPerm s.cpu.mem base size Perm.rw shm.bytes
        let shm' := { shm with mappedBase := some base, mappedLen := size }
        sRaw.cpu = applySyscallResult s.cpu (AsmCore.SyscallResult.retVal mem' s.cpu.os base) ∧
        sRaw.dev = s.dev.setAne (s.dev.ane.setShm (some shm')) := by
    intro sRaw effs; unfold vaneServerSvcRel execMmapSharedRel
    simp only [hnr, show (SYS_MMAP == SYS_OPENAT) = false by decide, show (SYS_MMAP == SYS_IOCTL) = false by decide,
      show (SYS_MMAP == SYS_CLOSE) = false by decide, show (SYS_MMAP == SYS_READ) = false by decide,
      show (SYS_MMAP == SYS_WRITE) = false by decide, beq_self_eq_true, hflags, hoff, hprot, hfd, hsizeEq,
      show ((s.cpu.readReg64 Reg.x1).toNat == 0) = false by simp; omega,
      show ((3#64 : BitVec 64).truncate 32).slt 0#32 = false by decide, show ((3#64 : BitVec 64).truncate 32).zeroExtend 64 = 3#64 by decide,
      hfds, hkind, hshm, hshmFd, hshmUnmapped, Option.isSome_none, show ¬ (size > shm.totalSize) by omega,
      bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    constructor
    · rintro ⟨_, ⟨rfl, hok | ⟨hno, _⟩⟩, rfl⟩
      · exact ⟨rfl, hok⟩
      · exact absurd hExists hno
    · rintro ⟨rfl, hok⟩; exact ⟨[], ⟨rfl, Or.inl hok⟩, rfl⟩
  apply reaches_svc hrun hfetch
  · rcases hExists with ⟨b, hb⟩
    exact ⟨⟨applySyscallResult s.cpu (AsmCore.SyscallResult.retVal (mapBytesWithPerm s.cpu.mem b size Perm.rw shm.bytes) s.cpu.os b),
            s.dev.setAne (s.dev.ane.setShm (some { shm with mappedBase := some b, mappedLen := size }))⟩,
           [], (hrel_iff _ _).mpr ⟨rfl, b, hb, rfl, rfl⟩⟩
  · intro sRaw sve' effs hrel hvl; rcases (hrel_iff sRaw effs).mp hrel with ⟨rfl, base, hv, hcpu, hdev⟩
    rw [hcpu, hdev, wrapSvcState_eq_ret (mapBytesWithPerm_cells_of_frozen s.cpu.mem base size Perm.rw shm.bytes),
      applySyscall_eq_ret_st hpc, List.append_nil]; exact hnext base sve' hv hvl

/-- Unmapping a disjoint `[shmBase, shmBase + shmSize)` range preserves frozen cells plus
    permissions and `metaReadable` across `[seg1Vaddr, seg1Vaddr + seg1MemSz)`. -/
theorem unmapRangeNonFrozen_preserves_bss {m : Arm64.Memory} {seg1Vaddr seg1MemSz shmSize : Nat} {shmBase : BitVec 64}
    (hShmEnd : shmBase.toNat + shmSize ≤ USER_VA_LIMIT)
    (hDisj : shmBase.toNat + shmSize ≤ seg1Vaddr ∨ seg1Vaddr + seg1MemSz ≤ shmBase.toNat)
    (hFr : ∀ a, m.Frozen a → (unmapRangeNonFrozen m shmBase shmSize).cells a = m.cells a)
    (hBssLt : seg1Vaddr + seg1MemSz < 2 ^ 64) :
    m.KeepsFrozen (unmapRangeNonFrozen m shmBase shmSize) ∧
    (∀ off < seg1MemSz, (unmapRangeNonFrozen m shmBase shmSize).perm (BitVec.ofNat 64 (seg1Vaddr + off)) = m.perm (BitVec.ofNat 64 (seg1Vaddr + off))) ∧
    (∀ off < seg1MemSz, (unmapRangeNonFrozen m shmBase shmSize).metaReadable (BitVec.ofNat 64 (seg1Vaddr + off)) = m.metaReadable (BitVec.ofNat 64 (seg1Vaddr + off))) := by
  have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hOut : ∀ off < seg1MemSz, ¬ ((BitVec.ofNat 64 (seg1Vaddr + off) - shmBase).toNat < shmSize) := fun off hoff => by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show seg1Vaddr + off < 2 ^ 64 by omega)]
    rcases hDisj with hL | hR <;> omega
  refine ⟨fun a hfr => by have hc := hFr a hfr; exact ⟨by unfold Mem.read8; rw [hc], by unfold Mem.perm; rw [hc], by unfold Mem.vmMeta; rw [hc]⟩,
    fun off hoff => by unfold Mem.perm unmapRangeNonFrozen; dsimp only []; simp only [hOut off hoff, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte],
    fun off hoff => by unfold Mem.metaReadable unmapRangeNonFrozen; dsimp only []; simp only [hOut off hoff, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]⟩

-- ============================================================================
-- 2. `serverMmapShmAsm` (`pcMmap .. pcMmap + 10`, shared across all 3 servers)
-- ============================================================================

/-- Fetch witness for the 11-instruction `serverMmapShmAsm` block (`pcMmap .. pcMmap + 10`). -/
abbrev ServerMmapShmFetches (m : Arm64.Memory) (pcMmap : Nat) (cfgShmOff offErr : BitVec 64) : Prop :=
  ∀ k < 11, baseCpuProgram.fetchMem m (pcAt (pcMmap + k)) = some (match k with
    | 0  => .moveWide .W64 .MOVZ .x0 0#16 0
    | 1  => .ldr .W64 .X64 false .x1 (.Offset (.gpr 19#5) cfgShmOff)
    | 2  => .moveWide .W64 .MOVZ .x2 3#16 0
    | 3  => .moveWide .W64 .MOVZ .x3 1#16 0
    | 4  => .moveWide .W64 .MOVZ .x4 3#16 0
    | 5  => .moveWide .W64 .MOVZ .x5 0#16 0
    | 6  => .moveWide .W64 .MOVZ .x8 222#16 0
    | 7  => .system false 0#16
    | 8  => .addSubImm .W64 .SUBS .xzr .x0 0#12 false
    | 9  => .bCond .LT offErr
    | 10 => .logicalShift .W64 .ORR (.gpr 28#5) .xzr .x0 .LSL 0
    | _  => .b 0#64)

/-- Shared Phase 1b `mmap(fd=3)` combinator (`pcMmap → pcMmap + 11`), reused across all 3 servers. -/
theorem serverMmapShm_core {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {pcMmap shmSize : Nat} {cfgBase cfgShmOff offErr : BitVec 64}
    {desc : AsmCore.FdEntry} {shm : ShmSlotState} {sM : VaneState} {trM : List VaneEffect}
    (hShmPos : 0 < shmSize) (hShmMod : shmSize % ANE_PAGE_SIZE_16K = 0) (hShmLt : shmSize < 2 ^ 64)
    (hrun : sM.cpu.status = .Running) (hpc : sM.cpu.pc = pcAt pcMmap)
    (hF0 : ServerMmapShmFetches sM.cpu.mem pcMmap cfgShmOff offErr)
    (hF1 : ∀ shmBase, ValidMmapAddr16K sM.cpu.mem shmBase shmSize →
      ServerMmapShmFetches (mapBytesWithPerm sM.cpu.mem shmBase shmSize Perm.rw shm.bytes) pcMmap cfgShmOff offErr)
    (hx19 : sM.cpu.readReg64 (.gpr 19#5) = cfgBase)
    (hCfg : sM.cpu.mem.read64 (cfgBase + cfgShmOff) = BitVec.ofNat 64 shmSize ∧ sM.cpu.mem.canRead (cfgBase + cfgShmOff) 8 = true)
    (hFd3 : sM.cpu.os.fs.fds 3#64 = some desc ∧ desc.kind = .custom SHM_SLOT_TAG)
    (hShm : sM.dev.ane.shm = some shm) (hShmFd : shm.fd = 3#64) (hShmUnmapped : shm.mappedBase = none)
    (hShmLe : shmSize ≤ shm.totalSize) (hExBase : ∃ b, ValidMmapAddr16K sM.cpu.mem b shmSize)
    (hcont : ∀ sF shmBase, ValidMmapAddr16K sM.cpu.mem shmBase shmSize →
      sF.cpu.status = .Running → sF.cpu.pc = pcAt (pcMmap + 11) →
      sF.cpu.mem = mapBytesWithPerm sM.cpu.mem shmBase shmSize Perm.rw shm.bytes → sF.cpu.os = sM.cpu.os →
      sF.dev = sM.dev.setAne (sM.dev.ane.setShm (some { shm with mappedBase := some shmBase, mappedLen := shmSize })) →
      sF.cpu.readReg64 (.gpr 28#5) = shmBase →
      (∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 24#5 ∨ r = 25#5 →
        sF.cpu.readReg64 (.gpr r) = sM.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace target done sF trM) :
    VaneServerStepReachesTrace target done sM trM := by
  refine step_movz pcMmap .x0 0#16 0 0#64 hrun hpc (by simpa using hF0 0 (by omega)) ?_ rfl
  refine step_ldr64 (pcMmap + 1) .x1 (.gpr 19#5) cfgShmOff (cfgBase + cfgShmOff) (BitVec.ofNat 64 shmSize) hrun rfl (hF0 1 (by omega)) (by simp [readReg64_writeReg64_gpr, hx19]) hCfg.2 hCfg.1 ?_ rfl
  refine step_movz (pcMmap + 2) .x2 3#16 0 PROT_RW hrun rfl (hF0 2 (by omega)) ?_ (by decide)
  refine step_movz (pcMmap + 3) .x3 1#16 0 MAP_SHARED hrun rfl (hF0 3 (by omega)) ?_ (by decide)
  refine step_movz (pcMmap + 4) .x4 3#16 0 3#64 hrun rfl (hF0 4 (by omega)) ?_ rfl
  refine step_movz (pcMmap + 5) .x5 0#16 0 0#64 hrun rfl (hF0 5 (by omega)) ?_ rfl
  refine step_movz (pcMmap + 6) .x8 222#16 0 SYS_MMAP hrun rfl (hF0 6 (by omega)) ?_ (by decide)
  apply with_state; intro sPreM hsPreM
  have hLenToNat : (BitVec.ofNat 64 shmSize).toNat = shmSize := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hShmLt]
  have hAlignEq : alignUp16K shmSize = shmSize := by unfold alignUp16K ANE_PAGE_SIZE_16K; unfold ANE_PAGE_SIZE_16K at hShmMod; omega
  refine step_mmap_shm (idx := pcMmap + 7) (desc := desc) (shm := shm) (size := shmSize)
    (by rw [hsPreM]; exact hrun) (by rw [hsPreM]; rfl) (by rw [hsPreM]; exact hF0 7 (by omega))
    (by rw [hsPreM]; simp [readReg64_writeReg64_gpr]) (by rw [hsPreM]; simp [readReg64_writeReg64_gpr, hLenToNat]; exact hShmPos)
    (by rw [hsPreM]; simp [readReg64_writeReg64_gpr, hLenToNat, hAlignEq]) (by rw [hsPreM]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreM]; simp [readReg64_writeReg64_gpr]) (by rw [hsPreM]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreM]; simp [readReg64_writeReg64_gpr]) (by rw [hsPreM]; exact hFd3.1) hFd3.2 (by rw [hsPreM]; exact hShm)
    hShmFd hShmUnmapped hShmLe (by rw [hsPreM]; exact hExBase) ?_
  intro shmBase sveM hValidM _
  have hValidM0 : ValidMmapAddr16K sM.cpu.mem shmBase shmSize := by rw [hsPreM] at hValidM; exact hValidM
  have hBaseLt : shmBase.toNat < 2 ^ 63 := by rcases hValidM0 with ⟨_, _, _, _, hlim, _⟩; have : USER_VA_LIMIT = 2 ^ 48 := rfl; omega
  have hF1' := hF1 shmBase hValidM0; apply with_state; intro sMp hsMp
  have hMp_run : sMp.cpu.status = .Running := by rw [hsMp]; simp [hsPreM, hrun]
  have hMp_mem : sMp.cpu.mem = mapBytesWithPerm sM.cpu.mem shmBase shmSize Perm.rw shm.bytes := by rw [hsMp, hsPreM]; rfl
  have hMp_x0 : sMp.cpu.readReg64 .x0 = shmBase := by rw [hsMp]; simp [syscallRetState_readReg64]
  refine step_cmpImm (pcMmap + 8) .x0 0#12 false hMp_run (by rw [hsMp]; rfl) (hMp_mem ▸ hF1' 8 (by omega)) ?_
  refine step_bCond_false (pcMmap + 9) .LT offErr hMp_run rfl (hMp_mem ▸ hF1' 9 (by omega))
    (by simp only [CpuState.setPC, CpuState.setPState, Bool.false_eq_true, ↓reduceIte, hMp_x0]; exact condHolds_lt_of_lt_2_63 hBaseLt) ?_
  refine step_movReg (pcMmap + 10) (.gpr 28#5) .x0 shmBase hMp_run rfl (hMp_mem ▸ hF1' 10 (by omega)) (by simp [hMp_x0]) ?_
  apply with_state; intro sF hsF
  refine hcont sF shmBase hValidM0 (by rw [hsF]; exact hMp_run) (by rw [hsF]; rfl) (by rw [hsF]; exact hMp_mem)
    (by rw [hsF]; change sMp.cpu.os = _; rw [hsMp, hsPreM]; rfl) (by rw [hsF]; change sMp.dev = _; rw [hsMp, hsPreM])
    (by rw [hsF]; simp [readReg64_writeReg64_gpr]) fun r hr => by
      rw [hsF]; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [hsMp, hsPreM, syscallRetState_readReg64, readReg64_writeReg64_gpr]

-- ============================================================================
-- 3. Fail-Closed `deviceFault` Startup Combinator (Shared Across All 3 Servers)
-- ============================================================================

/-- Indexed fetch witness for the 8-instruction unmapped `shutdown_err_3` exit path (`pcErr3 .. pcErr3 + 17`). -/
abbrev ShutdownErr3UnmappedFetches (m : Arm64.Memory) (pcErr3 : Nat) (exitReg : BitVec 5) : Prop :=
  ∀ k < 8, let sp : Nat × Arm64.Instr := match k with
    | 0 => (0,  .moveWide .W64 .MOVZ (.gpr exitReg) 3#16 0)
    | 1 => (1,  .cbz .W64 false (.gpr 28#5) 0x14#64)
    | 2 => (6,  .moveWide .W64 .MOVZ .x9 0#16 0)
    | 3 => (7,  .addSubShift .W64 .SUBS .xzr .x9 (.gpr 21#5) .LSL 0)
    | 4 => (8,  .bCond .CS 0x1c#64)
    | 5 => (15, .logicalShift .W64 .ORR .x0 .xzr (.gpr exitReg) .LSL 0)
    | 6 => (16, .moveWide .W64 .MOVZ .x8 94#16 0)
    | 7 => (17, .system false 0#16)
    | _ => (0,  .b 0#64)
    baseCpuProgram.fetchMem m (pcAt (pcErr3 + sp.1)) = some sp.2

/-- Shared Clause (2) fail-closed startup on `deviceFault = some err`, reused across all 3 servers. -/
theorem serverStartupFault_core {target : TaskStream.Target}
    {pcLoop pcErr3 numSlots : Nat} {fdReg exitReg : BitVec 5} {offExit offErr cfgBase devPathAddr err : BitVec 64} {s1 : VaneState}
    (hExitNe : exitReg ≠ 9#5 ∧ exitReg ≠ 21#5 ∧ exitReg ≠ 28#5 ∧ exitReg ≠ 31#5)
    (hSlotsPos : 0 < numSlots) (hNumLt : numSlots < 2 ^ 64) (hErrLo : 1 ≤ err.toNat) (hErrHi : err.toNat ≤ 2 ^ 63)
    (hrun : s1.cpu.status = .Running) (hpc : s1.cpu.pc = pcAt pcLoop)
    (hFOpen : ServerOpenAneFdFetches s1.cpu.mem pcLoop fdReg offExit offErr)
    (hFErr3 : ShutdownErr3UnmappedFetches s1.cpu.mem pcErr3 exitReg)
    (hErrDst : pcAt (pcLoop + 10) + offErr = pcAt pcErr3)
    (hx19 : s1.cpu.readReg64 (.gpr 19#5) = cfgBase) (hx21 : s1.cpu.readReg64 (.gpr 21#5) = 0#64)
    (hx24 : s1.cpu.readReg64 (.gpr 24#5) = BitVec.ofNat 64 numSlots) (hx28 : s1.cpu.readReg64 (.gpr 28#5) = 0#64)
    (hTraceNil : s1.cpu.os.trace = [])
    (hDevCfg : s1.cpu.mem.read64 cfgBase = devPathAddr ∧ s1.cpu.mem.canRead cfgBase 8 = true)
    (hDevPath : readCString s1.cpu.mem devPathAddr = .ok ANE_DEV_PATH) (hFault : s1.dev.ane.deviceFault = some err) :
    VaneServerStepReachesTrace target
      (fun sf trf => ∃ code, sf.cpu.status = .Exited code ∧
        (let out := ProcessOutcome.ofOsState code sf.cpu.os
         out.exitCode ≠ 0#64 ∧ out.signal = none ∧ out.stdout = [] ∧ out.stderr = []) ∧
        accelExecCount trf = 0 ∧ aneOpenCount trf = aneCloseCount trf)
      s1 [] := by
  refine serverOpenAneFd_fault_core hSlotsPos hNumLt hErrLo hErrHi hrun hpc hFOpen hErrDst hx19 hx21 hx24 hDevCfg hDevPath hFault ?_
  intro sE hE_run hE_pc hE_mem hE_os _ hE_reg
  have hE_x21 : sE.cpu.readReg64 (.gpr 21#5) = 0#64 := by rw [hE_reg 21#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx21]
  have hE_x28 : sE.cpu.readReg64 (.gpr 28#5) = 0#64 := by rw [hE_reg 28#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx28]
  refine step_movz pcErr3 (.gpr exitReg) 3#16 0 3#64 hE_run hE_pc (hE_mem ▸ by simpa using hFErr3 0 (by omega)) ?_ rfl
  refine step_cbz_true (pcErr3 + 1) (pcErr3 + 6) (.gpr 28#5) 0x14#64 hE_run rfl (hE_mem ▸ hFErr3 1 (by omega))
    (by simp [readReg64_writeReg64_gpr, beq_false_of_ne hExitNe.2.2.1.symm, hE_x28]) ?_ (by simpa [Nat.add_assoc] using pcAt_add_const (pcErr3 + 1) 5)
  refine step_movz (pcErr3 + 6) .x9 0#16 0 0#64 hE_run rfl (hE_mem ▸ hFErr3 2 (by omega)) ?_ rfl
  apply with_state; intro s7 hs7
  have h7_run : s7.cpu.status = .Running := by rw [hs7]; exact hE_run
  have h7_mem : s7.cpu.mem = sE.cpu.mem := by rw [hs7]; rfl
  have h7_x9 : s7.cpu.readReg64 .x9 = 0#64 := by rw [hs7]; simp [readReg64_writeReg64_gpr]
  have h7_x21 : s7.cpu.readReg64 (.gpr 21#5) = 0#64 := by rw [hs7]; simp [readReg64_writeReg64_gpr, beq_false_of_ne hExitNe.2.1.symm, hE_x21]
  have h7_exit : s7.cpu.readReg64 (.gpr exitReg) = 3#64 := by rw [hs7]; simp [readReg64_writeReg64_gpr, beq_false_of_ne hExitNe.1, beq_false_of_ne hExitNe.2.2.2]
  refine step_cmpReg (pcErr3 + 7) .x9 (.gpr 21#5) h7_run (by rw [hs7]; rfl) (h7_mem ▸ hE_mem ▸ hFErr3 3 (by omega)) ?_
  refine step_bCond_true (pcErr3 + 8) (pcErr3 + 15) .CS 0x1c#64 h7_run rfl (h7_mem ▸ hE_mem ▸ hFErr3 4 (by omega))
    (by simp only [CpuState.setPC, CpuState.setPState, h7_x9, h7_x21]; decide) ?_ (by simpa [Nat.add_assoc] using pcAt_add_const (pcErr3 + 8) 7)
  refine step_movReg (pcErr3 + 15) .x0 (.gpr exitReg) 3#64 h7_run rfl (h7_mem ▸ hE_mem ▸ hFErr3 5 (by omega)) (by simp [h7_exit]) ?_
  refine step_movz (pcErr3 + 16) .x8 94#16 0 SYS_EXIT_GROUP h7_run rfl (h7_mem ▸ hE_mem ▸ hFErr3 6 (by omega)) ?_ (by decide)
  apply with_state; intro sPreE hsPreE
  refine step_exit_group (by rw [hsPreE]; exact h7_run) (by rw [hsPreE]; exact h7_mem ▸ hE_mem ▸ hFErr3 7 (by omega)) (by rw [hsPreE]; simp [readReg64_writeReg64_gpr]) ?_
  intro sveE _
  have hcode : (sPreE.cpu.readReg64 Reg.x0 &&& 0xff#64) = 3#64 := by rw [hsPreE]; simp [readReg64_writeReg64_gpr]
  have hosE : sPreE.cpu.os.trace = [] := by rw [hsPreE]; change s7.cpu.os.trace = []; rw [hs7]; change sE.cpu.os.trace = []; rw [hE_os, hTraceNil]
  exact ⟨3#64, by simp [hcode], ⟨by simp [ProcessOutcome.ofOsState], rfl,
    by simp [ProcessOutcome.ofOsState, ProcessOutcome.traceStreamBytes, hosE],
    by simp [ProcessOutcome.ofOsState, ProcessOutcome.traceStreamBytes, hosE]⟩, rfl, rfl⟩

-- ============================================================================
-- 4. Shared Mapped Cleanup & ONNX EOF / Truncated Shutdown Combinators
-- ============================================================================

/-- Standard clean-shutdown postcondition shared by EOF, truncated-frame, and mapped cleanup proofs. -/
abbrev ShutdownPost (target : TaskStream.Target) (osBefore : AsmCore.LinuxOsState)
    (trBefore : List VaneEffect) (exitCode : BitVec 64) (sf : VaneState) (trf : List VaneEffect) : Prop :=
  ∃ out, ProcessTerminatedOutcome (vaneServerMachine target) sf out ∧
    out.exitCode = exitCode ∧ out.signal = none ∧
    stdoutDelta osBefore sf.cpu.os = [] ∧ stderrDelta osBefore sf.cpu.os = [] ∧
    aneLoadCount (trf.drop trBefore.length) = 0 ∧ accelExecCount (trf.drop trBefore.length) = 0 ∧
    aneOpenCount trf = aneCloseCount trf ∧ allAneFdsClosed sf.dev.ane

/-- Indexed fetch witness for the 16 non-`munmap` instructions of mapped cleanup + close loop + exit. -/
abbrev CleanupMappedFetches (m : Arm64.Memory) (pcClean : Nat) (cfgOff : BitVec 64) (exitReg : BitVec 5) : Prop :=
  ∀ k < 16, let sp : Nat × Arm64.Instr := match k with
    | 0  => (0,  .cbz .W64 false (.gpr 28#5) 0x14#64)
    | 1  => (1,  .logicalShift .W64 .ORR .x0 .xzr (.gpr 28#5) .LSL 0)
    | 2  => (2,  .ldr .W64 .X64 false .x1 (.Offset .x19 cfgOff))
    | 3  => (3,  .moveWide .W64 .MOVZ .x8 215#16 0)
    | 4  => (5,  .moveWide .W64 .MOVZ .x9 0#16 0)
    | 5  => (6,  .addSubShift .W64 .SUBS .xzr .x9 (.gpr 21#5) .LSL 0)
    | 6  => (7,  .bCond .CS 0x1c#64)
    | 7  => (8,  .addSubShift .W64 .ADD .x10 (.gpr 20#5) .x9 .LSL 3)
    | 8  => (9,  .ldr .W64 .X64 false .x0 (.Offset .x10 0#64))
    | 9  => (10, .moveWide .W64 .MOVZ .x8 57#16 0)
    | 10 => (11, .system false 0#16)
    | 11 => (12, .addSubImm .W64 .ADD .x9 .x9 1#12 false)
    | 12 => (13, .b 0xffffffffffffffe4#64)
    | 13 => (14, .logicalShift .W64 .ORR .x0 .xzr (.gpr exitReg) .LSL 0)
    | 14 => (15, .moveWide .W64 .MOVZ .x8 94#16 0)
    | 15 => (16, .system false 0#16)
    | _  => (0,  .b 0#64)
    baseCpuProgram.fetchMem m (pcAt (pcClean + sp.1)) = some sp.2

private theorem read64_unmapRangeNonFrozen_disj (m : Arm64.Memory) {addr : Nat} {shmBase : BitVec 64} {shmSize : Nat}
    (hAddrLt : addr + 8 < 2 ^ 64) (hShmEnd : shmBase.toNat + shmSize ≤ USER_VA_LIMIT)
    (hDisj : addr + 8 ≤ shmBase.toNat ∨ shmBase.toNat + shmSize ≤ addr) :
    (unmapRangeNonFrozen m shmBase shmSize).read64 (BitVec.ofNat 64 addr) = m.read64 (BitVec.ofNat 64 addr) := by
  have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  apply read64_eq_of_read8; intro b hb; rw [bv64_add_ofNat]
  have hOut : ¬ ((BitVec.ofNat 64 (addr + b) - shmBase).toNat < shmSize) := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show addr + b < 2 ^ 64 by omega)]
    rcases hDisj with hL | hR <;> omega
  unfold Mem.read8 unmapRangeNonFrozen; dsimp only []; simp only [hOut, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- Shared mapped cleanup (`munmap` + `close_fds_loop_run` + `exit_group`), reused across all 3 servers. -/
theorem serverCleanupMapped_core {target : TaskStream.Target} {MemOk : Arm64.Memory → Prop}
    {pcClean fdBase numSlots shmSize seg1Vaddr slotFdsOff : Nat} {exitReg : BitVec 5}
    {cfgBase cfgOff shmBase exitCode : BitVec 64}
    {osBefore : AsmCore.LinuxOsState} {trBefore : List VaneEffect} {s : VaneState} {tr : List VaneEffect}
    (hExitNe : exitReg ≠ 0#5 ∧ exitReg ≠ 1#5 ∧ exitReg ≠ 8#5 ∧ exitReg ≠ 9#5 ∧ exitReg ≠ 10#5 ∧ exitReg ≠ 31#5)
    (hCodeMask : (exitCode &&& 0xff#64) = exitCode) (hBaseNe0 : shmBase ≠ 0#64) (hNumLt : fdBase + numSlots < 2 ^ 31)
    (hSlotFdsEnd : seg1Vaddr + slotFdsOff + 8 * numSlots < 2 ^ 64) (hShmEnd : shmBase.toNat + shmSize ≤ USER_VA_LIMIT)
    (hDisj : seg1Vaddr + slotFdsOff + 8 * numSlots ≤ shmBase.toNat ∨ shmBase.toNat + shmSize ≤ seg1Vaddr + slotFdsOff)
    (hRun : s.cpu.status = .Running) (hPc : s.cpu.pc = pcAt pcClean) (hMemOk : MemOk s.cpu.mem)
    (hFetch : ∀ m, MemOk m → CleanupMappedFetches m pcClean cfgOff exitReg)
    (hCanRdSlot : ∀ m, MemOk m → ∀ k < numSlots, m.canRead (BitVec.ofNat 64 (seg1Vaddr + slotFdsOff) + BitVec.ofNat 64 (8 * k)) 8 = true)
    (hx19 : s.cpu.readReg64 .x19 = cfgBase) (hx20 : s.cpu.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (seg1Vaddr + slotFdsOff))
    (hx21 : s.cpu.readReg64 (.gpr 21#5) = BitVec.ofNat 64 numSlots) (hx28 : s.cpu.readReg64 (.gpr 28#5) = shmBase)
    (hxExit : s.cpu.readReg64 (.gpr exitReg) = exitCode)
    (hCfgRd : s.cpu.mem.canRead (cfgBase + cfgOff) 8 = true) (hCfgVal : s.cpu.mem.read64 (cfgBase + cfgOff) = BitVec.ofNat 64 shmSize)
    (hDmNone : ∀ fd, s.dev.ane.dmabufs fd = none) (hFnNone : ∀ id, s.dev.ane.fences id = none)
    (hOpenCnt : aneOpenCount tr = numSlots) (hCloseCnt : aneCloseCount tr = 0)
    (hSlotsOut : ∀ fd, (∀ j < numSlots, fd ≠ BitVec.ofNat 64 (fdBase + j)) → s.dev.ane.slots fd = none)
    (hTrEq : tr = trBefore)
    (hOsDelta : ∃ ev, s.cpu.os.trace = osBefore.trace ++ ev ∧ stdoutBytesOfTrace ev = [] ∧ stderrBytesOfTrace ev = [])
    (hSlotFds : ∀ k < numSlots, s.cpu.mem.read64 (BitVec.ofNat 64 (seg1Vaddr + (slotFdsOff + 8 * k))) = BitVec.ofNat 64 (fdBase + k))
    (hAneOpen : ∀ k < numSlots, isAneFd s.cpu.os (BitVec.ofNat 64 (fdBase + k)) = true)
    (hMunmap : ∀ {done} sPreU, sPreU.cpu.status = .Running → sPreU.cpu.pc = pcAt (pcClean + 4) →
      sPreU.cpu.mem = s.cpu.mem → sPreU.cpu.os = s.cpu.os → sPreU.dev = s.dev →
      sPreU.cpu.readReg64 .x0 = shmBase → sPreU.cpu.readReg64 .x1 = BitVec.ofNat 64 shmSize → sPreU.cpu.readReg64 .x8 = SYS_MUNMAP →
      (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 8#5 → sPreU.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      (∀ sU, sU.cpu.status = .Running → sU.cpu.pc = pcAt (pcClean + 5) → MemOk sU.cpu.mem →
        sU.cpu.mem = unmapRangeNonFrozen s.cpu.mem shmBase shmSize → sU.cpu.os = s.cpu.os →
        sU.dev.ane.slots = s.dev.ane.slots → sU.dev.ane.dmabufs = s.dev.ane.dmabufs → sU.dev.ane.fences = s.dev.ane.fences →
        (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 8#5 → sU.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace target done sU tr) →
      VaneServerStepReachesTrace target done sPreU tr) :
    VaneServerStepReachesTrace target (ShutdownPost target osBefore trBefore exitCode) s tr := by
  refine cleanup_mapped_run (MemOk := MemOk) (pcClean := pcClean) (fdBase := fdBase) (numSlots := numSlots)
    (shmSize := shmSize) (exitReg := exitReg) (cfgBase := cfgBase) (cfgOff := cfgOff) (shmBase := shmBase)
    (exitCode := exitCode) (osBefore := osBefore) (trBefore := trBefore)
    ⟨hExitNe.1, hExitNe.2.1, hExitNe.2.2.1, hExitNe.2.2.2.1, hExitNe.2.2.2.2.2⟩ hCodeMask hBaseNe0 hRun hPc hMemOk
    (fun m hm => let f := hFetch m hm; ⟨by simpa using f 0 (by omega), f 1 (by omega), f 2 (by omega), f 3 (by omega),
      f 4 (by omega), f 13 (by omega), f 14 (by omega), f 15 (by omega)⟩)
    hx19 hx28 hxExit hCfgRd hCfgVal hDmNone hFnNone hOpenCnt hCloseCnt hSlotsOut hTrEq hOsDelta (fun sPreU => hMunmap sPreU) ?_
  intro done sPreC hCrun hCpc hCmemOk hCmemEq hCos _ _ _ hCx9 hCxExit hCreg hNextC
  have fc := hFetch _ hCmemOk
  refine close_fds_loop_run (pcLoop := pcClean + 6) (fdBase := fdBase) (loaded := numSlots)
    (exitReg := exitReg) (slotFdsBase := BitVec.ofNat 64 (seg1Vaddr + slotFdsOff)) (exitCode := exitCode)
    ⟨hExitNe.1, hExitNe.2.2.1, hExitNe.2.2.2.1, hExitNe.2.2.2.2.1, hExitNe.2.2.2.2.2⟩ ⟨hNumLt, by omega⟩ numSlots (j := 0) (by omega)
    hCrun hCpc ⟨fc 5 (by omega), fc 6 (by omega), fc 7 (by omega), fc 8 (by omega), fc 9 (by omega), fc 10 (by omega), fc 11 (by omega), fc 12 (by omega)⟩
    hCx9 (by rw [hCreg 20#5 (by decide) (by decide) (by decide) (by decide)]; exact hx20)
    (by rw [hCreg 21#5 (by decide) (by decide) (by decide) (by decide)]; exact hx21) hCxExit
    (fun k _ hk => hCanRdSlot _ hCmemOk k hk)
    (fun k _ hk => by rw [bv64_add_ofNat, Nat.add_assoc, hCmemEq]
                      exact (read64_unmapRangeNonFrozen_disj s.cpu.mem (addr := seg1Vaddr + (slotFdsOff + 8 * k)) (by omega) hShmEnd (by rcases hDisj with hL | hR <;> omega)).trans (hSlotFds k hk))
    (fun k _ hk => by rw [hCos]; exact hAneOpen k hk) ?_
  intro sC trC h1 h2 h3 h4 h5 h6 h7 _ h9 h10 h11
  exact hNextC sC trC h1 h2 (h3 ▸ hCmemOk) h4 h5 h6 h7 h9 h10 h11

/-- Indexed fetch witness for the 15 ONNX request-header/payload + `shutdown_eof`/`shutdown_trunc`
    instructions shared between `Server/StartupShutdown` and `Spatial/Startup`. -/
abbrev OnnxShutdownFetches (m : Arm64.Memory) (pcReq pcTag pcEof : Nat) (offBadTag : BitVec 64) : Prop :=
  ∀ k < 15, let sp : Nat × Arm64.Instr := match k with
    | 0  => (pcReq,     .ldr .W64 .X64 false .x15 (.Offset .x19 0x78#64))
    | 1  => (pcReq + 1, .logicalShift .W64 .ORR .x9 .xzr .x15 .LSL 0)
    | 2  => (pcReq + 2, .moveWide .W64 .MOVZ .x10 16#16 0)
    | 3  => (pcReq + 3, .moveWide .W64 .MOVZ .x11 0#16 0)
    | 4  => (pcReq + 4, .moveWide .W64 .MOVN .x14 3#16 0)
    | 5  => (pcTag,     .ldr .W32 .W32 false .x9 (.Offset .x15 0#64))
    | 6  => (pcTag + 1, .addSubImm .W64 .SUBS .xzr .x9 1#12 false)
    | 7  => (pcTag + 2, .bCond .NE offBadTag)
    | 8  => (pcTag + 3, .addSubImm .W64 .ADD .x9 .x15 16#12 false)
    | 9  => (pcTag + 4, .moveWide .W64 .MOVZ .x10 4#16 0)
    | 10 => (pcTag + 5, .moveWide .W64 .MOVN .x14 3#16 0)
    | 11 => (pcEof,     .moveWide .W64 .MOVZ .x22 0#16 0)
    | 12 => (pcEof + 1, .b 0x10#64)
    | 13 => (pcEof + 2, .moveWide .W64 .MOVZ .x22 1#16 0)
    | 14 => (pcEof + 3, .b 0x8#64)
    | _  => (0,         .b 0#64)
    baseCpuProgram.fetchMem m (pcAt sp.1) = some sp.2

private theorem isTruncatedFrame_ge16_runSlot {rawOnnx : ByteArray} {opts : CompileOnnxOpts}
    {lay : ShmSlotLayout} {σ : Unit} {avail : List (BitVec 8)}
    (hTrunc : IsTruncatedFrame (validOnnxServerReq rawOnnx opts lay) encodeOnnxServerReq σ avail) (hGe16 : ¬ avail.length < 16) :
    ∃ reqId, avail.take 16 = encodePacketHeader { tag := TAG_RUN_SLOT, reqId := reqId } ∧ (avail.drop 16).length < 4 := by
  have hHdrLen : ∀ h : VanePacketHeader, (encodePacketHeader h).length = 16 := fun _ => rfl
  rcases hTrunc.2 with hShort | ⟨req, _, hLtEnc, hTakeEq⟩
  · unfold VANE_HEADER_SIZE at hShort; omega
  cases req with
  | badTag hdr => have hlen : (encodeOnnxServerReq (.badTag hdr)).length = 16 := hHdrLen hdr; omega
  | runSlot reqId shmSlotIdx _ | badSlot reqId shmSlotIdx =>
    have hU32Len : (encodeU32LE shmSlotIdx).length = 4 := rfl
    simp only [encodeOnnxServerReq, encodeVaneRequest, List.length_append, hHdrLen, hU32Len] at hLtEnc
    refine ⟨reqId, ?_, by simp; omega⟩
    rw [hTakeEq, List.take_take, Nat.min_eq_left (by omega)]
    change (encodePacketHeader { tag := TAG_RUN_SLOT, reqId := reqId } ++ encodeU32LE shmSlotIdx).take 16 = _
    rw [List.take_append_of_le_length (by rw [hHdrLen]; omega), List.take_of_length_le (by rw [hHdrLen]; omega)]

/-- Shared Clause (4) ONNX clean EOF shutdown (`pcReq → pcEof → pcEof + 5 → exit_group(0)`). -/
theorem onnxShutdownEof_core {target : TaskStream.Target} {Inv : VaneState → Prop}
    {pcReq pcTag pcEof : Nat} {offBadTag reqBuf : BitVec 64} {s : VaneState} {tr : List VaneEffect}
    (hInv : Inv s) (hRun : s.cpu.status = .Running) (hPc : s.cpu.pc = pcAt pcReq)
    (hInvRun : ∀ st, Inv st → st.cpu.status = .Running)
    (hInvUnch : ∀ st st', Inv st → st'.cpu.status = .Running → st'.cpu.mem = st.cpu.mem → st'.cpu.os = st.cpu.os → st'.dev = st.dev → CalleeSavedEq st st' → Inv st')
    (hF : ∀ st, Inv st → OnnxShutdownFetches st.cpu.mem pcReq pcTag pcEof offBadTag)
    (hx19 : s.cpu.readReg64 .x19 = BitVec.ofNat 64 CFG_VADDR)
    (hcfg15 : s.cpu.mem.read64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 15)) = reqBuf ∧ s.cpu.mem.canRead (BitVec.ofNat 64 (CFG_VADDR + 8 * 15)) 8 = true)
    (hQueue : s.cpu.os.fs.stdinQueue = []) (hEof : s.cpu.os.fs.unreadStdin = [])
    (hReadHdrEof : ∀ {done} sPre, Inv sPre → sPre.cpu.pc = pcAt (pcReq + 5) → sPre.cpu.readReg64 .x9 = reqBuf →
      sPre.cpu.readReg64 .x10 = 16#64 → sPre.cpu.readReg64 .x11 = 0#64 → sPre.cpu.readReg64 .x14 = -EINTR →
      sPre.cpu.os.fs.stdin.drop sPre.cpu.os.fs.stdinPos = [] →
      (∀ sEof, Inv sEof → sEof.cpu.pc = pcAt pcEof → sEof.cpu.os.trace = sPre.cpu.os.trace → sEof.dev.ane = sPre.dev.ane →
        VaneServerStepReachesTrace target done sEof tr) → VaneServerStepReachesTrace target done sPre tr)
    (hCleanup : ∀ sClean, Inv sClean → sClean.cpu.pc = pcAt (pcEof + 5) → sClean.cpu.readReg64 .x22 = 0#64 → sClean.dev.ane = s.dev.ane →
      (∃ ev, sClean.cpu.os.trace = s.cpu.os.trace ++ ev ∧ stdoutBytesOfTrace ev = [] ∧ stderrBytesOfTrace ev = []) →
      VaneServerStepReachesTrace target (ShutdownPost target s.cpu.os tr 0#64) sClean tr) :
    VaneServerStepReachesTrace target (ShutdownPost target s.cpu.os tr 0#64) s tr := by
  have hDrop : s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = [] := by
    have hq : s.cpu.os.fs.unreadStdin = s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos := by unfold AsmCore.FsState.unreadStdin AsmCore.FsState.allStdin; rw [hQueue]; simp
    rw [← hq]; exact hEof
  have hf0 := hF s hInv
  refine req_hdr_setup_core hRun hPc hx19 hcfg15 (hf0 0 (by omega)) (hf0 1 (by omega)) (hf0 2 (by omega)) (hf0 3 (by omega)) (hf0 4 (by omega)) ?_
  intro sPre hPre_run hPre_pc hPre_mem hPre_os hPre_dev _ hx9 hx10 hx11 hx14 hPre_cs
  refine hReadHdrEof sPre (hInvUnch s sPre hInv hPre_run hPre_mem hPre_os hPre_dev hPre_cs) hPre_pc hx9 hx10 hx11 hx14 (by rw [hPre_os]; exact hDrop) ?_
  intro sEof hEof_inv hEof_pc hEof_tr hEof_ane
  have hFE := hF sEof hEof_inv; have hEof_run := hInvRun sEof hEof_inv
  refine step_movz pcEof .x22 0#16 0 0#64 hEof_run hEof_pc (hFE 11 (by omega)) ?_ rfl
  refine step_b (pcEof + 1) (pcEof + 5) 0x10#64 hEof_run rfl (hFE 12 (by omega)) ?_ (by simpa [Nat.add_assoc] using pcAt_add_const (pcEof + 1) 4)
  apply with_state; intro sClean hsClean
  exact hCleanup sClean (hInvUnch sEof sClean hEof_inv (by rw [hsClean]; exact hEof_run) (by rw [hsClean]; rfl) (by rw [hsClean]; rfl) (by rw [hsClean])
      (fun r hr => by rw [hsClean]; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [readReg64_writeReg64_gpr]))
    (by rw [hsClean]; rfl) (by rw [hsClean]; simp [readReg64_writeReg64_gpr]) (by rw [hsClean]; exact hEof_ane.trans (by rw [hPre_dev]))
    ⟨[], by rw [hsClean]; change sEof.cpu.os.trace = _; rw [hEof_tr, hPre_os]; simp, rfl, rfl⟩

/-- Shared Clause (5) ONNX truncated framing shutdown (`IsTruncatedFrame` → `exit_group(1)`). -/
theorem onnxShutdownTrunc_core {target : TaskStream.Target} {rawOnnx : ByteArray} {opts : CompileOnnxOpts} {lay : ShmSlotLayout}
    {Inv : VaneState → Prop} {pcReq pcTag pcEof : Nat} {offBadTag reqBuf : BitVec 64} {σ : Unit} {s : VaneState} {tr : List VaneEffect}
    (hInv : Inv s) (hRun : s.cpu.status = .Running) (hPc : s.cpu.pc = pcAt pcReq)
    (hInvRun : ∀ st, Inv st → st.cpu.status = .Running)
    (hInvUnch : ∀ st st', Inv st → st'.cpu.status = .Running → st'.cpu.mem = st.cpu.mem → st'.cpu.os = st.cpu.os → st'.dev = st.dev → CalleeSavedEq st st' → Inv st')
    (hInvReqRd : ∀ st, Inv st → st.cpu.mem.canRead reqBuf 4 = true)
    (hF : ∀ st, Inv st → OnnxShutdownFetches st.cpu.mem pcReq pcTag pcEof offBadTag)
    (hx19 : s.cpu.readReg64 .x19 = BitVec.ofNat 64 CFG_VADDR)
    (hcfg15 : s.cpu.mem.read64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 15)) = reqBuf ∧ s.cpu.mem.canRead (BitVec.ofNat 64 (CFG_VADDR + 8 * 15)) 8 = true)
    (hQueue : s.cpu.os.fs.stdinQueue = [])
    (hTrunc : IsTruncatedFrame (validOnnxServerReq rawOnnx opts lay) encodeOnnxServerReq σ s.cpu.os.fs.unreadStdin)
    (hReadHdrTrunc : ∀ {done} sPre (avail : List (BitVec 8)), 0 < avail.length → avail.length < 16 → Inv sPre → sPre.cpu.pc = pcAt (pcReq + 5) →
      sPre.cpu.readReg64 .x9 = reqBuf → sPre.cpu.readReg64 .x10 = 16#64 → sPre.cpu.readReg64 .x11 = 0#64 → sPre.cpu.readReg64 .x14 = -EINTR →
      sPre.cpu.os.fs.stdin.drop sPre.cpu.os.fs.stdinPos = avail →
      (∀ sT, Inv sT → sT.cpu.pc = pcAt (pcEof + 2) → sT.dev.ane = sPre.dev.ane →
        (∃ ev, sT.cpu.os.trace = sPre.cpu.os.trace ++ ev ∧ stdoutBytesOfTrace ev = [] ∧ stderrBytesOfTrace ev = []) →
        VaneServerStepReachesTrace target done sT tr) → VaneServerStepReachesTrace target done sPre tr)
    (hReadHdrFull : ∀ {done} sPre (chunk rest : List (BitVec 8)), chunk.length = 16 → Inv sPre → sPre.cpu.pc = pcAt (pcReq + 5) →
      sPre.cpu.readReg64 .x15 = reqBuf → sPre.cpu.readReg64 .x9 = reqBuf → sPre.cpu.readReg64 .x10 = 16#64 → sPre.cpu.readReg64 .x11 = 0#64 →
      sPre.cpu.readReg64 .x14 = -EINTR → sPre.cpu.os.fs.stdin.drop sPre.cpu.os.fs.stdinPos = chunk ++ rest →
      (∀ sTag, Inv sTag → sTag.cpu.pc = pcAt pcTag → sTag.cpu.readReg64 .x15 = reqBuf → sTag.cpu.mem.readBytes reqBuf 16 = chunk →
        sTag.cpu.os.fs.stdin.drop sTag.cpu.os.fs.stdinPos = rest → sTag.dev.ane = sPre.dev.ane →
        (∃ ev, sTag.cpu.os.trace = sPre.cpu.os.trace ++ ev ∧ stdoutBytesOfTrace ev = [] ∧ stderrBytesOfTrace ev = []) →
        VaneServerStepReachesTrace target done sTag tr) → VaneServerStepReachesTrace target done sPre tr)
    (hReadPayTrunc : ∀ {done} sP (avail : List (BitVec 8)), avail.length < 4 → Inv sP → sP.cpu.pc = pcAt (pcTag + 6) →
      sP.cpu.readReg64 .x9 = reqBuf + 16#64 → sP.cpu.readReg64 .x10 = 4#64 → sP.cpu.readReg64 .x14 = -EINTR →
      sP.cpu.os.fs.stdin.drop sP.cpu.os.fs.stdinPos = avail →
      (∀ sT, Inv sT → sT.cpu.pc = pcAt (pcEof + 2) → sT.dev.ane = sP.dev.ane →
        (∃ ev, sT.cpu.os.trace = sP.cpu.os.trace ++ ev ∧ stdoutBytesOfTrace ev = [] ∧ stderrBytesOfTrace ev = []) →
        VaneServerStepReachesTrace target done sT tr) → VaneServerStepReachesTrace target done sP tr)
    (hCleanup : ∀ sClean, Inv sClean → sClean.cpu.pc = pcAt (pcEof + 5) → sClean.cpu.readReg64 .x22 = 1#64 → sClean.dev.ane = s.dev.ane →
      (∃ ev, sClean.cpu.os.trace = s.cpu.os.trace ++ ev ∧ stdoutBytesOfTrace ev = [] ∧ stderrBytesOfTrace ev = []) →
      VaneServerStepReachesTrace target (ShutdownPost target s.cpu.os tr 1#64) sClean tr) :
    VaneServerStepReachesTrace target (ShutdownPost target s.cpu.os tr 1#64) s tr := by
  let avail := s.cpu.os.fs.unreadStdin
  have hDrop : s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = avail := by unfold avail AsmCore.FsState.unreadStdin AsmCore.FsState.allStdin; rw [hQueue]; simp
  have hAvPos : 0 < avail.length := by cases hav : avail with | nil => exact absurd hav hTrunc.1 | cons _ _ => simp
  have hFromTrunc : ∀ sT, Inv sT → sT.cpu.pc = pcAt (pcEof + 2) → sT.dev.ane = s.dev.ane →
      (∃ ev, sT.cpu.os.trace = s.cpu.os.trace ++ ev ∧ stdoutBytesOfTrace ev = [] ∧ stderrBytesOfTrace ev = []) →
      VaneServerStepReachesTrace target (ShutdownPost target s.cpu.os tr 1#64) sT tr := fun sT hT_inv hT_pc hT_ane hT_ev => by
    have hFT := hF sT hT_inv; have hT_run := hInvRun sT hT_inv
    refine step_movz (pcEof + 2) .x22 1#16 0 1#64 hT_run hT_pc (hFT 13 (by omega)) ?_ rfl
    refine step_b (pcEof + 3) (pcEof + 5) 0x8#64 hT_run rfl (hFT 14 (by omega)) ?_ (by simpa [Nat.add_assoc] using pcAt_add_const (pcEof + 3) 2)
    apply with_state; intro sClean hsClean
    exact hCleanup sClean (hInvUnch sT sClean hT_inv (by rw [hsClean]; exact hT_run) (by rw [hsClean]; rfl) (by rw [hsClean]; rfl) (by rw [hsClean])
        (fun r hr => by rw [hsClean]; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [readReg64_writeReg64_gpr]))
      (by rw [hsClean]; rfl) (by rw [hsClean]; simp [readReg64_writeReg64_gpr]) (by rw [hsClean]; exact hT_ane)
      (by rcases hT_ev with ⟨ev, h1, h2, h3⟩; exact ⟨ev, by rw [hsClean]; exact h1, h2, h3⟩)
  have hf0 := hF s hInv
  refine req_hdr_setup_core hRun hPc hx19 hcfg15 (hf0 0 (by omega)) (hf0 1 (by omega)) (hf0 2 (by omega)) (hf0 3 (by omega)) (hf0 4 (by omega)) ?_
  intro sPre hPre_run hPre_pc hPre_mem hPre_os hPre_dev hx15 hx9 hx10 hx11 hx14 hPre_cs
  have hPre_inv := hInvUnch s sPre hInv hPre_run hPre_mem hPre_os hPre_dev hPre_cs
  by_cases hLt16 : avail.length < 16
  · refine hReadHdrTrunc sPre avail hAvPos hLt16 hPre_inv hPre_pc hx9 hx10 hx11 hx14 (by rw [hPre_os]; exact hDrop) ?_
    intro sT hT_inv hT_pc hT_ane ⟨ev, h1, h2, h3⟩
    exact hFromTrunc sT hT_inv hT_pc (hT_ane.trans (by rw [hPre_dev])) ⟨ev, by rw [h1, hPre_os], h2, h3⟩
  · rcases isTruncatedFrame_ge16_runSlot hTrunc hLt16 with ⟨reqId, hHdrEq, hDropLt4⟩
    refine hReadHdrFull sPre (avail.take 16) (avail.drop 16) (by rw [hHdrEq]; unfold encodePacketHeader; rfl) hPre_inv hPre_pc
      hx15 hx9 hx10 hx11 hx14 (by rw [hPre_os, hDrop, List.take_append_drop]) ?_
    intro sTag hTag_inv hTag_pc hx15_tag hRbTag hDropTag hAneTag ⟨ev1, hTrTag, hOut1, hErr1⟩
    have hFTag := hF sTag hTag_inv
    refine req_payload_setup_core (hInvRun sTag hTag_inv) hTag_pc hx15_tag (hInvReqRd sTag hTag_inv) (readBytes16_parts (hHdrEq ▸ hRbTag)).1
      (hFTag 5 (by omega)) (hFTag 6 (by omega)) (hFTag 7 (by omega)) (hFTag 8 (by omega)) (hFTag 9 (by omega)) (hFTag 10 (by omega)) ?_
    intro sP hP_run hP_pc hP_mem hP_os hP_dev _ hx9P hx10P hx14P hP_cs
    refine hReadPayTrunc sP (avail.drop 16) hDropLt4 (hInvUnch sTag sP hTag_inv hP_run hP_mem hP_os hP_dev hP_cs) hP_pc hx9P hx10P hx14P (by rw [hP_os]; exact hDropTag) ?_
    intro sT hT_inv hT_pc hT_ane ⟨ev2, hTr2, hOut2, hErr2⟩
    exact hFromTrunc sT hT_inv hT_pc (hT_ane.trans (by rw [hP_dev]; exact hAneTag.trans (by rw [hPre_dev])))
      ⟨ev1 ++ ev2, by rw [hTr2, hP_os, hTrTag, hPre_os, List.append_assoc],
       by unfold stdoutBytesOfTrace at hOut1 hOut2 ⊢; rw [List.filterMap_append, hOut1, hOut2]; rfl,
       by unfold stderrBytesOfTrace at hErr1 hErr2 ⊢; rw [List.filterMap_append, hErr1, hErr2]; rfl⟩

end Vane.Proofs.Elf.Core.StartupComb
