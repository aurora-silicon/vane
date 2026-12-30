module

public import Vane.Proofs.Elf.Server.Loader
import Vane.Proofs.Elf.ServerStepComb
public import Vane.Proofs.Elf.Core.StepRules
import Vane.Proofs.Elf.Core.SyscallRules

public section

/-!
# Persistent `VaneServer` Single-Syscall Symbolic Step Rules (`Vane.Proofs.Elf.ServerSyscalls`)

Single-syscall symbolic step rules for `vaneServerMachine target`:
- `step_srv_openat_ok`, `step_srv_openat_fault`
- `step_srv_ioctl_load_ext` (target-aware `.h17` / `.h16`), `step_srv_ioctl_exec`
- `step_srv_mmap_shm` (eliminating OOM via `ValidMmapAddr16K` witness), `step_srv_munmap_shm`
- `step_srv_close_ane`, `step_srv_exit_group`
- `step_srv_read_pipe_avail`, `step_srv_read_pipe_eof`, `step_srv_write_pipe` (relational partial
  pipe I/O + finite demonic `-EINTR` budget).
-/

namespace Vane.Proofs.Elf.ServerSyscalls

open AsmCore
open AsmCore.Process
open Arm64
open Vane.Hwx
open Vane.Verify
open Vane.Sections
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Elf
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.SyscallRules
open Vane.Proofs.Elf.ServerLayout
open Vane.Proofs.Elf.ServerLoader
open Vane.Proofs.Elf.ServerStepComb

-- ============================================================================
-- 1. Frozen-Memory Preservation Helper for `wrapSvcState`
-- ============================================================================

private theorem wrapSvcState_eq_ret {cpu : Arm64.State} {m : Arm64.Memory} {os : AsmCore.LinuxOsState}
    {ret : BitVec 64} (hfr : ∀ a, cpu.mem.Frozen a → m.cells a = cpu.mem.cells a) :
    wrapSvcState cpu (applySyscallResult cpu (AsmCore.SyscallResult.retVal m os ret)) =
      applySyscallResult cpu (AsmCore.SyscallResult.retVal m os ret) := by
  have hm := wrapSvcState_mem_eq cpu (applySyscallResult cpu (AsmCore.SyscallResult.retVal m os ret)) hfr
  cases cpu
  simp only [wrapSvcState, applySyscallResult, AsmCore.SyscallResult.retVal] at hm ⊢
  congr 1

-- ============================================================================
-- 2. Single-Syscall Symbolic Step Rules for `vaneServerMachine target`
-- ============================================================================

/-- `openat(dfd, "/dev/accel/accel0", flags, mode)` on a healthy device (`deviceFault = none`). -/
theorem step_srv_openat_ok {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect} {idx : Nat} {fd : BitVec 64}
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem s.cpu.mem s.cpu.pc = some (.system false 0#16))
    (hnr : s.cpu.readReg64 Reg.x8 = SYS_OPENAT)
    (hpath : readCString s.cpu.mem (s.cpu.readReg64 Reg.x1) = .ok ANE_DEV_PATH)
    (hfault : s.dev.ane.deviceFault = none)
    (hflags_ok : (((s.cpu.readReg64 Reg.x2).truncate 32 &&& ~~~(3#32 ||| AsmCore.O_CLOEXEC_W32)) != 0#32 ||
                  ((s.cpu.readReg64 Reg.x2).truncate 32 &&& 3#32) != O_RDWR_W32) = false)
    (hstdio : s.cpu.os.fs.hasClosedFreeStdioSlot = false)
    (halloc : s.cpu.os.fs.allocFd = some fd)
    (hnext : ∀ sve', sve'.vlLen = s.cpu.sve.vlLen →
      let hasCloexec := ((s.cpu.readReg64 Reg.x2).truncate 32 &&& AsmCore.O_CLOEXEC_W32) != 0#32
      let entry : AsmCore.FdEntry := {
        path := ANE_DEV_PATH, accMode := .rdwr, append := false,
        cloexec := hasCloexec, offset := 0, kind := .custom ANE_FD_TAG }
      let fs' := s.cpu.os.fs.setFd fd (some entry)
      let dev' := s.dev.setAne (s.dev.ane.setSlot fd (some none))
      VaneServerStepReachesTrace target done
        ⟨syscallRetState s.cpu s.cpu.mem (s.cpu.os.setFs fs') fd sve' (pcAt (idx + 1)), dev'⟩
        (tr ++ [.ane (.aneOpen fd)])) :
    VaneServerStepReachesTrace target done s tr := by
  let hasCloexec := ((s.cpu.readReg64 Reg.x2).truncate 32 &&& AsmCore.O_CLOEXEC_W32) != 0#32
  let entry : AsmCore.FdEntry := {
    path := ANE_DEV_PATH, accMode := .rdwr, append := false,
    cloexec := hasCloexec, offset := 0, kind := .custom ANE_FD_TAG }
  let fs' := s.cpu.os.fs.setFd fd (some entry)
  let dev' := s.dev.setAne (s.dev.ane.setSlot fd (some none))
  let cpu' := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal s.cpu.mem (s.cpu.os.setFs fs') fd)
  have hrel_iff : ∀ sRaw effs, vaneServerSvcRel target s sRaw effs ↔
      sRaw = { cpu := cpu', dev := dev' } ∧ effs = [.ane (.aneOpen fd)] := by
    intro sRaw effs
    unfold vaneServerSvcRel execOpenatAneServer
    simp [hnr, hpath, hfault, hflags_ok, hstdio, halloc, hasCloexec, entry, fs', dev', cpu']
  apply srv_reaches_svc hrun hfetch ⟨_, _, (hrel_iff _ _).mpr ⟨rfl, rfl⟩⟩
  intro sRaw sve' effs hrel hvl
  rcases (hrel_iff sRaw effs).mp hrel with ⟨rfl, rfl⟩
  rw [wrapSvcState_eq_ret (fun _ _ => rfl), applySyscall_eq_syscallRetState hpc]
  exact hnext sve' hvl

/-- `openat(dfd, "/dev/accel/accel0", flags, mode)` on a faulted device (`deviceFault = some err`). -/
theorem step_srv_openat_fault {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect} {idx : Nat} {err : BitVec 64}
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem s.cpu.mem s.cpu.pc = some (.system false 0#16))
    (hnr : s.cpu.readReg64 Reg.x8 = SYS_OPENAT)
    (hpath : readCString s.cpu.mem (s.cpu.readReg64 Reg.x1) = .ok ANE_DEV_PATH)
    (hfault : s.dev.ane.deviceFault = some err)
    (hnext : ∀ sve', sve'.vlLen = s.cpu.sve.vlLen →
      VaneServerStepReachesTrace target done
        ⟨syscallRetState s.cpu s.cpu.mem s.cpu.os (-err) sve' (pcAt (idx + 1)), s.dev⟩ tr) :
    VaneServerStepReachesTrace target done s tr := by
  let cpu' := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal s.cpu.mem s.cpu.os (-err))
  have hrel_iff : ∀ sRaw effs, vaneServerSvcRel target s sRaw effs ↔
      sRaw = { cpu := cpu', dev := s.dev } ∧ effs = [] := by
    intro sRaw effs
    unfold vaneServerSvcRel execOpenatAneServer
    simp [hnr, hpath, hfault, cpu']
  apply srv_reaches_svc hrun hfetch ⟨_, _, (hrel_iff _ _).mpr ⟨rfl, rfl⟩⟩
  intro sRaw sve' effs hrel hvl
  rcases (hrel_iff sRaw effs).mp hrel with ⟨rfl, rfl⟩
  rw [wrapSvcState_eq_ret (fun _ _ => rfl), applySyscall_eq_syscallRetState hpc, List.append_nil]
  exact hnext sve' hvl

/-- Target-aware `ioctl(fd, IOCTL_ANE_H16_LOAD_EXT, argPtr)` (`flags = 0`, single output,
    `info.target = target`, and `loadsTotal = 0` when `target = .h16`). -/
theorem step_srv_ioctl_load_ext {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect} {idx : Nat} {fd argPtr : BitVec 64}
    {secs : LoadSections} {hwxBytes : ByteArray}
    {info : HwxInfo} {summary : TaskVerifySummary} {fps : Array VerifiedTaskFootprint}
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem s.cpu.mem s.cpu.pc = some (.system false 0#16))
    (hnr : s.cpu.readReg64 Reg.x8 = SYS_IOCTL)
    (hfd_nonneg : ((s.cpu.readReg64 Reg.x0).truncate 32).slt 0#32 = false)
    (hfd_eq : ((s.cpu.readReg64 Reg.x0).truncate 32).zeroExtend 64 = fd)
    (hisAne : isAneFd s.cpu.os fd = true)
    (hcmd : (s.cpu.readReg64 Reg.x1).truncate 32 = IOCTL_ANE_H16_LOAD_EXT)
    (harg : s.cpu.readReg64 Reg.x2 = argPtr)
    (hslot : s.dev.ane.slots fd = some none)
    (hH16Ok : (target == .h16 && decide (s.dev.ane.loadsTotal > 0)) = false)
    (hargRange : userRangeOk argPtr H16_LOAD_EXT_ARGS_SIZE = true)
    (hargRd : s.cpu.mem.canRead argPtr H16_LOAD_EXT_ARGS_SIZE = true)
    (hargWr : s.cpu.mem.canWrite argPtr H16_LOAD_EXT_ARGS_SIZE = true)
    (hargs : let a := readH16LoadExtArgs s.cpu.mem argPtr
      a.flags = 0#32 ∧ a.reserved = [0#8, 0#8, 0#8] ∧
      a.externalSurfacesPtr = 0#64 ∧ a.externalSurfaceCount = 0#32 ∧ a.externalPad = 0#32 ∧
      a.bankCount.toNat ≤ 1 ∧ a.sectionCount = SECTIONS_COUNT ∧
      0 < a.hwxSize.toNat ∧ a.hwxSize.toNat ≤ maxFileSize ∧
      userRangeOk a.hwxPtr a.hwxSize.toNat = true ∧ s.cpu.mem.canRead a.hwxPtr a.hwxSize.toNat = true ∧
      userRangeOk a.sectionsPtr (4 * H16_SECTION_SIZE) = true ∧
      s.cpu.mem.canRead a.sectionsPtr (4 * H16_SECTION_SIZE) = true)
    (hsecs : readLoadSections s.cpu.mem (readH16Sections s.cpu.mem (readH16LoadExtArgs s.cpu.mem argPtr).sectionsPtr 4) = .ok secs)
    (hhwx : bytesToByteArray (s.cpu.mem.readBytes (readH16LoadExtArgs s.cpu.mem argPtr).hwxPtr (readH16LoadExtArgs s.cpu.mem argPtr).hwxSize.toNat) = hwxBytes)
    (hval : validateHwx hwxBytes = .ok info)
    (htgt : info.target = target)
    (hsurfLo : 2 ≤ info.surfaces.size)
    (hsurfHi : info.surfaces.size ≤ ANE_MAX_SURFACES)
    (hout1 : info.surfaces.toList.foldl (fun n sf => if sf.direction == .output then n + 1 else n) 0 = 1)
    (hver : verifyHwxTasksWithFootprints hwxBytes info true = .ok (summary, fps))
    (hsecv : validateSectionsWithInfo info secs = .ok ())
    (hnext : ∀ sve', sve'.vlLen = s.cpu.sve.vlLen →
      let prog : AneLoadedProg := { hwx := hwxBytes, info := info, summary := summary, fps := fps, sections := secs }
      let mem' := writeH16LoadExtSurfaceInfo s.cpu.mem argPtr info.surfaces
      let dev' := s.dev.setAne (s.dev.ane.withLoadedProg fd prog)
      VaneServerStepReachesTrace target done
        ⟨syscallRetState s.cpu mem' s.cpu.os 0#64 sve' (pcAt (idx + 1)), dev'⟩
        (tr ++ [.ane (.aneLoad fd hwxBytes)])) :
    VaneServerStepReachesTrace target done s tr := by
  rcases hargs with ⟨hf0, hres, hexp, hexc, hexpad, hbk, hsc, hszPos, hszMax, hhwxRng, hhwxRd, hsecRng, hsecRd⟩
  let prog : AneLoadedProg := { hwx := hwxBytes, info := info, summary := summary, fps := fps, sections := secs }
  let mem' := writeH16LoadExtSurfaceInfo s.cpu.mem argPtr info.surfaces
  let dev' := s.dev.setAne (s.dev.ane.withLoadedProg fd prog)
  let cpu' := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal mem' s.cpu.os 0#64)
  have hrel_iff : ∀ sRaw effs, vaneServerSvcRel target s sRaw effs ↔
      sRaw = { cpu := cpu', dev := dev' } ∧ effs = [.ane (.aneLoad fd hwxBytes)] := by
    intro sRaw effs
    unfold vaneServerSvcRel execIoctlAneServerRel execIoctlH16LoadExtFor
    have htgtB : (info.target != target) = false := by rw [htgt]; cases target <;> rfl
    have hH16F : ¬ (target == .h16 && decide (s.dev.ane.loadsTotal > 0)) = true := by rw [hH16Ok]; decide
    simp only [hnr, show (SYS_IOCTL == SYS_OPENAT) = false by decide, beq_self_eq_true,
      hfd_nonneg, hfd_eq, hisAne, hcmd, harg, hslot, hH16F, hargRange, hargRd, hargWr,
      hf0, hres, hexp, hexc, hexpad, hsc, hhwxRng, hhwxRd, hsecRng, hsecRd, hsecs, hhwx, hval,
      htgtB, hout1, hver, hsecv, BitVec.zero_and, bne_self_eq_false,
      show ¬ (readH16LoadExtArgs s.cpu.mem argPtr).bankCount.toNat > ANE_MAX_BANKS by unfold ANE_MAX_BANKS; omega,
      show ¬ (readH16LoadExtArgs s.cpu.mem argPtr).bankCount.toNat > 1 by omega,
      show ((readH16LoadExtArgs s.cpu.mem argPtr).hwxSize.toNat == 0) = false by simp; omega,
      show ¬ (readH16LoadExtArgs s.cpu.mem argPtr).hwxSize.toNat > maxFileSize by omega,
      show ¬ info.surfaces.size < 2 by omega,
      show ¬ info.surfaces.size > ANE_MAX_SURFACES by omega,
      Bool.not_true, Bool.not_false, Bool.or_false, Bool.and_false,
      Bool.false_eq_true, decide_false, ↓reduceIte, mem', dev', prog, cpu']
    constructor
    · rintro ⟨aneEffs, ⟨hcpu, hdev, rfl⟩, rfl⟩; exact ⟨by cases sRaw; simp_all, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨[.aneLoad fd hwxBytes], ⟨rfl, rfl, rfl⟩, rfl⟩
  apply srv_reaches_svc hrun hfetch ⟨_, _, (hrel_iff _ _).mpr ⟨rfl, rfl⟩⟩
  intro sRaw sve' effs hrel hvl
  rcases (hrel_iff sRaw effs).mp hrel with ⟨rfl, rfl⟩
  rw [wrapSvcState_eq_ret (fun a hfr => writeH16LoadExtSurfaceInfo_cells_of_frozen s.cpu.mem argPtr info.surfaces a hargWr hfr),
    applySyscall_eq_syscallRetState hpc]
  exact hnext sve' hvl

/-- `ioctl(fd, IOCTL_ANE_H16_EXEC, argPtr)` universally quantified over all complete `ConcTrace` schedules. -/
theorem step_srv_ioctl_exec {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect} {idx : Nat} {fd argPtr : BitVec 64}
    {prog : AneLoadedProg} {inList : List (Surface UInt16)}
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem s.cpu.mem s.cpu.pc = some (.system false 0#16))
    (hnr : s.cpu.readReg64 Reg.x8 = SYS_IOCTL)
    (hfd_nonneg : ((s.cpu.readReg64 Reg.x0).truncate 32).slt 0#32 = false)
    (hfd_eq : ((s.cpu.readReg64 Reg.x0).truncate 32).zeroExtend 64 = fd)
    (hisAne : isAneFd s.cpu.os fd = true)
    (hcmd : (s.cpu.readReg64 Reg.x1).truncate 32 = IOCTL_ANE_H16_EXEC)
    (harg : s.cpu.readReg64 Reg.x2 = argPtr)
    (hslot : s.dev.ane.slots fd = some (some prog))
    (hargRange : userRangeOk argPtr H16_EXEC_ARGS_SIZE = true)
    (hargRd : s.cpu.mem.canRead argPtr H16_EXEC_ARGS_SIZE = true)
    (hexecArgs : let ea := readH16ExecArgs s.cpu.mem argPtr
      ea.flags = 0#32 ∧ ea.count.toNat = prog.info.surfaces.size ∧
      userRangeOk ea.buffersPtr (prog.info.surfaces.size * H16_BUFFER_SIZE) = true ∧
      s.cpu.mem.canRead ea.buffersPtr (prog.info.surfaces.size * H16_BUFFER_SIZE) = true)
    (hchk : let ea := readH16ExecArgs s.cpu.mem argPtr
      let pairs := prog.info.surfaces.toList.zip (readH16Buffers s.cpu.mem ea.buffersPtr prog.info.surfaces.size)
      checkExecBuffers s.cpu.mem pairs = .ok)
    (hreadIn : let ea := readH16ExecArgs s.cpu.mem argPtr
      let pairs := prog.info.surfaces.toList.zip (readH16Buffers s.cpu.mem ea.buffersPtr prog.info.surfaces.size)
      readExecInputSurfaces s.cpu.mem pairs = .ok inList)
    (hschedEx : ∃ (microTr : List MicroOp) (stEnd : ConcState),
      ConcTrace prog.fps initConcState microTr stEnd ∧ allDone prog.fps.size stEnd)
    (hrunOk : ∀ (microTr : List MicroOp) (stEnd : ConcState),
      ConcTrace prog.fps initConcState microTr stEnd → allDone prog.fps.size stEnd →
      ∃ outSurfs mem',
        runProgramConcurrent prog.hwx prog.info inList.toArray microTr = .ok outSurfs ∧
        writeExecOutputSurfaces s.cpu.mem
          (prog.info.surfaces.toList.zip (readH16Buffers s.cpu.mem (readH16ExecArgs s.cpu.mem argPtr).buffersPtr prog.info.surfaces.size))
          outSurfs.toList = some mem' ∧
        ∀ sve', sve'.vlLen = s.cpu.sve.vlLen →
          VaneServerStepReachesTrace target done
            ⟨syscallRetState s.cpu mem' s.cpu.os 0#64 sve' (pcAt (idx + 1)), s.dev⟩
            (tr ++ [.ane (.aneExec fd inList.toArray)])) :
    VaneServerStepReachesTrace target done s tr := by
  rcases hexecArgs with ⟨hf0, hcnt, hbufRng, hbufRd⟩
  let pairs := prog.info.surfaces.toList.zip
    (readH16Buffers s.cpu.mem (readH16ExecArgs s.cpu.mem argPtr).buffersPtr prog.info.surfaces.size)
  have hrel_iff : ∀ sRaw effs, vaneServerSvcRel target s sRaw effs ↔
      sRaw.dev = s.dev ∧ effs = [.ane (.aneExec fd inList.toArray)] ∧
      ∃ (microTr : List MicroOp) (stEnd : ConcState),
        ConcTrace prog.fps initConcState microTr stEnd ∧ allDone prog.fps.size stEnd ∧
        match runProgramConcurrent prog.hwx prog.info inList.toArray microTr with
        | .ok outSurfs =>
          match writeExecOutputSurfaces s.cpu.mem pairs outSurfs.toList with
          | some mem' => sRaw.cpu = applySyscallResult s.cpu (AsmCore.SyscallResult.retVal mem' s.cpu.os 0#64)
          | none => sRaw.cpu = s.cpu.setStatus (.Exception "ane h16_exec output surface size mismatch")
        | .error msg => sRaw.cpu = s.cpu.setStatus (.Exception s!"ane h16_exec hardware fault: {msg}") := by
    intro sRaw effs
    unfold vaneServerSvcRel execIoctlAneServerRel execIoctlH16ExecRel
    simp only [hnr, show (SYS_IOCTL == SYS_OPENAT) = false by decide, beq_self_eq_true,
      hfd_nonneg, hfd_eq, hisAne, hcmd, show (IOCTL_ANE_H16_EXEC == IOCTL_ANE_H16_LOAD_EXT) = false by decide,
      harg, hslot, hargRange, hargRd, hf0, hcnt, hbufRng, hbufRd, hchk, hreadIn,
      BitVec.zero_and, bne_self_eq_false, show (0#32 == EXEC_FLAG_IN_PLACE) = false by decide,
      Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    constructor
    · rintro ⟨aneEffs, ⟨hdev, he, hrest⟩, rfl⟩; rw [he]; exact ⟨hdev, rfl, hrest⟩
    · rintro ⟨hdev, rfl, hrest⟩; exact ⟨[.aneExec fd inList.toArray], ⟨hdev, rfl, hrest⟩, rfl⟩
  apply srv_reaches_svc hrun hfetch
  · rcases hschedEx with ⟨microTr, stEnd, hct, hdone⟩
    rcases hrunOk microTr stEnd hct hdone with ⟨outSurfs, mem', hrunP, hwrOut, _⟩
    refine ⟨{ cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal mem' s.cpu.os 0#64), dev := s.dev },
      [.ane (.aneExec fd inList.toArray)], (hrel_iff _ _).mpr ⟨rfl, rfl, microTr, stEnd, hct, hdone, ?_⟩⟩
    simp only [hrunP, hwrOut, pairs]
  · intro sRaw sve' effs hrel hvl
    rcases (hrel_iff sRaw effs).mp hrel with ⟨hdev, rfl, microTr, stEnd, hct, hdone, hcpu⟩
    rcases hrunOk microTr stEnd hct hdone with ⟨outSurfs, mem', hrunP, hwrOut, hcont⟩
    simp only [hrunP, hwrOut, pairs] at hcpu
    rw [hcpu, hdev, wrapSvcState_eq_ret (writeExecOutputSurfaces_cells_of_frozen s.cpu.mem mem' pairs outSurfs.toList hchk hwrOut),
      applySyscall_eq_syscallRetState hpc]
    exact hcont sve' hvl

/-- `mmap(0, len, PROT_RW, MAP_SHARED, 3, 0)` on `SHM_SLOT`, eliminating OOM via a `ValidMmapAddr16K`
    witness and quantifying universally over all valid 16 KiB-aligned placements `base`. -/
theorem step_srv_mmap_shm {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect} {idx : Nat}
    {desc : AsmCore.FdEntry} {shm : ShmSlotState} {size : Nat}
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem s.cpu.mem s.cpu.pc = some (.system false 0#16))
    (hnr : s.cpu.readReg64 Reg.x8 = SYS_MMAP)
    (hlenPos : 0 < (s.cpu.readReg64 Reg.x1).toNat)
    (hsizeEq : alignUp16K (s.cpu.readReg64 Reg.x1).toNat = size)
    (hprot : s.cpu.readReg64 Reg.x2 = PROT_RW)
    (hflags : s.cpu.readReg64 Reg.x3 = MAP_SHARED)
    (hfd : s.cpu.readReg64 Reg.x4 = 3#64)
    (hoff : s.cpu.readReg64 Reg.x5 = 0#64)
    (hfds : s.cpu.os.fs.fds 3#64 = some desc)
    (hkind : desc.kind = .custom SHM_SLOT_TAG)
    (hshm : s.dev.ane.shm = some shm)
    (hshmFd : shm.fd = 3#64)
    (hshmUnmapped : shm.mappedBase = none)
    (hsizeLe : size ≤ shm.totalSize)
    (hExists : ∃ b, ValidMmapAddr16K s.cpu.mem b size)
    (hnext : ∀ (base : BitVec 64) (sve' : SveState),
      ValidMmapAddr16K s.cpu.mem base size → sve'.vlLen = s.cpu.sve.vlLen →
      let mem' := mapBytesWithPerm s.cpu.mem base size Perm.rw shm.bytes
      let shm' := { shm with mappedBase := some base, mappedLen := size }
      let dev' := s.dev.setAne (s.dev.ane.setShm (some shm'))
      VaneServerStepReachesTrace target done
        ⟨syscallRetState s.cpu mem' s.cpu.os base sve' (pcAt (idx + 1)), dev'⟩ tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hrel_iff : ∀ sRaw effs, vaneServerSvcRel target s sRaw effs ↔
      effs = [] ∧ ∃ base, ValidMmapAddr16K s.cpu.mem base size ∧
        let mem' := mapBytesWithPerm s.cpu.mem base size Perm.rw shm.bytes
        let shm' := { shm with mappedBase := some base, mappedLen := size }
        sRaw.cpu = applySyscallResult s.cpu (AsmCore.SyscallResult.retVal mem' s.cpu.os base) ∧
        sRaw.dev = s.dev.setAne (s.dev.ane.setShm (some shm')) := by
    intro sRaw effs
    unfold vaneServerSvcRel execMmapSharedRel
    simp only [hnr, show (SYS_MMAP == SYS_OPENAT) = false by decide,
      show (SYS_MMAP == SYS_IOCTL) = false by decide,
      show (SYS_MMAP == SYS_CLOSE) = false by decide,
      show (SYS_MMAP == SYS_READ) = false by decide,
      show (SYS_MMAP == SYS_WRITE) = false by decide,
      beq_self_eq_true, hflags, hoff, hprot, hfd, hsizeEq,
      show ((s.cpu.readReg64 Reg.x1).toNat == 0) = false by simp; omega,
      show ((3#64 : BitVec 64).truncate 32).slt 0#32 = false by decide,
      show ((3#64 : BitVec 64).truncate 32).zeroExtend 64 = 3#64 by decide,
      hfds, hkind, hshm, hshmFd, hshmUnmapped, Option.isSome_none,
      show ¬ (size > shm.totalSize) by omega,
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
    refine ⟨{ cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal (mapBytesWithPerm s.cpu.mem b size Perm.rw shm.bytes) s.cpu.os b)
              dev := s.dev.setAne (s.dev.ane.setShm (some { shm with mappedBase := some b, mappedLen := size })) },
      [], (hrel_iff _ _).mpr ⟨rfl, b, hb, rfl, rfl⟩⟩
  · intro sRaw sve' effs hrel hvl
    rcases (hrel_iff sRaw effs).mp hrel with ⟨rfl, base, hv, hcpu, hdev⟩
    have hFr : ∀ a, s.cpu.mem.Frozen a → (mapBytesWithPerm s.cpu.mem base size Perm.rw shm.bytes).cells a = s.cpu.mem.cells a := by
      intro a hfr; unfold mapBytesWithPerm; dsimp only []
      have hm : (s.cpu.mem.perm a).mapped = true := by
        unfold Mem.Frozen at hfr; cases hp : s.cpu.mem.perm a with | none => simp [hp] at hfr | some _ => simp
      simp [hm]
    rw [hcpu, hdev, wrapSvcState_eq_ret hFr, applySyscall_eq_syscallRetState hpc, List.append_nil]
    exact hnext base sve' hv hvl

/-- Exact full `munmap(shmBase, shmSize)` on mapped `SHM_SLOT` (with `weights = none`), syncing CPU
    memory bytes back into `shm.bytes`, restoring `mappedBase = none`, and preserving `ServerMemOk`. -/
theorem step_srv_munmap_shm {target : TaskStream.Target} {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect} {idx : Nat}
    {shm : ShmSlotState} {shmBase : BitVec 64} {shmSize : Nat}
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem s.cpu.mem s.cpu.pc = some (.system false 0#16))
    (hmem : ServerMemOk P ctx s.cpu.mem)
    (hshmOk : ShmMappedOk P s.cpu.mem shmBase shmSize)
    (hnr : s.cpu.readReg64 Reg.x8 = SYS_MUNMAP)
    (haddr : s.cpu.readReg64 Reg.x0 = shmBase)
    (hlen : s.cpu.readReg64 Reg.x1 = BitVec.ofNat 64 shmSize)
    (hsizePos : 0 < shmSize)
    (hsizeMod : shmSize % ANE_PAGE_SIZE_16K = 0)
    (hwt : s.dev.ane.weights = none)
    (hshm : s.dev.ane.shm = some shm)
    (hmBase : shm.mappedBase = some shmBase)
    (hmLen : shm.mappedLen = shmSize)
    (hbytesLen : shm.bytes.length = shmSize)
    (hnext : ∀ sve', sve'.vlLen = s.cpu.sve.vlLen →
      let synced := s.cpu.mem.readBytes shmBase shmSize
      let mem' := unmapRangeNonFrozen s.cpu.mem shmBase shmSize
      let shm' := { shm with bytes := synced, mappedBase := none, mappedLen := 0 }
      let dev' := s.dev.setAne (s.dev.ane.setShm (some shm'))
      ServerMemOk P ctx mem' →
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
    unfold alignUp16K
    have hP : ANE_PAGE_SIZE_16K = 0x4000 := rfl
    rw [hP] at hsizeMod ⊢; omega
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
  have hMem' : ServerMemOk P ctx (unmapRangeNonFrozen s.cpu.mem shmBase shmSize) := by
    have hBssOutside : ∀ off < P.L.seg1MemSz, ¬ ((srvBssAddr P.L off - shmBase).toNat < shmSize) := by
      intro off hoff
      have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
      have hDisj := hshmOk.disjBss
      have hlt : P.L.seg1Vaddr + off < 2 ^ 64 := by omega
      unfold srvBssAddr; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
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
      hVa, hwt, hshm, hmBase, hmLen, hOv, hNonFr, hCanRd, hOver,
      bne_self_eq_false, Bool.or_false, Bool.not_true, Bool.false_eq_true, decide_true, ↓reduceIte,
      synced, mem', shm', dev', cpu']
    simp
  apply srv_reaches_svc hrun hfetch ⟨_, _, (hrel_iff _ _).mpr ⟨rfl, rfl⟩⟩
  intro sRaw sve' effs hrel hvl
  rcases (hrel_iff sRaw effs).mp hrel with ⟨rfl, rfl⟩
  rw [wrapSvcState_eq_ret hFr, applySyscall_eq_syscallRetState hpc, List.append_nil]
  exact hnext sve' hvl hMem'

/-- `close(fd)` on an open ANE descriptor (`SYS_CLOSE = 57`). -/
theorem step_srv_close_ane {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect} {idx : Nat} {fd : BitVec 64}
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem s.cpu.mem s.cpu.pc = some (.system false 0#16))
    (hnr : s.cpu.readReg64 Reg.x8 = SYS_CLOSE)
    (hfd_nonneg : ((s.cpu.readReg64 Reg.x0).truncate 32).slt 0#32 = false)
    (hfd_eq : ((s.cpu.readReg64 Reg.x0).truncate 32).zeroExtend 64 = fd)
    (hisAne : isAneFd s.cpu.os fd = true)
    (hnext : ∀ sve', sve'.vlLen = s.cpu.sve.vlLen →
      let fs' := s.cpu.os.fs.setFd fd none
      let dev' := s.dev.setAne (s.dev.ane.setSlot fd none)
      VaneServerStepReachesTrace target done
        ⟨syscallRetState s.cpu s.cpu.mem (s.cpu.os.setFs fs') 0#64 sve' (pcAt (idx + 1)), dev'⟩
        (tr ++ [.ane (.aneClose fd)])) :
    VaneServerStepReachesTrace target done s tr := by
  let fs' := s.cpu.os.fs.setFd fd none
  let dev' := s.dev.setAne (s.dev.ane.setSlot fd none)
  let cpu' := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal s.cpu.mem (s.cpu.os.setFs fs') 0#64)
  have hrel_iff : ∀ sRaw effs, vaneServerSvcRel target s sRaw effs ↔
      sRaw = { cpu := cpu', dev := dev' } ∧ effs = [.ane (.aneClose fd)] := by
    intro sRaw effs
    unfold vaneServerSvcRel execCloseAne
    simp [hnr, show (SYS_CLOSE == SYS_OPENAT) = false by decide,
      show (SYS_CLOSE == SYS_IOCTL) = false by decide, hfd_nonneg, hfd_eq, hisAne, fs', dev', cpu']
  apply srv_reaches_svc hrun hfetch ⟨_, _, (hrel_iff _ _).mpr ⟨rfl, rfl⟩⟩
  intro sRaw sve' effs hrel hvl
  rcases (hrel_iff sRaw effs).mp hrel with ⟨rfl, rfl⟩
  rw [wrapSvcState_eq_ret (fun _ _ => rfl), applySyscall_eq_syscallRetState hpc]
  exact hnext sve' hvl

/-- `exit_group(code)` (`SYS_EXIT_GROUP = 94`) terminating in `.Exited (code &&& 0xff#64)`. -/
theorem step_srv_exit_group {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect}
    (hrun : s.cpu.status = .Running)
    (hfetch : baseCpuProgram.fetchMem s.cpu.mem s.cpu.pc = some (.system false 0#16))
    (hnr : s.cpu.readReg64 Reg.x8 = SYS_EXIT_GROUP)
    (hdone : ∀ sve', sve'.vlLen = s.cpu.sve.vlLen →
      done { cpu := { s.cpu with status := .Exited (s.cpu.readReg64 Reg.x0 &&& 0xff#64), sve := sve' }
             dev := s.dev } tr) :
    VaneServerStepReachesTrace target done s tr := by
  let cpu' := { s.cpu with status := .Exited (s.cpu.readReg64 Reg.x0 &&& 0xff#64) }
  have hrel_iff : ∀ sRaw effs, vaneServerSvcRel target s sRaw effs ↔
      sRaw = { cpu := cpu', dev := s.dev } ∧ effs = [] := by
    intro sRaw effs
    unfold vaneServerSvcRel Arm64.execExit AsmCore.execExit
    simp [hnr, show (SYS_EXIT_GROUP == SYS_OPENAT) = false by decide,
      show (SYS_EXIT_GROUP == SYS_IOCTL) = false by decide,
      show (SYS_EXIT_GROUP == SYS_CLOSE) = false by decide,
      show (SYS_EXIT_GROUP == SYS_READ) = false by decide,
      show (SYS_EXIT_GROUP == SYS_WRITE) = false by decide,
      show (SYS_EXIT_GROUP == SYS_MMAP) = false by decide,
      show (SYS_EXIT_GROUP == SYS_MUNMAP) = false by decide,
      show (SYS_EXIT_GROUP == SYS_PPOLL) = false by decide,
      applySyscallResult, AsmCore.SyscallResult.halt, cpu']
  apply srv_reaches_svc hrun hfetch ⟨_, _, (hrel_iff _ _).mpr ⟨rfl, rfl⟩⟩
  intro sRaw sve' effs hrel hvl
  rcases (hrel_iff sRaw effs).mp hrel with ⟨rfl, rfl⟩
  have hm := wrapSvcState_mem_eq s.cpu cpu' (fun _ _ => rfl)
  have hwrap : wrapSvcState s.cpu cpu' = cpu' := by
    cases s with | mk cpu dev => simp only [wrapSvcState, cpu'] at hm ⊢; congr 1
  rw [hwrap, List.append_nil]
  exact srv_reaches_refl (hdone sve' hvl)

/-- Relational pipe `read(0, buf, count)` with non-empty buffered `stdin`: splits into demonic
    `-EINTR` (when `0 < s.dev.eintrBudget`, consuming 1 budget) vs any partial `1 ≤ k ≤ min count' avail.length`. -/
theorem step_srv_read_pipe_avail {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect} {idx : Nat} {desc : AsmCore.FdEntry}
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem s.cpu.mem s.cpu.pc = some (.system false 0#16))
    (hnr : s.cpu.readReg64 Reg.x8 = SYS_READ)
    (hfd : s.cpu.readReg64 Reg.x0 = 0#64)
    (hfds : s.cpu.os.fs.fds 0#64 = some desc)
    (hkind : desc.kind = .stdio) (hcanRd : desc.accMode.canRead = true)
    (hva : (s.cpu.readReg64 Reg.x1).toNat + (s.cpu.readReg64 Reg.x2).toNat ≤ USER_VA_LIMIT)
    (hpos : 0 < min (s.cpu.readReg64 Reg.x2).toNat MAX_RW_COUNT)
    (hneEmpty : (s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos).isEmpty = false)
    (hwr : ∀ k, 1 ≤ k → k ≤ min (min (s.cpu.readReg64 Reg.x2).toNat MAX_RW_COUNT)
      (s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos).length →
      s.cpu.mem.canWrite (s.cpu.readReg64 Reg.x1) k = true)
    (hEintr : 0 < s.dev.eintrBudget → ∀ sve', sve'.vlLen = s.cpu.sve.vlLen →
      VaneServerStepReachesTrace target done
        ⟨syscallRetState s.cpu s.cpu.mem s.cpu.os (-EINTR) sve' (pcAt (idx + 1)), s.dev.consumeEintr⟩ tr)
    (hRead : ∀ k, 1 ≤ k → k ≤ min (min (s.cpu.readReg64 Reg.x2).toNat MAX_RW_COUNT)
      (s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos).length →
      ∀ sve', sve'.vlLen = s.cpu.sve.vlLen →
      let chunk := (s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos).take k
      let mem1 := s.cpu.mem.writeBytes (s.cpu.readReg64 Reg.x1) chunk
      let newPos := s.cpu.os.fs.stdinPos + k
      let fs1 := { s.cpu.os.fs with stdinPos := newPos }
      let os1 := (s.cpu.os.setFs (fs1.setFd 0#64 (some { desc with offset := newPos }))).appendTrace
        (TraceEvent.ofStdinBytes chunk)
      VaneServerStepReachesTrace target done
        ⟨syscallRetState s.cpu mem1 os1 (BitVec.ofNat 64 k) sve' (pcAt (idx + 1)), s.dev⟩ tr) :
    VaneServerStepReachesTrace target done s tr := by
  let avail := s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos
  let count' := min (s.cpu.readReg64 Reg.x2).toNat MAX_RW_COUNT
  have havailPos : 0 < avail.length := by
    cases ha : avail with | nil => simp [avail, ha] at hneEmpty | cons _ _ => simp
  have hrel_iff : ∀ sRaw effs, vaneServerSvcRel target s sRaw effs ↔
      effs = [] ∧
      ((0 < s.dev.eintrBudget ∧
        sRaw = { cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal s.cpu.mem s.cpu.os (-EINTR)),
                 dev := s.dev.consumeEintr }) ∨
       (∃ k, 1 ≤ k ∧ k ≤ min count' avail.length ∧
        let chunk := avail.take k
        let mem1 := s.cpu.mem.writeBytes (s.cpu.readReg64 Reg.x1) chunk
        let newPos := s.cpu.os.fs.stdinPos + k
        let fs1 := { s.cpu.os.fs with stdinPos := newPos }
        let os1 := (s.cpu.os.setFs (fs1.setFd 0#64 (some { desc with offset := newPos }))).appendTrace
          (TraceEvent.ofStdinBytes chunk)
        sRaw = { cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal mem1 os1 (BitVec.ofNat 64 k)),
                 dev := s.dev })) := by
    intro sRaw effs
    unfold vaneServerSvcRel evalPipeReadRel
    simp only [hnr, show (SYS_READ == SYS_OPENAT) = false by decide,
      show (SYS_READ == SYS_IOCTL) = false by decide,
      show (SYS_READ == SYS_CLOSE) = false by decide,
      beq_self_eq_true, hfd, show ((0#64 : BitVec 64).truncate 32 == 0#32) = true by decide,
      hfds, hkind, hcanRd, hva, show (FdKind.stdio == FdKind.stdio) = true from rfl,
      show (min (s.cpu.readReg64 Reg.x2).toNat MAX_RW_COUNT == 0) = false by simp; omega,
      hneEmpty, Bool.not_false, Bool.true_and, Bool.false_eq_true, decide_true, ↓reduceIte]
    constructor
    · rintro ⟨hbr, rfl⟩
      refine ⟨rfl, ?_⟩
      rcases hbr with he | ⟨k, hk1, hk2, hbody⟩
      · exact Or.inl he
      · have hcw := hwr k hk1 hk2
        simp only [hcw, ↓reduceIte] at hbody
        exact Or.inr ⟨k, hk1, hk2, hbody⟩
    · rintro ⟨rfl, hbr⟩
      refine ⟨?_, rfl⟩
      rcases hbr with he | ⟨k, hk1, hk2, hbody⟩
      · exact Or.inl he
      · exact Or.inr ⟨k, hk1, hk2, by simp only [hwr k hk1 hk2, ↓reduceIte]; exact hbody⟩
  apply srv_reaches_svc hrun hfetch
  · refine ⟨_, [], (hrel_iff _ _).mpr ⟨rfl, Or.inr ⟨1, by omega, by omega, rfl⟩⟩⟩
  · intro sRaw sve' effs hrel hvl
    rcases (hrel_iff sRaw effs).mp hrel with ⟨rfl, hbr⟩
    rcases hbr with ⟨hbud, rfl⟩ | ⟨k, hk1, hk2, rfl⟩
    · rw [wrapSvcState_eq_ret (fun _ _ => rfl), applySyscall_eq_syscallRetState hpc, List.append_nil]
      exact hEintr hbud sve' hvl
    · have hchunkLen : (avail.take k).length = k := List.length_take_of_le (by omega)
      have hcw := hwr k hk1 hk2
      rw [wrapSvcState_eq_ret (fun a hfr => writeBytes_cells_of_frozen s.cpu.mem _ (by rw [hchunkLen]; exact hcw) hfr),
        applySyscall_eq_syscallRetState hpc, List.append_nil]
      exact hRead k hk1 hk2 sve' hvl

/-- Relational pipe `read(0, buf, count)` at clean EOF (`avail` empty and `stdinQueue = []`):
    splits into demonic `-EINTR` (when `0 < s.dev.eintrBudget`) vs `0#64` EOF. -/
theorem step_srv_read_pipe_eof {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect} {idx : Nat} {desc : AsmCore.FdEntry}
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem s.cpu.mem s.cpu.pc = some (.system false 0#16))
    (hnr : s.cpu.readReg64 Reg.x8 = SYS_READ)
    (hfd : s.cpu.readReg64 Reg.x0 = 0#64)
    (hfds : s.cpu.os.fs.fds 0#64 = some desc)
    (hkind : desc.kind = .stdio) (hcanRd : desc.accMode.canRead = true)
    (hva : (s.cpu.readReg64 Reg.x1).toNat + (s.cpu.readReg64 Reg.x2).toNat ≤ USER_VA_LIMIT)
    (hpos : 0 < min (s.cpu.readReg64 Reg.x2).toNat MAX_RW_COUNT)
    (hempty : (s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos).isEmpty = true)
    (hqueue : s.cpu.os.fs.stdinQueue = [])
    (hEintr : 0 < s.dev.eintrBudget → ∀ sve', sve'.vlLen = s.cpu.sve.vlLen →
      VaneServerStepReachesTrace target done
        ⟨syscallRetState s.cpu s.cpu.mem s.cpu.os (-EINTR) sve' (pcAt (idx + 1)), s.dev.consumeEintr⟩ tr)
    (hEof : ∀ sve', sve'.vlLen = s.cpu.sve.vlLen →
      VaneServerStepReachesTrace target done
        ⟨syscallRetState s.cpu s.cpu.mem s.cpu.os 0#64 sve' (pcAt (idx + 1)), s.dev⟩ tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hrel_iff : ∀ sRaw effs, vaneServerSvcRel target s sRaw effs ↔
      effs = [] ∧
      ((0 < s.dev.eintrBudget ∧
        sRaw = { cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal s.cpu.mem s.cpu.os (-EINTR)),
                 dev := s.dev.consumeEintr }) ∨
       sRaw = { cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal s.cpu.mem s.cpu.os 0#64),
                dev := s.dev }) := by
    intro sRaw effs
    unfold vaneServerSvcRel evalPipeReadRel
    simp only [hnr, show (SYS_READ == SYS_OPENAT) = false by decide,
      show (SYS_READ == SYS_IOCTL) = false by decide,
      show (SYS_READ == SYS_CLOSE) = false by decide,
      beq_self_eq_true, hfd, show ((0#64 : BitVec 64).truncate 32 == 0#32) = true by decide,
      hfds, hkind, hcanRd, hva, show (FdKind.stdio == FdKind.stdio) = true from rfl,
      show (min (s.cpu.readReg64 Reg.x2).toNat MAX_RW_COUNT == 0) = false by simp; omega,
      hempty, hqueue, nextNonEmptyChunk, Mem.canWrite, Mem.allPerm,
      Bool.not_true, Bool.true_and, Bool.false_eq_true, decide_true, ↓reduceIte]
    exact ⟨fun ⟨h, rfl⟩ => ⟨rfl, h⟩, fun ⟨rfl, h⟩ => ⟨h, rfl⟩⟩
  apply srv_reaches_svc hrun hfetch ⟨_, [], (hrel_iff _ _).mpr ⟨rfl, Or.inr rfl⟩⟩
  intro sRaw sve' effs hrel hvl
  rcases (hrel_iff sRaw effs).mp hrel with ⟨rfl, ⟨hbud, rfl⟩ | rfl⟩
  · rw [wrapSvcState_eq_ret (fun _ _ => rfl), applySyscall_eq_syscallRetState hpc, List.append_nil]
    exact hEintr hbud sve' hvl
  · rw [wrapSvcState_eq_ret (fun _ _ => rfl), applySyscall_eq_syscallRetState hpc, List.append_nil]
    exact hEof sve' hvl

/-- Relational pipe `write(1, buf, count)`: splits into demonic `-EINTR` (when `0 < s.dev.eintrBudget`)
    vs any partial `1 ≤ k ≤ min count MAX_RW_COUNT` appending `readBytes buf k` to `stdout`. -/
theorem step_srv_write_pipe {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect} {idx : Nat} {desc : AsmCore.FdEntry}
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem s.cpu.mem s.cpu.pc = some (.system false 0#16))
    (hnr : s.cpu.readReg64 Reg.x8 = SYS_WRITE)
    (hfd : s.cpu.readReg64 Reg.x0 = 1#64)
    (hfds : s.cpu.os.fs.fds 1#64 = some desc)
    (hkind : desc.kind = .stdio) (hcanWr : desc.accMode.canWrite = true)
    (hopen : s.cpu.os.fs.isStdioClosed 1#64 = false)
    (hva : (s.cpu.readReg64 Reg.x1).toNat + (s.cpu.readReg64 Reg.x2).toNat ≤ USER_VA_LIMIT)
    (hpos : 0 < min (s.cpu.readReg64 Reg.x2).toNat MAX_RW_COUNT)
    (hrd : s.cpu.mem.canRead (s.cpu.readReg64 Reg.x1) (min (s.cpu.readReg64 Reg.x2).toNat MAX_RW_COUNT) = true)
    (hEintr : 0 < s.dev.eintrBudget → ∀ sve', sve'.vlLen = s.cpu.sve.vlLen →
      VaneServerStepReachesTrace target done
        ⟨syscallRetState s.cpu s.cpu.mem s.cpu.os (-EINTR) sve' (pcAt (idx + 1)), s.dev.consumeEintr⟩ tr)
    (hWrite : ∀ k, 1 ≤ k → k ≤ min (s.cpu.readReg64 Reg.x2).toNat MAX_RW_COUNT →
      ∀ sve', sve'.vlLen = s.cpu.sve.vlLen →
      let events := TraceEvent.ofBytes .stdout (s.cpu.mem.readBytes (s.cpu.readReg64 Reg.x1) k)
      VaneServerStepReachesTrace target done
        ⟨syscallRetState s.cpu s.cpu.mem (s.cpu.os.appendTrace events) (BitVec.ofNat 64 k) sve' (pcAt (idx + 1)), s.dev⟩ tr) :
    VaneServerStepReachesTrace target done s tr := by
  let count' := min (s.cpu.readReg64 Reg.x2).toNat MAX_RW_COUNT
  have hrel_iff : ∀ sRaw effs, vaneServerSvcRel target s sRaw effs ↔
      effs = [] ∧
      ((0 < s.dev.eintrBudget ∧
        sRaw = { cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal s.cpu.mem s.cpu.os (-EINTR)),
                 dev := s.dev.consumeEintr }) ∨
       (∃ k, 1 ≤ k ∧ k ≤ count' ∧
        let events := TraceEvent.ofBytes .stdout (s.cpu.mem.readBytes (s.cpu.readReg64 Reg.x1) k)
        sRaw = { cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal s.cpu.mem (s.cpu.os.appendTrace events) (BitVec.ofNat 64 k)),
                 dev := s.dev })) := by
    intro sRaw effs
    unfold vaneServerSvcRel evalPipeWriteRel
    simp only [hnr, show (SYS_WRITE == SYS_OPENAT) = false by decide,
      show (SYS_WRITE == SYS_IOCTL) = false by decide,
      show (SYS_WRITE == SYS_CLOSE) = false by decide,
      show (SYS_WRITE == SYS_READ) = false by decide,
      beq_self_eq_true, hfd, show ((1#64 : BitVec 64).truncate 32 == 1#32) = true by decide,
      hfds, hkind, hcanWr, hopen, hva, hrd, show (FdKind.stdio == FdKind.stdio) = true from rfl,
      show (min (s.cpu.readReg64 Reg.x2).toNat MAX_RW_COUNT == 0) = false by simp; omega,
      Bool.not_false, Bool.true_and, Bool.false_eq_true, decide_true, ↓reduceIte]
    exact ⟨fun ⟨h, rfl⟩ => ⟨rfl, h⟩, fun ⟨rfl, h⟩ => ⟨h, rfl⟩⟩
  apply srv_reaches_svc hrun hfetch ⟨_, [], (hrel_iff _ _).mpr ⟨rfl, Or.inr ⟨1, by omega, by omega, rfl⟩⟩⟩
  intro sRaw sve' effs hrel hvl
  rcases (hrel_iff sRaw effs).mp hrel with ⟨rfl, ⟨hbud, rfl⟩ | ⟨k, hk1, hk2, rfl⟩⟩
  · rw [wrapSvcState_eq_ret (fun _ _ => rfl), applySyscall_eq_syscallRetState hpc, List.append_nil]
    exact hEintr hbud sve' hvl
  · rw [wrapSvcState_eq_ret (fun _ _ => rfl), applySyscall_eq_syscallRetState hpc, List.append_nil]
    exact hWrite k hk1 hk2 sve' hvl

end Vane.Proofs.Elf.ServerSyscalls
