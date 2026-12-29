module

public import Arm64.Trusted.Syscalls.Fs.Select
public import Vane.Spec.Drivers.AneH17Types
public import Vane.Spec.MachineMicroOp

@[expose] public section

/-!
# Linux 7.3 `accel/ane` H16/H17 Syscall & `ioctl` Semantics (`Vane.Spec.Drivers.AneH17`)

Definitions-only specification (zero theorems, zero proof tactics) of the Linux 7.3
`/dev/accel/accel0` (`accel/ane` ABI v3) syscall and `ioctl` transitions matching
`internal/ane/ane.go` and `internal/ane/external.go`:

1. `openat("/dev/accel/accel0")` (`execOpenatAneServer`, with `deviceFault` support) and
   `close(fd)` (`execCloseAne`, `execCloseDmabuf`, `execCloseSyncFence`).
2. Target-aware `ioctl(fd, IOCTL_ANE_H16_LOAD_EXT, argPtr)` (`execIoctlH16LoadExtFor`),
   `ioctl(fd, IOCTL_ANE_H16_SURFACE_CREATE, argPtr)` (`execIoctlH16SurfaceCreate`),
   synchronous `ioctl(fd, IOCTL_ANE_H16_EXEC, argPtr)` (`execIoctlH16ExecRel`),
   asynchronous fenced `ioctl(fd, IOCTL_ANE_H16_EXEC_SYNC, argPtr)` (`execIoctlH16ExecSyncRel`),
   and server `ioctl` dispatcher (`execIoctlAneServerRel`), connecting hardware execution directly
   to `Vane.Spec.ConcurrentMachine.ConcTrace` and `Vane.Spec.MachineMicroOp.runProgramConcurrent`.
3. `ppoll` fence/stdin waiting with `-EINTR` (`execPpollSyncRel`) and 16 KiB shared `mmap`/`munmap`
   (`execMmapSharedRel`, `execMunmapAnon`, `execMunmapShared`).

## Scope & Hardware Notes
- **Target-Aware H16 vs. H17 Multi-Program Semantics**: `execIoctlH16LoadExtFor target` checks
  `info.target == target` and enforces H16's 1-program-per-boot hardware constraint
  (`uapi/drm/ane_accel.h:410-413`) via `loadsTotal == 0`, while H17 permits multiple loaded stages.
- **Fail-Closed Convention**: Following `AsmCore`'s syscall modeling discipline, valid-on-Linux
  unmodeled ioctl commands, open flags, load/exec flags, mapped/leased dmabuf closes, and
  multi-bank counts (`2..8`) fail closed with `.Exception` (trap) rather than returning synthetic
  errnos that could contradict real Linux 7.3 behavior.
-/

namespace Vane.Spec.Drivers.AneH17

open Arm64
open Vane.TaskStream
open Vane.Hwx
open Vane.Verify
open Vane.Sections
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp

-- ============================================================================
-- 1. Open & Close Syscall Transitions
-- ============================================================================

/-- Server-mode `openat(dfd, "/dev/accel/accel0", flags, mode)` transition:
    - Returns `-err` whenever `dev.ane.deviceFault = some err` (modeling missing, busy, or faulted
      accelerator nodes).
    - Otherwise accepts `O_RDWR` with optional `O_CLOEXEC`, allocates the lowest unused fd `≥ 3`
      with `FdKind.custom ANE_FD_TAG`, and initializes its `dev.ane` slot to `some none`.
    - Fails closed (`.Exception`) on unmodeled `openat` flag combinations outside
      `{O_RDWR, O_RDWR | O_CLOEXEC}`. -/
def execOpenatAneServer (s : State) (dev : VaneDeviceState) :
    State × VaneDeviceState × List AneEffect :=
  match dev.ane.deviceFault with
  | some err =>
    (applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-err)), dev, [])
  | none =>
    let flags := (arm64Args s).a2.truncate 32
    let allowedMask : BitVec 32 := 3#32 ||| AsmCore.O_CLOEXEC_W32
    if (flags &&& ~~~allowedMask) != 0#32 || (flags &&& 3#32) != O_RDWR_W32 then
      (applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled openat flags for /dev/accel/accel0"), dev, [])
    else if s.os.fs.hasClosedFreeStdioSlot then
      (applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled openat with closed stdio fd slot"), dev, [])
    else
      match s.os.fs.allocFd with
      | none =>
        (applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EMFILE)), dev, [])
      | some fd =>
        let hasCloexec := (flags &&& AsmCore.O_CLOEXEC_W32) != 0#32
        let entry : AsmCore.FdEntry := {
          path    := ANE_DEV_PATH
          accMode := .rdwr
          append  := false
          cloexec := hasCloexec
          offset  := 0
          kind    := .custom ANE_FD_TAG
        }
        let fs'  := s.os.fs.setFd fd (some entry)
        let dev' := dev.setAne (dev.ane.setSlot fd (some none))
        (applySyscallResult s (AsmCore.SyscallResult.retVal s.mem (s.os.setFs fs') fd), dev', [.aneOpen fd])

/-- Pure `close(fd)` transition on an open `FdKind.custom ANE_FD_TAG` descriptor:
    releases the ANE slot in `dev.ane` and removes `fd` from `s.os.fs`. -/
def execCloseAne (s : State) (dev : VaneDeviceState) (fd : BitVec 64) :
    State × VaneDeviceState × List AneEffect :=
  let fs'  := s.os.fs.setFd fd none
  let dev' := dev.setAne (dev.ane.setSlot fd none)
  (applySyscallResult s (AsmCore.SyscallResult.retVal s.mem (s.os.setFs fs') 0#64), dev', [.aneClose fd])

/-- Pure `close(fd)` transition on an open `FdKind.custom ANE_DMABUF_TAG` descriptor:
    fails closed if an in-flight ANE job still holds a DMA lease or if the dma-buf still has an
    active CPU `mmap` (preventing unmapped-via-anon accounting drift); otherwise frees `dmabufs fd`. -/
def execCloseDmabuf (s : State) (dev : VaneDeviceState) (fd : BitVec 64) :
    State × VaneDeviceState × List AneEffect :=
  match dev.ane.dmabufs fd with
  | some db =>
    if db.leasedBy.isSome then
      (applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled close of leased ANE dmabuf"), dev, [])
    else if db.mappedBase.isSome then
      (applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled close of mapped ANE dmabuf"), dev, [])
    else
      let fs'  := s.os.fs.setFd fd none
      let dev' := dev.setAne (dev.ane.setDmabuf fd none)
      (applySyscallResult s (AsmCore.SyscallResult.retVal s.mem (s.os.setFs fs') 0#64), dev', [])
  | none =>
    let fs' := s.os.fs.setFd fd none
    (applySyscallResult s (AsmCore.SyscallResult.retVal s.mem (s.os.setFs fs') 0#64), dev, [])

/-- Pure `close(fd)` transition on an open `FdKind.custom SYNC_FILE_TAG` descriptor:
    fails closed if the fence has not yet signaled (avoiding unmodeled dangling DMA leases);
    otherwise removes `fd` from `fences` and `s.os.fs`. -/
def execCloseSyncFence (s : State) (dev : VaneDeviceState) (fd : BitVec 64) :
    State × VaneDeviceState × List AneEffect :=
  match dev.ane.fences fd with
  | some fence =>
    if !fence.signaled then
      (applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled close of unsignaled sync_file fence"), dev, [])
    else
      let fs'  := s.os.fs.setFd fd none
      let dev' := dev.setAne (dev.ane.setFence fd none)
      (applySyscallResult s (AsmCore.SyscallResult.retVal s.mem (s.os.setFs fs') 0#64), dev', [])
  | none =>
    let fs' := s.os.fs.setFd fd none
    (applySyscallResult s (AsmCore.SyscallResult.retVal s.mem (s.os.setFs fs') 0#64), dev, [])

-- ============================================================================
-- 2. `ioctl` Program Load, Surface Creation, Synchronous & Async Fenced Exec
-- ============================================================================

/-- Target-aware `ioctl(fd, IOCTL_ANE_H16_LOAD_EXT, argPtr)` transition matching Linux 7.3
    `drivers/accel/ane/ane_h16_accel.c:596-642`:
    1. Enforces `info.target == target` (rejecting mismatched H16/H17 binaries with `-EINVAL`).
    2. Enforces H16's 1-program-per-boot hardware constraint (`target == .h16 → loadsTotal == 0`,
       else `-EBUSY`).
    3. Accepts all subsets of `LOAD_FLAG_SURFACES ||| LOAD_FLAG_EXTERNAL_SURFACES`:
       - `LOAD_FLAG_SURFACES` gates `ANE_MAX_SURFACES_ALL` (`16`) and multi-output support
         (without it, enforces `≤ 4` surfaces and single output).
       - `LOAD_FLAG_EXTERNAL_SURFACES` gates external dma-buf import from `externalSurfacesPtr`. -/
def execIoctlH16LoadExtFor (target : Target) (s : State) (dev : VaneDeviceState)
    (fd argPtr : BitVec 64) : State × VaneDeviceState × List AneEffect :=
  match dev.ane.slots fd with
  | none =>
    (applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EBADF)), dev, [])
  | some (some _) =>
    (applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EBUSY)), dev, [])
  | some none =>
    if target == .h16 && dev.ane.loadsTotal > 0 then
      (applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EBUSY)), dev, [])
    else if !userRangeOk argPtr H16_LOAD_EXT_ARGS_SIZE ||
            !s.mem.canRead argPtr H16_LOAD_EXT_ARGS_SIZE ||
            !s.mem.canWrite argPtr H16_LOAD_EXT_ARGS_SIZE then
      (applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os EFAULT_RET), dev, [])
    else
      let args := readH16LoadExtArgs s.mem argPtr
      let hwxSz := args.hwxSize.toNat
      let secsBytes := 4 * H16_SECTION_SIZE
      let hasSurfacesFlag := (args.flags &&& LOAD_FLAG_SURFACES) != 0#32
      let hasExternalFlag := (args.flags &&& LOAD_FLAG_EXTERNAL_SURFACES) != 0#32
      if (args.flags &&& ~~~LOAD_FLAGS_KNOWN_MASK) != 0#32 then
        (applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EINVAL)), dev, [])
      else if args.reserved != [0#8, 0#8, 0#8] || args.externalPad != 0#32 then
        (applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EINVAL)), dev, [])
      else if !hasExternalFlag &&
              (args.externalSurfacesPtr != 0#64 || args.externalSurfaceCount != 0#32) then
        (applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EINVAL)), dev, [])
      else if args.bankCount.toNat > ANE_MAX_BANKS then
        (applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EINVAL)), dev, [])
      else if args.bankCount.toNat > 1 then
        (applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled H16_LOAD_EXT multi-bank bankCount"), dev, [])
      else if args.sectionCount != SECTIONS_COUNT ||
              hwxSz == 0 || hwxSz > maxFileSize then
        (applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EINVAL)), dev, [])
      else if !userRangeOk args.hwxPtr hwxSz || !s.mem.canRead args.hwxPtr hwxSz ||
              !userRangeOk args.sectionsPtr secsBytes || !s.mem.canRead args.sectionsPtr secsBytes then
        (applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os EFAULT_RET), dev, [])
      else
        let secDescs := readH16Sections s.mem args.sectionsPtr 4
        match readLoadSections s.mem secDescs with
        | .efault =>
          (applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os EFAULT_RET), dev, [])
        | .einval =>
          (applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EINVAL)), dev, [])
        | .ok secs =>
          let hwxBytes := bytesToByteArray (s.mem.readBytes args.hwxPtr hwxSz)
          match validateHwx hwxBytes with
          | .error _ =>
            (applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EINVAL)), dev, [])
          | .ok info =>
            let maxSurfs := if hasSurfacesFlag then ANE_MAX_SURFACES_ALL else ANE_MAX_SURFACES
            let outCount := info.surfaces.toList.foldl (fun n sf => if sf.direction == .output then n + 1 else n) 0
            let outOk := if hasSurfacesFlag then 1 ≤ outCount else outCount == 1
            if info.target != target || info.surfaces.size < 2 || info.surfaces.size > maxSurfs || !outOk then
              (applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EINVAL)), dev, [])
            else
              match verifyHwxTasksWithFootprints hwxBytes info true,
                    validateSectionsWithInfo info secs with
              | .ok (summary, fps), .ok () =>
                if !hasExternalFlag then
                  let prog : AneLoadedProg := {
                    hwx      := hwxBytes
                    info     := info
                    summary  := summary
                    fps      := fps
                    sections := secs
                  }
                  let mem' := writeH16LoadExtSurfaceInfo s.mem argPtr info.surfaces
                  let dev' := dev.setAne (dev.ane.withLoadedProg fd prog)
                  (applySyscallResult s (AsmCore.SyscallResult.retVal mem' s.os 0#64), dev', [.aneLoad fd hwxBytes])
                else
                  let surfCount := info.surfaces.size
                  let fdsBytes := surfCount * 4
                  if args.externalSurfaceCount.toNat != surfCount then
                    (applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EINVAL)), dev, [])
                  else if !userRangeOk args.externalSurfacesPtr fdsBytes ||
                          !s.mem.canRead args.externalSurfacesPtr fdsBytes then
                    (applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os EFAULT_RET), dev, [])
                  else
                    let rawFds := readU32List s.mem args.externalSurfacesPtr surfCount
                    match checkExternalSurfacesAux s.os.fs dev.ane (info.surfaces.toList.zip rawFds) [] [] with
                    | .eacces =>
                      (applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EACCES)), dev, [])
                    | .ebusy =>
                      (applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EBUSY)), dev, [])
                    | .einval =>
                      (applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EINVAL)), dev, [])
                    | .ok boundFds =>
                      let prog : AneLoadedProg := {
                        hwx              := hwxBytes
                        info             := info
                        summary          := summary
                        fps              := fps
                        sections         := secs
                        externalSurfaces := boundFds
                      }
                      let mem' := writeH16LoadExtSurfaceInfo s.mem argPtr info.surfaces
                      let dev' := dev.setAne (dev.ane.withLoadedProg fd prog)
                      (applySyscallResult s (AsmCore.SyscallResult.retVal mem' s.os 0#64), dev', [.aneLoad fd hwxBytes])
              | _, _ =>
                (applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EINVAL)), dev, [])

/-- Pure `ioctl(fd, IOCTL_ANE_H16_SURFACE_CREATE, argPtr)` transition allocating a 16 KiB-aligned
    session-scoped ANE dma-buf descriptor (`ANE_DMABUF_TAG`). -/
def execIoctlH16SurfaceCreate (s : State) (dev : VaneDeviceState) (fd argPtr : BitVec 64) :
    State × VaneDeviceState × List AneEffect :=
  match dev.ane.slots fd with
  | none =>
    (applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EBADF)), dev, [])
  | some _ =>
    if !userRangeOk argPtr H16_SURFACE_CREATE_ARGS_SIZE ||
       !s.mem.canRead argPtr H16_SURFACE_CREATE_ARGS_SIZE ||
       !s.mem.canWrite argPtr H16_SURFACE_CREATE_ARGS_SIZE then
      (applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os EFAULT_RET), dev, [])
    else
      let args := readH16SurfaceCreateArgs s.mem argPtr
      let reqSz := args.size.toNat
      if reqSz == 0 || reqSz > maxSegmentVmSize ||
         (args.flags &&& ~~~SURFACE_FLAGS_KNOWN_MASK) != 0#32 then
        (applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EINVAL)), dev, [])
      else if s.os.fs.hasClosedFreeStdioSlot then
        (applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled surface_create with closed stdio fd slot"), dev, [])
      else
        match s.os.fs.allocFd with
        | none =>
          (applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EMFILE)), dev, [])
        | some dmabufFd =>
          let allocSize := alignUp16K reqSz
          let writable := (args.flags &&& SURFACE_FLAG_RDWR) != 0#32
          let hasCloexec := (args.flags &&& SURFACE_FLAG_CLOEXEC) != 0#32
          let entry : AsmCore.FdEntry := {
            path    := ""
            accMode := if writable then .rdwr else .rdonly
            append  := false
            cloexec := hasCloexec
            offset  := 0
            kind    := .custom ANE_DMABUF_TAG
          }
          let db : AneDmabuf := {
            size       := allocSize
            writable   := writable
            bytes      := List.replicate allocSize 0#8
            mappedBase := none
            mappedLen  := 0
            mappedPerm := none
            leasedBy   := none
          }
          let args' : H16SurfaceCreateArgs := {
            size  := BitVec.ofNat 64 allocSize
            flags := args.flags
            fd    := dmabufFd.truncate 32
          }
          let mem' := writeH16SurfaceCreateArgs s.mem argPtr args'
          let fs'  := s.os.fs.setFd dmabufFd (some entry)
          let dev' := dev.setAne (dev.ane.setDmabuf dmabufFd (some db))
          (applySyscallResult s (AsmCore.SyscallResult.retVal mem' (s.os.setFs fs') 0#64),
            dev', [.aneSurfaceCreate dmabufFd allocSize])

/-- Relational `ioctl(fd, IOCTL_ANE_H16_EXEC, argPtr)` transition on an open ANE descriptor `fd`:
    - Reads `H16ExecArgs` + `H16Buffer[count]` and validates surface count, spans, and memory
      permissions.
    - Reads input FP16 surfaces from `s.mem`.
    - Nondeterministically executes the loaded HWX program along ANY complete concurrent hardware
      micro-op trace `(tr, stEnd)` permitted by `ConcTrace prog.fps initConcState tr stEnd` with
      `allDone prog.fps.size stEnd` via `runProgramConcurrent`.
    - On `.ok outSurfs`, writes the output FP16 bytes into `s.mem` and returns `0`; on hardware
      execution error, fails closed with `.Exception`. -/
def execIoctlH16ExecRel (s : State) (dev : VaneDeviceState) (fd argPtr : BitVec 64)
    (s' : State) (dev' : VaneDeviceState) (effs : List AneEffect) : Prop :=
  match dev.ane.slots fd with
  | none =>
    s' = applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EBADF)) ∧
    dev' = dev ∧ effs = []
  | some none =>
    s' = applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EINVAL)) ∧
    dev' = dev ∧ effs = []
  | some (some prog) =>
    if !userRangeOk argPtr H16_EXEC_ARGS_SIZE || !s.mem.canRead argPtr H16_EXEC_ARGS_SIZE then
      s' = applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os EFAULT_RET) ∧
      dev' = dev ∧ effs = []
    else
      let execArgs := readH16ExecArgs s.mem argPtr
      let surfCount := prog.info.surfaces.size
      let bufsBytes := surfCount * H16_BUFFER_SIZE
      if (execArgs.flags &&& ~~~EXEC_FLAG_IN_PLACE) != 0#32 then
        s' = applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EINVAL)) ∧
        dev' = dev ∧ effs = []
      else if execArgs.flags == EXEC_FLAG_IN_PLACE then
        s' = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled H16_EXEC in-place flag") ∧
        dev' = dev ∧ effs = []
      else if execArgs.count.toNat != surfCount then
        s' = applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EINVAL)) ∧
        dev' = dev ∧ effs = []
      else if !userRangeOk execArgs.buffersPtr bufsBytes ||
              !s.mem.canRead execArgs.buffersPtr bufsBytes then
        s' = applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os EFAULT_RET) ∧
        dev' = dev ∧ effs = []
      else
        let bufs := readH16Buffers s.mem execArgs.buffersPtr surfCount
        let pairs := prog.info.surfaces.toList.zip bufs
        match checkExecBuffers s.mem pairs with
        | .efault =>
          s' = applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os EFAULT_RET) ∧
          dev' = dev ∧ effs = []
        | .einval =>
          s' = applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EINVAL)) ∧
          dev' = dev ∧ effs = []
        | .ok =>
          match readExecInputSurfaces s.mem pairs with
          | .error _ =>
            s' = applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EINVAL)) ∧
            dev' = dev ∧ effs = []
          | .ok inList =>
            let inSurfs := inList.toArray
            dev' = dev ∧ effs = [.aneExec fd inSurfs] ∧
            ∃ (tr : List MicroOp) (stEnd : ConcState),
              ConcTrace prog.fps initConcState tr stEnd ∧
              allDone prog.fps.size stEnd ∧
              match runProgramConcurrent prog.hwx prog.info inSurfs tr with
              | .ok outSurfs =>
                match writeExecOutputSurfaces s.mem pairs outSurfs.toList with
                | some mem' =>
                  s' = applySyscallResult s (AsmCore.SyscallResult.retVal mem' s.os 0#64)
                | none =>
                  s' = s.setStatus (.Exception "ane h16_exec output surface size mismatch")
              | .error msg =>
                s' = s.setStatus (.Exception s!"ane h16_exec hardware fault: {msg}")

/-- Relational `ioctl(fd, IOCTL_ANE_H16_EXEC_SYNC, argPtr)` transition supporting both
    synchronous in-place execution and asynchronous fenced execution (`EXEC_SYNC_OUT_FENCE`) with
    disjoint dma-buf lease enforcement (`Perm.protNone` on leased mapped surfaces while in flight,
    enabling depth-1 overlap across disjoint slots) and demonic `ConcTrace` hardware schedules.
    Matches Linux 7.3 `drivers/accel/ane/ane_h16_accel.c:2429`: only `in_fence_fd == -1`
    (`0xffffffff#32`) means no input fence; any other invalid/negative `in_fence_fd` returns
    `-EINVAL`. -/
def execIoctlH16ExecSyncRel (s : State) (dev : VaneDeviceState) (fd argPtr : BitVec 64)
    (s' : State) (dev' : VaneDeviceState) (effs : List AneEffect) : Prop :=
  match dev.ane.slots fd with
  | none =>
    s' = applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EBADF)) ∧
    dev' = dev ∧ effs = []
  | some none =>
    s' = applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EINVAL)) ∧
    dev' = dev ∧ effs = []
  | some (some prog) =>
    if !userRangeOk argPtr H16_EXEC_SYNC_ARGS_SIZE ||
       !s.mem.canRead argPtr H16_EXEC_SYNC_ARGS_SIZE ||
       !s.mem.canWrite argPtr H16_EXEC_SYNC_ARGS_SIZE then
      s' = applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os EFAULT_RET) ∧
      dev' = dev ∧ effs = []
    else
      let args := readH16ExecSyncArgs s.mem argPtr
      let surfCount := prog.info.surfaces.size
      if (args.flags &&& ~~~EXEC_SYNC_FLAGS_KNOWN_MASK) != 0#32 ||
         args.reserved != List.replicate 7 0#8 ||
         args.count.toNat != surfCount then
        s' = applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EINVAL)) ∧
        dev' = dev ∧ effs = []
      else if args.bankIdx != 0#8 then
        s' = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled H16_EXEC_SYNC non-zero bankIdx") ∧
        dev' = dev ∧ effs = []
      else if (args.flags &&& EXEC_FLAG_IN_PLACE) == 0#32 || args.buffersPtr != 0#64 then
        s' = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled H16_EXEC_SYNC copy mode") ∧
        dev' = dev ∧ effs = []
      else
        match extractAllBoundDmabufs prog.externalSurfaces with
        | none =>
          s' = applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EINVAL)) ∧
          dev' = dev ∧ effs = []
        | some boundFds =>
          if boundFds.length != surfCount then
            s' = applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EINVAL)) ∧
            dev' = dev ∧ effs = []
          else
            let preState : Except (BitVec 64) (Memory × AneDeviceState) :=
              if args.inFenceFd == 0xffffffff#32 then
                .ok (s.mem, dev.ane)
              else if args.inFenceFd.slt 0#32 then
                .error (-EINVAL)
              else
                let inFd := args.inFenceFd.zeroExtend 64
                match completeSyncFence s.mem dev.ane inFd with
                | none => .error (-EINVAL)
                | some (m0, a0) => .ok (m0, a0)
            match preState with
            | .error errRet =>
              s' = applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os errRet) ∧
              dev' = dev ∧ effs = []
            | .ok (mem0, ane0) =>
              let pairs := prog.info.surfaces.toList.zip boundFds
              match checkSyncDmabufs mem0 ane0 pairs with
              | .ebadf =>
                s' = applySyscallResult s (AsmCore.SyscallResult.retVal mem0 s.os (-EBADF)) ∧
                dev' = dev.setAne ane0 ∧ effs = []
              | .ebusy =>
                s' = applySyscallResult s (AsmCore.SyscallResult.retVal mem0 s.os (-EBUSY)) ∧
                dev' = dev.setAne ane0 ∧ effs = []
              | .einval =>
                s' = applySyscallResult s (AsmCore.SyscallResult.retVal mem0 s.os (-EINVAL)) ∧
                dev' = dev.setAne ane0 ∧ effs = []
              | .efault =>
                s' = applySyscallResult s (AsmCore.SyscallResult.retVal mem0 s.os EFAULT_RET) ∧
                dev' = dev.setAne ane0 ∧ effs = []
              | .ok =>
                match readSyncInputSurfaces mem0 ane0 pairs with
                | .error _ =>
                  s' = applySyscallResult s (AsmCore.SyscallResult.retVal mem0 s.os (-EINVAL)) ∧
                  dev' = dev.setAne ane0 ∧ effs = []
                | .ok inList =>
                  let inSurfs := inList.toArray
                  let wantOutFence := (args.flags &&& EXEC_SYNC_OUT_FENCE) != 0#32
                  if !wantOutFence then
                    effs = [.aneExecSync fd inSurfs none] ∧
                    ∃ (tr : List MicroOp) (stEnd : ConcState),
                      ConcTrace prog.fps initConcState tr stEnd ∧
                      allDone prog.fps.size stEnd ∧
                      match runProgramConcurrent prog.hwx prog.info inSurfs tr with
                      | .ok outSurfs =>
                        match pairSyncOutputBytes pairs outSurfs.toList with
                        | none =>
                          s' = s.setStatus (.Exception "ane h16_exec_sync output surface size mismatch") ∧
                          dev' = dev.setAne ane0
                        | some outPairs =>
                          match commitDmabufOutputs mem0 ane0 outPairs with
                          | some (mem1, ane1) =>
                            let mem2 := mem1.write32 (argPtr + 0x14#64) 0xffffffff#32
                            s' = applySyscallResult s (AsmCore.SyscallResult.retVal mem2 s.os 0#64) ∧
                            dev' = dev.setAne ane1
                          | none =>
                            s' = s.setStatus (.Exception "ane h16_exec_sync output commit fault") ∧
                            dev' = dev.setAne ane0
                      | .error msg =>
                        s' = s.setStatus (.Exception s!"ane h16_exec_sync hardware fault: {msg}") ∧
                        dev' = dev.setAne ane0
                  else if s.os.fs.hasClosedFreeStdioSlot then
                    s' = applySyscallResult s (AsmCore.SyscallResult.trap mem0 s.os "unmodeled H16_EXEC_SYNC with closed stdio fd slot") ∧
                    dev' = dev.setAne ane0 ∧ effs = []
                  else
                    let memRevoked := revokeDmabufMaps mem0 ane0 boundFds
                    if !memRevoked.canWrite (argPtr + 0x14#64) 4 then
                      s' = applySyscallResult s (AsmCore.SyscallResult.trap mem0 s.os "H16_EXEC_SYNC argPtr overlaps leased dmabuf") ∧
                      dev' = dev.setAne ane0 ∧ effs = []
                    else
                      match s.os.fs.allocFd with
                      | none =>
                        s' = applySyscallResult s (AsmCore.SyscallResult.retVal mem0 s.os (-EMFILE)) ∧
                        dev' = dev.setAne ane0 ∧ effs = []
                      | some outFd =>
                        effs = [.aneExecSync fd inSurfs (some outFd)] ∧
                        ∃ (tr : List MicroOp) (stEnd : ConcState),
                          ConcTrace prog.fps initConcState tr stEnd ∧
                          allDone prog.fps.size stEnd ∧
                          match runProgramConcurrent prog.hwx prog.info inSurfs tr with
                          | .ok outSurfs =>
                            match pairSyncOutputBytes pairs outSurfs.toList with
                            | some outPairs =>
                              let jobId := ane0.nextJobId
                              let leasedAne := setDmabufLeases ane0 boundFds (some jobId)
                              let fenceEntry : AsmCore.FdEntry := {
                                path    := ""
                                accMode := .rdonly
                                append  := false
                                cloexec := true
                                offset  := 0
                                kind    := .custom SYNC_FILE_TAG
                              }
                              let fs' := s.os.fs.setFd outFd (some fenceEntry)
                              let mem1 := memRevoked.write32 (argPtr + 0x14#64) (outFd.truncate 32)
                              let fence : AneSyncFence := {
                                jobId          := jobId
                                aneFd          := fd
                                leasedDmabufs  := boundFds
                                pendingOutputs := outPairs
                                signaled       := false
                              }
                              let ane2 := { leasedAne.setFence outFd (some fence) with nextJobId := jobId + 1 }
                              s' = applySyscallResult s (AsmCore.SyscallResult.retVal mem1 (s.os.setFs fs') 0#64) ∧
                              dev' = dev.setAne ane2
                            | none =>
                              s' = s.setStatus (.Exception "ane h16_exec_sync output surface size mismatch") ∧
                              dev' = dev.setAne ane0
                          | .error msg =>
                            s' = s.setStatus (.Exception s!"ane h16_exec_sync hardware fault: {msg}") ∧
                            dev' = dev.setAne ane0

-- ============================================================================
-- 3. `ppoll`, Shared `mmap`/`munmap`, and Server `ioctl` Dispatcher
-- ============================================================================

/-- Relational `ppoll(ufds, nfds, tsp, sigmask, sigsetsize)` (`SYS_PPOLL = 73`) matching Linux 7.3
    `drivers/dma-buf/sync_file.c:210`:
    - Demonic `-EINTR` (`-4#64`) return whenever `dev.eintrBudget > 0` (consuming 1 budget unit),
    - Blocking wait (`tsp = NULL`, `nfds = 1`, `events = POLLIN`) on a `SYNC_FILE_TAG` out-fence:
      restores leased dma-buf CPU permissions, commits pending DMA outputs, releases dma-buf
      leases, writes `POLLIN` to `revents`, returns `1`, and emits `.aneFenceWait`,
    - Blocking wait (`tsp = NULL`, `nfds = 1`, `events = POLLIN`) on `stdin` (`fd = 0`): reports
      `POLLIN` when unread bytes remain or `POLLHUP` at EOF,
    - Fails closed on non-null timeout for blocking `events = POLLIN` waits and on negative `fd`
      with infinite timeout (`tsp = NULL`),
    - Standard `AsmCore.execPpoll` non-blocking descriptor-validity probes (`events = 0`) otherwise. -/
def execPpollSyncRel (s : State) (dev : VaneDeviceState)
    (s' : State) (dev' : VaneDeviceState) (effs : List AneEffect) : Prop :=
  let args       := arm64Args s
  let ufds       := args.a0
  let nfds       := (args.a1.truncate 32).toNat
  let tsp        := args.a2
  let sigmask    := args.a3
  let sigsetsize := args.a4
  if sigmask != 0#64 && sigsetsize != 8#64 then
    s' = applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EINVAL)) ∧
    dev' = dev ∧ effs = []
  else if sigmask != 0#64 then
    s' = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll (non-null sigmask)") ∧
    dev' = dev ∧ effs = []
  else if nfds > AsmCore.FsState.maxOpenFds then
    s' = applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EINVAL)) ∧
    dev' = dev ∧ effs = []
  else if nfds == 1 && tsp == 0#64 then
    if !userRangeOk ufds 8 || !s.mem.canRead ufds 8 || !s.mem.canWrite (ufds + 6#64) 2 then
      s' = applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os EFAULT_RET) ∧
      dev' = dev ∧ effs = []
    else
      let rawFd := s.mem.read32 ufds
      let events := s.mem.read16 (ufds + 4#64)
      if rawFd.slt 0#32 then
        s' = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll negative fd with null timeout") ∧
        dev' = dev ∧ effs = []
      else if events == POLLIN then
        let pfd := rawFd.zeroExtend 64
        let eintrBranch : Prop :=
          0 < dev.eintrBudget ∧
          s' = applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EINTR)) ∧
          dev' = dev.consumeEintr ∧ effs = []
        let readyBranch : Prop :=
          match s.os.fs.fds pfd with
          | none =>
            let m1 := s.mem.write16 (ufds + 6#64) AsmCore.POLLNVAL
            s' = applySyscallResult s (AsmCore.SyscallResult.retVal m1 s.os 1#64) ∧
            dev' = dev ∧ effs = []
          | some desc =>
            if desc.kind == .custom SYNC_FILE_TAG then
              match completeSyncFence s.mem dev.ane pfd with
              | none =>
                s' = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "ppoll sync_file commit fault") ∧
                dev' = dev ∧ effs = []
              | some (m1, ane1) =>
                let m2 := m1.write16 (ufds + 6#64) POLLIN
                s' = applySyscallResult s (AsmCore.SyscallResult.retVal m2 s.os 1#64) ∧
                dev' = dev.setAne ane1 ∧ effs = [.aneFenceWait pfd]
            else if pfd == 0#64 && desc.kind == .stdio then
              let rev := if s.os.fs.unreadStdin.isEmpty then POLLHUP else POLLIN
              let m1 := s.mem.write16 (ufds + 6#64) rev
              s' = applySyscallResult s (AsmCore.SyscallResult.retVal m1 s.os 1#64) ∧
              dev' = dev ∧ effs = []
            else
              s' = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll fd kind") ∧
              dev' = dev ∧ effs = []
        eintrBranch ∨ readyBranch
      else
        s' = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll (null timeout)") ∧
        dev' = dev ∧ effs = []
  else
    s' = execPpoll s ∧ dev' = dev ∧ effs = []

/-- Relational `mmap(addr, len, prot, flags, fd, offset)` (`SYS_MMAP = 222`) handling:
    - `MAP_SHARED` (`offset = 0`) on:
      - `SHM_SLOT_TAG` (`fd 3`, strictly `PROT_READ | PROT_WRITE`, non-frozen `Perm.rw`),
      - `ANE_DMABUF_TAG` (strictly `PROT_READ | PROT_WRITE` on writable dma-bufs, non-frozen
        `Perm.rw`; `-EACCES` on read-only dma-bufs, fail-closed on `PROT_READ`-only),
      - `WEIGHTS_FD_TAG` (`fd 4`, strictly `PROT_READ`, permanently frozen `Perm.ro`; `-EACCES` on
        `PROT_WRITE`),
    - Anonymous private `MAP_PRIVATE | MAP_ANONYMOUS` (`PROT_READ | PROT_WRITE`, `offset = 0`)
      with `RLIMIT_AS`, `RLIMIT_DATA`, and `physMemAvail` accounting at 16 KiB granularity. -/
def execMmapSharedRel (s : State) (dev : VaneDeviceState)
    (s' : State) (dev' : VaneDeviceState) (effs : List AneEffect) : Prop :=
  let args   := arm64Args s
  let len    := args.a1.toNat
  let prot   := args.a2
  let flags  := args.a3
  let rawFd  := args.a4.truncate 32
  let offset := args.a5
  if flags == MAP_SHARED then
    effs = [] ∧
    if offset != 0#64 then
      s' = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled MAP_SHARED non-zero offset") ∧
      dev' = dev
    else if len == 0 then
      s' = applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EINVAL)) ∧
      dev' = dev
    else if rawFd.slt 0#32 then
      s' = applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EBADF)) ∧
      dev' = dev
    else
      let fd := rawFd.zeroExtend 64
      match s.os.fs.fds fd with
      | none =>
        s' = applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EBADF)) ∧
        dev' = dev
      | some desc =>
        let size := alignUp16K len
        if desc.kind == .custom SHM_SLOT_TAG then
          match dev.ane.shm with
          | some shm =>
            if shm.fd != fd || shm.mappedBase.isSome then
              s' = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled duplicate SHM_SLOT mmap") ∧
              dev' = dev
            else if prot != PROT_RW then
              s' = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled SHM_SLOT mmap prot (requires PROT_READ|PROT_WRITE)") ∧
              dev' = dev
            else if size > shm.totalSize then
              s' = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled SHM_SLOT mmap exceeding backing size") ∧
              dev' = dev
            else
              (∃ base, ValidMmapAddr16K s.mem base size ∧
                let mem' := mapBytesWithPerm s.mem base size Perm.rw shm.bytes
                let shm' := { shm with mappedBase := some base, mappedLen := size }
                s' = applySyscallResult s (AsmCore.SyscallResult.retVal mem' s.os base) ∧
                dev' = dev.setAne (dev.ane.setShm (some shm'))) ∨
              ((¬ ∃ base, ValidMmapAddr16K s.mem base size) ∧
                s' = applySyscallResult s (AsmCore.SyscallResult.oom s.mem s.os) ∧
                dev' = dev)
          | none =>
            s' = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "SHM_SLOT fd missing backing state") ∧
            dev' = dev
        else if desc.kind == .custom WEIGHTS_FD_TAG then
          match dev.ane.weights with
          | some wt =>
            if wt.fd != fd || wt.mappedBase.isSome then
              s' = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled duplicate WEIGHTS_FD mmap") ∧
              dev' = dev
            else if (prot &&& PROT_WRITE) != 0#64 then
              s' = applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EACCES)) ∧
              dev' = dev
            else if prot != PROT_READ then
              s' = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled WEIGHTS_FD mmap prot") ∧
              dev' = dev
            else if size > alignUp16K wt.size then
              s' = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled WEIGHTS_FD mmap exceeding backing size") ∧
              dev' = dev
            else
              (∃ base, ValidMmapAddr16K s.mem base size ∧
                let mem' := mapBytesWithPerm s.mem base size Perm.ro wt.bytes
                let wt'  := { wt with mappedBase := some base, mappedLen := size }
                s' = applySyscallResult s (AsmCore.SyscallResult.retVal mem' s.os base) ∧
                dev' = dev.setAne (dev.ane.setWeights (some wt'))) ∨
              ((¬ ∃ base, ValidMmapAddr16K s.mem base size) ∧
                s' = applySyscallResult s (AsmCore.SyscallResult.oom s.mem s.os) ∧
                dev' = dev)
          | none =>
            s' = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "WEIGHTS_FD missing backing state") ∧
            dev' = dev
        else if desc.kind == .custom ANE_DMABUF_TAG then
          match dev.ane.dmabufs fd with
          | some db =>
            if db.mappedBase.isSome then
              s' = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled duplicate ANE dmabuf mmap") ∧
              dev' = dev
            else if db.leasedBy.isSome then
              s' = applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EBUSY)) ∧
              dev' = dev
            else if prot != PROT_RW then
              s' = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled ANE dmabuf mmap prot (requires PROT_READ|PROT_WRITE)") ∧
              dev' = dev
            else if !db.writable then
              s' = applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EACCES)) ∧
              dev' = dev
            else if size > db.size then
              s' = applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EINVAL)) ∧
              dev' = dev
            else
              (∃ base, ValidMmapAddr16K s.mem base size ∧
                let mem' := mapBytesWithPerm s.mem base size Perm.rw db.bytes
                let db'  := { db with mappedBase := some base, mappedLen := size, mappedPerm := some Perm.rw }
                s' = applySyscallResult s (AsmCore.SyscallResult.retVal mem' s.os base) ∧
                dev' = dev.setAne (dev.ane.setDmabuf fd (some db'))) ∨
              ((¬ ∃ base, ValidMmapAddr16K s.mem base size) ∧
                s' = applySyscallResult s (AsmCore.SyscallResult.oom s.mem s.os) ∧
                dev' = dev)
          | none =>
            s' = applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EBADF)) ∧
            dev' = dev
        else
          s' = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled MAP_SHARED fd kind") ∧
          dev' = dev
  else if flags == MAP_PRIVATE_ANONYMOUS && offset == 0#64 && prot == PROT_RW then
    effs = [] ∧ dev' = dev ∧
    if len == 0 then
      s' = applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EINVAL))
    else
      let size := alignUp16K len
      if s.os.rlimitAsExceeded size || s.os.rlimitDataExceeded size then
        s' = applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-ENOMEM))
      else if !decide (size ≤ s.os.physMemAvail) then
        s' = applySyscallResult s (AsmCore.SyscallResult.oom s.mem s.os)
      else
        (∃ base, ValidMmapAddr16K s.mem base size ∧
          let mem' := s.mem.mapZero base size
          let os'  := ((s.os.setPhysMemAvail (s.os.physMemAvail - size)).setVmAccounting
            (s.os.totalVm + size) (s.os.dataVm + size)).clearStackRange base size
          s' = applySyscallResult s (AsmCore.SyscallResult.retVal mem' os' base)) ∨
        ((¬ ∃ base, ValidMmapAddr16K s.mem base size) ∧
          s' = applySyscallResult s (AsmCore.SyscallResult.oom s.mem s.os))
  else
    s' = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled mmap flags/prot") ∧
    dev' = dev ∧ effs = []

/-- Fallback `munmap(addr, len)` for anonymous non-frozen mappings (16 KiB-aligned) with
    `physMemAvail`, `totalVm`, `dataVm`, and `isStackByte` accounting. -/
def execMunmapAnon (s : State) (addr : BitVec 64) (len : Nat) : State :=
  let size := alignUp16K len
  if addr.toNat % ANE_PAGE_SIZE_16K != 0 || len == 0 || !decide (addr.toNat + size ≤ USER_VA_LIMIT) then
    applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EINVAL))
  else if !s.mem.allPerm (fun p => !p.frozen) addr size then
    applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "munmap on frozen memory")
  else
    let unmappedTotal := s.mem.countPerm (·.mapped) addr size
    let unmappedData  := s.mem.countDataRw s.os.isStackByte addr size
    let reclaimed     := s.mem.countRw addr size
    let os' := ((s.os.setPhysMemAvail (s.os.physMemAvail + reclaimed)).setVmAccounting
      (s.os.totalVm - unmappedTotal) (s.os.dataVm - unmappedData)).clearStackRange addr size
    applySyscallResult s (AsmCore.SyscallResult.retVal (unmapRangeNonFrozen s.mem addr size) os' 0#64)

/-- Pure `munmap(addr, len)` (`SYS_MUNMAP = 215`) handling `SHM_SLOT`, `WEIGHTS_FD`, and
    `ANE_DMABUF` shared mappings:
    - Fails closed on any overlap with `WEIGHTS_FD` (`Perm.ro` permanently mapped weights),
    - Allows exact full unmap of unleased `SHM_SLOT` / `ANE_DMABUF` mappings (syncing bytes back
      into backing storage), failing closed on partial/overlapping or leased unmaps,
    - Delegates disjoint ranges to `execMunmapAnon`. -/
def execMunmapShared (s : State) (dev : VaneDeviceState) :
    State × VaneDeviceState × List AneEffect :=
  let args := arm64Args s
  let addr := Arm64.untaggedAddr args.a0
  let len  := args.a1.toNat
  let size := alignUp16K len
  if addr.toNat % ANE_PAGE_SIZE_16K != 0 || len == 0 || !decide (addr.toNat + size ≤ USER_VA_LIMIT) then
    (applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EINVAL)), dev, [])
  else
    let weightsOverlap : Bool :=
      match dev.ane.weights with
      | some wt =>
        match wt.mappedBase with
        | some wBase => rangesOverlap addr.toNat size wBase.toNat wt.mappedLen
        | none => false
      | none => false
    if weightsOverlap then
      (applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "munmap on WEIGHTS_FD not supported"), dev, [])
    else
      let shmOverlap : Option (ShmSlotState × BitVec 64) :=
        match dev.ane.shm with
        | some shm =>
          match shm.mappedBase with
          | some sBase =>
            if rangesOverlap addr.toNat size sBase.toNat shm.mappedLen then some (shm, sBase) else none
          | none => none
        | none => none
      match shmOverlap with
      | some (shm, sBase) =>
        if addr != sBase || size != shm.mappedLen then
          (applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled partial or overlapping SHM_SLOT munmap"), dev, [])
        else if !s.mem.allPerm (fun p => !p.frozen) addr shm.mappedLen then
          (applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "munmap on frozen memory"), dev, [])
        else
          let synced := if s.mem.canRead addr shm.mappedLen then s.mem.readBytes addr shm.mappedLen else shm.bytes
          let mem' := unmapRangeNonFrozen s.mem addr shm.mappedLen
          let shm' := { shm with bytes := overwriteDmabufPrefix shm.bytes synced, mappedBase := none, mappedLen := 0 }
          (applySyscallResult s (AsmCore.SyscallResult.retVal mem' s.os 0#64),
            dev.setAne (dev.ane.setShm (some shm')), [])
      | none =>
        match findOverlappingDmabuf dev.ane addr size with
        | some (dmabufFd, db) =>
          if db.leasedBy.isSome then
            (applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled munmap of leased ANE dmabuf"), dev, [])
          else if db.mappedBase != some addr || size != db.mappedLen then
            (applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled partial or overlapping ANE dmabuf munmap"), dev, [])
          else if !s.mem.allPerm (fun p => !p.frozen) addr db.mappedLen then
            (applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "munmap on frozen memory"), dev, [])
          else
            let synced := if s.mem.canRead addr db.mappedLen then s.mem.readBytes addr db.mappedLen else db.bytes
            let mem' := unmapRangeNonFrozen s.mem addr db.mappedLen
            let db'  := { db with bytes := overwriteDmabufPrefix db.bytes synced, mappedBase := none, mappedLen := 0, mappedPerm := none }
            (applySyscallResult s (AsmCore.SyscallResult.retVal mem' s.os 0#64),
              dev.setAne (dev.ane.setDmabuf dmabufFd (some db')), [])
        | none =>
          (execMunmapAnon s addr len, dev, [])

/-- Target-aware server `ioctl(fd, cmd, arg)` dispatcher for open `ANE_FD_TAG` descriptors
    supporting `{IOCTL_ANE_H16_LOAD_EXT, IOCTL_ANE_H16_EXEC, IOCTL_ANE_H16_SURFACE_CREATE,
    IOCTL_ANE_H16_EXEC_SYNC}` and failing closed on all other ioctl commands. -/
def execIoctlAneServerRel (target : Target) (s : State) (dev : VaneDeviceState) (fd : BitVec 64)
    (s' : State) (dev' : VaneDeviceState) (effs : List AneEffect) : Prop :=
  let args := arm64Args s
  let cmd := args.a1.truncate 32
  let argPtr := args.a2
  if cmd == IOCTL_ANE_H16_LOAD_EXT then
    let (cpu', d', evs) := execIoctlH16LoadExtFor target s dev fd argPtr
    s' = cpu' ∧ dev' = d' ∧ effs = evs
  else if cmd == IOCTL_ANE_H16_EXEC then
    execIoctlH16ExecRel s dev fd argPtr s' dev' effs
  else if cmd == IOCTL_ANE_H16_SURFACE_CREATE then
    let (cpu', d', evs) := execIoctlH16SurfaceCreate s dev fd argPtr
    s' = cpu' ∧ dev' = d' ∧ effs = evs
  else if cmd == IOCTL_ANE_H16_EXEC_SYNC then
    execIoctlH16ExecSyncRel s dev fd argPtr s' dev' effs
  else
    s' = applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled ioctl cmd on /dev/accel/accel0") ∧
    dev' = dev ∧ effs = []

end Vane.Spec.Drivers.AneH17
