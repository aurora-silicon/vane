module

public import AsmCore.Process.Machine
public import Arm64.Trusted.Process.Loader
public import Arm64.Trusted.Process.Assumptions
public import Vane.Spec.Drivers.AneH17

@[expose] public section

/-!
# Vane Linux 7.3 AArch64 + Accelerator Server Process Machine (`Vane.Spec.VaneMachine`)

Definitions-only specification (zero theorems, zero proof tactics) instantiating
`AsmCore.Process.Machine` for persistent static `aarch64-linux` ELF64 accelerator servers driving
Linux 7.3 syscalls and Vane's Apple Silicon accelerator drivers:

1. `VaneState := { cpu : Arm64.State, dev : VaneDeviceState }`.
2. Relational partial pipe `read`/`write` + `-EINTR` semantics (`evalPipeReadRel`,
   `evalPipeWriteRel`) on `fd ∈ {0, 1}`, and target-indexed `vaneServerMachine (target : Target)`
   wiring target-aware `H16_LOAD_EXT`, `H16_SURFACE_CREATE`, `H16_EXEC`, `H16_EXEC_SYNC`,
   `SYS_MMAP`, `SYS_MUNMAP`, `SYS_PPOLL`, `SYS_CLOSE`, and relational partial
   `SYS_READ`/`SYS_WRITE`.
3. Trace-accounting helpers (`accelExecCount`, `aneOpenCount`, `aneLoadCount`, `aneExecCount`,
   `aneCloseCount`, `stdoutBytesOfTrace`, `stderrBytesOfTrace`, `stdoutDelta`, `stderrDelta`,
   `allAneFdsClosed`) and flat little-endian FP16 surface byte codecs (`surfaceToBytes`,
   `surfacesToBytes`, `bytesToSurface`).
-/

namespace Vane.Spec.VaneMachine

open Arm64
open Vane.TaskStream
open Vane.Spec.Drivers.AneH17

-- ============================================================================
-- 1. Combined CPU + Device State, Observable Effects, & Trace Accounting
-- ============================================================================

/-- Complete Vane user-space process state: AArch64 CPU + Linux OS state paired with extensible
    accelerator device state (ANE backend alongside future GPU device state). -/
structure VaneState where
  cpu : Arm64.State
  dev : VaneDeviceState

/-- Observable driver effect trace entry for `vaneServerMachine`. -/
inductive VaneEffect where
  | ane (ev : AneEffect)

/-- Count how many hardware accelerator execution dispatches occurred in a `VaneEffect` trace
    (counting both synchronous `aneExec` and fenced/in-place `aneExecSync`, and extensible to
    future GPU submit events so top-level soundness specs stay stable across ANE, GPU, and hybrid
    ELFs). -/
def accelExecCount : List VaneEffect → Nat
  | [] => 0
  | .ane (.aneExec _ _) :: rest => 1 + accelExecCount rest
  | .ane (.aneExecSync _ _ _) :: rest => 1 + accelExecCount rest
  | _ :: rest => accelExecCount rest

/-- Count how many `/dev/accel/accel0` opens occurred in a `VaneEffect` trace. -/
def aneOpenCount : List VaneEffect → Nat
  | [] => 0
  | .ane (.aneOpen _) :: rest => 1 + aneOpenCount rest
  | _ :: rest => aneOpenCount rest

/-- Count how many `H16_LOAD_EXT` program loads occurred in a `VaneEffect` trace. -/
def aneLoadCount : List VaneEffect → Nat
  | [] => 0
  | .ane (.aneLoad _ _) :: rest => 1 + aneLoadCount rest
  | _ :: rest => aneLoadCount rest

/-- Count how many ANE executions (`aneExec` or `aneExecSync`) occurred in a `VaneEffect` trace. -/
def aneExecCount : List VaneEffect → Nat
  | [] => 0
  | .ane (.aneExec _ _) :: rest => 1 + aneExecCount rest
  | .ane (.aneExecSync _ _ _) :: rest => 1 + aneExecCount rest
  | _ :: rest => aneExecCount rest

/-- Count how many `/dev/accel/accel0` closes occurred in a `VaneEffect` trace. -/
def aneCloseCount : List VaneEffect → Nat
  | [] => 0
  | .ane (.aneClose _) :: rest => 1 + aneCloseCount rest
  | _ :: rest => aneCloseCount rest

/-- Extract all `stdout` (`fd = 1`) bytes from a `List AsmCore.TraceEvent`, in order. -/
def stdoutBytesOfTrace (tr : List AsmCore.TraceEvent) : List (BitVec 8) :=
  tr.filterMap fun
    | .writeByte .stdout b => some b
    | _ => none

/-- Extract all `stderr` (`fd = 2`) bytes from a `List AsmCore.TraceEvent`, in order. -/
def stderrBytesOfTrace (tr : List AsmCore.TraceEvent) : List (BitVec 8) :=
  tr.filterMap fun
    | .writeByte .stderr b => some b
    | _ => none

/-- Exact `stdout` bytes emitted between OS states `before` and `after`. -/
def stdoutDelta (before after : AsmCore.LinuxOsState) : List (BitVec 8) :=
  stdoutBytesOfTrace (after.trace.drop before.trace.length)

/-- Exact `stderr` bytes emitted between OS states `before` and `after`. -/
def stderrDelta (before after : AsmCore.LinuxOsState) : List (BitVec 8) :=
  stderrBytesOfTrace (after.trace.drop before.trace.length)

/-- Every ANE device handle, session dma-buf, and `sync_file` fence has been closed. -/
def allAneFdsClosed (ane : AneDeviceState) : Prop :=
  ∀ fd, ane.slots fd = none ∧ ane.dmabufs fd = none ∧ ane.fences fd = none

-- ============================================================================
-- 2. Custom Descriptor Predicates & Relational Partial Pipe I/O + `-EINTR`
-- ============================================================================

/-- Bare AArch64 `CpuProgram` used exclusively to fetch instructions and step non-`SVC #0`
    instructions identically to `Arm64.Step`. -/
def baseCpuProgram : Arm64.Program := {}

/-- Check whether `fd` in `os.fs` is an open `FdKind.custom ANE_FD_TAG` descriptor. -/
def isAneFd (os : AsmCore.LinuxOsState) (fd : BitVec 64) : Bool :=
  match os.fs.fds fd with
  | some desc => desc.kind == .custom ANE_FD_TAG
  | none => false

/-- Check whether `fd` in `os.fs` is an open `FdKind.custom ANE_DMABUF_TAG` descriptor. -/
def isDmabufFd (os : AsmCore.LinuxOsState) (fd : BitVec 64) : Bool :=
  match os.fs.fds fd with
  | some desc => desc.kind == .custom ANE_DMABUF_TAG
  | none => false

/-- Check whether `fd` in `os.fs` is an open `FdKind.custom SYNC_FILE_TAG` descriptor. -/
def isSyncFenceFd (os : AsmCore.LinuxOsState) (fd : BitVec 64) : Bool :=
  match os.fs.fds fd with
  | some desc => desc.kind == .custom SYNC_FILE_TAG
  | none => false

/-- Check whether `fd` in `os.fs` is an open `FdKind.custom SHM_SLOT_TAG` descriptor. -/
def isShmSlotFd (os : AsmCore.LinuxOsState) (fd : BitVec 64) : Bool :=
  match os.fs.fds fd with
  | some desc => desc.kind == .custom SHM_SLOT_TAG
  | none => false

/-- Check whether `fd` in `os.fs` is an open `FdKind.custom WEIGHTS_FD_TAG` descriptor. -/
def isWeightsFd (os : AsmCore.LinuxOsState) (fd : BitVec 64) : Bool :=
  match os.fs.fds fd with
  | some desc => desc.kind == .custom WEIGHTS_FD_TAG
  | none => false

/-- Find the next non-empty interactive arrival chunk in `stdinQueue`, skipping empty chunks. -/
def nextNonEmptyChunk : List (List (BitVec 8)) → Option (List (BitVec 8) × List (List (BitVec 8)))
  | [] => none
  | [] :: rest => nextNonEmptyChunk rest
  | (b :: bs) :: rest => some (b :: bs, rest)

/-- Relational `read(fd, buf, count)` on pipe `stdin` (`fd = 0`) modeling Linux short reads
    (returning any `1 ≤ k ≤ min count avail`) and `-EINTR` (`-4#64`) interruptions bounded by
    `s.dev.eintrBudget`. Non-`stdin` descriptors and invalid calls delegate to `execRead`. -/
def evalPipeReadRel (s sRaw : VaneState) : Prop :=
  let rawFd := (s.cpu.readReg64 Reg.x0).truncate 32
  let buf   := s.cpu.readReg64 Reg.x1
  let count := s.cpu.readReg64 Reg.x2
  if rawFd == 0#32 then
    match s.cpu.os.fs.fds 0#64 with
    | some desc =>
      if desc.kind == .stdio && desc.accMode.canRead &&
         decide (buf.toNat + count.toNat ≤ USER_VA_LIMIT) then
        let count' := min count.toNat MAX_RW_COUNT
        if count' == 0 then
          sRaw = { cpu := execRead s.cpu, dev := s.dev }
        else
          let pos := s.cpu.os.fs.stdinPos
          let avail := s.cpu.os.fs.stdin.drop pos
          let eintrBranch : Prop :=
            0 < s.dev.eintrBudget ∧
            sRaw = { cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal s.cpu.mem s.cpu.os (-EINTR)),
                     dev := s.dev.consumeEintr }
          let deliver (availBytes baseStdin : List (BitVec 8)) (baseQueue : List (List (BitVec 8))) : Prop :=
            ∃ k : Nat, 1 ≤ k ∧ k ≤ min count' availBytes.length ∧
              let chunk := availBytes.take k
              if s.cpu.mem.canWrite buf k then
                let mem1 := s.cpu.mem.writeBytes buf chunk
                let newPos := pos + k
                let fs1 := { s.cpu.os.fs with stdin := baseStdin, stdinQueue := baseQueue, stdinPos := newPos }
                let fs2 := fs1.setFd 0#64 (some { desc with offset := newPos })
                let os1 := (s.cpu.os.setFs fs2).appendTrace (AsmCore.TraceEvent.ofStdinBytes chunk)
                sRaw = { cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal mem1 os1 (BitVec.ofNat 64 k)),
                         dev := s.dev }
              else if !s.cpu.mem.canWrite buf 1 then
                sRaw = { cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal s.cpu.mem s.cpu.os EFAULT_RET),
                         dev := s.dev }
              else
                sRaw = { cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.trap s.cpu.mem s.cpu.os "unmodeled partial-fault short read"),
                         dev := s.dev }
          if !avail.isEmpty then
            eintrBranch ∨ deliver avail s.cpu.os.fs.stdin s.cpu.os.fs.stdinQueue
          else
            match nextNonEmptyChunk s.cpu.os.fs.stdinQueue with
            | some (nextChunk, rest) =>
              eintrBranch ∨ deliver nextChunk (s.cpu.os.fs.stdin ++ nextChunk) rest
            | none =>
              let eofBranch : Prop :=
                if s.cpu.mem.canWrite buf 0 then
                  sRaw = { cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal s.cpu.mem s.cpu.os 0#64),
                           dev := s.dev }
                else
                  sRaw = { cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal s.cpu.mem s.cpu.os EFAULT_RET),
                           dev := s.dev }
              eintrBranch ∨ eofBranch
      else
        sRaw = { cpu := execRead s.cpu, dev := s.dev }
    | none =>
      sRaw = { cpu := execRead s.cpu, dev := s.dev }
  else
    sRaw = { cpu := execRead s.cpu, dev := s.dev }

/-- Relational `write(fd, buf, count)` on pipe `stdout` (`fd = 1`) modeling Linux short writes
    (returning any `1 ≤ k ≤ min count MAX_RW_COUNT`) and `-EINTR` (`-4#64`) interruptions bounded
    by `s.dev.eintrBudget`. Non-`stdout` descriptors and invalid/faulting buffers delegate to
    `execWrite`. -/
def evalPipeWriteRel (s sRaw : VaneState) : Prop :=
  let rawFd := (s.cpu.readReg64 Reg.x0).truncate 32
  let buf   := s.cpu.readReg64 Reg.x1
  let count := s.cpu.readReg64 Reg.x2
  if rawFd == 1#32 then
    match s.cpu.os.fs.fds 1#64 with
    | some desc =>
      if desc.kind == .stdio && desc.accMode.canWrite && !s.cpu.os.fs.isStdioClosed 1#64 &&
         decide (buf.toNat + count.toNat ≤ USER_VA_LIMIT) then
        let count' := min count.toNat MAX_RW_COUNT
        if count' == 0 then
          sRaw = { cpu := execWrite s.cpu, dev := s.dev }
        else if s.cpu.mem.canRead buf count' then
          let eintrBranch : Prop :=
            0 < s.dev.eintrBudget ∧
            sRaw = { cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal s.cpu.mem s.cpu.os (-EINTR)),
                     dev := s.dev.consumeEintr }
          let writeBranch : Prop :=
            ∃ k : Nat, 1 ≤ k ∧ k ≤ count' ∧
              let events := AsmCore.TraceEvent.ofBytes .stdout (s.cpu.mem.readBytes buf k)
              sRaw = { cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal s.cpu.mem (s.cpu.os.appendTrace events) (BitVec.ofNat 64 k)),
                       dev := s.dev }
          eintrBranch ∨ writeBranch
        else
          sRaw = { cpu := execWrite s.cpu, dev := s.dev }
      else
        sRaw = { cpu := execWrite s.cpu, dev := s.dev }
    | none =>
      sRaw = { cpu := execWrite s.cpu, dev := s.dev }
  else
    sRaw = { cpu := execWrite s.cpu, dev := s.dev }

-- ============================================================================
-- 3. Target-Indexed Server Small-Step Semantics & `vaneServerMachine`
-- ============================================================================

/-- Target-indexed Linux 7.3 + Vane server supervisor-call (`SVC #0`) transition relation wiring
    `openat("/dev/accel/accel0")` (with `deviceFault`), target-aware `H16_LOAD_EXT`,
    `H16_SURFACE_CREATE`, `H16_EXEC`, `H16_EXEC_SYNC`, `SYS_MMAP`, `SYS_MUNMAP`, `SYS_PPOLL`,
    `SYS_CLOSE`, relational partial `SYS_READ`/`SYS_WRITE`, and `SYS_EXIT`/`SYS_EXIT_GROUP`. -/
def vaneServerSvcRel (target : Target) (s sRaw : VaneState) (effs : List VaneEffect) : Prop :=
  let nr := s.cpu.readReg64 Reg.x8
  if nr == SYS_OPENAT then
    let fname := s.cpu.readReg64 Reg.x1
    match readCString s.cpu.mem fname with
    | .ok path =>
      if path == ANE_DEV_PATH then
        let (cpu', dev', aneEffs) := execOpenatAneServer s.cpu s.dev
        sRaw = { cpu := cpu', dev := dev' } ∧ effs = aneEffs.map VaneEffect.ane
      else
        sRaw = { cpu := s.cpu.setStatus (.Exception "unmodeled openat path"), dev := s.dev } ∧
        effs = []
    | .errno err =>
      sRaw = { cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal s.cpu.mem s.cpu.os (-err)),
               dev := s.dev } ∧
      effs = []
    | .trap msg =>
      sRaw = { cpu := s.cpu.setStatus (.Exception msg), dev := s.dev } ∧
      effs = []
  else if nr == SYS_IOCTL then
    let rawFd := (s.cpu.readReg64 Reg.x0).truncate 32
    if rawFd.slt 0#32 then
      sRaw = { cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal s.cpu.mem s.cpu.os (-EBADF)),
               dev := s.dev } ∧
      effs = []
    else
      let fd := rawFd.zeroExtend 64
      if isAneFd s.cpu.os fd then
        ∃ aneEffs,
          execIoctlAneServerRel target s.cpu s.dev fd sRaw.cpu sRaw.dev aneEffs ∧
          effs = aneEffs.map VaneEffect.ane
      else
        match s.cpu.os.fs.fds fd with
        | none =>
          if fd < 3#64 && !s.cpu.os.fs.isStdioClosed fd then
            sRaw = { cpu := s.cpu.setStatus (.Exception "unmodeled stdio fd"), dev := s.dev } ∧
            effs = []
          else
            sRaw = { cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal s.cpu.mem s.cpu.os (-EBADF)),
                     dev := s.dev } ∧
            effs = []
        | some _ =>
          sRaw = { cpu := s.cpu.setStatus (.Exception "unmodeled ioctl on non-ANE fd"),
                   dev := s.dev } ∧
          effs = []
  else if nr == SYS_CLOSE then
    let rawFd := (s.cpu.readReg64 Reg.x0).truncate 32
    if !rawFd.slt 0#32 then
      let fd := rawFd.zeroExtend 64
      if isAneFd s.cpu.os fd then
        let (cpu', dev', aneEffs) := execCloseAne s.cpu s.dev fd
        sRaw = { cpu := cpu', dev := dev' } ∧ effs = aneEffs.map VaneEffect.ane
      else if isDmabufFd s.cpu.os fd then
        let (cpu', dev', aneEffs) := execCloseDmabuf s.cpu s.dev fd
        sRaw = { cpu := cpu', dev := dev' } ∧ effs = aneEffs.map VaneEffect.ane
      else if isSyncFenceFd s.cpu.os fd then
        let (cpu', dev', aneEffs) := execCloseSyncFence s.cpu s.dev fd
        sRaw = { cpu := cpu', dev := dev' } ∧ effs = aneEffs.map VaneEffect.ane
      else if isShmSlotFd s.cpu.os fd || isWeightsFd s.cpu.os fd then
        let fs' := s.cpu.os.fs.setFd fd none
        sRaw = { cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal s.cpu.mem (s.cpu.os.setFs fs') 0#64),
                 dev := s.dev } ∧
        effs = []
      else
        sRaw = { cpu := execClose s.cpu, dev := s.dev } ∧ effs = []
    else
      sRaw = { cpu := execClose s.cpu, dev := s.dev } ∧ effs = []
  else if nr == SYS_READ then
    evalPipeReadRel s sRaw ∧ effs = []
  else if nr == SYS_WRITE then
    evalPipeWriteRel s sRaw ∧ effs = []
  else if nr == SYS_MMAP then
    ∃ aneEffs,
      execMmapSharedRel s.cpu s.dev sRaw.cpu sRaw.dev aneEffs ∧
      effs = aneEffs.map VaneEffect.ane
  else if nr == SYS_MUNMAP then
    let (cpu', dev', aneEffs) := execMunmapShared s.cpu s.dev
    sRaw = { cpu := cpu', dev := dev' } ∧ effs = aneEffs.map VaneEffect.ane
  else if nr == SYS_PPOLL then
    ∃ aneEffs,
      execPpollSyncRel s.cpu s.dev sRaw.cpu sRaw.dev aneEffs ∧
      effs = aneEffs.map VaneEffect.ane
  else if nr == SYS_EXIT || nr == SYS_EXIT_GROUP then
    sRaw = { cpu := execExit s.cpu, dev := s.dev } ∧ effs = []
  else
    sRaw = { cpu := s.cpu.setStatus (.Exception "unmodeled syscall (svc)"), dev := s.dev } ∧
    effs = []

/-- Wrapped server supervisor-call transition preserving frozen memory, `tpidrEl0`, and
    `sve.vlLen` while nondeterministically havocing SVE syscall-clobbered registers. -/
def evalVaneServerSvcRel (target : Target) (s s' : VaneState) (effs : List VaneEffect) : Prop :=
  ∃ sRaw sve',
    vaneServerSvcRel target s sRaw effs ∧
    sve'.vlLen = s.cpu.sve.vlLen ∧
    s' = { cpu := { wrapSvcState s.cpu sRaw.cpu with sve := sve' }, dev := sRaw.dev }

/-- Single-step traced operational semantics for `vaneServerMachine target`. -/
inductive VaneServerStepEff (target : Target) : VaneState → VaneState → List VaneEffect → Prop where
  | exec_cpu {s : VaneState} {inst : Instr} {cpu' : Arm64.State}
      (h_run : s.cpu.status = .Running)
      (h_fetch : baseCpuProgram.fetchMem s.cpu.mem s.cpu.pc = some inst)
      (h_not_svc : inst ≠ .system false 0#16)
      (h_step : Arm64.Step baseCpuProgram s.cpu cpu') :
      VaneServerStepEff target s { cpu := cpu', dev := s.dev } []
  | exec_svc {s s' : VaneState} {effs : List VaneEffect}
      (h_run : s.cpu.status = .Running)
      (h_fetch : baseCpuProgram.fetchMem s.cpu.mem s.cpu.pc = some (.system false 0#16))
      (h_svc : evalVaneServerSvcRel target s s' effs) :
      VaneServerStepEff target s s' effs
  | halt_unmapped {s : VaneState}
      (h_run : s.cpu.status = .Running)
      (h_fetch : baseCpuProgram.fetchMem s.cpu.mem s.cpu.pc = none) :
      VaneServerStepEff target s { cpu := { s.cpu with status := .Halted }, dev := s.dev } []

/-- Untraced single-step transition relation of `vaneServerMachine target`. -/
def VaneServerStep (target : Target) (s s' : VaneState) : Prop :=
  ∃ effs, VaneServerStepEff target s s' effs

/-- Reflexive-transitive closure of `VaneServerStep target`. -/
inductive VaneServerSteps (target : Target) : VaneState → VaneState → Prop where
  | refl (s : VaneState) : VaneServerSteps target s s
  | step {s1 s2 s3 : VaneState}
      (h1 : VaneServerStep target s1 s2) (h2 : VaneServerSteps target s2 s3) :
      VaneServerSteps target s1 s3

/-- Inductive demonic reachability (`AF done`) over `VaneServerStep target`. -/
inductive VaneServerStepReaches (target : Target) (done : VaneState → Prop) : VaneState → Prop where
  | here {s : VaneState} (hdone : done s) :
      VaneServerStepReaches target done s
  | step {s : VaneState}
      (hrun : s.cpu.status = .Running)
      (hprog : ∃ s', VaneServerStep target s s')
      (hnext : ∀ s', VaneServerStep target s s' → VaneServerStepReaches target done s') :
      VaneServerStepReaches target done s

/-- Reflexive-transitive closure of `VaneServerStepEff target` accumulating emitted effects. -/
inductive VaneServerStepsTrace (target : Target) :
    VaneState → VaneState → List VaneEffect → Prop where
  | refl (s : VaneState) : VaneServerStepsTrace target s s []
  | step {s1 s2 s3 : VaneState} {e1 tr : List VaneEffect}
      (h1 : VaneServerStepEff target s1 s2 e1) (h2 : VaneServerStepsTrace target s2 s3 tr) :
      VaneServerStepsTrace target s1 s3 (e1 ++ tr)

/-- Inductive demonic reachability (`AF done`) over `VaneServerStepEff target` accumulating the
    emitted `VaneEffect` trace prefix (`tr ++ effs` at each step). -/
inductive VaneServerStepReachesTrace (target : Target)
    (done : VaneState → List VaneEffect → Prop) :
    VaneState → List VaneEffect → Prop where
  | here {s : VaneState} {tr : List VaneEffect} (hdone : done s tr) :
      VaneServerStepReachesTrace target done s tr
  | step {s : VaneState} {tr : List VaneEffect}
      (hrun : s.cpu.status = .Running)
      (hprog : ∃ s' effs, VaneServerStepEff target s s' effs)
      (hnext : ∀ s' effs, VaneServerStepEff target s s' effs →
        VaneServerStepReachesTrace target done s' (tr ++ effs)) :
      VaneServerStepReachesTrace target done s tr

/-- Server startup environment configuration attached at `execve(2)` time: optional inherited
    `SHM_SLOT` descriptor (`fd 3`), optional inherited read-only external weights descriptor
    (`fd 4`), optional `/dev/accel/accel0` fault errno, and finite `-EINTR` budget. -/
structure VaneServerInit where
  shm         : Option ShmSlotState := none
  weights     : Option ExternalWeightsState := none
  deviceFault : Option (BitVec 64) := none
  eintrBudget : Nat := 0

/-- Load a parsed static AArch64 `ElfImage` with Linux `inputs` and inherited server handles
    `srvInit` into an initial `VaneState`. -/
def initVaneServerState (img : AsmCore.Process.ElfImage)
    (inputs : AsmCore.Process.ProcessInputs) (srvInit : VaneServerInit := {}) :
    Except String VaneState := do
  let cpu0 ← Arm64.Process.ElfImage.loadState img inputs
  let fs1 ←
    match srvInit.shm with
    | none => pure cpu0.os.fs
    | some shm =>
      if shm.fd.toNat < 3 || shm.fd.toNat ≥ AsmCore.FsState.maxOpenFds ||
         cpu0.os.fs.fds shm.fd != none then
        .error "initVaneServerState: invalid or occupied SHM_SLOT fd"
      else
        let entry : AsmCore.FdEntry := {
          path    := ""
          accMode := .rdwr
          append  := false
          cloexec := false
          offset  := 0
          kind    := .custom SHM_SLOT_TAG
        }
        pure (cpu0.os.fs.setFd shm.fd (some entry))
  let fs2 ←
    match srvInit.weights with
    | none => pure fs1
    | some wt =>
      if wt.fd.toNat < 3 || wt.fd.toNat ≥ AsmCore.FsState.maxOpenFds ||
         fs1.fds wt.fd != none then
        .error "initVaneServerState: invalid or occupied WEIGHTS_FD fd"
      else
        let entry : AsmCore.FdEntry := {
          path    := ""
          accMode := .rdonly
          append  := false
          cloexec := false
          offset  := 0
          kind    := .custom WEIGHTS_FD_TAG
        }
        pure (fs1.setFd wt.fd (some entry))
  let ane0 : AneDeviceState := {
    AneDeviceState.empty with
    shm         := srvInit.shm
    weights     := srvInit.weights
    deviceFault := srvInit.deviceFault
  }
  pure {
    cpu := { cpu0 with os := cpu0.os.setFs fs2 }
    dev := { ane := ane0, eintrBudget := srvInit.eintrBudget }
  }

/-- Target-indexed Linux 7.3 AArch64 + Vane persistent server instantiation of
    `AsmCore.Process.Machine`. -/
def vaneServerMachine (target : Target) : AsmCore.Process.Machine where
  State            := VaneState
  Program          := Unit
  defaultProg      := ()
  Step             := fun _ => VaneServerStep target
  Steps            := fun _ => VaneServerSteps target
  StepReaches      := fun _ => VaneServerStepReaches target
  Effect           := VaneEffect
  StepsTrace       := fun _ => VaneServerStepsTrace target
  StepReachesTrace := fun _ => VaneServerStepReachesTrace target
  statusOf         := fun s => s.cpu.status
  osOf             := fun s => s.cpu.os
  parseElf         := Arm64.Process.ElfImage.parse
  loadState        := fun img inputs => initVaneServerState img inputs {}
  inputsValid      := Arm64.Process.ProcessInputs.Valid

-- ============================================================================
-- 4. Flat Little-Endian FP16 Surface Byte Codecs
-- ============================================================================

/-- Encode one FP16 `Machine.Surface UInt16` as flat little-endian bytes (`none` padding cells
    encode as `0x0000`, matching `Vane.Spec.Machine.bytesOfSurface`). -/
def surfaceToBytes (s : Vane.Spec.Machine.Surface UInt16) : List (BitVec 8) :=
  byteArrayToBytes (Vane.Spec.Machine.bytesOfSurface s)

/-- Encode one frame (an array of FP16 surfaces) by concatenating each surface's flat
    little-endian FP16 bytes in order. -/
def surfacesToBytes (surfs : Array (Vane.Spec.Machine.Surface UInt16)) : List (BitVec 8) :=
  surfs.toList.flatMap surfaceToBytes

/-- Decode flat little-endian FP16 bytes into a `Machine.Surface UInt16`. -/
def bytesToSurface (bs : List (BitVec 8)) : Except String (Vane.Spec.Machine.Surface UInt16) :=
  Vane.Spec.Machine.surfaceOfBytes (α := UInt16) (bytesToByteArray bs)

end Vane.Spec.VaneMachine
