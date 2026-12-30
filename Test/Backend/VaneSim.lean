module

public import Vane.Spec.LlmServer

public section

/-!
# Shared Concrete `vaneServerMachine` Fast Simulator (`Test.VaneSim`)

Deterministic O(1) segment-backed and RX instruction-cached concrete simulator for
`Vane.Spec.VaneMachine.vaneServerMachine` (`VaneServerStepEff`, including `mmap(fd=3)`, `munmap`,
partial `read`/`write`, and `-EINTR` injection), plus FP16 surface builders, used by
`Test.ServerEmit`.
-/

namespace Test.VaneSim

open Arm64
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine

/-- Materialize an `ElfImage`'s segments into O(1) `Array`-backed cells matching `loadState`
    extensionally (`Snapshot.loadCellAt`), so concrete simulation executes multi-KB HWX loads and
    frames in milliseconds rather than O(N^2) linked-list lookups. -/
abbrev FastSeg := Nat × Nat × Nat × AsmCore.Perm × Array (BitVec 8)

/-- Configuration options for the `vaneServerMachine` concrete simulator. -/
structure SimOpts where
  target          : Vane.TaskStream.Target := .h17
  maxReadChunk    : Option Nat := none
  maxWriteChunk   : Option Nat := none
  fuel            : Nat := 500000
  /-- Optional test-only hardware NaN fault injector: `(execIdx, halfwordIdx)` overwrites
      halfword `halfwordIdx` of output surface 0 on the 0-based `execIdx`-th `H16_EXEC` call
      with quiet FP16 NaN (`0x7e00`). Default `none` (exact `AneH17` semantics). -/
  injectNaNAtExec : Option (Nat × Nat) := none

/-- Canonical 16 KiB-aligned `SHM_SLOT` `mmap` base address (`64 GiB`, well below stack). -/
def SHM_MMAP_BASE : BitVec 64 := 0x1000000000#64

/-- Canonical 16 KiB-aligned `WEIGHTS_FD` `mmap` base address (`80 GiB`, disjoint from `SHM_SLOT`). -/
def WEIGHTS_MMAP_BASE : BitVec 64 := 0x1400000000#64

def mkFastMem (segs : Array FastSeg) (fallback : Arm64.Memory) : Arm64.Memory :=
  ⟨fun a =>
    let an := a.toNat
    let rec lookup (i : Nat) : Option (Option (AsmCore.Perm × AsmCore.LinuxVmMeta) × BitVec 8) :=
      if h : i < segs.size then
        let (st, len, nonAnonLen, perm, arr) := segs[i]
        if st ≤ an && an < st + len then
          let idx := an - st
          let vm : AsmCore.LinuxVmMeta := { lazyFree := false, anon := !(idx < nonAnonLen) }
          some (some (perm, vm), arr[idx]!)
        else
          lookup (i + 1)
      else
        fallback.cells a
    termination_by segs.size - i
    lookup 0⟩

def flattenMem (segs : Array FastSeg) (m : Arm64.Memory) (fallback : Arm64.Memory) :
    Arm64.Memory × Array FastSeg :=
  let segs' := segs.map fun (st, len, nonAnonLen, perm, arr) =>
    if perm.w then
      let arr' := Array.ofFn (n := len) fun j =>
        match m.cells (BitVec.ofNat 64 (st + j.val)) with
        | some (_, b) => b
        | none => 0#8
      (st, len, nonAnonLen, perm, arr')
    else
      (st, len, nonAnonLen, perm, arr)
  (mkFastMem segs' fallback, segs')

/-- O(N) in-place byte write into a uniquely-owned writable `FastSeg` (RC = 1 swap; exact match to
    `Mem.writeBytes`). -/
def writeBytesFastSegs (segs : Array FastSeg) (addr : BitVec 64) (bs : List (BitVec 8)) :
    Option (Array FastSeg) := Id.run do
  let an := addr.toNat
  let n := bs.length
  if an + n > USER_VA_LIMIT then return none
  for i in [:segs.size] do
    let (st, len, _, perm, _) := segs[i]!
    if perm.w && st ≤ an && an + n ≤ st + len then
      let (st, len, nonAnonLen, perm, arr) := segs[i]!
      let mut segs' := segs.set! i (0, 0, 0, perm, #[])
      let mut arr' := arr
      let mut off := an - st
      for b in bs do
        arr' := arr'.set! off b
        off := off + 1
      segs' := segs'.set! i (st, len, nonAnonLen, perm, arr')
      return some segs'
  return none

private def removeSegAt (segs : Array FastSeg) (base : Nat) : Array FastSeg :=
  segs.filter fun (st, _, _, _, _) => st != base

private def readSegBytes (segs : Array FastSeg) (base len : Nat) : Option (List (BitVec 8)) :=
  match segs.find? fun (st, l, _, _, _) => st == base && l == len with
  | some (_, _, _, _, arr) => some arr.toList
  | none => none

/-- O(1) in-place fast-path for `.str sz rt (.Offset rn off)` into uniquely-owned `segs`. -/
def tryFastStr (segs : Array FastSeg) (cpu : Arm64.State) (inst : Arm64.Instr) :
    Option (Arm64.State × Array FastSeg) :=
  match inst with
  | .str sz rt (.Offset rn off) =>
    if !Arm64.checkRegSPAligned cpu rn then none
    else
      let n : Nat := match sz with | .B8 => 1 | .H16 => 2 | .W32 => 4 | .X64 => 8
      let base := if rn == .sp then cpu.sp else cpu.readReg64 rn
      let addr := base + off
      let v := (cpu.readReg64 rt).toNat
      let bs : List (BitVec 8) :=
        (List.range n).map fun i => BitVec.ofNat 8 ((v >>> (8 * i)) &&& 0xff)
      match writeBytesFastSegs segs addr bs with
      | some segs' => some ({ cpu with pc := cpu.pc + 4#64 }, segs')
      | none => none
  | _ => none

/-- O(N) output surface writer matching `writeExecOutputSurfaces` without O(N^2) closure chains. -/
def writeExecOutputSurfacesFast (segs : Array FastSeg) :
    List (Vane.Hwx.ValidatedSurface × H16Buffer) → List (Surface UInt16) → Option (Array FastSeg)
  | [], [] => some segs
  | (surf, buf) :: rest, outs =>
    match surf.direction with
    | .input => writeExecOutputSurfacesFast segs rest outs
    | .output =>
      match outs with
      | [] => none
      | outSurf :: restOuts =>
        let outBytes := surfaceToBytes outSurf
        if outBytes.length == buf.size.toNat then
          match writeBytesFastSegs segs buf.ptr outBytes with
          | some segs' => writeExecOutputSurfacesFast segs' rest restOuts
          | none => none
        else
          none
  | [], _ :: _ => none

/-- Deterministic concrete `H16Exec` step matching `execIoctlH16ExecRel` on the canonical
    sequential `seqTrace prog.fps.size` schedule, updating writable segments in O(N). -/
def execIoctlH16ExecDet (s : Arm64.State) (dev : VaneDeviceState) (fd argPtr : BitVec 64)
    (segs : Array FastSeg) (fallback : Arm64.Memory)
    (injectNaN? : Option Nat := none) :
    Arm64.State × VaneDeviceState × List AneEffect × Array FastSeg :=
  match dev.ane.slots fd with
  | none =>
    (applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EBADF)), dev, [], segs)
  | some none =>
    (applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EINVAL)), dev, [], segs)
  | some (some prog) =>
    if !userRangeOk argPtr H16_EXEC_ARGS_SIZE || !s.mem.canRead argPtr H16_EXEC_ARGS_SIZE then
      (applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os EFAULT_RET), dev, [], segs)
    else
      let execArgs := readH16ExecArgs s.mem argPtr
      let surfCount := prog.info.surfaces.size
      let bufsBytes := surfCount * H16_BUFFER_SIZE
      if (execArgs.flags &&& ~~~EXEC_FLAG_IN_PLACE) != 0#32 then
        (applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EINVAL)), dev, [], segs)
      else if execArgs.flags == EXEC_FLAG_IN_PLACE then
        (applySyscallResult s (AsmCore.SyscallResult.trap s.mem s.os "unmodeled H16_EXEC in-place flag"), dev, [], segs)
      else if execArgs.count.toNat != surfCount then
        (applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EINVAL)), dev, [], segs)
      else if !userRangeOk execArgs.buffersPtr bufsBytes ||
              !s.mem.canRead execArgs.buffersPtr bufsBytes then
        (applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os EFAULT_RET), dev, [], segs)
      else
        let bufs := readH16Buffers s.mem execArgs.buffersPtr surfCount
        let pairs := prog.info.surfaces.toList.zip bufs
        match checkExecBuffers s.mem pairs with
        | .efault =>
          (applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os EFAULT_RET), dev, [], segs)
        | .einval =>
          (applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EINVAL)), dev, [], segs)
        | .ok =>
          match readExecInputSurfaces s.mem pairs with
          | .error _ =>
            (applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EINVAL)), dev, [], segs)
          | .ok inList =>
            let inSurfs := inList.toArray
            let tr := seqTrace prog.fps.size
            match runProgramConcurrent prog.hwx prog.info inSurfs tr with
            | .ok outSurfsRaw =>
              let outSurfs :=
                match injectNaN? with
                | some hwIdx =>
                  if h0 : 0 < outSurfsRaw.size then
                    let s0 := outSurfsRaw[0]'h0
                    let s0' := if hIdx : hwIdx < s0.size then s0.set hwIdx (some 0x7e00) hIdx else s0
                    outSurfsRaw.set 0 s0' h0
                  else outSurfsRaw
                | none => outSurfsRaw
              match writeExecOutputSurfacesFast segs pairs outSurfs.toList with
              | some segs' =>
                let mem' := mkFastMem segs' fallback
                (applySyscallResult s (AsmCore.SyscallResult.retVal mem' s.os 0#64), dev, [.aneExec fd inSurfs], segs')
              | none =>
                match writeExecOutputSurfaces s.mem pairs outSurfs.toList with
                | some mem' =>
                  let (memFlat, segs') := flattenMem segs mem' fallback
                  (applySyscallResult s (AsmCore.SyscallResult.retVal memFlat s.os 0#64), dev, [.aneExec fd inSurfs], segs')
                | none =>
                  (s.setStatus (.Exception "ane h16_exec output surface size mismatch"), dev, [.aneExec fd inSurfs], segs)
            | .error msg =>
              (s.setStatus (.Exception s!"ane h16_exec hardware fault: {msg}"), dev, [.aneExec fd inSurfs], segs)

/-- Deterministic concrete `SVC #0` step faithful to `vaneServerSvcRel opts.target`, supporting
    `mmap`/`munmap`, capped `read`/`write` chunks, and `-EINTR` injection. -/
def stepSvcDet (opts : SimOpts) (s : VaneState) (segs : Array FastSeg) (fallback : Arm64.Memory)
    (execCount : Nat := 0) :
    VaneState × List VaneEffect × Array FastSeg :=
  let nr := s.cpu.readReg64 Reg.x8
  let (sRaw, effs, segsOut) : VaneState × List VaneEffect × Array FastSeg :=
    if nr == SYS_OPENAT then
      let fname := s.cpu.readReg64 Reg.x1
      match readCString s.cpu.mem fname with
      | .ok path =>
        if path == ANE_DEV_PATH then
          let (cpu', dev', aneEffs) := execOpenatAneServer s.cpu s.dev
          ({ cpu := cpu', dev := dev' }, aneEffs.map VaneEffect.ane, segs)
        else
          ({ cpu := s.cpu.setStatus (.Exception "unmodeled openat path"), dev := s.dev }, [], segs)
      | .errno err =>
        ({ cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal s.cpu.mem s.cpu.os (-err)),
           dev := s.dev }, [], segs)
      | .trap msg =>
        ({ cpu := s.cpu.setStatus (.Exception msg), dev := s.dev }, [], segs)
    else if nr == SYS_IOCTL then
      let rawFd := (s.cpu.readReg64 Reg.x0).truncate 32
      if rawFd.slt 0#32 then
        ({ cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal s.cpu.mem s.cpu.os (-EBADF)),
           dev := s.dev }, [], segs)
      else
        let fd := rawFd.zeroExtend 64
        if isAneFd s.cpu.os fd then
          let args := arm64Args s.cpu
          let cmd := args.a1.truncate 32
          let argPtr := args.a2
          if cmd == IOCTL_ANE_H16_LOAD_EXT then
            let (cpu', dev', evs) := execIoctlH16LoadExtFor opts.target s.cpu s.dev fd argPtr
            let (memFlat, segs') := flattenMem segs cpu'.mem fallback
            ({ cpu := { cpu' with mem := memFlat }, dev := dev' }, evs.map VaneEffect.ane, segs')
          else if cmd == IOCTL_ANE_H16_EXEC then
            let injectNaN? : Option Nat :=
              match opts.injectNaNAtExec with
              | some (targetIdx, hwIdx) => if execCount == targetIdx then some hwIdx else none
              | none => none
            let (cpu', dev', evs, segs') := execIoctlH16ExecDet s.cpu s.dev fd argPtr segs fallback injectNaN?
            ({ cpu := cpu', dev := dev' }, evs.map VaneEffect.ane, segs')
          else
            ({ cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.trap s.cpu.mem s.cpu.os "unmodeled ioctl cmd"),
               dev := s.dev }, [], segs)
        else
          ({ cpu := s.cpu.setStatus (.Exception "unmodeled ioctl on non-ANE fd"), dev := s.dev }, [], segs)
    else if nr == SYS_MMAP then
      let args := arm64Args s.cpu
      let len := args.a1.toNat
      let prot := args.a2
      let flags := args.a3
      let rawFd := args.a4.truncate 32
      let offset := args.a5
      let fd := rawFd.zeroExtend 64
      if flags == MAP_SHARED && offset == 0#64 && len > 0 && !rawFd.slt 0#32 &&
         isShmSlotFd s.cpu.os fd then
        match s.dev.ane.shm with
        | some shm =>
          let size := alignUp16K len
          if shm.fd != fd || shm.mappedBase.isSome || prot != PROT_RW || size > shm.totalSize then
            ({ cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.trap s.cpu.mem s.cpu.os "invalid SHM_SLOT mmap"),
               dev := s.dev }, [], segs)
          else
            let srcArr := shm.bytes.toArray
            let arr := Array.ofFn (n := size) fun i => srcArr.getD i.val 0#8
            let newSeg : FastSeg := (SHM_MMAP_BASE.toNat, size, size, AsmCore.Perm.rw, arr)
            let segs' := segs.push newSeg
            let mem' := mkFastMem segs' fallback
            let shm' := { shm with mappedBase := some SHM_MMAP_BASE, mappedLen := size }
            let dev' := s.dev.setAne (s.dev.ane.setShm (some shm'))
            ({ cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal mem' s.cpu.os SHM_MMAP_BASE),
               dev := dev' }, [], segs')
        | none =>
          ({ cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.trap s.cpu.mem s.cpu.os "SHM_SLOT missing"),
             dev := s.dev }, [], segs)
      else if flags == MAP_SHARED && offset == 0#64 && len > 0 && !rawFd.slt 0#32 &&
              isWeightsFd s.cpu.os fd then
        match s.dev.ane.weights with
        | some wt =>
          let size := alignUp16K len
          if wt.fd != fd || wt.mappedBase.isSome || prot != PROT_READ || size > alignUp16K wt.size then
            ({ cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.trap s.cpu.mem s.cpu.os "invalid WEIGHTS_FD mmap"),
               dev := s.dev }, [], segs)
          else
            let srcArr := wt.bytes.toArray
            let arr := Array.ofFn (n := size) fun i => srcArr.getD i.val 0#8
            let newSeg : FastSeg := (WEIGHTS_MMAP_BASE.toNat, size, size, AsmCore.Perm.ro, arr)
            let segs' := segs.push newSeg
            let mem' := mkFastMem segs' fallback
            let wt' := { wt with mappedBase := some WEIGHTS_MMAP_BASE, mappedLen := size }
            let dev' := s.dev.setAne (s.dev.ane.setWeights (some wt'))
            ({ cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal mem' s.cpu.os WEIGHTS_MMAP_BASE),
               dev := dev' }, [], segs')
        | none =>
          ({ cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.trap s.cpu.mem s.cpu.os "WEIGHTS_FD missing"),
             dev := s.dev }, [], segs)
      else
        ({ cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.trap s.cpu.mem s.cpu.os "unmodeled mmap"),
           dev := s.dev }, [], segs)
    else if nr == SYS_MUNMAP then
      let args := arm64Args s.cpu
      let addr := Arm64.untaggedAddr args.a0
      let len := args.a1.toNat
      let size := alignUp16K len
      let weightsOverlap : Bool :=
        match s.dev.ane.weights with
        | some wt =>
          match wt.mappedBase with
          | some wBase => rangesOverlap addr.toNat size wBase.toNat wt.mappedLen
          | none => false
        | none => false
      if weightsOverlap then
        ({ cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.trap s.cpu.mem s.cpu.os "munmap on WEIGHTS_FD not supported"),
           dev := s.dev }, [], segs)
      else
      match s.dev.ane.shm with
      | some shm =>
        if shm.mappedBase == some addr && size == shm.mappedLen && size > 0 then
          let synced := (readSegBytes segs addr.toNat size).getD shm.bytes
          let segs' := removeSegAt segs addr.toNat
          let mem' := mkFastMem segs' fallback
          let shm' := { shm with bytes := overwriteDmabufPrefix shm.bytes synced, mappedBase := none, mappedLen := 0 }
          let dev' := s.dev.setAne (s.dev.ane.setShm (some shm'))
          ({ cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal mem' s.cpu.os 0#64),
             dev := dev' }, [], segs')
        else
          ({ cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.trap s.cpu.mem s.cpu.os "unmodeled munmap"),
             dev := s.dev }, [], segs)
      | none =>
        ({ cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.trap s.cpu.mem s.cpu.os "unmodeled munmap"),
           dev := s.dev }, [], segs)
    else if nr == SYS_CLOSE then
      let rawFd := (s.cpu.readReg64 Reg.x0).truncate 32
      if !rawFd.slt 0#32 && isAneFd s.cpu.os (rawFd.zeroExtend 64) then
        let fd := rawFd.zeroExtend 64
        let (cpu', dev', evs) := execCloseAne s.cpu s.dev fd
        ({ cpu := cpu', dev := dev' }, evs.map VaneEffect.ane, segs)
      else
        ({ cpu := execClose s.cpu, dev := s.dev }, [], segs)
    else if nr == SYS_READ then
      let fd := s.cpu.readReg64 Reg.x0
      let rawFd := fd.truncate 32
      let buf := s.cpu.readReg64 Reg.x1
      let count := s.cpu.readReg64 Reg.x2
      let count' := min count.toNat AsmCore.MAX_RW_COUNT
      if rawFd == 0#32 && count' > 0 && s.dev.eintrBudget > 0 then
        ({ cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal s.cpu.mem s.cpu.os (-EINTR)),
           dev := s.dev.consumeEintr }, [], segs)
      else
        let avail := s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos
        let cap := match opts.maxReadChunk with
          | some c => max 1 c
          | none => AsmCore.MAX_RW_COUNT
        match rawFd == 0#32, s.cpu.os.fs.fds 0#64 with
        | true, some desc =>
          if desc.kind == .stdio && desc.accMode.canRead && buf.toNat + count.toNat ≤ USER_VA_LIMIT then
            if avail.isEmpty then
              ({ cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal s.cpu.mem s.cpu.os 0#64),
                 dev := s.dev }, [], segs)
            else
              let k := min (min count' avail.length) cap
              let chunk := avail.take k
              match writeBytesFastSegs segs buf chunk with
              | some segs' =>
                let mem1 := mkFastMem segs' fallback
                let newPos := s.cpu.os.fs.stdinPos + k
                let fs1 := { s.cpu.os.fs with stdinPos := newPos }
                let os1 := (s.cpu.os.setFs (fs1.setFd 0#64 (some { desc with offset := newPos }))).appendTrace
                  (AsmCore.TraceEvent.ofStdinBytes chunk)
                ({ cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal mem1 os1 (BitVec.ofNat 64 k)),
                   dev := s.dev }, [], segs')
              | none =>
                ({ cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal s.cpu.mem s.cpu.os EFAULT_RET),
                   dev := s.dev }, [], segs)
          else
            let cpu' := execRead s.cpu
            let (memFlat, segs') := flattenMem segs cpu'.mem fallback
            ({ cpu := { cpu' with mem := memFlat }, dev := s.dev }, [], segs')
        | _, _ =>
          let cpu' := execRead s.cpu
          let (memFlat, segs') := flattenMem segs cpu'.mem fallback
          ({ cpu := { cpu' with mem := memFlat }, dev := s.dev }, [], segs')
    else if nr == SYS_WRITE then
      let rawFd := (s.cpu.readReg64 Reg.x0).truncate 32
      let buf := s.cpu.readReg64 Reg.x1
      let count := s.cpu.readReg64 Reg.x2
      if rawFd == 1#32 then
        let count' := min count.toNat AsmCore.MAX_RW_COUNT
        if count' > 0 && s.dev.eintrBudget > 0 then
          ({ cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal s.cpu.mem s.cpu.os (-EINTR)),
             dev := s.dev.consumeEintr }, [], segs)
        else if count' > 0 && buf.toNat + count.toNat ≤ USER_VA_LIMIT && s.cpu.mem.canRead buf count' then
          let cap := match opts.maxWriteChunk with
            | some c => max 1 c
            | none => AsmCore.MAX_RW_COUNT
          let k := min count' cap
          let events := AsmCore.TraceEvent.ofBytes .stdout (s.cpu.mem.readBytes buf k)
          ({ cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal s.cpu.mem (s.cpu.os.appendTrace events) (BitVec.ofNat 64 k)),
             dev := s.dev }, [], segs)
        else
          ({ cpu := execWrite s.cpu, dev := s.dev }, [], segs)
      else
        ({ cpu := execWrite s.cpu, dev := s.dev }, [], segs)
    else if nr == SYS_EXIT || nr == SYS_EXIT_GROUP then
      ({ cpu := execExit s.cpu, dev := s.dev }, [], segs)
    else
      ({ cpu := s.cpu.setStatus (.Exception "unmodeled syscall (svc)"), dev := s.dev }, [], segs)
  ({ cpu := wrapSvcState s.cpu sRaw.cpu, dev := sRaw.dev }, effs, segsOut)

/-- Pre-decode the read-only RX segment into an O(1) instruction cache for fast simulation. -/
def buildInstrCache (img : AsmCore.Process.ElfImage) : Nat × Array (Option Arm64.Instr) :=
  match img.segments.find? (fun r => r.perm.x && !r.perm.w) with
  | none => (0, #[])
  | some rx =>
    let arr := rx.bytes.toArray
    let nWords := (min arr.size 0x4000) / 4
    let cache := Array.ofFn (n := nWords) fun i =>
      let off := 4 * i.val
      let b0 := arr[off]!.zeroExtend 32
      let b1 := arr[off + 1]!.zeroExtend 32
      let b2 := arr[off + 2]!.zeroExtend 32
      let b3 := arr[off + 3]!.zeroExtend 32
      let word := b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)
      Arm64.decode word
    (rx.start.toNat, cache)

/-- Run a loaded `VaneState` up to `opts.fuel` steps until non-`.Running`, keeping `segs` uniquely
    owned (`RC = 1`) for O(1) in-place stores and using a pre-decoded RX instruction cache. -/
def runDet (opts : SimOpts) (img : AsmCore.Process.ElfImage) (s0 : VaneState) :
    Except String (VaneState × List VaneEffect × Nat) :=
  let initSegs : Array FastSeg :=
    img.segments.toArray.map fun r => (r.start.toNat, r.bytes.length, r.nonAnonLen, r.perm, r.bytes.toArray)
  let fallback := s0.cpu.mem
  let (rxBase, instrCache) := buildInstrCache img
  let fetchCached (segs : Array FastSeg) (pc : BitVec 64) : Option Arm64.Instr :=
    let pcn := pc.toNat
    if rxBase ≤ pcn && (pcn - rxBase) % 4 == 0 then
      let idx := (pcn - rxBase) / 4
      if h : idx < instrCache.size then instrCache[idx]
      else baseCpuProgram.fetchMem (mkFastMem segs fallback) pc
    else baseCpuProgram.fetchMem (mkFastMem segs fallback) pc
  let rec go (rem steps execCount : Nat) (s : VaneState) (segs : Array FastSeg)
      (revEffs : List VaneEffect) :
      Except String (VaneState × List VaneEffect × Nat) :=
    if s.cpu.status != .Running then
      .ok ({ s with cpu := { s.cpu with mem := mkFastMem segs fallback } }, revEffs.reverse, steps)
    else
      match rem with
      | 0 =>
        .error s!"VaneServer simulation exceeded {opts.fuel} steps at pc={s.cpu.pc}"
      | r + 1 =>
        match fetchCached segs s.cpu.pc with
        | none =>
          let s' := { cpu := { s.cpu with status := .Halted }, dev := s.dev }
          go r (steps + 1) execCount s' segs revEffs
        | some (.system false 0#16) =>
          let sWithMem := { s with cpu := { s.cpu with mem := mkFastMem segs fallback } }
          let (s', evs, segs') := stepSvcDet opts sWithMem segs fallback execCount
          let sBare := { s' with cpu := { s'.cpu with mem := fallback } }
          let didExec := evs.any fun e => match e with | .ane (.aneExec ..) => true | _ => false
          go r (steps + 1) (if didExec then execCount + 1 else execCount) sBare segs' (evs.reverse ++ revEffs)
        | some inst =>
          match tryFastStr segs s.cpu inst with
          | some (cpu', segs') =>
            go r (steps + 1) execCount { cpu := cpu', dev := s.dev } segs' revEffs
          | none =>
            let cpu' := Arm64.execInstPure inst { s.cpu with mem := mkFastMem segs fallback }
            match inst with
            | .str .. =>
              let (_, segs') := flattenMem segs cpu'.mem fallback
              go r (steps + 1) execCount { cpu := { cpu' with mem := fallback }, dev := s.dev } segs' revEffs
            | _ =>
              go r (steps + 1) execCount { cpu := { cpu' with mem := fallback }, dev := s.dev } segs revEffs
  go opts.fuel 0 0 s0 initSegs []

/-- Build initial `SHM_SLOT` backing state for `vaneServerMachine` simulation. -/
def mkShmBacking (lay : ShmSlotLayout) (initBytes : List (BitVec 8)) : ShmSlotState :=
  { fd := 3#64
    totalSize := lay.totalSize
    numSlots := lay.numSlots
    slotStride := lay.slotStride
    bytes := initBytes ++ List.replicate (lay.totalSize - initBytes.length) 0#8
    mappedBase := none
    mappedLen := 0 }

/-- Execute a pre-parsed `VaneServer` `ElfImage` under `vaneServerMachine opts.target`. -/
def runServerImgUnderMachine (img : AsmCore.Process.ElfImage) (lay : ShmSlotLayout)
    (stdinBytes : List (BitVec 8)) (shmInitBytes : List (BitVec 8))
    (opts : SimOpts := { fuel := 500000 })
    (deviceFault : Option (BitVec 64) := none) (eintrBudget : Nat := 0) :
    Except String (VaneState × AsmCore.Process.ProcessOutcome × List VaneEffect × Nat) := do
  let shm := mkShmBacking lay shmInitBytes
  let srvInit : VaneServerInit := {
    shm := some shm
    weights := none
    deviceFault := deviceFault
    eintrBudget := eintrBudget
  }
  let s0 ← initVaneServerState img { stdin := stdinBytes } srvInit
  let (sf, tr, steps) ← runDet opts img s0
  match sf.cpu.status with
  | .Exited code =>
    let out := AsmCore.Process.ProcessOutcome.ofOsState code sf.cpu.os
    pure (sf, out, tr, steps)
  | other =>
    .error s!"VaneServer terminated with non-Exited status {repr other} at pc={sf.cpu.pc} after {steps} steps"

/-- Parse raw server ELF64 bytes and execute under `vaneServerMachine opts.target`. -/
def runServerUnderMachine (srv : CompiledOnnxServer) (stdinBytes : List (BitVec 8))
    (shmInitBytes : List (BitVec 8))
    (opts : SimOpts := { fuel := 500000 })
    (deviceFault : Option (BitVec 64) := none) (eintrBudget : Nat := 0) :
    Except String (VaneState × AsmCore.Process.ProcessOutcome × List VaneEffect × Nat) := do
  let img ← Arm64.Process.ElfImage.parse srv.elfBytes
  runServerImgUnderMachine img srv.shmSlotLayout stdinBytes shmInitBytes opts deviceFault eintrBudget

/-- Execute a pre-parsed LLM `VaneServer` `ElfImage` with inherited `SHM_SLOT` (`fd 3`) and
    external weights bundle (`fd 4`) under `vaneServerMachine .h17`. -/
def runLlmServerImgUnderMachine (img : AsmCore.Process.ElfImage) (lay : ShmSlotLayout)
    (bundleBytes : ByteArray) (stdinBytes : List (BitVec 8))
    (shmInitBytes : List (BitVec 8) := List.replicate lay.totalSize 0#8)
    (opts : SimOpts := { target := .h17, fuel := 2000000 })
    (deviceFault : Option (BitVec 64) := none) (eintrBudget : Nat := 0) :
    Except String (VaneState × AsmCore.Process.ProcessOutcome × List VaneEffect × Nat) := do
  let shm := mkShmBacking lay shmInitBytes
  let wt : ExternalWeightsState := {
    fd         := 4#64
    size       := bundleBytes.size
    bytes      := byteArrayToBytes bundleBytes
    mappedBase := none
    mappedLen  := 0
  }
  let srvInit : VaneServerInit := {
    shm         := some shm
    weights     := some wt
    deviceFault := deviceFault
    eintrBudget := eintrBudget
  }
  let s0 ← initVaneServerState img { stdin := stdinBytes } srvInit
  let (sf, tr, steps) ← runDet opts img s0
  match sf.cpu.status with
  | .Exited code =>
    let out := AsmCore.Process.ProcessOutcome.ofOsState code sf.cpu.os
    pure (sf, out, tr, steps)
  | other =>
    .error s!"LLM VaneServer terminated with non-Exited status {repr other} at pc={sf.cpu.pc} after {steps} steps"

/-- Parse raw LLM server ELF64 bytes and execute under `vaneServerMachine .h17`. -/
def runLlmServerUnderMachine (srv : CompiledLlmServer) (stdinBytes : List (BitVec 8))
    (shmInitBytes : List (BitVec 8) := List.replicate srv.shmSlotLayout.totalSize 0#8)
    (opts : SimOpts := { target := .h17, fuel := 2000000 })
    (deviceFault : Option (BitVec 64) := none) (eintrBudget : Nat := 0) :
    Except String (VaneState × AsmCore.Process.ProcessOutcome × List VaneEffect × Nat) := do
  let img ← Arm64.Process.ElfImage.parse srv.elfBytes
  runLlmServerImgUnderMachine img srv.shmSlotLayout srv.bundleBytes stdinBytes shmInitBytes opts deviceFault eintrBudget

/-- Verify no ANE program slots, dmabufs, or fences remain open on fds `0..1023`. -/
def checkAllSlotsClosed (sf : VaneState) : Bool :=
  (List.range 1024).all fun i =>
    let fd := BitVec.ofNat 64 i
    (sf.dev.ane.slots fd).isNone && (sf.dev.ane.dmabufs fd).isNone && (sf.dev.ane.fences fd).isNone

/-- Build an FP16 surface of shape `d` from `(ch, r, col) → UInt16`. -/
def mkTestSurface (d : Vane.Pe.TensorDims) (gen : Nat → Nat → Nat → UInt16) : Surface UInt16 :=
  let t : Vane.Spec.Tensor UInt16 d := fun ch r col => gen ch.val r.val col.val
  Vane.Spec.surfaceOf d t

/-- Build a `[1, 16, 8, 8]` FP16 surface (`8192 B` span, `64 B` row stride) matching `relu_fp16.onnx`. -/
def mkReluTestSurface (gen : Nat → Nat → Nat → UInt16) : Surface UInt16 :=
  mkTestSurface { c := 16, h := 8, w := 8 } gen

end Test.VaneSim
