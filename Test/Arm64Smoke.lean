module

public import Test.Harness
import Vane.Spec.VaneMachine

/-!
# Trusted AArch64 Semantics Smoke Tests (`Test.Arm64Smoke`)

Verifies that the pinned `arm64-semantics` (`AsmCore` + `Arm64`) trusted packages
elaborate, link statically into `vane-test`, decode AArch64 instructions, parse
ELF64 images cleanly, and validate Linux 7.3 `accel/ane` ABI v3 layouts and guards.
-/

namespace Arm64SmokeTests

open Vane.Spec.Drivers.AneH17

/-- Test-only 248-byte `H16LoadExtArgs` writer for ABI v3 struct-layout verification. -/
private def writeH16LoadExtArgsTest (m : Arm64.Memory) (addr : BitVec 64)
    (a : H16LoadExtArgs) : Arm64.Memory :=
  let m := m.write64 addr a.hwxPtr
  let m := m.write64 (addr + 0x08#64) a.hwxSize
  let m := m.write64 (addr + 0x10#64) a.sectionsPtr
  let m := m.write32 (addr + 0x18#64) a.sectionCount
  let m := m.write32 (addr + 0x1c#64) a.flags
  let m := m.write32 (addr + 0x20#64) a.surfaceCount
  let m := m.write8  (addr + 0x24#64) a.bankCount
  let m := m.writeBytes (addr + 0x25#64) (a.reserved.take 3)
  let m := writeU64List m (addr + 0x28#64) (a.surfaceSize.take ANE_MAX_SURFACES)
  let m := writeU32List m (addr + 0x48#64) (a.surfaceDirection.take ANE_MAX_SURFACES)
  let m := writeU64List m (addr + 0x58#64) (a.extSurfaceSize.take ANE_MAX_SURFACES_EXT)
  let m := writeU32List m (addr + 0xb8#64) (a.extSurfaceDirection.take ANE_MAX_SURFACES_EXT)
  let m := m.write64 (addr + 0xe8#64) a.externalSurfacesPtr
  let m := m.write32 (addr + 0xf0#64) a.externalSurfaceCount
  m.write32 (addr + 0xf4#64) a.externalPad

public def runArm64SmokeTests (parallel : Bool) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]

  tasks := tasks.push (fun () => checkOk "arm64-semantics: decode svc #0" (do
    match Arm64.decode 0xd4000001#32 with
    | some (.system false 0#16) => pure ()
    | other => throw s!"unexpected decode for svc #0: {repr other}"
  ))

  tasks := tasks.push (fun () => checkOk "arm64-semantics: decode movz x0, #42" (do
    match Arm64.decode 0xd2800540#32 with
    | some (.moveWide .W64 .MOVZ (.gpr 0#5) 42#16 0) => pure ()
    | other => throw s!"unexpected decode for movz x0, #42: {repr other}"
  ))

  tasks := tasks.push (fun () => checkOk "arm64-semantics: ElfImage.parse rejects empty input" (do
    match AsmCore.Process.ElfImage.parse [] with
    | .error _ => pure ()
    | .ok _ => throw "expected empty ELF image to fail closed"
  ))

  tasks := tasks.push (fun () => checkOk "ane-h17: ioctl ABI v3 constants match Go driver" (do
    let loadExt := IOCTL_ANE_H16_LOAD_EXT
    let execCmd := IOCTL_ANE_H16_EXEC
    let execSync := IOCTL_ANE_H16_EXEC_SYNC
    let surfCreate := IOCTL_ANE_H16_SURFACE_CREATE
    if loadExt != 0xc0f86447#32 then
      throw s!"IOCTL_ANE_H16_LOAD_EXT mismatch: got {loadExt}, expected 0xc0f86447"
    if execCmd != 0x40106448#32 then
      throw s!"IOCTL_ANE_H16_EXEC mismatch: got {execCmd}, expected 0x40106448"
    if execSync != 0xc020644a#32 then
      throw s!"IOCTL_ANE_H16_EXEC_SYNC mismatch: got {execSync}, expected 0xc020644a"
    if surfCreate != 0xc010644c#32 then
      throw s!"IOCTL_ANE_H16_SURFACE_CREATE mismatch: got {surfCreate}, expected 0xc010644c"
  ))

  tasks := tasks.push (fun () => checkOk "vane-machine: surfaceToBytes / surfacesToBytes / bytesToSurface round-trip" (do
    let s0 : Vane.Spec.Machine.Surface UInt16 := #[some 0x3c00, some 0x4000, some 0xbc00, some 0x0000]
    let s1 : Vane.Spec.Machine.Surface UInt16 := #[some 0x4200, some 0x7bff]
    let frame0 : Array (Vane.Spec.Machine.Surface UInt16) := #[s0, s1]
    let b0 := Vane.Spec.VaneMachine.surfacesToBytes frame0
    if b0.length != 12 then
      throw s!"expected 12 bytes for frame0, got {b0.length}"
    match Vane.Spec.VaneMachine.bytesToSurface (Vane.Spec.VaneMachine.surfaceToBytes s0) with
    | .ok dec0 =>
      if dec0 != s0 then
        throw "bytesToSurface round-trip mismatch on s0"
    | .error e => throw s!"bytesToSurface s0 failed: {e}"
    match Vane.Spec.VaneMachine.bytesToSurface (b0.drop 8) with
    | .ok dec1 =>
      if dec1 != s1 then
        throw "bytesToSurface round-trip mismatch on s1"
    | .error e => throw s!"bytesToSurface s1 failed: {e}"
  ))

  tasks := tasks.push (fun () => checkOk "ane-h17: H16LoadExtArgs layout round-trip and zero-field / bank / flag / H16-limit validation" (do
    let base : BitVec 64 := 0x10000#64
    let mem0 : Arm64.Memory := AsmCore.Mem.empty.mapZero base 512
    let sample : H16LoadExtArgs := {
      hwxPtr               := 0x20000#64
      hwxSize              := 4096#64
      sectionsPtr          := 0x30000#64
      sectionCount         := 4#32
      flags                := 0#32
      surfaceCount         := 2#32
      bankCount            := 1#8
      reserved             := [0x11#8, 0x22#8, 0x33#8]
      surfaceSize          := [0x100#64, 0x200#64, 0x300#64, 0x400#64]
      surfaceDirection     := [1#32, 2#32, 1#32, 0#32]
      extSurfaceSize       := (List.range 12).map (fun i => BitVec.ofNat 64 (0x1000 + i * 64))
      extSurfaceDirection  := (List.range 12).map (fun i => BitVec.ofNat 32 (i % 2 + 1))
      externalSurfacesPtr  := 0x40000#64
      externalSurfaceCount := 3#32
      externalPad          := 0x55#32
    }
    let mem1 := writeH16LoadExtArgsTest mem0 base sample
    let got := readH16LoadExtArgs mem1 base
    if got != sample then
      throw "H16LoadExtArgs write/read round-trip mismatch"
    -- Verify exact byte offsets of key ABI v3 fields
    if mem1.read32 (base + 0x20#64) != 2#32 then throw "surfaceCount offset +0x20 mismatch"
    if mem1.read8  (base + 0x24#64) != 1#8 then throw "bankCount offset +0x24 mismatch"
    if mem1.read64 (base + 0x28#64) != 0x100#64 then throw "surfaceSize[0] offset +0x28 mismatch"
    if mem1.read32 (base + 0x48#64) != 1#32 then throw "surfaceDirection[0] offset +0x48 mismatch"
    if mem1.read64 (base + 0x58#64) != 0x1000#64 then throw "extSurfaceSize[0] offset +0x58 mismatch"
    if mem1.read32 (base + 0xb8#64) != 1#32 then throw "extSurfaceDirection[0] offset +0xb8 mismatch"
    if mem1.read64 (base + 0xe8#64) != 0x40000#64 then throw "externalSurfacesPtr offset +0xe8 mismatch"
    if mem1.read32 (base + 0xf0#64) != 3#32 then throw "externalSurfaceCount offset +0xf0 mismatch"
    if mem1.read32 (base + 0xf4#64) != 0x55#32 then throw "externalPad offset +0xf4 mismatch"
    -- Verify writeH16LoadExtSurfaceInfo writes surfaceCount, sizes, and directions cleanly
    let dummySect : Vane.Hwx.SectionInfo := {
      ordinal := 0, sectName := "", segName := "", addr := 0, size := 0,
      offset := 0, align := 0, reloff := 0, nreloc := 0, flags := 0
    }
    let mkSurf (dir : Vane.Hwx.SurfaceDirection) (span : UInt64) : Vane.Hwx.ValidatedSurface := {
      shortName := "s", symbolName := "s", direction := dir, n := 1, channels := 1,
      height := 1, width := 1, rowStride := 64, planeStride := 64, batchStride := span,
      span := span, sect := dummySect, vmSize := 16384
    }
    let mem2 := writeH16LoadExtSurfaceInfo mem0 base
      #[mkSurf .input 128, mkSurf .output 256]
    let got2 := readH16LoadExtArgs mem2 base
    if got2.surfaceCount != 2#32 ||
       got2.surfaceSize != [128#64, 256#64, 0#64, 0#64] ||
       got2.surfaceDirection != [1#32, 2#32, 0#32, 0#32] then
      throw "writeH16LoadExtSurfaceInfo mismatch"
    -- Verify execIoctlH16LoadExtFor rejects nonzero reserved/external* fields with -EINVAL,
    -- traps fail-closed on unmodeled bankCount 2..8, rejects bankCount > 8 / unknown flags with -EINVAL,
    -- and enforces H16's 1-program-per-boot limit with -EBUSY.
    let fd : BitVec 64 := 3#64
    let dev : VaneDeviceState :=
      VaneDeviceState.empty.setAne (AneDeviceState.empty.setSlot fd (some none))
    let baseArgs : H16LoadExtArgs := {
      hwxPtr := 0x20000#64, hwxSize := 64#64, sectionsPtr := 0x30000#64,
      sectionCount := 4#32, flags := 0#32, surfaceCount := 0#32, bankCount := 0#8,
      reserved := [0#8, 0#8, 0#8],
      surfaceSize := List.replicate 4 0#64, surfaceDirection := List.replicate 4 0#32,
      extSurfaceSize := List.replicate 12 0#64, extSurfaceDirection := List.replicate 12 0#32,
      externalSurfacesPtr := 0#64, externalSurfaceCount := 0#32, externalPad := 0#32
    }
    let runLoad (tgt : Vane.TaskStream.Target) (d : VaneDeviceState) (a : H16LoadExtArgs) : Arm64.State :=
      let m := writeH16LoadExtArgsTest mem0 base a
      let st : Arm64.State := { (default : Arm64.State) with mem := m, status := .Running }
      (execIoctlH16LoadExtFor tgt st d fd base).1
    let expectEinval (label : String) (a : H16LoadExtArgs) : Except String Unit := do
      let st' := runLoad .h17 dev a
      if st'.status != .Running || st'.readReg64 Arm64.Reg.x0 != -Arm64.EINVAL then
        throw s!"{label}: expected -EINVAL, got status={repr st'.status} x0={st'.readReg64 Arm64.Reg.x0}"
    let expectTrap (label : String) (a : H16LoadExtArgs) : Except String Unit := do
      let st' := runLoad .h17 dev a
      match st'.status with
      | .Exception _ => pure ()
      | other => throw s!"{label}: expected fail-closed .Exception trap, got {repr other}"
    expectEinval "nonzero reserved" { baseArgs with reserved := [1#8, 0#8, 0#8] }
    expectEinval "nonzero externalSurfacesPtr" { baseArgs with externalSurfacesPtr := 0x1000#64 }
    expectEinval "nonzero externalSurfaceCount" { baseArgs with externalSurfaceCount := 1#32 }
    expectEinval "nonzero externalPad" { baseArgs with externalPad := 1#32 }
    expectEinval "bankCount > 8" { baseArgs with bankCount := 9#8 }
    expectEinval "unknown flags bit" { baseArgs with flags := 4#32 }
    expectTrap "unmodeled bankCount=2" { baseArgs with bankCount := 2#8 }
    -- H16 1-program-per-boot enforcement when loadsTotal > 0 -> -EBUSY
    let devH16Used : VaneDeviceState :=
      VaneDeviceState.empty.setAne { AneDeviceState.empty.setSlot fd (some none) with loadsTotal := 1 }
    let stBusy := runLoad .h16 devH16Used baseArgs
    if stBusy.status != .Running || stBusy.readReg64 Arm64.Reg.x0 != -EBUSY then
      throw s!"H16 second load: expected -EBUSY, got status={repr stBusy.status} x0={stBusy.readReg64 Arm64.Reg.x0}"
    -- execCloseDmabuf must trap fail-closed when db.mappedBase.isSome
    let mappedDb : AneDmabuf := {
      size := ANE_PAGE_SIZE_16K, writable := true, bytes := [],
      mappedBase := some 0x20000#64, mappedLen := ANE_PAGE_SIZE_16K, mappedPerm := some AsmCore.Perm.rw
    }
    let devMapped : VaneDeviceState :=
      VaneDeviceState.empty.setAne (AneDeviceState.empty.setDmabuf fd (some mappedDb))
    let stClose := (execCloseDmabuf { (default : Arm64.State) with status := .Running } devMapped fd).1
    match stClose.status with
    | .Exception _ => pure ()
    | other => throw s!"close of mapped dmabuf: expected fail-closed .Exception trap, got {repr other}"
  ))

  runTasks parallel tasks

end Arm64SmokeTests
