module

public import Arm64.Trusted.Syscalls.Include.Uapi
public import AsmCore.Syscalls.Fs.Open
public import Vane.Sections
public import Vane.Spec.Machine

@[expose] public section

/-!
# Linux 7.3 `accel/ane` H16/H17 ABI Types, Wire Codecs & State (`Vane.Spec.Drivers.AneH17Types`)

Definitions-only specification (zero theorems, zero proof tactics) of the Linux 7.3
`/dev/accel/accel0` (`accel/ane` ABI v3) constants, wire layouts, device state structures, and
pure user-memory / surface / dma-buf / mapping helpers matching `internal/ane/ane.go` and
`internal/ane/external.go`:

1. Exact ABI v3 constants (`ANE_DEV_PATH`, `ANE_FD_TAG`, `ANE_DMABUF_TAG`, `SYNC_FILE_TAG`,
   `SHM_SLOT_TAG`, `WEIGHTS_FD_TAG`, `IOCTL_ANE_H16_LOAD_EXT = 0xc0f86447`,
   `IOCTL_ANE_H16_EXEC = 0x40106448`, `IOCTL_ANE_H16_EXEC_SYNC = 0xc020644a`,
   `IOCTL_ANE_H16_SURFACE_CREATE = 0xc010644c`, `SECTION_GENERIC..SECTION_TEXT_PROPERTIES`).
2. Little-endian struct definitions and memory codecs over `Arm64.Memory` for `H16Section` (16 B),
   `H16LoadExtArgs` (248 B), `H16ExecArgs` (16 B), `H16Buffer` (16 B), `H16SurfaceCreateArgs`
   (16 B), and `H16ExecSyncArgs` (32 B).
3. `AneLoadedProg`, `AneDmabuf`, `AneSyncFence`, `ShmSlotLayout`, `ShmSlotState`,
   `ExternalWeightsState`, `AneDeviceState`, extensible `VaneDeviceState`, and observable driver
   events `AneEffect`.
4. Pure user-memory section/buffer/dma-buf validators, surface readers/writers, sync-fence
   completion helpers, and 16 KiB shared-mapping range helpers consumed by
   `Vane.Spec.Drivers.AneH17`.
-/

namespace Vane.Spec.Drivers.AneH17

open Arm64
open Vane.TaskStream
open Vane.Hwx
open Vane.Verify
open Vane.Sections
open Vane.Spec.Machine

-- ============================================================================
-- 1. Linux `accel/ane` ABI v3 Constants (matching `internal/ane/{ane,external}.go`)
-- ============================================================================

/-- Character device path for the primary Apple Neural Engine `accel/ane` node. -/
def ANE_DEV_PATH : String := "/dev/accel/accel0"

/-- Extension tag used with `AsmCore.FdKind.custom ANE_FD_TAG` (ASCII `"ANE0"`). -/
def ANE_FD_TAG : Nat := 0x414e4530

/-- Extension tag for session-scoped ANE dma-buf descriptors (ASCII `"ADMB"`). -/
def ANE_DMABUF_TAG : Nat := 0x41444d42

/-- Extension tag for Linux `sync_file` out-fence descriptors (ASCII `"SYNC"`). -/
def SYNC_FILE_TAG : Nat := 0x53594e43

/-- Extension tag for host-server ping-pong `SHM_SLOT` descriptor on `fd 3` (ASCII `"SHMS"`). -/
def SHM_SLOT_TAG : Nat := 0x53484d53

/-- Extension tag for optional read-only external weights descriptor on `fd 4` (ASCII `"WGHT"`). -/
def WEIGHTS_FD_TAG : Nat := 0x57474854

/-- Linux `_IOC_WRITE` (`1`) and `_IOC_READ | _IOC_WRITE` (`3`) directions. -/
def DRM_IOC_WRITE : BitVec 32 := 1#32
def DRM_IOC_RW    : BitVec 32 := 3#32

/-- DRM ioctl type byte `'d'` (`0x64`) and driver command base (`0x40`). -/
def DRM_IOCTL_BASE   : BitVec 32 := 0x64#32
def DRM_COMMAND_BASE : BitVec 32 := 0x40#32

/-- `accel/ane` ABI v3 DRM command numbers (`uapi/drm/ane_accel.h`). -/
def CMD_ANE_H16_LOAD           : BitVec 32 := 0x07#32
def CMD_ANE_H16_EXEC           : BitVec 32 := 0x08#32
def CMD_ANE_H16_EXEC_SYNC      : BitVec 32 := 0x0a#32
def CMD_ANE_H16_SURFACE_CREATE : BitVec 32 := 0x0c#32

/-- Compute a Linux DRM ioctl request number: `(dir << 30) | (size << 16) | ('d' << 8) | (0x40 + nr)`. -/
def drmIOC (dir nr size : BitVec 32) : BitVec 32 :=
  (dir <<< 30) ||| (size <<< 16) ||| (DRM_IOCTL_BASE <<< 8) ||| (DRM_COMMAND_BASE + nr)

/-- Exact ABI v3 struct sizes in bytes (`internal/ane/{ane,external}.go`). -/
def H16_SECTION_SIZE             : Nat := 16
def H16_LOAD_EXT_ARGS_SIZE       : Nat := 248
def H16_EXEC_ARGS_SIZE           : Nat := 16
def H16_BUFFER_SIZE              : Nat := 16
def H16_SURFACE_CREATE_ARGS_SIZE : Nat := 16
def H16_EXEC_SYNC_ARGS_SIZE      : Nat := 32

/-- Surface array capacities in `struct drm_ane_h16_load` (`4` inline + `12` ext = `16` total). -/
def ANE_MAX_SURFACES     : Nat := 4
def ANE_MAX_SURFACES_EXT : Nat := 12
def ANE_MAX_SURFACES_ALL : Nat := 16

/-- `DRM_IOCTL_ANE_H16_LOAD` for full 248-byte `H16LoadExtArgs`: `_IOWR('d', 0x47, 248) = 0xc0f86447`. -/
def IOCTL_ANE_H16_LOAD_EXT : BitVec 32 :=
  drmIOC DRM_IOC_RW CMD_ANE_H16_LOAD (BitVec.ofNat 32 H16_LOAD_EXT_ARGS_SIZE)

/-- `DRM_IOCTL_ANE_H16_EXEC` for 16-byte `H16ExecArgs`: `_IOW('d', 0x48, 16) = 0x40106448`. -/
def IOCTL_ANE_H16_EXEC : BitVec 32 :=
  drmIOC DRM_IOC_WRITE CMD_ANE_H16_EXEC (BitVec.ofNat 32 H16_EXEC_ARGS_SIZE)

/-- `DRM_IOCTL_ANE_H16_EXEC_SYNC` for 32-byte `H16ExecSyncArgs`: `_IOWR('d', 0x4a, 32) = 0xc020644a`. -/
def IOCTL_ANE_H16_EXEC_SYNC : BitVec 32 :=
  drmIOC DRM_IOC_RW CMD_ANE_H16_EXEC_SYNC (BitVec.ofNat 32 H16_EXEC_SYNC_ARGS_SIZE)

/-- `DRM_IOCTL_ANE_H16_SURFACE_CREATE` for 16-byte `H16SurfaceCreateArgs`: `_IOWR('d', 0x4c, 16) = 0xc010644c`. -/
def IOCTL_ANE_H16_SURFACE_CREATE : BitVec 32 :=
  drmIOC DRM_IOC_RW CMD_ANE_H16_SURFACE_CREATE (BitVec.ofNat 32 H16_SURFACE_CREATE_ARGS_SIZE)

/-- Host-built LOAD section kind tags (`uapi/drm/ane_accel.h`). -/
def SECTION_GENERIC         : BitVec 32 := 1#32
def SECTION_OPERATION       : BitVec 32 := 2#32
def SECTION_PROCEDURE       : BitVec 32 := 3#32
def SECTION_TEXT_PROPERTIES : BitVec 32 := 4#32
def SECTIONS_COUNT          : BitVec 32 := 4#32

/-- Linux `O_RDWR` access-mode bits (`2`, `include/uapi/asm-generic/fcntl.h`). -/
def O_RDWR_W32 : BitVec 32 := 2#32

/-- `DRM_ANE_H16_LOAD` flag bits (`uapi/drm/ane_accel.h`, `internal/ane/external.go`). -/
def LOAD_FLAG_SURFACES          : BitVec 32 := 1#32
def LOAD_FLAG_EXTERNAL_SURFACES : BitVec 32 := 2#32
def LOAD_FLAGS_KNOWN_MASK       : BitVec 32 := LOAD_FLAG_SURFACES ||| LOAD_FLAG_EXTERNAL_SURFACES

/-- `DRM_ANE_H16_EXEC` / `DRM_ANE_H16_EXEC_SYNC` flag bits (`uapi/drm/ane_accel.h`, `internal/ane/external.go`). -/
def EXEC_FLAG_IN_PLACE         : BitVec 32 := 1#32
def EXEC_SYNC_OUT_FENCE        : BitVec 32 := 2#32
def EXEC_SYNC_FLAGS_KNOWN_MASK : BitVec 32 := EXEC_FLAG_IN_PLACE ||| EXEC_SYNC_OUT_FENCE

/-- `DRM_IOCTL_ANE_H16_SURFACE_CREATE` flag bits (`DRM_CLOEXEC`, `DRM_RDWR`). -/
def SURFACE_FLAG_CLOEXEC     : BitVec 32 := AsmCore.O_CLOEXEC_W32
def SURFACE_FLAG_RDWR        : BitVec 32 := O_RDWR_W32
def SURFACE_FLAGS_KNOWN_MASK : BitVec 32 := SURFACE_FLAG_CLOEXEC ||| SURFACE_FLAG_RDWR

/-- Maximum valid `bank_count` accepted by Linux `accel/ane` (`1..8`; `0` aliases `1`). -/
def ANE_MAX_BANKS : Nat := 8

/-- Apple Silicon Linux 16 KiB host page size (`0x4000`, `internal/ane/ane.go`). -/
def ANE_PAGE_SIZE_16K : Nat := 0x4000

/-- Round `n` up to a multiple of `ANE_PAGE_SIZE_16K` (`16384`). -/
def alignUp16K (n : Nat) : Nat :=
  ((n + ANE_PAGE_SIZE_16K - 1) / ANE_PAGE_SIZE_16K) * ANE_PAGE_SIZE_16K

/-- Linux errno constants (`include/uapi/asm-generic/errno-base.h`). -/
def EINTR  : BitVec 64 := 4#64
def EACCES : BitVec 64 := 13#64
def EBUSY  : BitVec 64 := 16#64

/-- Linux `poll` event/revent flags (`include/uapi/asm-generic/poll.h`). -/
def POLLIN  : BitVec 16 := 0x0001#16
def POLLHUP : BitVec 16 := 0x0010#16

/-- Linux AArch64 `__NR_munmap` (`215`) and `__NR_mmap` (`222`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_MUNMAP : BitVec 64 := 215#64
def SYS_MMAP   : BitVec 64 := 222#64

/-- Linux `mmap` protection, shared-mapping flags, and lowest non-fixed placement address
    (`include/uapi/asm-generic/mman-common.h`, `CONFIG_LSM_MMAP_MIN_ADDR = 65536`). -/
def PROT_READ             : BitVec 64 := 0x1#64
def PROT_WRITE            : BitVec 64 := 0x2#64
def PROT_RW               : BitVec 64 := 0x3#64
def MAP_SHARED            : BitVec 64 := 0x1#64
def MAP_PRIVATE_ANONYMOUS : BitVec 64 := 0x22#64
def MMAP_MIN_ADDR_16K     : Nat := 65536

-- ============================================================================
-- 2. Byte Conversions & Little-Endian Struct Readers/Writers over `Arm64.Memory`
-- ============================================================================

/-- Convert a `List (BitVec 8)` to a `ByteArray`. -/
def bytesToByteArray (bs : List (BitVec 8)) : ByteArray :=
  ByteArray.mk (bs.map fun b => b.toNat.toUInt8).toArray

/-- Convert a `ByteArray` to a `List (BitVec 8)`. -/
def byteArrayToBytes (ba : ByteArray) : List (BitVec 8) :=
  ba.data.toList.map fun b => BitVec.ofNat 8 b.toNat

/-- Read `count` consecutive 32-bit little-endian words starting at `addr`. -/
def readU32List (m : Memory) (addr : BitVec 64) : Nat → List (BitVec 32)
  | 0 => []
  | n + 1 => m.read32 addr :: readU32List m (addr + 4#64) n

/-- Read `count` consecutive 64-bit little-endian doublewords starting at `addr`. -/
def readU64List (m : Memory) (addr : BitVec 64) : Nat → List (BitVec 64)
  | 0 => []
  | n + 1 => m.read64 addr :: readU64List m (addr + 8#64) n

/-- Write a list of 32-bit little-endian words sequentially starting at `addr`. -/
def writeU32List (m : Memory) (addr : BitVec 64) : List (BitVec 32) → Memory
  | [] => m
  | w :: ws => writeU32List (m.write32 addr w) (addr + 4#64) ws

/-- Write a list of 64-bit little-endian doublewords sequentially starting at `addr`. -/
def writeU64List (m : Memory) (addr : BitVec 64) : List (BitVec 64) → Memory
  | [] => m
  | w :: ws => writeU64List (m.write64 addr w) (addr + 8#64) ws

/-- `struct drm_ane_h16_section` (16 bytes): `Kind (u32)`, `Size (u32)`, `DataPtr (u64)`. -/
structure H16Section where
  kind    : BitVec 32
  size    : BitVec 32
  dataPtr : BitVec 64
  deriving DecidableEq, Repr, Inhabited

/-- Read a 16-byte `H16Section` from `m` at `addr`. -/
def readH16Section (m : Memory) (addr : BitVec 64) : H16Section where
  kind    := m.read32 addr
  size    := m.read32 (addr + 4#64)
  dataPtr := m.read64 (addr + 8#64)

/-- Read `count` contiguous 16-byte `H16Section` descriptors starting at `addr`. -/
def readH16Sections (m : Memory) (addr : BitVec 64) : Nat → List H16Section
  | 0 => []
  | n + 1 => readH16Section m addr :: readH16Sections m (addr + 16#64) n

/-- `struct drm_ane_h16_load` full ABI v3 extended layout (248 bytes, `internal/ane/external.go`). -/
structure H16LoadExtArgs where
  hwxPtr               : BitVec 64
  hwxSize              : BitVec 64
  sectionsPtr          : BitVec 64
  sectionCount         : BitVec 32
  flags                : BitVec 32
  surfaceCount         : BitVec 32
  bankCount            : BitVec 8
  reserved             : List (BitVec 8)
  surfaceSize          : List (BitVec 64)
  surfaceDirection     : List (BitVec 32)
  extSurfaceSize       : List (BitVec 64)
  extSurfaceDirection  : List (BitVec 32)
  externalSurfacesPtr  : BitVec 64
  externalSurfaceCount : BitVec 32
  externalPad          : BitVec 32
  deriving DecidableEq, Repr, Inhabited

/-- Read a 248-byte `H16LoadExtArgs` from `m` at `addr`. -/
def readH16LoadExtArgs (m : Memory) (addr : BitVec 64) : H16LoadExtArgs where
  hwxPtr               := m.read64 addr
  hwxSize              := m.read64 (addr + 0x08#64)
  sectionsPtr          := m.read64 (addr + 0x10#64)
  sectionCount         := m.read32 (addr + 0x18#64)
  flags                := m.read32 (addr + 0x1c#64)
  surfaceCount         := m.read32 (addr + 0x20#64)
  bankCount            := m.read8  (addr + 0x24#64)
  reserved             := m.readBytes (addr + 0x25#64) 3
  surfaceSize          := readU64List m (addr + 0x28#64) ANE_MAX_SURFACES
  surfaceDirection     := readU32List m (addr + 0x48#64) ANE_MAX_SURFACES
  extSurfaceSize       := readU64List m (addr + 0x58#64) ANE_MAX_SURFACES_EXT
  extSurfaceDirection  := readU32List m (addr + 0xb8#64) ANE_MAX_SURFACES_EXT
  externalSurfacesPtr  := m.read64 (addr + 0xe8#64)
  externalSurfaceCount := m.read32 (addr + 0xf0#64)
  externalPad          := m.read32 (addr + 0xf4#64)

/-- Write the kernel-populated surface metadata (`surfaceCount`, `surfaceSize[0..3]`,
    `surfaceDirection[0..3]`, `extSurfaceSize[0..11]`, `extSurfaceDirection[0..11]`) back into
    an `H16LoadExtArgs` struct in user memory at `addr`. -/
def writeH16LoadExtSurfaceInfo (m : Memory) (addr : BitVec 64)
    (surfaces : Array ValidatedSurface) : Memory :=
  let surfList := surfaces.toList
  let primary := surfList.take ANE_MAX_SURFACES
  let ext     := (surfList.drop ANE_MAX_SURFACES).take ANE_MAX_SURFACES_EXT
  let padU64 (xs : List (BitVec 64)) (n : Nat) : List (BitVec 64) :=
    xs ++ List.replicate (n - xs.length) 0#64
  let padU32 (xs : List (BitVec 32)) (n : Nat) : List (BitVec 32) :=
    xs ++ List.replicate (n - xs.length) 0#32
  let m := m.write32 (addr + 0x20#64) (BitVec.ofNat 32 surfList.length)
  let m := writeU64List m (addr + 0x28#64)
    (padU64 (primary.map fun s => BitVec.ofNat 64 s.span.toNat) ANE_MAX_SURFACES)
  let m := writeU32List m (addr + 0x48#64)
    (padU32 (primary.map fun s => BitVec.ofNat 32 s.direction.toUInt32.toNat) ANE_MAX_SURFACES)
  let m := writeU64List m (addr + 0x58#64)
    (padU64 (ext.map fun s => BitVec.ofNat 64 s.span.toNat) ANE_MAX_SURFACES_EXT)
  writeU32List m (addr + 0xb8#64)
    (padU32 (ext.map fun s => BitVec.ofNat 32 s.direction.toUInt32.toNat) ANE_MAX_SURFACES_EXT)

/-- `struct drm_ane_h16_exec` (16 bytes): `BuffersPtr (u64)`, `Count (u32)`, `Flags (u32)`. -/
structure H16ExecArgs where
  buffersPtr : BitVec 64
  count      : BitVec 32
  flags      : BitVec 32
  deriving DecidableEq, Repr, Inhabited

/-- Read a 16-byte `H16ExecArgs` from `m` at `addr`. -/
def readH16ExecArgs (m : Memory) (addr : BitVec 64) : H16ExecArgs where
  buffersPtr := m.read64 addr
  count      := m.read32 (addr + 0x08#64)
  flags      := m.read32 (addr + 0x0c#64)

/-- `struct drm_ane_h16_buffer` (16 bytes): `Ptr (u64)`, `Size (u64)`. -/
structure H16Buffer where
  ptr  : BitVec 64
  size : BitVec 64
  deriving DecidableEq, Repr, Inhabited

/-- Read a 16-byte `H16Buffer` from `m` at `addr`. -/
def readH16Buffer (m : Memory) (addr : BitVec 64) : H16Buffer where
  ptr  := m.read64 addr
  size := m.read64 (addr + 0x08#64)

/-- Read `count` contiguous 16-byte `H16Buffer` descriptors starting at `addr`. -/
def readH16Buffers (m : Memory) (addr : BitVec 64) : Nat → List H16Buffer
  | 0 => []
  | n + 1 => readH16Buffer m addr :: readH16Buffers m (addr + 16#64) n

/-- `struct drm_ane_h16_surface_create` (16 bytes, `internal/ane/external.go`):
    `Size (u64)`, `Flags (u32)`, `FD (s32)`. -/
structure H16SurfaceCreateArgs where
  size  : BitVec 64
  flags : BitVec 32
  fd    : BitVec 32
  deriving DecidableEq, Repr, Inhabited

/-- Read a 16-byte `H16SurfaceCreateArgs` from `m` at `addr`. -/
def readH16SurfaceCreateArgs (m : Memory) (addr : BitVec 64) : H16SurfaceCreateArgs where
  size  := m.read64 addr
  flags := m.read32 (addr + 0x08#64)
  fd    := m.read32 (addr + 0x0c#64)

/-- Write a 16-byte `H16SurfaceCreateArgs` to `m` at `addr`. -/
def writeH16SurfaceCreateArgs (m : Memory) (addr : BitVec 64) (a : H16SurfaceCreateArgs) : Memory :=
  ((m.write64 addr a.size).write32 (addr + 0x08#64) a.flags).write32 (addr + 0x0c#64) a.fd

/-- `struct drm_ane_h16_exec_sync` (32 bytes, `internal/ane/external.go`):
    `BuffersPtr (u64)`, `Count (u32)`, `Flags (u32)`, `InFenceFD (s32)`, `OutFenceFD (s32)`,
    `BankIdx (u8)`, `Reserved ([7]u8)`. -/
structure H16ExecSyncArgs where
  buffersPtr : BitVec 64
  count      : BitVec 32
  flags      : BitVec 32
  inFenceFd  : BitVec 32
  outFenceFd : BitVec 32
  bankIdx    : BitVec 8
  reserved   : List (BitVec 8)
  deriving DecidableEq, Repr, Inhabited

/-- Read a 32-byte `H16ExecSyncArgs` from `m` at `addr`. -/
def readH16ExecSyncArgs (m : Memory) (addr : BitVec 64) : H16ExecSyncArgs where
  buffersPtr := m.read64 addr
  count      := m.read32 (addr + 0x08#64)
  flags      := m.read32 (addr + 0x0c#64)
  inFenceFd  := m.read32 (addr + 0x10#64)
  outFenceFd := m.read32 (addr + 0x14#64)
  bankIdx    := m.read8  (addr + 0x18#64)
  reserved   := m.readBytes (addr + 0x19#64) 7

-- ============================================================================
-- 3. ANE & Extensible Vane Device State
-- ============================================================================

/-- A validated, strictly verified ANE H16/H17 program loaded onto an open `/dev/accel/accel0` fd.
    `externalSurfaces` records per-surface dma-buf fd bindings in physical HWX surface order
    when loaded with `LOAD_FLAG_EXTERNAL_SURFACES` (`[]` in copy mode). -/
structure AneLoadedProg where
  hwx              : ByteArray
  info             : HwxInfo
  summary          : TaskVerifySummary
  fps              : Array VerifiedTaskFootprint
  sections         : LoadSections
  externalSurfaces : List (Option (BitVec 64)) := []

/-- Session-scoped ANE dma-buf surface allocated via `DRM_IOCTL_ANE_H16_SURFACE_CREATE`.
    `leasedBy = some jobId` indicates an in-flight asynchronous `H16_EXEC_SYNC` job holds an
    exclusive DMA lease on this surface until its `sync_file` fence completes (while leased, any
    CPU mapping `[mappedBase, mappedBase + mappedLen)` is revoked to `Perm.protNone` and restored
    to `mappedPerm` upon fence completion). -/
structure AneDmabuf where
  size       : Nat
  writable   : Bool
  bytes      : List (BitVec 8)
  mappedBase : Option (BitVec 64) := none
  mappedLen  : Nat := 0
  mappedPerm : Option Perm := none
  leasedBy   : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

/-- In-flight or completed Linux `sync_file` out-fence created by `DRM_IOCTL_ANE_H16_EXEC_SYNC`.
    Carries the leased dma-buf descriptors and pending DMA output writes to commit atomically
    when `ppoll` or a chained `inFenceFd` completes the fence. -/
structure AneSyncFence where
  jobId          : Nat
  aneFd          : BitVec 64
  leasedDmabufs  : List (BitVec 64)
  pendingOutputs : List (BitVec 64 × List (BitVec 8))
  signaled       : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Static geometry of the host-server ping-pong `SHM_SLOT` shared memory region on `fd 3`. -/
structure ShmSlotLayout where
  numSlots   : Nat
  slotStride : Nat
  inOffset   : Nat
  inBytes    : Nat
  outOffset  : Nat
  outBytes   : Nat
  totalSize  : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Runtime backing state for the host-server ping-pong `SHM_SLOT` mapping (`fd 3`). -/
structure ShmSlotState where
  fd         : BitVec 64 := 3#64
  totalSize  : Nat
  numSlots   : Nat
  slotStride : Nat
  bytes      : List (BitVec 8)
  mappedBase : Option (BitVec 64) := none
  mappedLen  : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- Optional read-only external weights backing state on `fd 4`. -/
structure ExternalWeightsState where
  fd         : BitVec 64 := 4#64
  size       : Nat
  bytes      : List (BitVec 8)
  mappedBase : Option (BitVec 64) := none
  mappedLen  : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- Per-process Linux `accel/ane` device state:
    - `slots`: open `/dev/accel/accel0` descriptors (`some none` = open unloaded, `some (some prog)` = loaded).
    - `dmabufs`: session-scoped ANE dma-bufs with DMA lease tracking (`leasedBy`).
    - `fences`: Linux `sync_file` out-fences for depth-1 async execution overlap.
    - `shm`: optional ping-pong `SHM_SLOT` backing on `fd 3`.
    - `weights`: optional read-only external weights backing on `fd 4`.
    - `deviceFault`: optional errno returned by `openat("/dev/accel/accel0")` (modeling missing,
      busy, permission-denied, or faulted device nodes).
    - `loadsTotal`: cumulative successful `H16_LOAD_EXT` count (enforces H16's 1-program-per-boot
      constraint directly in `execIoctlH16LoadExtFor .h16`).
    - `nextJobId`: monotonically increasing fence/lease job identifier. -/
structure AneDeviceState where
  slots       : BitVec 64 → Option (Option AneLoadedProg) := fun _ => none
  dmabufs     : BitVec 64 → Option AneDmabuf := fun _ => none
  fences      : BitVec 64 → Option AneSyncFence := fun _ => none
  shm         : Option ShmSlotState := none
  weights     : Option ExternalWeightsState := none
  deviceFault : Option (BitVec 64) := none
  loadsTotal  : Nat := 0
  nextJobId   : Nat := 0

namespace AneDeviceState

/-- Empty ANE device state with no open handles. -/
def empty : AneDeviceState := { slots := fun _ => none }

/-- Update the stage slot bound to `/dev/accel/accel0` file descriptor `fd`. -/
def setSlot (st : AneDeviceState) (fd : BitVec 64) (v : Option (Option AneLoadedProg)) :
    AneDeviceState :=
  { st with slots := fun k => if k == fd then v else st.slots k }

/-- Update the dma-buf descriptor bound to `fd`. -/
def setDmabuf (st : AneDeviceState) (fd : BitVec 64) (v : Option AneDmabuf) :
    AneDeviceState :=
  { st with dmabufs := fun k => if k == fd then v else st.dmabufs k }

/-- Update the `sync_file` fence bound to `fd`. -/
def setFence (st : AneDeviceState) (fd : BitVec 64) (v : Option AneSyncFence) :
    AneDeviceState :=
  { st with fences := fun k => if k == fd then v else st.fences k }

/-- Update the ping-pong `SHM_SLOT` backing state. -/
def setShm (st : AneDeviceState) (v : Option ShmSlotState) : AneDeviceState :=
  { st with shm := v }

/-- Update the optional read-only external weights backing state. -/
def setWeights (st : AneDeviceState) (v : Option ExternalWeightsState) : AneDeviceState :=
  { st with weights := v }

/-- Bind a newly loaded program to `fd` and increment `loadsTotal`. -/
def withLoadedProg (st : AneDeviceState) (fd : BitVec 64) (prog : AneLoadedProg) :
    AneDeviceState :=
  { st.setSlot fd (some (some prog)) with loadsTotal := st.loadsTotal + 1 }

end AneDeviceState

/-- Extensible per-process Vane Linux 7.3 accelerator device state.
    Houses the ANE backend (`ane`) alongside future GPU device state without altering the
    top-level `vaneServerMachine` or `VaneServer` contract, plus a finite `-EINTR` interruption
    budget (`eintrBudget`) for relational pipe/poll semantics. -/
structure VaneDeviceState where
  ane         : AneDeviceState := AneDeviceState.empty
  eintrBudget : Nat := 0

namespace VaneDeviceState

/-- Initial empty device state at `execve(2)` time. -/
def empty : VaneDeviceState := { ane := AneDeviceState.empty }

/-- Update the ANE sub-state. -/
def setAne (dev : VaneDeviceState) (ane : AneDeviceState) : VaneDeviceState :=
  { dev with ane := ane }

/-- Consume one `-EINTR` interruption from `dev.eintrBudget`. -/
def consumeEintr (dev : VaneDeviceState) : VaneDeviceState :=
  { dev with eintrBudget := dev.eintrBudget - 1 }

end VaneDeviceState

/-- Driver-level observable events emitted by `AneH17` syscalls. -/
inductive AneEffect where
  | aneOpen          (fd : BitVec 64)
  | aneLoad          (fd : BitVec 64) (hwx : ByteArray)
  | aneExec          (fd : BitVec 64) (inputs : Array (Machine.Surface UInt16))
  | aneClose         (fd : BitVec 64)
  | aneSurfaceCreate (fd : BitVec 64) (size : Nat)
  | aneExecSync      (fd : BitVec 64) (inputs : Array (Machine.Surface UInt16)) (outFence : Option (BitVec 64))
  | aneFenceWait     (fenceFd : BitVec 64)

-- ============================================================================
-- 4. Pure Section, Buffer, DMA-buf, Fence, and Mapping Range Helpers
-- ============================================================================

/-- Check that `[addr, addr + len)` lies inside the 48-bit user virtual address space. -/
def userRangeOk (addr : BitVec 64) (len : Nat) : Bool :=
  decide (addr.toNat + len ≤ USER_VA_LIMIT)

/-- Outcome of reading and assembling the 4 host-built LOAD sections from user memory. -/
inductive ReadSectionsResult where
  | ok (secs : LoadSections)
  | efault
  | einval

/-- Read one section's bytes by kind from the 4-element `H16Section` list. -/
def findSectionByKind (m : Memory) (secs : List H16Section) (kind : BitVec 32) :
    Except Bool ByteArray :=
  match secs.find? (·.kind == kind) with
  | none => .error false
  | some sec =>
    let sz := sec.size.toNat
    if sz < minSectionSize || sz > maxSectionSize || sz % 4 != 0 then
      .error false
    else if !userRangeOk sec.dataPtr sz || !m.canRead sec.dataPtr sz then
      .error true
    else
      .ok (bytesToByteArray (m.readBytes sec.dataPtr sz))

/-- Read and assemble all 4 required ABI v3 LOAD sections from user memory. -/
def readLoadSections (m : Memory) (secs : List H16Section) : ReadSectionsResult :=
  match findSectionByKind m secs SECTION_GENERIC,
        findSectionByKind m secs SECTION_OPERATION,
        findSectionByKind m secs SECTION_PROCEDURE,
        findSectionByKind m secs SECTION_TEXT_PROPERTIES with
  | .ok gen, .ok op, .ok proc, .ok tprop =>
    .ok { generic := gen, operation := op, procedure := proc, textProperties := tprop }
  | .error true, _, _, _ | _, .error true, _, _ | _, _, .error true, _ | _, _, _, .error true =>
    .efault
  | _, _, _, _ => .einval

/-- Result of validating `externalSurfacesPtr` dma-buf bindings for `LOAD_FLAG_EXTERNAL_SURFACES`. -/
inductive CheckExtSurfacesResult where
  | ok (bound : List (Option (BitVec 64)))
  | eacces
  | ebusy
  | einval

/-- Validate per-surface external dma-buf descriptors against HWX surface layouts and permissions
    matching Linux 7.3 `drivers/accel/ane/ane_h16_accel.c:547-552`:
    - `-1` (`0xffffffff#32`) requests a driver-allocated internal surface (`none`).
    - Any other negative fd (`< -1`) or non-dmabuf/closed fd returns `-EINVAL`.
    - Duplicate dma-buf fds across any two surfaces (input or output) return `-EINVAL`.
    - Read-only dma-buf bound to an output surface returns `-EACCES`.
    - Active DMA-leased dma-buf returns `-EBUSY`. -/
def checkExternalSurfacesAux (fs : AsmCore.FsState) (ane : AneDeviceState) :
    List (ValidatedSurface × BitVec 32) → List (Option (BitVec 64)) → List (BitVec 64) →
    CheckExtSurfacesResult
  | [], acc, _ => .ok acc.reverse
  | (surf, rawFd) :: rest, acc, seenFds =>
    if rawFd == 0xffffffff#32 then
      checkExternalSurfacesAux fs ane rest (none :: acc) seenFds
    else if rawFd.slt 0#32 then
      .einval
    else
      let dmabufFd := rawFd.zeroExtend 64
      if seenFds.contains dmabufFd then
        .einval
      else
        match fs.fds dmabufFd, ane.dmabufs dmabufFd with
        | some desc, some db =>
          if desc.kind != .custom ANE_DMABUF_TAG then .einval
          else if db.leasedBy.isSome then .ebusy
          else
            let reqSize := alignUp16K (max surf.vmSize.toNat surf.span.toNat)
            if db.size < reqSize then .einval
            else
              match surf.direction with
              | .output =>
                if !db.writable then .eacces
                else checkExternalSurfacesAux fs ane rest (some dmabufFd :: acc) (dmabufFd :: seenFds)
              | .input =>
                checkExternalSurfacesAux fs ane rest (some dmabufFd :: acc) (dmabufFd :: seenFds)
        | _, _ => .einval

/-- Result of validating `H16Exec` buffer descriptors against the loaded HWX surfaces. -/
inductive CheckExecBufsResult where
  | ok
  | efault
  | einval

/-- Check that every `(surf, buf)` pair has exact byte size `surf.span`, lies inside user VA
    space, and has readable memory for inputs / writable memory for outputs. -/
def checkExecBuffers (m : Memory) :
    List (ValidatedSurface × H16Buffer) → CheckExecBufsResult
  | [] => .ok
  | (surf, buf) :: rest =>
    if buf.size.toNat != surf.span.toNat then
      .einval
    else if !userRangeOk buf.ptr buf.size.toNat then
      .efault
    else
      let accessOk :=
        match surf.direction with
        | .input  => m.canRead buf.ptr buf.size.toNat
        | .output => m.canWrite buf.ptr buf.size.toNat
      if !accessOk then .efault
      else checkExecBuffers m rest

/-- Read all input surfaces (in exact HWX input-surface order) from user memory `m` as
    little-endian FP16 `Machine.Surface UInt16` arrays. -/
def readExecInputSurfaces (m : Memory) :
    List (ValidatedSurface × H16Buffer) → Except String (List (Machine.Surface UInt16))
  | [] => .ok []
  | (surf, buf) :: rest =>
    match surf.direction with
    | .input =>
      let raw := bytesToByteArray (m.readBytes buf.ptr buf.size.toNat)
      match surfaceOfBytes (α := UInt16) raw with
      | .ok sf => (readExecInputSurfaces m rest).map (sf :: ·)
      | .error e => .error e
    | .output => readExecInputSurfaces m rest

/-- Write all output surfaces (in exact HWX output-surface order) back into user memory `m` as
    little-endian FP16 bytes (`bytesOfSurface`). -/
def writeExecOutputSurfaces (m : Memory) :
    List (ValidatedSurface × H16Buffer) → List (Machine.Surface UInt16) → Option Memory
  | [], [] => some m
  | (surf, buf) :: rest, outs =>
    match surf.direction with
    | .input => writeExecOutputSurfaces m rest outs
    | .output =>
      match outs with
      | [] => none
      | outSurf :: restOuts =>
        let outBytes := byteArrayToBytes (bytesOfSurface outSurf)
        if outBytes.length == buf.size.toNat then
          writeExecOutputSurfaces (m.writeBytes buf.ptr outBytes) rest restOuts
        else
          none
  | [], _ :: _ => none

/-- Update architectural permission on all non-frozen mapped bytes in `[base, base + len)`,
    preserving byte values and VM metadata (`lazyFree`, `anon`). Never touches frozen bytes. -/
def setRangePermNonFrozen (m : Memory) (base : BitVec 64) (len : Nat) (p : Perm) : Memory :=
  ⟨fun a =>
    if (a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen then
      some (some (p, { lazyFree := m.isLazyFree a, anon := m.isAnon a }), m.read8 a)
    else
      m.cells a⟩

/-- Revoke CPU access (`Perm.protNone`) across all mapped pages of `fds` while an asynchronous
    ANE DMA job holds an exclusive lease on them. -/
def revokeDmabufMaps (mem : Memory) (ane : AneDeviceState) (fds : List (BitVec 64)) : Memory :=
  fds.foldl (fun m d =>
    match ane.dmabufs d with
    | some db =>
      match db.mappedBase with
      | some base => setRangePermNonFrozen m base db.mappedLen Perm.protNone
      | none => m
    | none => m) mem

/-- Restore saved CPU mapping permissions (`db.mappedPerm`) across all mapped pages of `fds` when
    their asynchronous ANE DMA lease completes. -/
def restoreDmabufMaps (mem : Memory) (ane : AneDeviceState) (fds : List (BitVec 64)) : Memory :=
  fds.foldl (fun m d =>
    match ane.dmabufs d with
    | some db =>
      match db.mappedBase, db.mappedPerm with
      | some base, some p => setRangePermNonFrozen m base db.mappedLen p
      | _, _ => m
    | none => m) mem

/-- Update the prefix of a dma-buf's backing byte list with `outBytes`, preserving the trailing
    padding up to `db.size`. -/
def overwriteDmabufPrefix (old outBytes : List (BitVec 8)) : List (BitVec 8) :=
  outBytes ++ old.drop outBytes.length

/-- Apply pending DMA output writes to both `ane.dmabufs` and any live CPU `mmap` in `mem`. -/
def commitDmabufOutputs (mem : Memory) (ane : AneDeviceState) :
    List (BitVec 64 × List (BitVec 8)) → Option (Memory × AneDeviceState)
  | [] => some (mem, ane)
  | (dmabufFd, outBytes) :: rest =>
    match ane.dmabufs dmabufFd with
    | none => none
    | some db =>
      if !db.writable || outBytes.length > db.size then
        none
      else
        let db' := { db with bytes := overwriteDmabufPrefix db.bytes outBytes }
        let ane' := ane.setDmabuf dmabufFd (some db')
        match db.mappedBase with
        | none => commitDmabufOutputs mem ane' rest
        | some base =>
          if outBytes.length ≤ db.mappedLen && mem.canWrite base outBytes.length then
            commitDmabufOutputs (mem.writeBytes base outBytes) ane' rest
          else
            none

/-- Set `leasedBy` on a list of dma-buf descriptors in `ane`. -/
def setDmabufLeases (ane : AneDeviceState) (fds : List (BitVec 64)) (lease : Option Nat) :
    AneDeviceState :=
  fds.foldl (fun acc d =>
    match acc.dmabufs d with
    | some db => acc.setDmabuf d (some { db with leasedBy := lease })
    | none => acc) ane

/-- Complete an in-flight `AneSyncFence` on `fenceFd`: restores CPU mapping permissions on leased
    dma-bufs, commits pending DMA outputs into both backing dma-bufs and CPU `mmap` views,
    releases all DMA leases, and marks `signaled := true`. -/
def completeSyncFence (mem : Memory) (ane : AneDeviceState) (fenceFd : BitVec 64) :
    Option (Memory × AneDeviceState) :=
  match ane.fences fenceFd with
  | none => none
  | some fence =>
    if fence.signaled then
      some (mem, ane)
    else
      let memRestored := restoreDmabufMaps mem ane fence.leasedDmabufs
      match commitDmabufOutputs memRestored ane fence.pendingOutputs with
      | none => none
      | some (mem1, ane1) =>
        let ane2 := setDmabufLeases ane1 fence.leasedDmabufs none
        let ane3 := ane2.setFence fenceFd (some { fence with signaled := true })
        some (mem1, ane3)

/-- Extract concrete dma-buf fd list if all surfaces of `prog` are externally bound. -/
def extractAllBoundDmabufs : List (Option (BitVec 64)) → Option (List (BitVec 64))
  | [] => some []
  | none :: _ => none
  | some fd :: rest => (extractAllBoundDmabufs rest).map (fd :: ·)

/-- Result of validating externally bound dma-bufs prior to `H16_EXEC_SYNC`. -/
inductive CheckSyncDmabufsResult where
  | ok
  | ebadf
  | ebusy
  | einval
  | efault

/-- Check that every bound `(surf, dmabufFd)` is open, unleased, sized `≥ surf.span`, and has
    compatible CPU mapping coverage and permissions (if mapped). -/
def checkSyncDmabufs (mem : Memory) (ane : AneDeviceState) :
    List (ValidatedSurface × BitVec 64) → CheckSyncDmabufsResult
  | [] => .ok
  | (surf, dmabufFd) :: rest =>
    match ane.dmabufs dmabufFd with
    | none => .ebadf
    | some db =>
      if db.leasedBy.isSome then .ebusy
      else if db.size < surf.span.toNat then .einval
      else
        match surf.direction with
        | .input =>
          let readOk := match db.mappedBase with
            | some base => surf.span.toNat ≤ db.mappedLen && mem.canRead base surf.span.toNat
            | none => true
          if !readOk then .efault
          else checkSyncDmabufs mem ane rest
        | .output =>
          if !db.writable then .einval
          else
            let writeOk := match db.mappedBase with
              | some base => surf.span.toNat ≤ db.mappedLen && mem.canWrite base surf.span.toNat
              | none => true
            if !writeOk then .efault
            else checkSyncDmabufs mem ane rest

/-- Read all FP16 input surfaces from externally bound dma-bufs (live CPU `mmap` bytes when
    mapped, else backing `db.bytes`). -/
def readSyncInputSurfaces (mem : Memory) (ane : AneDeviceState) :
    List (ValidatedSurface × BitVec 64) → Except String (List (Machine.Surface UInt16))
  | [] => .ok []
  | (surf, dmabufFd) :: rest =>
    match surf.direction with
    | .output => readSyncInputSurfaces mem ane rest
    | .input =>
      match ane.dmabufs dmabufFd with
      | none => .error "missing input dmabuf"
      | some db =>
        let rawBytes := match db.mappedBase with
          | some base => mem.readBytes base surf.span.toNat
          | none => db.bytes.take surf.span.toNat
        match surfaceOfBytes (α := UInt16) (bytesToByteArray rawBytes) with
        | .ok sf => (readSyncInputSurfaces mem ane rest).map (sf :: ·)
        | .error e => .error e

/-- Pair evaluated output FP16 surfaces with their bound output dma-buf fds and raw bytes. -/
def pairSyncOutputBytes :
    List (ValidatedSurface × BitVec 64) → List (Machine.Surface UInt16) →
    Option (List (BitVec 64 × List (BitVec 8)))
  | [], [] => some []
  | (surf, dmabufFd) :: rest, outs =>
    match surf.direction with
    | .input => pairSyncOutputBytes rest outs
    | .output =>
      match outs with
      | [] => none
      | outSurf :: restOuts =>
        let outBytes := byteArrayToBytes (bytesOfSurface outSurf)
        if outBytes.length == surf.span.toNat then
          (pairSyncOutputBytes rest restOuts).map ((dmabufFd, outBytes) :: ·)
        else
          none
  | [], _ :: _ => none

/-- Valid 16 KiB-aligned unmapped placement `[base, base + size)` within user VA space. -/
def ValidMmapAddr16K (m : Memory) (base : BitVec 64) (size : Nat) : Prop :=
  0 < size ∧
  size % ANE_PAGE_SIZE_16K = 0 ∧
  MMAP_MIN_ADDR_16K ≤ base.toNat ∧
  base.toNat % ANE_PAGE_SIZE_16K = 0 ∧
  base.toNat + size ≤ USER_VA_LIMIT ∧
  m.canMap base size = true

/-- Unmap all non-frozen bytes of `[base, base + len)`, leaving frozen bytes unchanged. -/
def unmapRangeNonFrozen (m : Memory) (base : BitVec 64) (len : Nat) : Memory :=
  ⟨fun a => if (a - base).toNat < len && !(m.perm a).frozen then none else m.cells a⟩

/-- Map currently unmapped bytes of `[base, base + size)` with architectural permission `p`
    (non-anonymous file/device-backed) initialized from `bs` (zero-padded to `size`).
    Never touches frozen or already-mapped bytes. -/
def mapBytesWithPerm (m : Memory) (base : BitVec 64) (size : Nat) (p : Perm)
    (bs : List (BitVec 8)) : Memory :=
  let arr := bs.toArray
  ⟨fun a =>
    let off := (a - base).toNat
    if off < size && !(m.perm a).mapped then
      let b := arr.getD off 0#8
      some (some (p, { lazyFree := false, anon := false }), b)
    else
      m.cells a⟩

/-- Check whether two half-open byte intervals `[a1, a1 + l1)` and `[a2, a2 + l2)` overlap. -/
def rangesOverlap (a1 l1 a2 l2 : Nat) : Bool :=
  l1 > 0 && l2 > 0 && a1 < a2 + l2 && a2 < a1 + l1

/-- Find an open `ANE_DMABUF_TAG` descriptor whose live mapping overlaps `[addr, addr + size)`. -/
def findOverlappingDmabuf (ane : AneDeviceState) (addr : BitVec 64) (size : Nat) :
    Option (BitVec 64 × AneDmabuf) :=
  (List.range AsmCore.FsState.maxOpenFds).findSome? fun i =>
    let fd := BitVec.ofNat 64 i
    match ane.dmabufs fd with
    | some db =>
      match db.mappedBase with
      | some base =>
        if rangesOverlap addr.toNat size base.toNat db.mappedLen then some (fd, db) else none
      | none => none
    | none => none

end Vane.Spec.Drivers.AneH17
