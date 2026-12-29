module

public import Vane.Elf.AArch64Emit
import Vane.Elf.Common
public import Vane.UnifiedChain
public import Vane.Spec.VaneServer
import Vane.Frontend.Lower

public section

/-!
# Persistent `VaneServer` Static `aarch64-linux` ELF64 Emitter (`Vane.Elf.ServerEmit`)

Compiles a semantically verified `VerifiedUnifiedChain` (or raw ONNX bytes via
`Vane.Frontend.Lower.compileOnnxBytes`) into a standalone 2-segment static `aarch64-linux`
ELF64 persistent server executable (`ET_EXEC`, `EM_AARCH64 = 183`, `p_align = 0x10000`,
Apple Silicon 16 KiB page-safe) implementing the framed binary protocol and ping-pong
`SHM_SLOT` (`fd 3`) contract of `Vane.Spec.VaneServer`:

- **Startup**:
  1. Opens `/dev/accel/accel0` and calls `IOCTL_ANE_H16_LOAD_EXT` once per program slot
     (failing closed on any device/load error by closing opened ANE fds and exiting with `3`).
  2. Maps inherited `SHM_SLOT` (`fd 3`) via `mmap(0, shmTotalSize, PROT_READ|PROT_WRITE, MAP_SHARED, 3, 0)`
     into `x28` (failing closed with `exit 3` on `mmap` failure).
- **Persistent Framed Request Loop (`req_loop`)**:
  - Reads exact 16-byte `VanePacketHeader` with partial-`read` and `-EINTR` (`-4`) retry.
    Clean `EOF` at byte 0 exits `0`; mid-header `EOF` or error exits `1`.
  - Unrecognized `tag ≠ TAG_RUN_SLOT (1)` responds in-band with 20-byte `TAG_ERR(reqId, ERR_BAD_TAG=5)`
    without reading payload bytes and stays alive.
  - Reads exact 4-byte `shmSlotIdx` with partial-`read` and `-EINTR` retry (`EOF`/error → `exit 1`).
  - Out-of-range `shmSlotIdx ≥ 2` responds in-band with `TAG_ERR(reqId, ERR_BAD_SLOT=3)` and stays alive.
  - Evaluates compile-time FP16 guards directly on `[inPtr, inPtr + inBytes)` BEFORE mutating BSS or
    dispatching ANE: Pass 1 checks `reqNonNaN` (`ERR_FP16_NAN = 1`); Pass 2 checks `reqNeNorm`
    (`ERR_FP16_NENORM = 2`). Rejections emit `TAG_ERR` in-band and keep the server alive.
  - Copies `[inPtr, inPtr + inBytes)` into `.bss` `inBase`, executes all stages via `H16_EXEC`
    (with optional pre-step packed copies), gathers multi-output graphs if needed, copies `.bss`
    `outBase` into `[outPtr, outPtr + outBytes)` inside `shmSlotIdx` (leaving the other ping-pong
    slot bit-for-bit untouched), and sends 20-byte `TAG_SLOT_DONE(reqId, shmSlotIdx)` with
    partial-`write` + `-EINTR` retry.
- **Clean Shutdown**: `munmap(shmBase, shmTotalSize)` (if mapped), `close` all opened ANE fds,
  `exit_group(code)`.

Pure Lean 4 stdlib (zero `Lean.Loop.forIn` / `while`, zero `partial`/`unsafe`).
-/

namespace Vane.Elf

open Vane.Elf.AArch64
open Vane.Hwx
open Vane.Sections
open Vane.Backend.Partition
open Vane.VerifyChain
open Vane.VerifiedHwx
open Vane.UnifiedChain
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Drivers.AneH17

/-- Maximum loaded ANE program slots for `VaneServer` (`fds 0,1,2` = stdio, `fd 3` = `SHM_SLOT`,
    so `4..1023` leaves at most `1020` open ANE descriptors). -/
def MAX_SERVER_PROGRAM_SLOTS : Nat := 1020

/-- Maximum `SHM_SLOT` backing size (256 MiB), ensuring `ValidMmapAddr16K` is always satisfiable. -/
def MAX_SHM_BYTES : Nat := 256 * 1024 * 1024

/-- Number of ping-pong `SHM_SLOT` slots in `VaneServer` (`0` and `1`). -/
def SERVER_NUM_SHM_SLOTS : Nat := 2

/-!
`ServerConfigHeader` layout at fixed `CFG_VADDR = 0x400800` (19 × `u64` = 152 bytes):
- `+0x00` (`imm12=0`):  `devPathAddr`      (u64) — `"/dev/accel/accel0\0"`
- `+0x08` (`imm12=1`):  `numSlots`         (u64) — number of stage HWX programs (`1..1020`)
- `+0x10` (`imm12=2`):  `slotTableAddr`    (u64) — `slotTable[numSlots]`, 32 B each
- `+0x18` (`imm12=3`):  `numSteps`         (u64) — number of execution steps per frame (`>= 1`)
- `+0x20` (`imm12=4`):  `stepTableAddr`    (u64) — `stepTable[numSteps]`, 48 B each
- `+0x28` (`imm12=5`):  `inBase`           (u64) — contiguous `.bss` graph input frame buffer
- `+0x30` (`imm12=6`):  `totalInputBytes`  (u64) — input frame byte length (`> 0`, multiple of 64)
- `+0x38` (`imm12=7`):  `outBase`          (u64) — contiguous `.bss` graph output frame buffer
- `+0x40` (`imm12=8`):  `totalOutputBytes` (u64) — output frame byte length (`> 0`, multiple of 64)
- `+0x48` (`imm12=9`):  `outCopyTableAddr` (u64) — optional output gather `CopyOp[]` (`32 B` each)
- `+0x50` (`imm12=10`): `outCopyCount`     (u64) — number of output gather copy entries (`0` for direct)
- `+0x58` (`imm12=11`): `reqNonNaN`        (u64) — `0` or `1` (`ERR_FP16_NAN` guard enabled)
- `+0x60` (`imm12=12`): `slotFdsAddr`      (u64) — `.bss` `u64 slotFds[numSlots]`
- `+0x68` (`imm12=13`): `loadArgsAddr`     (u64) — `.bss` `H16LoadExtArgs` (248 B), followed at `+256` by `H16ExecArgs`
- `+0x70` (`imm12=14`): `reqNeNorm`        (u64) — `0` or `1` (`ERR_FP16_NENORM` guard enabled)
- `+0x78` (`imm12=15`): `reqBufAddr`       (u64) — `.bss` 64 B scratch (`reqBuf[32]` + `respBuf[32]`)
- `+0x80` (`imm12=16`): `shmSlotStride`    (u64) — `shmSlotLayout.slotStride`
- `+0x88` (`imm12=17`): `shmOutOffset`     (u64) — `shmSlotLayout.outOffset`
- `+0x90` (`imm12=18`): `shmTotalSize`     (u64) — `shmSlotLayout.totalSize`
-/

/-- Symbolic AArch64 assembly of the fixed persistent `VaneServer` `_start` entrypoint. -/
def serverStartAsmItems : List AsmItem := [
  -- Phase 0: Load persistent pointers from ServerConfigHeader at CFG_VADDR = 0x400800
  .op (.movz64 x19 (lo16 CFG_VADDR) 0#2),
  .op (.movk64 x19 (hi16 CFG_VADDR) 1#2),
  .op (.ldr64Imm x20 x19 12#12),          -- x20 = slotFdsAddr
  .op (.movz64 x21 0#16 0#2),             -- x21 = loadedCount = 0
  .op (.ldr64Imm x23 x19 13#12),          -- x23 = loadArgsAddr (execArgsAddr = x23 + 256)
  .op (.ldr64Imm x24 x19 1#12),           -- x24 = numSlots
  .op (.ldr64Imm x25 x19 3#12),           -- x25 = numSteps
  .op (.ldr64Imm x26 x19 2#12),           -- x26 = slotPtr = slotTableAddr
  .op (.movz64 x28 0#16 0#2),             -- x28 = shmBase = 0 (unmapped)

  -- Phase 1: Startup — open /dev/accel/accel0 and H16_LOAD_EXT each program slot once
  .label "load_loop",
  .op (.cmpReg64 x21 x24),
  .bCondTo .hs "mmap_shm",

  -- openat(AT_FDCWD (-100), devPathAddr, O_RDWR | O_CLOEXEC (0x80002), 0)
  .op (.movn64 x0 ABI_AT_FDCWD_NOT 0#2),
  .op (.ldr64Imm x1 x19 0#12),
  .op (.movz64 x2 (lo16 ABI_O_RDWR_CLOEXEC) 0#2),
  .op (.movk64 x2 (hi16 ABI_O_RDWR_CLOEXEC) 1#2),
  .op (.movz64 x3 0#16 0#2),
  .op (.movz64 x8 ABI_SYS_OPENAT 0#2),
  .op .svc0,
  .op (.cmpImm64 x0 0#12),
  .bCondTo .lt "shutdown_err_3",

  -- Record open fd in slotFds[x21] and increment loadedCount so failure closes it cleanly
  .op (.addRegLsl64 x9 x20 x21 3#6),
  .op (.str64Imm x0 x9 0#12),
  .op (.movReg64 x10 x0),
  .op (.addImm64 x21 x21 1#12),

  -- Zero 248 bytes (31 u64 words) of H16LoadExtArgs at x23
  .op (.movReg64 x9 x23),
  .op (.movz64 x11 31#16 0#2),
  .label "zero_load_args",
  .op (.str64Imm xzr x9 0#12),
  .op (.addImm64 x9 x9 8#12),
  .op (.subImm64 x11 x11 1#12),
  .cbnzTo x11 "zero_load_args",

  -- Populate H16LoadExtArgs from slotTable entry at x26
  .op (.ldr64Imm x9 x26 0#12),            -- hwxPtr
  .op (.str64Imm x9 x23 0#12),            -- loadArgs.hwxPtr (+0x00)
  .op (.ldr64Imm x9 x26 1#12),            -- hwxSize
  .op (.str64Imm x9 x23 1#12),            -- loadArgs.hwxSize (+0x08)
  .op (.ldr64Imm x9 x26 2#12),            -- sectionsPtr
  .op (.str64Imm x9 x23 2#12),            -- loadArgs.sectionsPtr (+0x10)
  .op (.movz64 x9 4#16 0#2),              -- sectionCount = 4 (lo32), flags = 0 (hi32)
  .op (.str64Imm x9 x23 3#12),            -- loadArgs.sectionCount / flags (+0x18..+0x1f)

  -- ioctl(fd, IOCTL_ANE_H16_LOAD_EXT, loadArgsAddr)
  .op (.movReg64 x0 x10),
  .op (.movz64 x1 (lo16 ABI_IOCTL_H16_LOAD_EXT) 0#2),
  .op (.movk64 x1 (hi16 ABI_IOCTL_H16_LOAD_EXT) 1#2),
  .op (.movReg64 x2 x23),
  .op (.movz64 x8 ABI_SYS_IOCTL 0#2),
  .op .svc0,
  .op (.cmpImm64 x0 0#12),
  .bCondTo .lt "shutdown_err_3",

  .op (.addImm64 x26 x26 32#12),
  .bTo "load_loop",

  -- Phase 1b: mmap inherited SHM_SLOT (fd = 3)
  .label "mmap_shm",
  .op (.movz64 x0 0#16 0#2),              -- addr = NULL
  .op (.ldr64Imm x1 x19 18#12),           -- len = shmTotalSize
  .op (.movz64 x2 3#16 0#2),              -- prot = PROT_READ | PROT_WRITE (3)
  .op (.movz64 x3 1#16 0#2),              -- flags = MAP_SHARED (1)
  .op (.movz64 x4 3#16 0#2),              -- fd = 3 (SHM_SLOT)
  .op (.movz64 x5 0#16 0#2),              -- offset = 0
  .op (.movz64 x8 ABI_SYS_MMAP 0#2),
  .op .svc0,
  .op (.cmpImm64 x0 0#12),
  .bCondTo .lt "shutdown_err_3",
  .op (.movReg64 x28 x0),                 -- x28 = shmBase

  -- Phase 2: Persistent Framed Request Loop (`ServerInv` invariant point)
  .label "req_loop",
  .op (.ldr64Imm x15 x19 15#12),          -- x15 = reqBufAddr
  .op (.movReg64 x9 x15),                 -- ptr = reqBuf
  .op (.movz64 x10 16#16 0#2),            -- rem = 16 (VANE_HEADER_SIZE)
  .op (.movz64 x11 0#16 0#2),             -- got = 0
  .op (.movn64 x14 3#16 0#2),             -- x14 = -4 (-EINTR)

  .label "read_hdr_loop",
  .cbzTo x10 "hdr_read_done",
  .op (.movz64 x0 0#16 0#2),              -- fd = 0 (stdin)
  .op (.movReg64 x1 x9),
  .op (.movReg64 x2 x10),
  .op (.movz64 x8 ABI_SYS_READ 0#2),
  .op .svc0,
  .op (.cmpReg64 x0 x14),                 -- ret == -EINTR?
  .bCondTo .eq "read_hdr_loop",
  .cbzTo x0 "hdr_eof",                    -- ret == 0 (EOF)?
  .op (.cmpImm64 x0 0#12),                -- ret < 0 (error)?
  .bCondTo .lt "shutdown_trunc",
  .op (.addRegLsl64 x9 x9 x0 0#6),        -- ptr += ret
  .op (.addRegLsl64 x11 x11 x0 0#6),      -- got += ret
  .op (.subReg64 x10 x10 x0),             -- rem -= ret
  .bTo "read_hdr_loop",

  .label "hdr_eof",
  .cbzTo x11 "shutdown_eof",              -- got == 0 -> clean EOF (exit 0)
  .bTo "shutdown_trunc",                  -- 0 < got < 16 -> truncated header (exit 1)

  .label "hdr_read_done",
  .op (.ldr32Imm x9 x15 0#12),            -- tag (u32, zero-extended)
  .op (.cmpImm64 x9 1#12),                -- tag == TAG_RUN_SLOT (1)?
  .bCondTo .ne "err_bad_tag",

  -- Read 4-byte shmSlotIdx payload into reqBuf + 16
  .op (.addImm64 x9 x15 16#12),           -- ptr = reqBuf + 16
  .op (.movz64 x10 4#16 0#2),             -- rem = 4
  .op (.movn64 x14 3#16 0#2),             -- x14 = -4 (-EINTR)
  .label "read_payload_loop",
  .cbzTo x10 "payload_read_done",
  .op (.movz64 x0 0#16 0#2),
  .op (.movReg64 x1 x9),
  .op (.movReg64 x2 x10),
  .op (.movz64 x8 ABI_SYS_READ 0#2),
  .op .svc0,
  .op (.cmpReg64 x0 x14),
  .bCondTo .eq "read_payload_loop",
  .op (.cmpImm64 x0 0#12),
  .bCondTo .le "shutdown_trunc",          -- EOF or error mid-payload -> exit 1
  .op (.addRegLsl64 x9 x9 x0 0#6),
  .op (.subReg64 x10 x10 x0),
  .bTo "read_payload_loop",

  .label "payload_read_done",
  .op (.ldr32Imm x9 x15 4#12),            -- shmSlotIdx = u32 at reqBuf + 16
  .op (.cmpImm64 x9 2#12),                -- shmSlotIdx >= 2?
  .bCondTo .hs "err_bad_slot",

  -- Compute inPtr = slotBase (since inOffset = 0) into x15
  .op (.movReg64 x15 x28),                -- slotBase = shmBase
  .cbzTo x9 "in_ptr_ready",
  .op (.ldr64Imm x10 x19 16#12),          -- shmSlotStride
  .op (.addRegLsl64 x15 x15 x10 0#6),     -- slotBase = shmBase + shmSlotStride
  .label "in_ptr_ready",

  -- Phase 2b: FP16 Input-Domain Guards directly on [inPtr, inPtr + totalInputBytes)
  -- Pass 1 (reqNonNaN -> ERR_FP16_NAN = 1)
  .op (.ldr64Imm x11 x19 11#12),          -- reqNonNaN
  .cbzTo x11 "check_nenorm_start",
  .op (.movReg64 x9 x15),                 -- ptr = inPtr
  .op (.ldr64Imm x10 x19 6#12),           -- rem = totalInputBytes (even)
  .op (.movz64 x12 0x7fff#16 0#2),
  .op (.movz64 x13 0x7c00#16 0#2),
  .label "check_nan_loop",
  .cbzTo x10 "check_nenorm_start",
  .op (.ldrhImm x0 x9 0#12),
  .op (.andReg64 x0 x0 x12),
  .op (.cmpReg64 x0 x13),
  .bCondTo .hi "err_fp16_nan",
  .op (.addImm64 x9 x9 2#12),
  .op (.subImm64 x10 x10 2#12),
  .bTo "check_nan_loop",

  -- Pass 2 (reqNeNorm -> ERR_FP16_NENORM = 2)
  .label "check_nenorm_start",
  .op (.ldr64Imm x11 x19 14#12),          -- reqNeNorm
  .cbzTo x11 "checks_done",
  .op (.movReg64 x9 x15),                 -- ptr = inPtr
  .op (.ldr64Imm x10 x19 6#12),           -- rem = totalInputBytes (even)
  .op (.movz64 x12 0x7fff#16 0#2),
  .op (.movz64 x13 0x7c00#16 0#2),
  .op (.movz64 x14 0x8000#16 0#2),
  .label "check_nenorm_loop",
  .cbzTo x10 "checks_done",
  .op (.ldrhImm x0 x9 0#12),
  .op (.cmpReg64 x0 x14),
  .bCondTo .eq "err_fp16_nenorm",
  .op (.andReg64 x0 x0 x12),
  .op (.cmpReg64 x0 x13),
  .bCondTo .hi "err_fp16_nenorm",
  .op (.addImm64 x9 x9 2#12),
  .op (.subImm64 x10 x10 2#12),
  .bTo "check_nenorm_loop",

  -- Phase 2c: Copy [inPtr, inPtr + totalInputBytes) -> BSS inBase (8-byte bulk loop)
  .label "checks_done",
  .op (.ldr64Imm x11 x19 5#12),           -- dst = inBase
  .op (.movReg64 x12 x15),                -- src = inPtr
  .op (.ldr64Imm x13 x19 6#12),           -- rem = totalInputBytes (multiple of 64)
  .label "shm_in_copy_loop",
  .cbzTo x13 "shm_in_copy_done",
  .op (.ldr64Imm x14 x12 0#12),
  .op (.str64Imm x14 x11 0#12),
  .op (.addImm64 x11 x11 8#12),
  .op (.addImm64 x12 x12 8#12),
  .op (.subImm64 x13 x13 8#12),
  .bTo "shm_in_copy_loop",
  .label "shm_in_copy_done",

  -- Phase 3: Execute all numSteps H16_EXEC steps (reusing exact Elf64Emit step loop)
  .op (.movz64 x26 0#16 0#2),             -- stepIdx = 0
  .op (.ldr64Imm x27 x19 4#12),           -- stepPtr = stepTableAddr

  .label "step_loop",
  .op (.cmpReg64 x26 x25),
  .bCondTo .hs "steps_done",

  -- Optional pre-step copies (for .packed physical input surfaces)
  .op (.ldr64Imm x9 x27 3#12),            -- copyPtr = step.copyTableAddr
  .op (.ldr64Imm x10 x27 4#12),           -- copyRem = step.copyCount
  .label "step_copy_outer",
  .cbzTo x10 "step_copy_done",
  .op (.ldr64Imm x11 x9 0#12),            -- dst
  .op (.ldr64Imm x12 x9 1#12),            -- src
  .op (.ldr64Imm x13 x9 2#12),            -- byteLen (multiple of 8)
  .label "step_copy_inner",
  .cbzTo x13 "step_copy_next",
  .op (.ldr64Imm x14 x12 0#12),
  .op (.str64Imm x14 x11 0#12),
  .op (.addImm64 x11 x11 8#12),
  .op (.addImm64 x12 x12 8#12),
  .op (.subImm64 x13 x13 8#12),
  .bTo "step_copy_inner",
  .label "step_copy_next",
  .op (.addImm64 x9 x9 32#12),
  .op (.subImm64 x10 x10 1#12),
  .bTo "step_copy_outer",

  .label "step_copy_done",
  -- Populate H16ExecArgs at execArgsAddr = x23 + 256
  .op (.addImm64 x15 x23 256#12),
  .op (.ldr64Imm x9 x27 1#12),            -- buffersPtr
  .op (.str64Imm x9 x15 0#12),            -- execArgs.buffersPtr (+0x00)
  .op (.ldr64Imm x9 x27 2#12),            -- bufCount (lo32), flags = 0 (hi32)
  .op (.str64Imm x9 x15 1#12),            -- execArgs.count / flags (+0x08..+0x0f)

  -- fd = slotFds[step.slotIdx]
  .op (.ldr64Imm x9 x27 0#12),
  .op (.addRegLsl64 x9 x20 x9 3#6),
  .op (.ldr64Imm x0 x9 0#12),

  -- ioctl(fd, IOCTL_ANE_H16_EXEC, execArgsAddr)
  .op (.movz64 x1 (lo16 ABI_IOCTL_H16_EXEC) 0#2),
  .op (.movk64 x1 (hi16 ABI_IOCTL_H16_EXEC) 1#2),
  .op (.movReg64 x2 x15),
  .op (.movz64 x8 ABI_SYS_IOCTL 0#2),
  .op .svc0,
  .op (.cmpImm64 x0 0#12),
  .bCondTo .lt "shutdown_err_3",

  .op (.addImm64 x26 x26 1#12),
  .op (.addImm64 x27 x27 48#12),
  .bTo "step_loop",

  -- Phase 4: Optional output gather + copy BSS outBase -> SHM [outPtr, outPtr + totalOutputBytes)
  .label "steps_done",
  .op (.ldr64Imm x9 x19 9#12),            -- outCopyTableAddr
  .op (.ldr64Imm x10 x19 10#12),          -- outCopyCount
  .label "out_copy_outer",
  .cbzTo x10 "out_copy_done",
  .op (.ldr64Imm x11 x9 0#12),            -- dst
  .op (.ldr64Imm x12 x9 1#12),            -- src
  .op (.ldr64Imm x13 x9 2#12),            -- byteLen (multiple of 8)
  .label "out_copy_inner",
  .cbzTo x13 "out_copy_next",
  .op (.ldr64Imm x14 x12 0#12),
  .op (.str64Imm x14 x11 0#12),
  .op (.addImm64 x11 x11 8#12),
  .op (.addImm64 x12 x12 8#12),
  .op (.subImm64 x13 x13 8#12),
  .bTo "out_copy_inner",
  .label "out_copy_next",
  .op (.addImm64 x9 x9 32#12),
  .op (.subImm64 x10 x10 1#12),
  .bTo "out_copy_outer",

  .label "out_copy_done",
  .op (.ldr64Imm x15 x19 15#12),          -- x15 = reqBufAddr
  .op (.ldr32Imm x9 x15 4#12),            -- x9 = shmSlotIdx (0 or 1)
  .op (.movReg64 x11 x28),                -- x11 = shmBase
  .cbzTo x9 "out_slot_ready",
  .op (.ldr64Imm x10 x19 16#12),          -- shmSlotStride
  .op (.addRegLsl64 x11 x11 x10 0#6),     -- x11 = shmBase + shmSlotStride
  .label "out_slot_ready",
  .op (.ldr64Imm x10 x19 17#12),          -- shmOutOffset
  .op (.addRegLsl64 x11 x11 x10 0#6),     -- dst = outPtr = slotBase + shmOutOffset
  .op (.ldr64Imm x12 x19 7#12),           -- src = outBase
  .op (.ldr64Imm x13 x19 8#12),           -- rem = totalOutputBytes (multiple of 64)
  .label "shm_out_copy_loop",
  .cbzTo x13 "shm_out_copy_done",
  .op (.ldr64Imm x14 x12 0#12),
  .op (.str64Imm x14 x11 0#12),
  .op (.addImm64 x11 x11 8#12),
  .op (.addImm64 x12 x12 8#12),
  .op (.subImm64 x13 x13 8#12),
  .bTo "shm_out_copy_loop",
  .label "shm_out_copy_done",

  -- Build 20-byte TAG_SLOT_DONE(reqId, shmSlotIdx) in respBuf = x15 + 32
  .op (.movz64 x10 0x81#16 0#2),          -- TAG_SLOT_DONE
  .op (.str32Imm x10 x15 8#12),           -- respBuf.tag (+32)
  .op (.str32Imm xzr x15 9#12),           -- respBuf.flags = 0 (+36)
  .op (.ldr64Imm x10 x15 1#12),           -- reqId from reqBuf + 8
  .op (.str64Imm x10 x15 5#12),           -- respBuf.reqId (+40)
  .op (.str32Imm x9 x15 12#12),           -- respBuf.shmSlotIdx (+48)
  .bTo "send_resp_20",

  -- Phase 4b: In-Band TAG_ERR Builders & 20-Byte Response Writer (partial-write + -EINTR retry)
  .label "err_fp16_nan",
  .op (.movz64 x11 1#16 0#2),             -- ERR_FP16_NAN
  .bTo "build_err_resp",
  .label "err_fp16_nenorm",
  .op (.movz64 x11 2#16 0#2),             -- ERR_FP16_NENORM
  .bTo "build_err_resp",
  .label "err_bad_slot",
  .op (.movz64 x11 3#16 0#2),             -- ERR_BAD_SLOT
  .bTo "build_err_resp",
  .label "err_bad_tag",
  .op (.movz64 x11 5#16 0#2),             -- ERR_BAD_TAG

  .label "build_err_resp",
  .op (.ldr64Imm x15 x19 15#12),          -- x15 = reqBufAddr
  .op (.movz64 x10 0xff#16 0#2),          -- TAG_ERR
  .op (.str32Imm x10 x15 8#12),           -- respBuf.tag (+32)
  .op (.str32Imm xzr x15 9#12),           -- respBuf.flags = 0 (+36)
  .op (.ldr64Imm x10 x15 1#12),           -- reqId from reqBuf + 8
  .op (.str64Imm x10 x15 5#12),           -- respBuf.reqId (+40)
  .op (.str32Imm x11 x15 12#12),          -- respBuf.errCode (+48)

  .label "send_resp_20",
  .op (.addImm64 x9 x15 32#12),           -- ptr = respBuf
  .op (.movz64 x10 20#16 0#2),            -- rem = 20
  .op (.movn64 x14 3#16 0#2),             -- x14 = -4 (-EINTR)
  .label "write_resp_loop",
  .cbzTo x10 "req_loop",                  -- all 20 bytes written -> next request!
  .op (.movz64 x0 1#16 0#2),              -- fd = 1 (stdout)
  .op (.movReg64 x1 x9),
  .op (.movReg64 x2 x10),
  .op (.movz64 x8 ABI_SYS_WRITE 0#2),
  .op .svc0,
  .op (.cmpReg64 x0 x14),                 -- ret == -EINTR?
  .bCondTo .eq "write_resp_loop",
  .op (.cmpImm64 x0 0#12),
  .bCondTo .le "shutdown_err_3",
  .op (.addRegLsl64 x9 x9 x0 0#6),
  .op (.subReg64 x10 x10 x0),
  .bTo "write_resp_loop",

  -- Phase 5: Clean Shutdown — munmap SHM_SLOT (if mapped), close ANE fds [0 .. x21), exit_group
  .label "shutdown_eof",
  .op (.movz64 x22 0#16 0#2),
  .bTo "cleanup_and_exit",
  .label "shutdown_trunc",
  .op (.movz64 x22 1#16 0#2),
  .bTo "cleanup_and_exit",
  .label "shutdown_err_3",
  .op (.movz64 x22 3#16 0#2),

  .label "cleanup_and_exit",
  .cbzTo x28 "close_fds_start",
  .op (.movReg64 x0 x28),                 -- addr = shmBase
  .op (.ldr64Imm x1 x19 18#12),           -- len = shmTotalSize
  .op (.movz64 x8 ABI_SYS_MUNMAP 0#2),
  .op .svc0,

  .label "close_fds_start",
  .op (.movz64 x9 0#16 0#2),              -- i = 0
  .label "close_loop",
  .op (.cmpReg64 x9 x21),
  .bCondTo .hs "do_exit",
  .op (.addRegLsl64 x10 x20 x9 3#6),      -- &slotFds[i]
  .op (.ldr64Imm x0 x10 0#12),            -- fd
  .op (.movz64 x8 ABI_SYS_CLOSE 0#2),
  .op .svc0,
  .op (.addImm64 x9 x9 1#12),
  .bTo "close_loop",

  .label "do_exit",
  .op (.movReg64 x0 x22),
  .op (.movz64 x8 ABI_SYS_EXIT_GROUP 0#2),
  .op .svc0
]

/-- Pure ping-pong `SHM_SLOT` layout constructor for `(inBytes, outBytes)`. -/
def mkShmSlotLayout (inBytes outBytes : Nat) : ShmSlotLayout :=
  let outOffset := alignUpNat inBytes 64
  let slotStride := alignUpNat (outOffset + outBytes) 64
  let totalSize := alignUp16K (SERVER_NUM_SHM_SLOTS * slotStride)
  { numSlots   := SERVER_NUM_SHM_SLOTS
    slotStride := slotStride
    inOffset   := 0
    inBytes    := inBytes
    outOffset  := outOffset
    outBytes   := outBytes
    totalSize  := totalSize }

/-- Pure raw server ELF64 builder from a sealed `VerifiedUnifiedChain`, returning raw ELF bytes
    paired with the static `(reqNonNaN, reqNeNorm, shmSlotLayout)` metadata. -/
def compileChainToServerElfRaw (chain : VerifiedUnifiedChain) :
    Except String (ByteArray × CompiledOnnxServer) := do
  match chain.kind with
  | .spatialTile _ =>
    .error "compile-server-elf: spatial_tile host crop/stitch is not supported yet"
  | .dag vc =>
    let part := vc.part
    let numSlots := chain.stageHwx.size
    if numSlots == 0 then
      .error "compile-server-elf: chain has 0 stages"
    else if numSlots > MAX_SERVER_PROGRAM_SLOTS then
      .error s!"compile-server-elf: {numSlots} stages exceeds Linux server fd limit ({MAX_SERVER_PROGRAM_SLOTS})"
    else if part.stages.size != numSlots then
      .error s!"compile-server-elf: stage count mismatch ({part.stages.size} != {numSlots})"
    else if part.target == .h16 && numSlots > 1 then
      .error "compile-server-elf: multi-stage H16 is unsupported (H16 enforces 1-program-per-boot caveat; use --target h17)"
    else if part.inputs.isEmpty then
      .error "compile-server-elf: graph has 0 runtime inputs"
    else if part.outputs.isEmpty then
      .error "compile-server-elf: graph has 0 outputs"
    else do
      -- 1. Assemble fixed persistent server `_start` and verify it fits before `CFG_OFFSET = 0x800`
      let startInsns ← assemble serverStartAsmItems
      let startBytes := encodeInstrs startInsns
      if ENTRY_OFFSET + startBytes.size > CFG_OFFSET then
        .error s!"compile-server-elf: internal error: _start ({startBytes.size}B) overflows CFG_OFFSET ({CFG_OFFSET})"

      -- 2. Lay out Segment 0 `.rodata` prefix (19-u64 header + devPath + constantsBlob)
      let hdrEnd := CFG_OFFSET + 19 * 8           -- 0x898
      let devPathOff := hdrEnd
      let afterDevPath := devPathOff + ABI_ANE_DEV_PATH.toUTF8.size + 1
      let constRodataOff := alignUpNat afterDevPath 64
      let afterConst := constRodataOff + part.constantsBlob.size

      -- 3. Plan `.bss` layout (relative to `seg1Vaddr`) & stage execution descriptors
      let slotFdsBssOff : Nat := 0
      let loadArgsBssOff := alignUpNat (numSlots * 8) 64
      let reqBufBssOff := alignUpNat (loadArgsBssOff + 320) 64
      let inBaseBssOff := alignUpNat (reqBufBssOff + 64) 64
      let (inLayout, afterInputsBss) ← validateGraphInputsAux part.inputs.toList inBaseBssOff []
      let totalInputBytes := afterInputsBss - inBaseBssOff
      if totalInputBytes == 0 || totalInputBytes > MAX_RW_BYTES then
        .error s!"compile-server-elf: totalInputBytes {totalInputBytes} out of range (1..{MAX_RW_BYTES})"

      let (stageOutBss, steps, afterStagesBss) ←
        planStagesAux constRodataOff part.constantsBlob.size inLayout part.stages chain.stageHwx
          0 afterInputsBss [] []
      if steps.isEmpty then
        .error "compile-server-elf: chain has 0 execution steps"

      let (outBaseBssOff, totalOutputBytes, outCopies, totalBssUsed) ←
        match part.outputs.toList with
        | [o] =>
          let (srcBssOff, sz) ← resolveGraphOutputBss part.stages stageOutBss o
          .ok (srcBssOff, sz, [], afterStagesBss)
        | outs =>
          let gatherBase := alignUpNat afterStagesBss 64
          let (cps, totOut) ← planGraphOutputsAux part.stages stageOutBss outs gatherBase [] 0
          .ok (gatherBase, totOut, cps, gatherBase + totOut)

      if totalOutputBytes == 0 || totalOutputBytes > MAX_RW_BYTES then
        .error s!"compile-server-elf: totalOutputBytes {totalOutputBytes} out of range (1..{MAX_RW_BYTES})"

      -- 4. Compute ping-pong `SHM_SLOT` layout and enforce 256 MiB ceiling
      let shmLayout := mkShmSlotLayout totalInputBytes totalOutputBytes
      if shmLayout.totalSize == 0 || shmLayout.totalSize > MAX_SHM_BYTES then
        .error s!"compile-server-elf: shmTotalSize {shmLayout.totalSize} out of range (1..{MAX_SHM_BYTES})"

      -- 5. Lay out remaining Segment 0 `.rodata` tables to determine exact `seg0Len` and `seg1Vaddr`
      let (slotLayouts, afterSlotBlobs) := layoutSlotsRodataAux chain.stageHwx 0 afterConst []
      let slotTableOff := alignUpNat afterSlotBlobs 8
      let afterSlotTable := slotTableOff + numSlots * 32
      let (stepLayouts, afterStepPayloads) := layoutStepsRodataAux steps afterSlotTable []
      let stepTableOff := alignUpNat afterStepPayloads 8
      let afterStepTable := stepTableOff + stepLayouts.length * 48
      let (outCopyTableOff, seg0Len) :=
        if outCopies.isEmpty then (0, afterStepTable)
        else
          let oco := alignUpNat afterStepTable 8
          (oco, oco + outCopies.length * 32)

      let seg1Vaddr := alignUpNat (SEG0_VADDR + seg0Len) PAGE_ALIGN
      let seg1MemSz := alignUpNat (Nat.max 1 totalBssUsed) PAGE_ALIGN
      if seg1Vaddr + seg1MemSz > MAX_USER_END then
        .error s!"compile-server-elf: virtual address end 0x{Nat.toDigits 16 (seg1Vaddr + seg1MemSz) |> String.ofList} exceeds limit"

      -- 6. Emit Segment 0 bytes
      let reqNonNaN := unifiedChainRequiresNonNaNInputs chain
      let reqNeNorm := unifiedChainRequiresNeNormInputs chain

      let buf := ByteArray.emptyWithCapacity seg0Len
      let buf := emitElfHeader buf
      let buf := emitPhdr buf 5 0 SEG0_VADDR seg0Len seg0Len        -- PT_LOAD RX
      let buf := emitPhdr buf 6 0 seg1Vaddr 0 seg1MemSz             -- PT_LOAD RW (.bss)
      let buf := pushZeroBytes buf (ENTRY_OFFSET - buf.size)
      let buf := buf ++ startBytes
      let buf := pushZeroBytes buf (CFG_OFFSET - buf.size)

      -- ServerConfigHeader (19 u64s at CFG_VADDR = 0x400800)
      let buf := pushU64LE buf (SEG0_VADDR + devPathOff)            -- +0x00 devPathAddr
      let buf := pushU64LE buf numSlots                             -- +0x08 numSlots
      let buf := pushU64LE buf (SEG0_VADDR + slotTableOff)          -- +0x10 slotTableAddr
      let buf := pushU64LE buf stepLayouts.length                   -- +0x18 numSteps
      let buf := pushU64LE buf (SEG0_VADDR + stepTableOff)          -- +0x20 stepTableAddr
      let buf := pushU64LE buf (seg1Vaddr + inBaseBssOff)           -- +0x28 inBase
      let buf := pushU64LE buf totalInputBytes                      -- +0x30 totalInputBytes
      let buf := pushU64LE buf (seg1Vaddr + outBaseBssOff)          -- +0x38 outBase
      let buf := pushU64LE buf totalOutputBytes                     -- +0x40 totalOutputBytes
      let buf := pushU64LE buf (if outCopies.isEmpty then 0 else SEG0_VADDR + outCopyTableOff)
      let buf := pushU64LE buf outCopies.length                     -- +0x50 outCopyCount
      let buf := pushU64LE buf (if reqNonNaN then 1 else 0)         -- +0x58 reqNonNaN
      let buf := pushU64LE buf (seg1Vaddr + slotFdsBssOff)          -- +0x60 slotFdsAddr
      let buf := pushU64LE buf (seg1Vaddr + loadArgsBssOff)         -- +0x68 loadArgsAddr
      let buf := pushU64LE buf (if reqNeNorm then 1 else 0)         -- +0x70 reqNeNorm
      let buf := pushU64LE buf (seg1Vaddr + reqBufBssOff)           -- +0x78 reqBufAddr
      let buf := pushU64LE buf shmLayout.slotStride                 -- +0x80 shmSlotStride
      let buf := pushU64LE buf shmLayout.outOffset                  -- +0x88 shmOutOffset
      let buf := pushU64LE buf shmLayout.totalSize                  -- +0x90 shmTotalSize

      -- .rodata payloads
      let buf := pushCString buf ABI_ANE_DEV_PATH
      let buf := padToAlign buf 64
      let buf := buf ++ part.constantsBlob
      let buf := emitSlotBlobsAux buf chain.stageHwx slotLayouts 0
      let buf := padToAlign buf 8
      let buf := emitSlotTableAux buf slotLayouts
      let buf := emitStepPayloadsAux buf seg1Vaddr stepLayouts
      let buf := padToAlign buf 8
      let buf := emitStepTableAux buf stepLayouts
      let buf :=
        if outCopies.isEmpty then buf
        else emitCopyOpsAux (padToAlign buf 8) seg1Vaddr outCopies

      if buf.size != seg0Len then
        .error s!"compile-server-elf: internal layout size mismatch ({buf.size} != {seg0Len})"
      else
        let srv : CompiledOnnxServer := {
          elfBytes      := buf.data.toList.map fun b => BitVec.ofNat 8 b.toNat
          reqNonNaN     := reqNonNaN
          reqNeNorm     := reqNeNorm
          shmSlotLayout := shmLayout
        }
        .ok (buf, srv)

/-- Top-level pure ONNX → persistent `VaneServer` static `aarch64-linux` ELF64 compiler
    matching the exact signature of `Vane.Spec.S_compileOnnxToServerElf_e2e_sound`. -/
def compileOnnxToServerElf (rawOnnx : ByteArray) (opts : CompileOnnxOpts := {}) :
    Except String Vane.Spec.CompiledOnnxServer := do
  let chain ← compileOnnxBytes rawOnnx opts
  let (_, srv) ← compileChainToServerElfRaw chain
  pure srv

end Vane.Elf
