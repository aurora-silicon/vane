module

public import Vane.Elf.AArch64Emit
import Vane.Elf.Common
public import Vane.UnifiedChain
public import Vane.Spec.VaneServer

public section

/-!
# Spatially Tiled `VaneServer` Static `aarch64-linux` ELF64 Emitter (`Vane.Elf.SpatialServerEmit`)

Compiles a semantically verified 2D spatially tiled `VerifiedUnifiedChain` (`.spatialTile vt`,
covering all single-node ops and all 6 spatial view macros verified by
`Vane.VerifyTileView.VerifiedTiledWithViews`) into a standalone 2-segment static `aarch64-linux`
ELF64 persistent server executable (`ET_EXEC`, `EM_AARCH64 = 183`, `p_align = 0x10000`, Apple
Silicon 16 KiB page-safe) implementing the exact framed binary wire protocol and ping-pong
`SHM_SLOT` (`fd 3`) contract of `Vane.Spec.VaneServer`.

- **Startup**: opens `/dev/accel/accel0` and invokes `IOCTL_ANE_H16_LOAD_EXT` once per unique
  tile program slot (`1 .. MAX_SERVER_PROGRAM_SLOTS`; H16 enforces at most 1 program slot), then
  maps inherited `SHM_SLOT` (`fd 3`) into `x28`.
- **Persistent Framed Request Loop (`req_loop`)**: identical 16-byte header + 4-byte `shmSlotIdx`
  protocol, partial-`read`/`write` + `-EINTR` retry, in-band `TAG_ERR` (`ERR_BAD_TAG`,
  `ERR_BAD_SLOT`, `ERR_FP16_NAN`, `ERR_FP16_NENORM`), and ping-pong slot isolation.
- **Spatial Tile Execution (Phase 3)**:
  1. Zeroes `[outBase, outBase + totalOutputBytes)` via `fn_memzero8` (guaranteeing canonical
     `0x0000` on every 64 B row-stride padding halfword).
  2. For each tile placement `t` (`0 .. numTiles - 1`):
     - Zeroes `[tileInBuf, tileInBuf + tileInBytes)` via `fn_memzero8`.
     - Extracts `[t.inY0 .. t.inY0 + validInH) × [t.inX0 .. t.inX0 + validInW)` across all
       `fullInC` planes from `inBase` into `tileInBuf` via `fn_rect_copy_u16`.
     - Executes `ioctl(slotFds[t.programIdx], IOCTL_ANE_H16_EXEC, execArgsAddr)` with the
       program's 2-surface `(tileInBuf, tileOutBuf)` table.
     - Stitches `[t.cropY .. t.cropY + t.outH) × [t.cropX .. t.cropX + t.outW)` across all
       `totalOutC` planes from `tileOutBuf` into `outBase` at `(t.outY0, t.outX0)` via
       `fn_rect_copy_u16`.
- **Clean Shutdown**: `munmap(shmBase, shmTotalSize)` (if mapped), closes all opened ANE fds,
  `exit_group(code)`.

Pure Lean 4 stdlib (zero `Lean.Loop.forIn` / `while`, zero `partial`/`unsafe`).
-/

namespace Vane.Elf

open Vane.Elf.AArch64
open Vane.Hwx
open Vane.Sections
open Vane.Pe
open Vane.Backend.SpatialTile
open Vane.VerifyTileView
open Vane.VerifiedHwx
open Vane.UnifiedChain
open Vane.Spec
open Vane.Spec.Drivers.AneH17

/-- Maximum loaded ANE program slots for `VaneServer` (`fds 4..1023`). -/
abbrev SPATIAL_MAX_SERVER_SLOTS : Nat := 1020

/-- Maximum `SHM_SLOT` backing size (256 MiB). -/
abbrev SPATIAL_MAX_SHM_BYTES : Nat := 256 * 1024 * 1024

/-- Number of ping-pong `SHM_SLOT` slots (`0` and `1`). -/
abbrev SPATIAL_NUM_SHM_SLOTS : Nat := 2

/-!
`SpatialServerConfigHeader` layout at fixed `CFG_VADDR = 0x400800` (24 × `u64` = 192 bytes):
- `+0x00` (`imm12=0`):  `devPathAddr`      (u64) — `"/dev/accel/accel0\0"`
- `+0x08` (`imm12=1`):  `numSlots`         (u64) — number of unique tile HWX programs (`1..1020`)
- `+0x10` (`imm12=2`):  `slotTableAddr`    (u64) — `slotTable[numSlots]`, 32 B each
- `+0x18` (`imm12=3`):  `numTiles`         (u64) — number of tile executions per frame (`>= 1`)
- `+0x20` (`imm12=4`):  `tileTableAddr`    (u64) — `tileTable[numTiles]`, 112 B each
- `+0x28` (`imm12=5`):  `inBase`           (u64) — contiguous `.bss` full-frame input buffer
- `+0x30` (`imm12=6`):  `totalInputBytes`  (u64) — full input surface byte length (`> 0`, mult 64)
- `+0x38` (`imm12=7`):  `outBase`          (u64) — contiguous `.bss` full-frame output buffer
- `+0x40` (`imm12=8`):  `totalOutputBytes` (u64) — full output surface byte length (`> 0`, mult 64)
- `+0x48` (`imm12=9`):  `tileInBufAddr`    (u64) — shared `.bss` tile input scratch buffer
- `+0x50` (`imm12=10`): `fullInC`          (u64) — input channel count `C_in`
- `+0x58` (`imm12=11`): `reqNonNaN`        (u64) — `0` or `1` (`ERR_FP16_NAN` guard enabled)
- `+0x60` (`imm12=12`): `slotFdsAddr`      (u64) — `.bss` `u64 slotFds[numSlots]`
- `+0x68` (`imm12=13`): `loadArgsAddr`     (u64) — `.bss` `H16LoadExtArgs` (248 B), `+256` = `H16ExecArgs`
- `+0x70` (`imm12=14`): `reqNeNorm`        (u64) — `0` or `1` (`ERR_FP16_NENORM` guard enabled)
- `+0x78` (`imm12=15`): `reqBufAddr`       (u64) — `.bss` 64 B scratch (`reqBuf[32]` + `respBuf[32]`)
- `+0x80` (`imm12=16`): `shmSlotStride`    (u64) — `shmSlotLayout.slotStride`
- `+0x88` (`imm12=17`): `shmOutOffset`     (u64) — `shmSlotLayout.outOffset`
- `+0x90` (`imm12=18`): `shmTotalSize`     (u64) — `shmSlotLayout.totalSize`
- `+0x98` (`imm12=19`): `fullInPlane`      (u64) — `surfPlane fullInD`
- `+0xa0` (`imm12=20`): `fullInRow`        (u64) — `surfRow fullInD`
- `+0xa8` (`imm12=21`): `totalOutC`        (u64) — sum of output channel counts `C_out`
- `+0xb0` (`imm12=22`): `fullOutPlane`     (u64) — `surfPlane fullOutD`
- `+0xb8` (`imm12=23`): `fullOutRow`       (u64) — `surfRow fullOutD`

`TileStepDesc` layout (14 × `u64` = 112 bytes each):
- `+0x00` (`imm12=0`):  `programIdx`       (u64)
- `+0x08` (`imm12=1`):  `buffersPtr`       (u64) — `.rodata` pointer to 2-entry `H16Buffer[2]`
- `+0x10` (`imm12=2`):  `tileInBytes`      (u64) — `surfSpan tileInD` (multiple of 64)
- `+0x18` (`imm12=3`):  `inSrcAddr`        (u64) — `inBase + inY0 * fullInRow + 2 * inX0`
- `+0x20` (`imm12=4`):  `validInH`         (u64) — `min p.inH (fullInH - inY0)`
- `+0x28` (`imm12=5`):  `validInRowBytes`  (u64) — `2 * min p.inW (fullInW - inX0)`
- `+0x30` (`imm12=6`):  `tileInPlane`      (u64) — `surfPlane tileInD`
- `+0x38` (`imm12=7`):  `tileInRow`        (u64) — `surfRow tileInD`
- `+0x40` (`imm12=8`):  `outSrcAddr`       (u64) — `tileOutBuf + cropY * tileOutRow + 2 * cropX`
- `+0x48` (`imm12=9`):  `outDstAddr`       (u64) — `outBase + outY0 * fullOutRow + 2 * outX0`
- `+0x50` (`imm12=10`): `outH`             (u64) — `t.outH`
- `+0x58` (`imm12=11`): `outRowBytes`      (u64) — `2 * t.outW`
- `+0x60` (`imm12=12`): `tileOutPlane`     (u64) — `surfPlane tileOutD`
- `+0x68` (`imm12=13`): `tileOutRow`       (u64) — `surfRow tileOutD`
-/

/-- Symbolic AArch64 assembly of the persistent spatially-tiled `VaneServer` `_start` entrypoint
    plus pure leaf helpers `fn_memzero8`, `fn_memcpy8`, and `fn_rect_copy_u16`. -/
def spatialServerStartAsmItems : List AsmItem := [
  -- Phase 0: Load persistent pointers from SpatialServerConfigHeader at CFG_VADDR = 0x400800
  .op (.movz64 x19 (lo16 CFG_VADDR) 0#2),
  .op (.movk64 x19 (hi16 CFG_VADDR) 1#2),
  .op (.ldr64Imm x20 x19 12#12),          -- x20 = slotFdsAddr
  .op (.movz64 x21 0#16 0#2),             -- x21 = loadedCount = 0
  .op (.ldr64Imm x23 x19 13#12),          -- x23 = loadArgsAddr (execArgsAddr = x23 + 256)
  .op (.ldr64Imm x24 x19 1#12),           -- x24 = numSlots
  .op (.ldr64Imm x25 x19 3#12),           -- x25 = numTiles
  .op (.ldr64Imm x26 x19 2#12),           -- x26 = slotPtr = slotTableAddr
  .op (.movz64 x28 0#16 0#2),             -- x28 = shmBase = 0 (unmapped)

  -- Phase 1: Startup — open /dev/accel/accel0 and H16_LOAD_EXT each tile program slot once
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

  -- Zero 248 bytes of H16LoadExtArgs at x23 via fn_memzero8 (preserves x10, x19..x28)
  .op (.movReg64 x0 x23),
  .op (.movz64 x1 248#16 0#2),
  .blTo "fn_memzero8",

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

  -- Phase 2: Persistent Framed Request Loop (`SpatialServerInv` invariant point)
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

  -- Phase 2c: Copy [inPtr, inPtr + totalInputBytes) -> BSS inBase via fn_memcpy8
  .label "checks_done",
  .op (.ldr64Imm x0 x19 5#12),            -- dst = inBase
  .op (.movReg64 x1 x15),                 -- src = inPtr
  .op (.ldr64Imm x2 x19 6#12),            -- len = totalInputBytes (multiple of 64)
  .blTo "fn_memcpy8",

  -- Phase 3: Spatial Tile Execution Loop (zero outBase -> for each tile: zero, extract, exec, stitch)
  .label "spatial_exec_start",
  .op (.ldr64Imm x0 x19 7#12),            -- dst = outBase
  .op (.ldr64Imm x1 x19 8#12),            -- len = totalOutputBytes (multiple of 64)
  .blTo "fn_memzero8",

  .op (.movz64 x26 0#16 0#2),             -- tileIdx = 0
  .op (.ldr64Imm x27 x19 4#12),           -- tilePtr = tileTableAddr

  .label "tile_loop",
  .op (.cmpReg64 x26 x25),
  .bCondTo .hs "tiles_done",

  -- 3a. Zero tileInBuf[0 .. tileInBytes)
  .op (.ldr64Imm x0 x19 9#12),            -- dst = tileInBufAddr
  .op (.ldr64Imm x1 x27 2#12),            -- len = tile.tileInBytes
  .blTo "fn_memzero8",

  -- 3b. Extract input window from inBase into tileInBuf
  .op (.ldr64Imm x0 x19 9#12),            -- dstBase = tileInBufAddr
  .op (.ldr64Imm x1 x27 3#12),            -- srcBase = tile.inSrcAddr
  .op (.ldr64Imm x2 x19 10#12),           -- planes = fullInC
  .op (.ldr64Imm x3 x27 4#12),            -- rows = tile.validInH
  .op (.ldr64Imm x4 x27 5#12),            -- rowBytes = tile.validInRowBytes
  .op (.ldr64Imm x5 x27 6#12),            -- dstPlane = tile.tileInPlane
  .op (.ldr64Imm x6 x27 7#12),            -- dstRow = tile.tileInRow
  .op (.ldr64Imm x7 x19 19#12),           -- srcPlane = fullInPlane
  .op (.ldr64Imm x8 x19 20#12),           -- srcRow = fullInRow
  .blTo "fn_rect_copy_u16",

  -- 3c. Populate H16ExecArgs at execArgsAddr = x23 + 256 and ioctl(slotFds[programIdx], H16_EXEC)
  .op (.addImm64 x15 x23 256#12),
  .op (.ldr64Imm x9 x27 1#12),            -- buffersPtr
  .op (.str64Imm x9 x15 0#12),            -- execArgs.buffersPtr (+0x00)
  .op (.movz64 x9 2#16 0#2),              -- count = 2 (lo32), flags = 0 (hi32)
  .op (.str64Imm x9 x15 1#12),            -- execArgs.count / flags (+0x08..+0x0f)

  .op (.ldr64Imm x9 x27 0#12),            -- programIdx
  .op (.addRegLsl64 x9 x20 x9 3#6),       -- &slotFds[programIdx]
  .op (.ldr64Imm x0 x9 0#12),             -- fd = slotFds[programIdx]

  .op (.movz64 x1 (lo16 ABI_IOCTL_H16_EXEC) 0#2),
  .op (.movk64 x1 (hi16 ABI_IOCTL_H16_EXEC) 1#2),
  .op (.movReg64 x2 x15),
  .op (.movz64 x8 ABI_SYS_IOCTL 0#2),
  .op .svc0,
  .op (.cmpImm64 x0 0#12),
  .bCondTo .lt "shutdown_err_3",

  -- 3d. Stitch cropped output window from tileOutBuf into outBase across all totalOutC planes
  .op (.ldr64Imm x0 x27 9#12),            -- dstBase = tile.outDstAddr
  .op (.ldr64Imm x1 x27 8#12),            -- srcBase = tile.outSrcAddr
  .op (.ldr64Imm x2 x19 21#12),           -- planes = totalOutC
  .op (.ldr64Imm x3 x27 10#12),           -- rows = tile.outH
  .op (.ldr64Imm x4 x27 11#12),           -- rowBytes = tile.outRowBytes
  .op (.ldr64Imm x5 x19 22#12),           -- dstPlane = fullOutPlane
  .op (.ldr64Imm x6 x19 23#12),           -- dstRow = fullOutRow
  .op (.ldr64Imm x7 x27 12#12),           -- srcPlane = tile.tileOutPlane
  .op (.ldr64Imm x8 x27 13#12),           -- srcRow = tile.tileOutRow
  .blTo "fn_rect_copy_u16",

  .op (.addImm64 x26 x26 1#12),
  .op (.addImm64 x27 x27 112#12),
  .bTo "tile_loop",

  -- Phase 4: Copy BSS outBase -> SHM [outPtr, outPtr + totalOutputBytes) and send TAG_SLOT_DONE
  .label "tiles_done",
  .op (.ldr64Imm x15 x19 15#12),          -- x15 = reqBufAddr
  .op (.ldr32Imm x9 x15 4#12),            -- x9 = shmSlotIdx (0 or 1)
  .op (.movReg64 x0 x28),                 -- x0 = shmBase
  .cbzTo x9 "out_slot_ready",
  .op (.ldr64Imm x10 x19 16#12),          -- shmSlotStride
  .op (.addRegLsl64 x0 x0 x10 0#6),       -- x0 = shmBase + shmSlotStride
  .label "out_slot_ready",
  .op (.ldr64Imm x10 x19 17#12),          -- shmOutOffset
  .op (.addRegLsl64 x0 x0 x10 0#6),       -- dst = outPtr = slotBase + shmOutOffset
  .op (.ldr64Imm x1 x19 7#12),            -- src = outBase
  .op (.ldr64Imm x2 x19 8#12),            -- len = totalOutputBytes (multiple of 64)
  .blTo "fn_memcpy8",                     -- preserves x9 (shmSlotIdx) & x15 (reqBufAddr)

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
  .op .svc0,

  -- Leaf Subroutine 1: fn_memzero8(x0 = dst, x1 = byteLen [mult 8]) — clobbers x0, x1
  .label "fn_memzero8",
  .cbzTo x1 "fn_memzero8_done",
  .op (.str64Imm xzr x0 0#12),
  .op (.addImm64 x0 x0 8#12),
  .op (.subImm64 x1 x1 8#12),
  .bTo "fn_memzero8",
  .label "fn_memzero8_done",
  .op .ret,

  -- Leaf Subroutine 2: fn_memcpy8(x0 = dst, x1 = src, x2 = byteLen [mult 8]) — clobbers x0..x3
  .label "fn_memcpy8",
  .cbzTo x2 "fn_memcpy8_done",
  .op (.ldr64Imm x3 x1 0#12),
  .op (.str64Imm x3 x0 0#12),
  .op (.addImm64 x0 x0 8#12),
  .op (.addImm64 x1 x1 8#12),
  .op (.subImm64 x2 x2 8#12),
  .bTo "fn_memcpy8",
  .label "fn_memcpy8_done",
  .op .ret,

  -- Leaf Subroutine 3: fn_rect_copy_u16(x0=dstBase, x1=srcBase, x2=planes, x3=rows, x4=rowBytes,
  --                                     x5=dstPlane, x6=dstRow, x7=srcPlane, x8=srcRow)
  -- Clobbers x0, x1, x2, x9..x15; preserves x3..x8, x19..x30.
  .label "fn_rect_copy_u16",
  .cbzTo x2 "fn_rect_done",
  .op (.movReg64 x9 x0),                  -- curDstRow = curDstPlane
  .op (.movReg64 x10 x1),                 -- curSrcRow = curSrcPlane
  .op (.movReg64 x11 x3),                 -- remRows = rows
  .label "fn_rect_row_loop",
  .cbzTo x11 "fn_rect_next_plane",
  .op (.movReg64 x12 x9),                 -- curDst = curDstRow
  .op (.movReg64 x13 x10),                -- curSrc = curSrcRow
  .op (.movReg64 x14 x4),                 -- remBytes = rowBytes
  .label "fn_rect_col_loop",
  .cbzTo x14 "fn_rect_next_row",
  .op (.ldrhImm x15 x13 0#12),
  .op (.strhImm x15 x12 0#12),
  .op (.addImm64 x12 x12 2#12),
  .op (.addImm64 x13 x13 2#12),
  .op (.subImm64 x14 x14 2#12),
  .bTo "fn_rect_col_loop",
  .label "fn_rect_next_row",
  .op (.addRegLsl64 x9 x9 x6 0#6),        -- curDstRow += dstRow
  .op (.addRegLsl64 x10 x10 x8 0#6),      -- curSrcRow += srcRow
  .op (.subImm64 x11 x11 1#12),
  .bTo "fn_rect_row_loop",
  .label "fn_rect_next_plane",
  .op (.addRegLsl64 x0 x0 x5 0#6),        -- curDstPlane += dstPlane
  .op (.addRegLsl64 x1 x1 x7 0#6),        -- curSrcPlane += srcPlane
  .op (.subImm64 x2 x2 1#12),
  .bTo "fn_rect_copy_u16",
  .label "fn_rect_done",
  .op .ret
]

-- ============================================================================
-- 2. Validated Spatial Program & Tile Step Descriptors (Pure Structural Rec)
-- ============================================================================

/-- Validated per-program buffer order & surface byte sizes for a spatial tile program slot. -/
structure SpatialProgSpec where
  /-- `true` iff `surfaces[0]` is `.input` and `surfaces[1]` is `.output`;
      `false` iff `surfaces[0]` is `.output` and `surfaces[1]` is `.input`. -/
  inputFirst   : Bool
  tileInBytes  : Nat
  tileOutBytes : Nat
  inH          : Nat
  inW          : Nat
  outH         : Nat
  outW         : Nat
  deriving DecidableEq, Repr

/-- Precomputed per-tile execution & crop/stitch descriptor emitted into `.rodata` (112 B). -/
structure SpatialTileStepSpec where
  programIdx      : Nat
  tileInBytes     : Nat
  inSrcBssOff     : Nat
  validInH        : Nat
  validInRowBytes : Nat
  tileInPlane     : Nat
  tileInRow       : Nat
  outSrcBssOff    : Nat
  outDstBssOff    : Nat
  outH            : Nat
  outRowBytes     : Nat
  tileOutPlane    : Nat
  tileOutRow      : Nat
  deriving DecidableEq, Repr

/-- Validate that all logical outputs share `(fullOutH, fullOutW)` with positive channels and sum
    to `totalOutC`. -/
def validateSpatialOutputsAux (fullOutH fullOutW : Nat) :
    List DagAneOutput → Nat → Except String Nat
  | [], acc => .ok acc
  | o :: rest, acc =>
    if o.dims.c == 0 || o.dims.h != fullOutH || o.dims.w != fullOutW then
      .error s!"compile-server-elf: spatial_tile output dims mismatch ({o.dims.c}x{o.dims.h}x{o.dims.w} vs {fullOutH}x{fullOutW})"
    else
      validateSpatialOutputsAux fullOutH fullOutW rest (acc + o.dims.c)

/-- Validate every unique compiled tile program slot `0 .. stageHwx.size - 1` and track max tile
    scratch input/output byte sizes. -/
def validateSpatialProgramsAux
    (target : TaskStream.Target)
    (fullInC totalOutC : Nat)
    (programs : Array CompiledTileProgram)
    (stageHwx : Array VerifiedHwx)
    (idx : Nat)
    (maxIn maxOut : Nat)
    (acc : List SpatialProgSpec) :
    Except String (List SpatialProgSpec × Nat × Nat) :=
  if h : idx < stageHwx.size then
    match programs[idx]? with
    | none => .error s!"compile-server-elf: spatial_tile program index {idx} out of bounds"
    | some p =>
      let vh := stageHwx[idx]'h
      let info := vh.info
      if info.target != target then
        .error s!"compile-server-elf: spatial_tile program[{idx}] target mismatch"
      else if vh.hwx.isEmpty || vh.hwx.size > maxFileSize then
        .error s!"compile-server-elf: spatial_tile program[{idx}] HWX size {vh.hwx.size} out of bounds"
      else if p.inH == 0 || p.inW == 0 || p.outH == 0 || p.outW == 0 then
        .error s!"compile-server-elf: spatial_tile program[{idx}] has zero spatial dim"
      else if info.surfaces.size != 2 then
        .error s!"compile-server-elf: spatial_tile program[{idx}] expected 2 HWX surfaces, got {info.surfaces.size}"
      else do
        checkSectionValid "generic" vh.sections.generic
        checkSectionValid "operation" vh.sections.operation
        checkSectionValid "procedure" vh.sections.procedure
        checkSectionValid "textProperties" vh.sections.textProperties
        let tileInD : TensorDims := { c := fullInC, h := p.inH, w := p.inW }
        let tileOutD : TensorDims := { c := totalOutC, h := p.outH, w := p.outW }
        let tileInBytes := surfSpan tileInD
        let tileOutBytes := surfSpan tileOutD
        if tileInBytes == 0 || tileInBytes % 64 != 0 || tileInBytes > MAX_RW_BYTES then
          .error s!"compile-server-elf: spatial_tile program[{idx}] invalid tileInBytes {tileInBytes}"
        else if tileOutBytes == 0 || tileOutBytes % 64 != 0 || tileOutBytes > MAX_RW_BYTES then
          .error s!"compile-server-elf: spatial_tile program[{idx}] invalid tileOutBytes {tileOutBytes}"
        else
          match info.surfaces[0]?, info.surfaces[1]? with
          | some s0, some s1 =>
            if s0.direction == .input && s1.direction == .output &&
               s0.span.toNat == tileInBytes && s1.span.toNat == tileOutBytes then
              let spec : SpatialProgSpec := {
                inputFirst := true, tileInBytes := tileInBytes, tileOutBytes := tileOutBytes,
                inH := p.inH, inW := p.inW, outH := p.outH, outW := p.outW
              }
              validateSpatialProgramsAux target fullInC totalOutC programs stageHwx (idx + 1)
                (Nat.max maxIn tileInBytes) (Nat.max maxOut tileOutBytes) (spec :: acc)
            else if s0.direction == .output && s1.direction == .input &&
                    s0.span.toNat == tileOutBytes && s1.span.toNat == tileInBytes then
              let spec : SpatialProgSpec := {
                inputFirst := false, tileInBytes := tileInBytes, tileOutBytes := tileOutBytes,
                inH := p.inH, inW := p.inW, outH := p.outH, outW := p.outW
              }
              validateSpatialProgramsAux target fullInC totalOutC programs stageHwx (idx + 1)
                (Nat.max maxIn tileInBytes) (Nat.max maxOut tileOutBytes) (spec :: acc)
            else
              .error s!"compile-server-elf: spatial_tile program[{idx}] HWX surface directions/spans mismatch"
          | _, _ => .error s!"compile-server-elf: spatial_tile program[{idx}] missing HWX surface"
  else
    .ok (acc.reverse, maxIn, maxOut)
termination_by stageHwx.size - idx

/-- Validate every tile placement `t` and construct its precomputed `SpatialTileStepSpec`. -/
def planSpatialTilesAux
    (fullInD : TensorDims) (totalOutC fullOutH fullOutW : Nat)
    (inBaseBssOff outBaseBssOff tileOutBufBssOff : Nat)
    (programs : Array CompiledTileProgram)
    (tiles : Array TilePlacement)
    (idx : Nat)
    (acc : List SpatialTileStepSpec) :
    Except String (List SpatialTileStepSpec) :=
  if h : idx < tiles.size then
    let t := tiles[idx]'h
    match programs[t.programIdx]? with
    | none => .error s!"compile-server-elf: spatial_tile tile[{idx}] programIdx {t.programIdx} out of bounds"
    | some p =>
      if t.inY0 > fullInD.h || t.inX0 > fullInD.w then
        .error s!"compile-server-elf: spatial_tile tile[{idx}] input origin ({t.inY0},{t.inX0}) exceeds ({fullInD.h},{fullInD.w})"
      else if t.outY0 + t.outH > fullOutH || t.outX0 + t.outW > fullOutW then
        .error s!"compile-server-elf: spatial_tile tile[{idx}] output rect out of bounds"
      else if t.cropY + t.outH > p.outH || t.cropX + t.outW > p.outW then
        .error s!"compile-server-elf: spatial_tile tile[{idx}] crop rect out of bounds"
      else
        let fullInRow := surfRow fullInD
        let fullOutD : TensorDims := { c := totalOutC, h := fullOutH, w := fullOutW }
        let fullOutRow := surfRow fullOutD
        let tileInD : TensorDims := { c := fullInD.c, h := p.inH, w := p.inW }
        let tileOutD : TensorDims := { c := totalOutC, h := p.outH, w := p.outW }
        let validInH := Nat.min p.inH (fullInD.h - t.inY0)
        let validInW := Nat.min p.inW (fullInD.w - t.inX0)
        let step : SpatialTileStepSpec := {
          programIdx      := t.programIdx
          tileInBytes     := surfSpan tileInD
          inSrcBssOff     := inBaseBssOff + t.inY0 * fullInRow + 2 * t.inX0
          validInH        := validInH
          validInRowBytes := 2 * validInW
          tileInPlane     := surfPlane tileInD
          tileInRow       := surfRow tileInD
          outSrcBssOff    := tileOutBufBssOff + t.cropY * surfRow tileOutD + 2 * t.cropX
          outDstBssOff    := outBaseBssOff + t.outY0 * fullOutRow + 2 * t.outX0
          outH            := t.outH
          outRowBytes     := 2 * t.outW
          tileOutPlane    := surfPlane tileOutD
          tileOutRow      := surfRow tileOutD
        }
        planSpatialTilesAux fullInD totalOutC fullOutH fullOutW
          inBaseBssOff outBaseBssOff tileOutBufBssOff programs tiles (idx + 1) (step :: acc)
  else
    .ok acc.reverse
termination_by tiles.size - idx

-- ============================================================================
-- 3. Segment 0 `.rodata` Serializers for Program Buffer Tables & Tile Table
-- ============================================================================

/-- Emit 2-entry `H16Buffer[2]` (32 bytes) per program slot in exact HWX surface direction order. -/
def emitSpatialProgBufTablesAux
    (buf : ByteArray) (seg1Vaddr tileInBufBssOff tileOutBufBssOff : Nat) :
    List SpatialProgSpec → ByteArray
  | [] => buf
  | sp :: rest =>
    let inAddr := seg1Vaddr + tileInBufBssOff
    let outAddr := seg1Vaddr + tileOutBufBssOff
    let buf :=
      if sp.inputFirst then
        let buf := pushU64LE buf inAddr
        let buf := pushU64LE buf sp.tileInBytes
        let buf := pushU64LE buf outAddr
        pushU64LE buf sp.tileOutBytes
      else
        let buf := pushU64LE buf outAddr
        let buf := pushU64LE buf sp.tileOutBytes
        let buf := pushU64LE buf inAddr
        pushU64LE buf sp.tileInBytes
    emitSpatialProgBufTablesAux buf seg1Vaddr tileInBufBssOff tileOutBufBssOff rest

/-- Emit 14-u64 (`112`-byte) `TileStepDesc` entries into `.rodata`. -/
def emitSpatialTileTableAux
    (buf : ByteArray) (progBufTablesOff seg1Vaddr : Nat) :
    List SpatialTileStepSpec → ByteArray
  | [] => buf
  | st :: rest =>
    let buf := pushU64LE buf st.programIdx
    let buf := pushU64LE buf (SEG0_VADDR + progBufTablesOff + 32 * st.programIdx)
    let buf := pushU64LE buf st.tileInBytes
    let buf := pushU64LE buf (seg1Vaddr + st.inSrcBssOff)
    let buf := pushU64LE buf st.validInH
    let buf := pushU64LE buf st.validInRowBytes
    let buf := pushU64LE buf st.tileInPlane
    let buf := pushU64LE buf st.tileInRow
    let buf := pushU64LE buf (seg1Vaddr + st.outSrcBssOff)
    let buf := pushU64LE buf (seg1Vaddr + st.outDstBssOff)
    let buf := pushU64LE buf st.outH
    let buf := pushU64LE buf st.outRowBytes
    let buf := pushU64LE buf st.tileOutPlane
    let buf := pushU64LE buf st.tileOutRow
    emitSpatialTileTableAux buf progBufTablesOff seg1Vaddr rest

-- ============================================================================
-- 4. Pure `SHM_SLOT` Geometry & Top-Level Spatial Server ELF64 Builder
-- ============================================================================

/-- Pure ping-pong `SHM_SLOT` layout constructor matching `Vane.Elf.ServerEmit.mkShmSlotLayout`. -/
def mkSpatialShmSlotLayout (inBytes outBytes : Nat) : ShmSlotLayout :=
  let outOffset := alignUpNat inBytes 64
  let slotStride := alignUpNat (outOffset + outBytes) 64
  let totalSize := alignUp16K (SPATIAL_NUM_SHM_SLOTS * slotStride)
  { numSlots   := SPATIAL_NUM_SHM_SLOTS
    slotStride := slotStride
    inOffset   := 0
    inBytes    := inBytes
    outOffset  := outOffset
    outBytes   := outBytes
    totalSize  := totalSize }

/-- Emit Segment 0 (headers, `_start`, `SpatialServerConfigHeader`, `.rodata` blobs & tables)
    and build `(ByteArray, CompiledOnnxServer)` for a validated spatially-tiled server. -/
def emitSpatialSeg0Tail (chain : VerifiedUnifiedChain)
    (fullInD : TensorDims) (totalOutC fullOutH fullOutW totalInputBytes totalOutputBytes : Nat)
    (shmLayout : ShmSlotLayout) (startBytes : ByteArray)
    (progSpecs : List SpatialProgSpec) (maxTileInBytes maxTileOutBytes : Nat)
    (inBaseBssOff outBaseBssOff tileInBufBssOff tileOutBufBssOff totalBssUsed : Nat)
    (tileSteps : List SpatialTileStepSpec) :
    Except String (ByteArray × CompiledOnnxServer) :=
  let numSlots := chain.stageHwx.size
  let fullOutD : TensorDims := { c := totalOutC, h := fullOutH, w := fullOutW }
  let slotFdsBssOff : Nat := 0
  let loadArgsBssOff := alignUpNat (numSlots * 8) 64
  let reqBufBssOff := alignUpNat (loadArgsBssOff + 320) 64
  let devPathOff := CFG_OFFSET + 24 * 8
  let afterDevPath := devPathOff + ABI_ANE_DEV_PATH.toUTF8.size + 1
  let (slotLayouts, afterSlotBlobs) := layoutSlotsRodataAux chain.stageHwx 0 afterDevPath []
  let slotTableOff := alignUpNat afterSlotBlobs 8
  let afterSlotTable := slotTableOff + numSlots * 32
  let progBufTablesOff := alignUpNat afterSlotTable 8
  let afterProgBufTables := progBufTablesOff + numSlots * 32
  let tileTableOff := alignUpNat afterProgBufTables 8
  let seg0Len := tileTableOff + tileSteps.length * 112
  let seg1Vaddr := alignUpNat (SEG0_VADDR + seg0Len) PAGE_ALIGN
  let seg1MemSz := alignUpNat (Nat.max 1 totalBssUsed) PAGE_ALIGN
  if seg1Vaddr + seg1MemSz > MAX_USER_END then
    .error s!"compile-server-elf: spatial_tile virtual address end exceeds limit"
  else
    let reqNonNaN := unifiedChainRequiresNonNaNInputs chain
    let reqNeNorm := unifiedChainRequiresNeNormInputs chain
    let buf := ByteArray.emptyWithCapacity seg0Len
    let buf := emitElfHeader buf
    let buf := emitPhdr buf 5 0 SEG0_VADDR seg0Len seg0Len
    let buf := emitPhdr buf 6 0 seg1Vaddr 0 seg1MemSz
    let buf := pushZeroBytes buf (ENTRY_OFFSET - buf.size)
    let buf := buf ++ startBytes
    let buf := pushZeroBytes buf (CFG_OFFSET - buf.size)
    let buf := pushU64LE buf (SEG0_VADDR + devPathOff)
    let buf := pushU64LE buf numSlots
    let buf := pushU64LE buf (SEG0_VADDR + slotTableOff)
    let buf := pushU64LE buf tileSteps.length
    let buf := pushU64LE buf (SEG0_VADDR + tileTableOff)
    let buf := pushU64LE buf (seg1Vaddr + inBaseBssOff)
    let buf := pushU64LE buf totalInputBytes
    let buf := pushU64LE buf (seg1Vaddr + outBaseBssOff)
    let buf := pushU64LE buf totalOutputBytes
    let buf := pushU64LE buf (seg1Vaddr + tileInBufBssOff)
    let buf := pushU64LE buf fullInD.c
    let buf := pushU64LE buf (if reqNonNaN then 1 else 0)
    let buf := pushU64LE buf (seg1Vaddr + slotFdsBssOff)
    let buf := pushU64LE buf (seg1Vaddr + loadArgsBssOff)
    let buf := pushU64LE buf (if reqNeNorm then 1 else 0)
    let buf := pushU64LE buf (seg1Vaddr + reqBufBssOff)
    let buf := pushU64LE buf shmLayout.slotStride
    let buf := pushU64LE buf shmLayout.outOffset
    let buf := pushU64LE buf shmLayout.totalSize
    let buf := pushU64LE buf (surfPlane fullInD)
    let buf := pushU64LE buf (surfRow fullInD)
    let buf := pushU64LE buf totalOutC
    let buf := pushU64LE buf (surfPlane fullOutD)
    let buf := pushU64LE buf (surfRow fullOutD)
    let buf := pushCString buf ABI_ANE_DEV_PATH
    let buf := emitSlotBlobsAux buf chain.stageHwx slotLayouts 0
    let buf := padToAlign buf 8
    let buf := emitSlotTableAux buf slotLayouts
    let buf := padToAlign buf 8
    let buf := emitSpatialProgBufTablesAux buf seg1Vaddr tileInBufBssOff tileOutBufBssOff progSpecs
    let buf := padToAlign buf 8
    let buf := emitSpatialTileTableAux buf progBufTablesOff seg1Vaddr tileSteps
    if buf.size != seg0Len then
      .error s!"compile-server-elf: spatial_tile internal layout size mismatch ({buf.size} != {seg0Len})"
    else
      let _ := maxTileInBytes; let _ := maxTileOutBytes
      let srv : CompiledOnnxServer := {
        elfBytes      := buf.data.toList.map fun b => BitVec.ofNat 8 b.toNat
        reqNonNaN     := reqNonNaN
        reqNeNorm     := reqNeNorm
        shmSlotLayout := shmLayout
      }
      .ok (buf, srv)

/-- Pure raw spatially-tiled server ELF64 builder from a sealed `VerifiedUnifiedChain`
    (`.spatialTile vt`), returning raw ELF64 bytes paired with static `CompiledOnnxServer`
    metadata. -/
def compileSpatialTiledToServerElfRaw (chain : VerifiedUnifiedChain) (vt : VerifiedTiledWithViews) :
    Except String (ByteArray × CompiledOnnxServer) := do
  let tiled := vt.tiled
  let numSlots := chain.stageHwx.size
  if numSlots == 0 then
    .error "compile-server-elf: spatial_tile chain has 0 programs"
  else if numSlots > SPATIAL_MAX_SERVER_SLOTS then
    .error s!"compile-server-elf: spatial_tile {numSlots} programs exceeds Linux server fd limit ({SPATIAL_MAX_SERVER_SLOTS})"
  else if tiled.programs.size != numSlots then
    .error s!"compile-server-elf: spatial_tile program count mismatch ({tiled.programs.size} != {numSlots})"
  else if tiled.target == .h16 && numSlots > 1 then
    .error "compile-server-elf: multi-program spatial_tile on H16 is unsupported (H16 enforces 1-program-per-boot caveat; use --target h17)"
  else if tiled.tiles.isEmpty then
    .error "compile-server-elf: spatial_tile chain has 0 tiles"
  else do
    let fullDesc ← match extractMultiDagAne? vt.prog with
      | some d => .ok d
      | none => .error "compile-server-elf: spatial_tile program is outside MultiDagAneProgram"
    if fullDesc.inputs.size != 1 then
      .error s!"compile-server-elf: spatial_tile expected 1 graph input, got {fullDesc.inputs.size}"
    else if !fullDesc.staticInputs.isEmpty then
      .error "compile-server-elf: spatial_tile static constant inputs are unsupported"
    else if fullDesc.outputs.isEmpty then
      .error "compile-server-elf: spatial_tile graph has 0 outputs"
    else
      match fullDesc.inputs[0]? with
      | none => .error "compile-server-elf: spatial_tile missing graph input"
      | some fullIn => do
        let fullInD := fullIn.dims
        let fullOutH := tiled.output.h
        let fullOutW := tiled.output.w
        if fullInD.c == 0 || fullInD.h == 0 || fullInD.w == 0 then
          .error "compile-server-elf: spatial_tile graph input has zero dimension"
        else if fullOutH == 0 || fullOutW == 0 then
          .error "compile-server-elf: spatial_tile graph output has zero spatial dimension"
        else do
          let totalOutC ← validateSpatialOutputsAux fullOutH fullOutW fullDesc.outputs.toList 0
          if totalOutC == 0 || totalOutC != tiled.output.c then
            .error s!"compile-server-elf: spatial_tile output channel count mismatch ({totalOutC} != {tiled.output.c})"
          else do
            let fullOutD : TensorDims := { c := totalOutC, h := fullOutH, w := fullOutW }
            let totalInputBytes := surfSpan fullInD
            let totalOutputBytes := surfSpan fullOutD
            if totalInputBytes == 0 || totalInputBytes % 64 != 0 || totalInputBytes > MAX_RW_BYTES then
              .error s!"compile-server-elf: spatial_tile totalInputBytes {totalInputBytes} out of range (1..{MAX_RW_BYTES})"
            else if totalOutputBytes == 0 || totalOutputBytes % 64 != 0 || totalOutputBytes > MAX_RW_BYTES then
              .error s!"compile-server-elf: spatial_tile totalOutputBytes {totalOutputBytes} out of range (1..{MAX_RW_BYTES})"
            else do
              let shmLayout := mkSpatialShmSlotLayout totalInputBytes totalOutputBytes
              if shmLayout.totalSize == 0 || shmLayout.totalSize > SPATIAL_MAX_SHM_BYTES then
                .error s!"compile-server-elf: spatial_tile shmTotalSize {shmLayout.totalSize} out of range (1..{SPATIAL_MAX_SHM_BYTES})"
              else do
                -- 1. Assemble `_start` + leaf subroutines and verify fit before `CFG_OFFSET = 0x800`
                let startInsns ← assemble spatialServerStartAsmItems
                let startBytes := encodeInstrs startInsns
                if ENTRY_OFFSET + startBytes.size > CFG_OFFSET then
                  .error s!"compile-server-elf: internal error: spatial _start ({startBytes.size}B) overflows CFG_OFFSET ({CFG_OFFSET})"
                else do
                  -- 2. Validate programs & compute max tile scratch sizes
                  let (progSpecs, maxTileInBytes, maxTileOutBytes) ←
                    validateSpatialProgramsAux tiled.target fullInD.c totalOutC
                      tiled.programs chain.stageHwx 0 0 0 []
                  if maxTileInBytes == 0 || maxTileOutBytes == 0 then
                    .error "compile-server-elf: spatial_tile empty tile scratch buffer"
                  else do
                    -- 3. Plan `.bss` layout (7 pairwise-disjoint 64B-aligned regions)
                    let loadArgsBssOff := alignUpNat (numSlots * 8) 64
                    let reqBufBssOff := alignUpNat (loadArgsBssOff + 320) 64
                    let inBaseBssOff := alignUpNat (reqBufBssOff + 64) 64
                    let outBaseBssOff := alignUpNat (inBaseBssOff + totalInputBytes) 64
                    let tileInBufBssOff := alignUpNat (outBaseBssOff + totalOutputBytes) 64
                    let tileOutBufBssOff := alignUpNat (tileInBufBssOff + maxTileInBytes) 64
                    let totalBssUsed := tileOutBufBssOff + maxTileOutBytes

                    -- 4. Validate tiles & build precomputed `TileStepDesc` list
                    let tileSteps ← planSpatialTilesAux fullInD totalOutC fullOutH fullOutW
                      inBaseBssOff outBaseBssOff tileOutBufBssOff tiled.programs tiled.tiles 0 []

                    -- 5. Emit Segment 0 bytes & build `CompiledOnnxServer`
                    emitSpatialSeg0Tail chain fullInD totalOutC fullOutH fullOutW
                      totalInputBytes totalOutputBytes shmLayout startBytes
                      progSpecs maxTileInBytes maxTileOutBytes
                      inBaseBssOff outBaseBssOff tileInBufBssOff tileOutBufBssOff totalBssUsed tileSteps

-- ============================================================================
-- 5. Pure Structural I/O Metadata Extractor for `VerifiedServerElf`
-- ============================================================================

private def extractSpatialOutputsMetaAux
    (outNames : Array String) (fallbackName : String) (totalOuts : Nat)
    (outs : Array DagAneOutput) (idx : Nat) (acc : Array (String × Nat)) (sumBytes : Nat) :
    Array (String × Nat) × Nat :=
  if h : idx < outs.size then
    let o := outs[idx]'h
    let rawNm := outNames.getD idx ""
    let nm :=
      if !rawNm.isEmpty then rawNm
      else if totalOuts == 1 then fallbackName
      else s!"y{idx}"
    let sz := surfSpan o.dims
    extractSpatialOutputsMetaAux outNames fallbackName totalOuts outs (idx + 1)
      (acc.push (nm, sz)) (sumBytes + sz)
  else
    (acc, sumBytes)
termination_by outs.size - idx

/-- Extract ordered `(name, byteSize)` pairs for the runtime graph input and every logical output
    of a `.spatialTile vt` chain, matching the exact contiguous `SHM_SLOT` packing order. -/
def extractSpatialIoMeta (vt : VerifiedTiledWithViews) (expectedOutBytes : Nat) :
    Except String (Array (String × Nat) × Array (String × Nat)) := do
  let fullDesc ← match extractMultiDagAne? vt.prog with
    | some d => .ok d
    | none => .error "compile-server-elf: spatial_tile program is outside MultiDagAneProgram"
  if fullDesc.inputs.size != 1 || fullDesc.outputs.isEmpty then
    .error "compile-server-elf: spatial_tile invalid input/output count"
  else
    match fullDesc.inputs[0]? with
    | none => .error "compile-server-elf: spatial_tile missing input"
    | some fullIn =>
      let inputs := #[(vt.tiled.input.name, surfSpan fullIn.dims)]
      let (outputs, sumOutBytes) :=
        extractSpatialOutputsMetaAux vt.prog.outputNames vt.tiled.output.name
          fullDesc.outputs.size fullDesc.outputs 0 #[] 0
      if sumOutBytes != expectedOutBytes then
        .error s!"compile-server-elf: spatial_tile output byte sum {sumOutBytes} != {expectedOutBytes}"
      else
        .ok (inputs, outputs)

end Vane.Elf
