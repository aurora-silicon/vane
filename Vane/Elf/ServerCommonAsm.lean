module

public import Vane.Elf.AArch64Emit
public import Vane.Elf.Common

@[expose] public section

/-!
# Shared Persistent `VaneServer` AArch64 Assembly Subroutines (`Vane.Elf.ServerCommonAsm`)

Pure `List AsmItem` fragments shared across the three persistent `VaneServer` static `aarch64-linux`
ELF64 emitters (`Vane.Elf.ServerEmit`, `Vane.Elf.SpatialServerEmit`, `Vane.Elf.LlmServerAsm`, and
`Vane.Elf.LlmServerEmit`):

- Startup (`mmap`, `/dev/accel/accel0` `openat` + `slotFds[x21]` registration, `H16_LOAD_EXT` /
  `H16_EXEC` `ioctl` wrappers, and ONNX `Phase 0` / slot-load / slot-exec blocks).
- Framed stdin/stdout pipe loops with partial-`read`/`write` and `-EINTR` retry, ONNX request-loop
  decoding & FP16 input-domain guards, SHM output slot pointer calculation, and 20-byte response /
  in-band `TAG_ERR` framing.
- Fail-closed shutdown (`munmap` `SHM_SLOT`, `close` opened ANE fds `[0 .. x21)`, `exit_group`).
- Zero-stack leaf subroutines (`fn_memzero8`, `fn_memcpy8`) and inline 8-byte copy loops.

Marked `@[expose] public section` so proof modules that `import all` one of the server emitters
unfold these pure list definitions transparently by `rfl`.
-/

namespace Vane.Elf

open Vane.Elf.AArch64

/-- `mmap(NULL, *(x19 + 8*lenImm12), prot, MAP_SHARED, fd, 0)` into `dstReg`, failing closed to
    `shutdown_err_3` on negative return (11 instructions). -/
def serverMmapFdAsm (lenImm12 : BitVec 12) (prot fd : BitVec 16) (dstReg : Gpr) : List AsmItem := [
  .op (.movz64 x0 0#16 0#2),              -- addr = NULL
  .op (.ldr64Imm x1 x19 lenImm12),        -- len = *(x19 + 8 * lenImm12)
  .op (.movz64 x2 prot 0#2),              -- prot
  .op (.movz64 x3 1#16 0#2),              -- flags = MAP_SHARED (1)
  .op (.movz64 x4 fd 0#2),                -- fd
  .op (.movz64 x5 0#16 0#2),              -- offset = 0
  .op (.movz64 x8 ABI_SYS_MMAP 0#2),
  .op .svc0,
  .op (.cmpImm64 x0 0#12),
  .bCondTo .lt "shutdown_err_3",
  .op (.movReg64 dstReg x0)
]

/-- Phase 1b: `mmap` inherited `SHM_SLOT` (`fd = 3`, `PROT_READ | PROT_WRITE`, `MAP_SHARED`) into
    `x28`, labelled `"mmap_shm"` (11 instructions). -/
def serverMmapShmAsm (shmTotalSizeImm12 : BitVec 12) : List AsmItem :=
  .label "mmap_shm" :: serverMmapFdAsm shmTotalSizeImm12 3#16 3#16 x28

/-- Phase 1 loop header: exit `"load_loop"` to `"mmap_shm"` once `x21 >= x24`, otherwise open
    `/dev/accel/accel0` (`O_RDWR | O_CLOEXEC`), store the fd into `slotFds[x21]`, copy it to
    `fdReg`, and increment `x21` immediately so any subsequent error closes it cleanly
    (15 instructions). -/
def serverOpenAneFdAsm (fdReg : Gpr) : List AsmItem := [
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
  .op (.movReg64 fdReg x0),
  .op (.addImm64 x21 x21 1#12)
]

/-- Zero 248 bytes of `H16LoadExtArgs` at `x23` via `fn_memzero8` (3 instructions). -/
def callMemzeroLoadArgsAsm : List AsmItem := [
  .op (.movReg64 x0 x23),
  .op (.movz64 x1 248#16 0#2),
  .blTo "fn_memzero8"
]

/-- Invoke `ioctl(x0, ioctlCmd, arg2)` where `setArg2` populates `x2`, failing closed to
    `"shutdown_err_3"` on negative return (7 instructions). -/
def serverIoctlAsm (ioctlCmd : Nat) (setArg2 : AsmInstr) : List AsmItem := [
  .op (.movz64 x1 (lo16 ioctlCmd) 0#2),
  .op (.movk64 x1 (hi16 ioctlCmd) 1#2),
  .op setArg2,
  .op (.movz64 x8 ABI_SYS_IOCTL 0#2),
  .op .svc0,
  .op (.cmpImm64 x0 0#12),
  .bCondTo .lt "shutdown_err_3"
]

/-- Invoke `ioctl(fdReg, IOCTL_ANE_H16_LOAD_EXT, x23)` and fail closed to `"shutdown_err_3"`
    (8 instructions). -/
def serverIoctlH16LoadExtAsm (fdReg : Gpr) : List AsmItem :=
  .op (.movReg64 x0 fdReg) :: serverIoctlAsm ABI_IOCTL_H16_LOAD_EXT (.movReg64 x2 x23)

/-- ONNX server Phase 0: load persistent config pointers from `CFG_VADDR = 0x400800` into
    `x19..x28` (9 instructions). -/
def onnxPhase0InitAsm : List AsmItem := [
  .op (.movz64 x19 (lo16 CFG_VADDR) 0#2),
  .op (.movk64 x19 (hi16 CFG_VADDR) 1#2),
  .op (.ldr64Imm x20 x19 12#12),          -- x20 = slotFdsAddr
  .op (.movz64 x21 0#16 0#2),             -- x21 = loadedCount = 0
  .op (.ldr64Imm x23 x19 13#12),          -- x23 = loadArgsAddr (execArgsAddr = x23 + 256)
  .op (.ldr64Imm x24 x19 1#12),           -- x24 = numSlots
  .op (.ldr64Imm x25 x19 3#12),           -- x25 = numSteps / numTiles
  .op (.ldr64Imm x26 x19 2#12),           -- x26 = slotPtr = slotTableAddr
  .op (.movz64 x28 0#16 0#2)              -- x28 = shmBase = 0 (unmapped)
]

/-- Populate `H16LoadExtArgs` at `x23` from `slotTable` entry at `x26`, invoke
    `ioctl(x10, IOCTL_ANE_H16_LOAD_EXT, x23)`, advance `x26 += 32`, and branch to `"load_loop"`
    (18 instructions). -/
def onnxLoadSlotIoctlAsm : List AsmItem := [
  .op (.ldr64Imm x9 x26 0#12),            -- hwxPtr
  .op (.str64Imm x9 x23 0#12),            -- loadArgs.hwxPtr (+0x00)
  .op (.ldr64Imm x9 x26 1#12),            -- hwxSize
  .op (.str64Imm x9 x23 1#12),            -- loadArgs.hwxSize (+0x08)
  .op (.ldr64Imm x9 x26 2#12),            -- sectionsPtr
  .op (.str64Imm x9 x23 2#12),            -- loadArgs.sectionsPtr (+0x10)
  .op (.movz64 x9 4#16 0#2),              -- sectionCount = 4 (lo32), flags = 0 (hi32)
  .op (.str64Imm x9 x23 3#12)             -- loadArgs.sectionCount / flags (+0x18..+0x1f)
] ++ (serverIoctlH16LoadExtAsm x10 ++ [
  .op (.addImm64 x26 x26 32#12),
  .bTo "load_loop"
])

/-- Load `fd = slotFds[*(x27 + 0)]` and invoke `ioctl(fd, IOCTL_ANE_H16_EXEC, x15)`
    (10 instructions). -/
def onnxExecSlotIoctlAsm : List AsmItem := [
  .op (.ldr64Imm x9 x27 0#12),
  .op (.addRegLsl64 x9 x20 x9 3#6),
  .op (.ldr64Imm x0 x9 0#12)
] ++ serverIoctlAsm ABI_IOCTL_H16_EXEC (.movReg64 x2 x15)

/-- Partial-`read` + `-EINTR` (`x14 = -4`) retry loop reading `x10` bytes from `stdin` (`fd = 0`)
    into `x9` while accumulating total bytes read in `x11` (15 instructions). -/
def pipeReadLoopWithGotAsm (loopLbl doneLbl eofLbl errLbl : String) : List AsmItem := [
  .label loopLbl,
  .cbzTo x10 doneLbl,
  .op (.movz64 x0 0#16 0#2),              -- fd = 0 (stdin)
  .op (.movReg64 x1 x9),
  .op (.movReg64 x2 x10),
  .op (.movz64 x8 ABI_SYS_READ 0#2),
  .op .svc0,
  .op (.cmpReg64 x0 x14),                 -- ret == -EINTR?
  .bCondTo .eq loopLbl,
  .cbzTo x0 eofLbl,                       -- ret == 0 (EOF)?
  .op (.cmpImm64 x0 0#12),                -- ret < 0 (error)?
  .bCondTo .lt errLbl,
  .op (.addRegLsl64 x9 x9 x0 0#6),        -- ptr += ret
  .op (.addRegLsl64 x11 x11 x0 0#6),      -- got += ret
  .op (.subReg64 x10 x10 x0),             -- rem -= ret
  .bTo loopLbl
]

/-- Partial-`write` + `-EINTR` (`x14 = -4`) retry loop writing `x10` bytes from `x9` to `stdout`
    (`fd = 1`) (13 instructions). -/
def pipeWriteLoopAsm (loopLbl doneLbl errLbl : String) : List AsmItem := [
  .label loopLbl,
  .cbzTo x10 doneLbl,
  .op (.movz64 x0 1#16 0#2),              -- fd = 1 (stdout)
  .op (.movReg64 x1 x9),
  .op (.movReg64 x2 x10),
  .op (.movz64 x8 ABI_SYS_WRITE 0#2),
  .op .svc0,
  .op (.cmpReg64 x0 x14),                 -- ret == -EINTR?
  .bCondTo .eq loopLbl,
  .op (.cmpImm64 x0 0#12),
  .bCondTo .le errLbl,
  .op (.addRegLsl64 x9 x9 x0 0#6),
  .op (.subReg64 x10 x10 x0),
  .bTo loopLbl
]

/-- ONNX server Phase 2 + Phase 2b: persistent framed `req_loop` reading the 16-byte header and
    4-byte `shmSlotIdx`, computing `inPtr` into `x15`, and running both compile-time FP16
    input-domain guards (`reqNonNaN` and `reqNeNorm`) directly on `[inPtr, inPtr + totalInputBytes)`
    through `.label "checks_done"` (79 instructions). -/
def onnxReqLoopAndGuardsAsm : List AsmItem := [
  .label "req_loop",
  .op (.ldr64Imm x15 x19 15#12),          -- x15 = reqBufAddr
  .op (.movReg64 x9 x15),                 -- ptr = reqBuf
  .op (.movz64 x10 16#16 0#2),            -- rem = 16 (VANE_HEADER_SIZE)
  .op (.movz64 x11 0#16 0#2),             -- got = 0
  .op (.movn64 x14 3#16 0#2)              -- x14 = -4 (-EINTR)
] ++ (pipeReadLoopWithGotAsm "read_hdr_loop" "hdr_read_done" "hdr_eof" "shutdown_trunc" ++ [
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

  .label "checks_done"
])

/-- Reload `x15 = reqBufAddr`, `x9 = shmSlotIdx`, and compute `dstReg = slotBase + shmOutOffset`
    (8 instructions + 1 label). -/
def onnxOutSlotPtrAsm (dstReg : Gpr) : List AsmItem := [
  .op (.ldr64Imm x15 x19 15#12),          -- x15 = reqBufAddr
  .op (.ldr32Imm x9 x15 4#12),            -- x9 = shmSlotIdx (0 or 1)
  .op (.movReg64 dstReg x28),             -- dstReg = shmBase
  .cbzTo x9 "out_slot_ready",
  .op (.ldr64Imm x10 x19 16#12),          -- shmSlotStride
  .op (.addRegLsl64 dstReg dstReg x10 0#6),
  .label "out_slot_ready",
  .op (.ldr64Imm x10 x19 17#12),          -- shmOutOffset
  .op (.addRegLsl64 dstReg dstReg x10 0#6)
]

/-- ONNX server Phase 4 tail + Phase 4b: build 20-byte `TAG_SLOT_DONE` or in-band `TAG_ERR`
    (`ERR_FP16_NAN`, `ERR_FP16_NENORM`, `ERR_BAD_SLOT`, `ERR_BAD_TAG`) into `respBuf = x15 + 32`
    and write all 20 bytes to `stdout` with partial-`write` + `-EINTR` retry (37 instructions). -/
def onnxBuildSlotDoneAndErrRespAsm : List AsmItem := [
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
  .op (.movn64 x14 3#16 0#2)              -- x14 = -4 (-EINTR)
] ++ pipeWriteLoopAsm "write_resp_loop" "req_loop" "shutdown_err_3"

/-- Phase 5: clean shutdown — set exit code in `exitReg`, `munmap` `SHM_SLOT` if `x28 ≠ 0`,
    `close` all opened ANE fds `[0 .. x21)`, and invoke `exit_group(exitReg)` (22 instructions). -/
def serverShutdownAsm (exitReg : Gpr) (shmTotalSizeImm12 : BitVec 12) : List AsmItem := [
  .label "shutdown_eof",
  .op (.movz64 exitReg 0#16 0#2),
  .bTo "cleanup_and_exit",
  .label "shutdown_trunc",
  .op (.movz64 exitReg 1#16 0#2),
  .bTo "cleanup_and_exit",
  .label "shutdown_err_3",
  .op (.movz64 exitReg 3#16 0#2),

  .label "cleanup_and_exit",
  .cbzTo x28 "close_fds_start",
  .op (.movReg64 x0 x28),                 -- addr = shmBase
  .op (.ldr64Imm x1 x19 shmTotalSizeImm12), -- len = shmTotalSize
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
  .op (.movReg64 x0 exitReg),
  .op (.movz64 x8 ABI_SYS_EXIT_GROUP 0#2),
  .op .svc0
]

/-- Leaf subroutine `fn_memzero8(x0 = dst, x1 = byteLen [mult 8])` — clobbers `x0, x1`
    (6 instructions). -/
def fnMemzero8Asm : List AsmItem := [
  .label "fn_memzero8",
  .cbzTo x1 "fn_memzero8_done",
  .op (.str64Imm xzr x0 0#12),
  .op (.addImm64 x0 x0 8#12),
  .op (.subImm64 x1 x1 8#12),
  .bTo "fn_memzero8",
  .label "fn_memzero8_done",
  .op .ret
]

/-- Leaf subroutine `fn_memcpy8(x0 = dst, x1 = src, x2 = byteLen [mult 8])` using `scratchReg`
    (8 instructions). -/
def fnMemcpy8Asm (scratchReg : Gpr) : List AsmItem := [
  .label "fn_memcpy8",
  .cbzTo x2 "fn_memcpy8_done",
  .op (.ldr64Imm scratchReg x1 0#12),
  .op (.str64Imm scratchReg x0 0#12),
  .op (.addImm64 x0 x0 8#12),
  .op (.addImm64 x1 x1 8#12),
  .op (.subImm64 x2 x2 8#12),
  .bTo "fn_memcpy8",
  .label "fn_memcpy8_done",
  .op .ret
]

/-- Inline 8-byte bulk copy loop (`x11 = dst`, `x12 = src`, `x13 = byteLen [mult 8]`, scratch `x14`)
    (7 instructions). -/
def inlineCopy8LoopAsm (loopLbl doneLbl : String) : List AsmItem := [
  .label loopLbl,
  .cbzTo x13 doneLbl,
  .op (.ldr64Imm x14 x12 0#12),
  .op (.str64Imm x14 x11 0#12),
  .op (.addImm64 x11 x11 8#12),
  .op (.addImm64 x12 x12 8#12),
  .op (.subImm64 x13 x13 8#12),
  .bTo loopLbl,
  .label doneLbl
]

end Vane.Elf
