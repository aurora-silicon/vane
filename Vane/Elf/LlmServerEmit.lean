module

public import Vane.Elf.AArch64Emit
import Vane.Elf.LlmServerAsm
public import Vane.Elf.LlmBundle
import Vane.Elf.Common

public section

/-!
# Persistent Multi-Slot LLM `VaneServer` Static `aarch64-linux` ELF64 Emitter (`Vane.Elf.LlmServerEmit`)

Compiles a validated `Vane.Spec.LlmModelSpec` (or precompiled `CompiledChunkPlan` arrays from
parallel CLI compilation) into:
1. A compact 2-segment static `aarch64-linux` ELF64 persistent server executable (`ET_EXEC`,
   `EM_AARCH64 = 183`, `p_align = 0x10000`, Apple Silicon 16 KiB page-safe) with fixed
   `LLM_CFG_OFFSET = 0x4000`, zero stack frame usage, and leaf subroutines (`bl`/`ret`).
2. A deterministic 16 KiB-padded external weights bundle (`bundleBytes`) mapped read-only from
   inherited `fd 4` (`WEIGHTS_FD`).

Implements the complete wire protocol, host surface packing, KV-cache management, NaN detection
and `-0.0 → +0.0` canonicalization, deterministic `fp16OrderKey` Top-K selection into `SHM_SLOT`
(`fd 3`), per-slot NaN auto-reset, and fail-closed startup/shutdown semantics of
`Vane.Spec.LlmServer`.

Pure Lean 4 stdlib (zero `Lean.Loop.forIn` / `while`, zero `partial`/`unsafe`, zero `Float`).
-/

namespace Vane.Elf

open Vane.Elf.AArch64
open Vane.Spec
open Vane.Spec.Drivers.AneH17

/-- Fixed `.rodata` config header file offset for LLM `VaneServer` ELFs (`16 KiB`). -/
def LLM_CFG_OFFSET : Nat := 0x4000

/-- Fixed `.rodata` config header virtual address (`0x404000`). -/
def LLM_CFG_VADDR : Nat := SEG0_VADDR + LLM_CFG_OFFSET

/-- Number of `u64` fields in `LlmConfigHeader` (`63 × 8 = 504` bytes). -/
def LLM_CFG_U64_COUNT : Nat := 63

/-- Maximum external weights bundle size (`4 GiB`). -/
def MAX_LLM_BUNDLE_BYTES : Nat := 4 * 1024 * 1024 * 1024

/-- Sealed persistent LLM `VaneServer` ELF64 + 16 KiB-padded external weights bundle token.
    Its `mk` constructor is private so callers can only obtain one via `assembleVerifiedLlmServerElf`
    or `compileLlmToVerifiedServerElf` and write it to disk strictly via
    `Vane.Cli.writeVerifiedLlmServer`. -/
structure VerifiedLlmServerElf where
  private mk ::
  elfBytes : ByteArray
  compiled : CompiledLlmServer

-- ============================================================================
-- 1. Zero-Stack AArch64 Assembly for Persistent LLM `VaneServer`
-- ============================================================================

/-- Complete symbolic AArch64 assembly stream for the persistent multi-slot LLM `VaneServer`
    entrypoint (`_start`), request loop, shutdown, and leaf/mid-level subroutines. -/
def llmServerStartAsmItems : List AsmItem := [
  -- ==========================================================================
  -- Phase 0: Load persistent pointers from LlmConfigHeader at LLM_CFG_VADDR (0x404000)
  -- ==========================================================================
  .op (.movz64 x19 (lo16 LLM_CFG_VADDR) 0#2),
  .op (.movk64 x19 (hi16 LLM_CFG_VADDR) 1#2),
  .op (.ldr64Imm x20 x19 4#12),           -- x20 = slotFdsAddr
  .op (.movz64 x21 0#16 0#2),             -- x21 = loadedCount = 0
  .op (.movz64 x22 0#16 0#2),             -- x22 = weightsBase = 0
  .op (.ldr64Imm x23 x19 5#12),           -- x23 = loadArgsAddr
  .op (.movz64 x28 0#16 0#2),             -- x28 = shmBase = 0 (unmapped)

  -- Phase 0b: mmap inherited read-only weights bundle (fd = 4, PROT_READ, MAP_SHARED)
  .op (.movz64 x0 0#16 0#2),              -- addr = NULL
  .op (.ldr64Imm x1 x19 3#12),            -- len = bundleSize
  .op (.movz64 x2 1#16 0#2),              -- prot = PROT_READ (1)
  .op (.movz64 x3 1#16 0#2),              -- flags = MAP_SHARED (1)
  .op (.movz64 x4 4#16 0#2),              -- fd = 4 (WEIGHTS_FD)
  .op (.movz64 x5 0#16 0#2),              -- offset = 0
  .op (.movz64 x8 ABI_SYS_MMAP 0#2),
  .op .svc0,
  .op (.cmpImm64 x0 0#12),
  .bCondTo .lt "shutdown_err_3",
  .op (.movReg64 x22 x0),                 -- x22 = weightsBase

  -- ==========================================================================
  -- Phase 1: Startup — open /dev/accel/accel0 and H16_LOAD_EXT all numProgs stages once
  -- ==========================================================================
  .op (.ldr64Imm x24 x19 1#12),           -- x24 = numProgs
  .op (.ldr64Imm x25 x19 2#12),           -- x25 = progPtr = progTableAddr
  .label "load_loop",
  .op (.cmpReg64 x21 x24),
  .bCondTo .hs "mmap_shm",

  -- openat(AT_FDCWD, devPathAddr, O_RDWR | O_CLOEXEC, 0)
  .op (.movn64 x0 ABI_AT_FDCWD_NOT 0#2),
  .op (.ldr64Imm x1 x19 0#12),
  .op (.movz64 x2 (lo16 ABI_O_RDWR_CLOEXEC) 0#2),
  .op (.movk64 x2 (hi16 ABI_O_RDWR_CLOEXEC) 1#2),
  .op (.movz64 x3 0#16 0#2),
  .op (.movz64 x8 ABI_SYS_OPENAT 0#2),
  .op .svc0,
  .op (.cmpImm64 x0 0#12),
  .bCondTo .lt "shutdown_err_3",

  -- Record open fd in slotFds[x21] and increment loadedCount immediately
  .op (.addRegLsl64 x9 x20 x21 3#6),
  .op (.str64Imm x0 x9 0#12),
  .op (.movReg64 x26 x0),                 -- x26 = fd
  .op (.addImm64 x21 x21 1#12),

  -- Zero 248 bytes of H16LoadExtArgs at x23
  .op (.movReg64 x0 x23),
  .op (.movz64 x1 248#16 0#2),
  .blTo "fn_memzero8",

  -- Build 4 x H16Section in secScratch = x23 + 256 (64 B)
  .op (.addImm64 x9 x23 256#12),
  -- sec[0]: GENERIC (1)
  .op (.movz64 x10 ABI_SEC_KIND_GENERIC 0#2),
  .op (.str32Imm x10 x9 0#12),
  .op (.ldr64Imm x10 x25 3#12),           -- genSize
  .op (.str32Imm x10 x9 1#12),
  .op (.ldr64Imm x10 x25 2#12),           -- genRelOff
  .op (.addRegLsl64 x10 x10 x22 0#6),
  .op (.str64Imm x10 x9 1#12),
  -- sec[1]: OPERATION (2)
  .op (.movz64 x10 ABI_SEC_KIND_OPERATION 0#2),
  .op (.str32Imm x10 x9 4#12),
  .op (.ldr64Imm x10 x25 5#12),           -- opSize
  .op (.str32Imm x10 x9 5#12),
  .op (.ldr64Imm x10 x25 4#12),           -- opRelOff
  .op (.addRegLsl64 x10 x10 x22 0#6),
  .op (.str64Imm x10 x9 3#12),
  -- sec[2]: PROCEDURE (3)
  .op (.movz64 x10 ABI_SEC_KIND_PROCEDURE 0#2),
  .op (.str32Imm x10 x9 8#12),
  .op (.ldr64Imm x10 x25 7#12),           -- procSize
  .op (.str32Imm x10 x9 9#12),
  .op (.ldr64Imm x10 x25 6#12),           -- procRelOff
  .op (.addRegLsl64 x10 x10 x22 0#6),
  .op (.str64Imm x10 x9 5#12),
  -- sec[3]: TEXT_PROPERTIES (4)
  .op (.movz64 x10 ABI_SEC_KIND_TEXT_PROPERTIES 0#2),
  .op (.str32Imm x10 x9 12#12),
  .op (.ldr64Imm x10 x25 9#12),           -- tpropSize
  .op (.str32Imm x10 x9 13#12),
  .op (.ldr64Imm x10 x25 8#12),           -- tpropRelOff
  .op (.addRegLsl64 x10 x10 x22 0#6),
  .op (.str64Imm x10 x9 7#12),

  -- Populate H16LoadExtArgs at x23
  .op (.ldr64Imm x10 x25 0#12),           -- hwxRelOff
  .op (.addRegLsl64 x10 x10 x22 0#6),
  .op (.str64Imm x10 x23 0#12),           -- hwxPtr (+0x00)
  .op (.ldr64Imm x10 x25 1#12),           -- hwxSize
  .op (.str64Imm x10 x23 1#12),           -- hwxSize (+0x08)
  .op (.str64Imm x9 x23 2#12),            -- sectionsPtr = secScratch (+0x10)
  .op (.movz64 x10 4#16 0#2),             -- sectionCount = 4 (lo32), flags = 0 (hi32)
  .op (.str64Imm x10 x23 3#12),           -- (+0x18..+0x1f)

  -- ioctl(fd, IOCTL_ANE_H16_LOAD_EXT, loadArgsAddr)
  .op (.movReg64 x0 x26),
  .op (.movz64 x1 (lo16 ABI_IOCTL_H16_LOAD_EXT) 0#2),
  .op (.movk64 x1 (hi16 ABI_IOCTL_H16_LOAD_EXT) 1#2),
  .op (.movReg64 x2 x23),
  .op (.movz64 x8 ABI_SYS_IOCTL 0#2),
  .op .svc0,
  .op (.cmpImm64 x0 0#12),
  .bCondTo .lt "shutdown_err_3",

  .op (.addImm64 x25 x25 80#12),
  .bTo "load_loop",

  -- Phase 1b: mmap inherited SHM_SLOT (fd = 3, PROT_READ|PROT_WRITE, MAP_SHARED)
  .label "mmap_shm",
  .op (.movz64 x0 0#16 0#2),
  .op (.ldr64Imm x1 x19 14#12),           -- shmTotalSize
  .op (.movz64 x2 3#16 0#2),              -- PROT_READ | PROT_WRITE
  .op (.movz64 x3 1#16 0#2),              -- MAP_SHARED
  .op (.movz64 x4 3#16 0#2),              -- fd = 3
  .op (.movz64 x5 0#16 0#2),
  .op (.movz64 x8 ABI_SYS_MMAP 0#2),
  .op .svc0,
  .op (.cmpImm64 x0 0#12),
  .bCondTo .lt "shutdown_err_3",
  .op (.movReg64 x28 x0),                 -- x28 = shmBase

  -- ==========================================================================
  -- Phase 2: Persistent Framed Request Loop
  -- ==========================================================================
  .label "req_loop",
  .op (.ldr64Imm x0 x19 6#12),            -- reqBufAddr
  .op (.movz64 x1 16#16 0#2),             -- 16 B header
  .op (.movz64 x2 1#16 0#2),              -- allowCleanEof = 1
  .blTo "fn_read_exact",
  .op (.cmpImm64 x0 1#12),
  .bCondTo .eq "shutdown_eof",
  .cbnzTo x0 "shutdown_trunc",

  -- Dispatch on tag (u32 at reqBuf + 0)
  .op (.ldr64Imm x9 x19 6#12),            -- reqBufAddr
  .op (.ldr32Imm x10 x9 0#12),            -- tag
  .op (.cmpImm64 x10 2#12),               -- TAG_PREFILL_CHUNK (2)
  .bCondTo .eq "handle_prefill",
  .op (.cmpImm64 x10 3#12),               -- TAG_DECODE_BATCH (3)
  .bCondTo .eq "handle_decode",
  .op (.cmpImm64 x10 4#12),               -- TAG_FREE_SLOT (4)
  .bCondTo .eq "handle_free",
  -- Unrecognized tag -> TAG_ERR(reqId, ERR_BAD_TAG) without reading payload
  .op (.movz64 x11 5#16 0#2),
  .bTo "send_err_resp",

  -- ==========================================================================
  -- Handler A: TAG_FREE_SLOT (4)
  -- ==========================================================================
  .label "handle_free",
  .op (.ldr64Imm x0 x19 6#12),
  .op (.addImm64 x0 x0 16#12),            -- reqBuf + 16
  .op (.movz64 x1 4#16 0#2),
  .op (.movz64 x2 0#16 0#2),
  .blTo "fn_read_exact",
  .cbnzTo x0 "shutdown_trunc",

  .op (.ldr64Imm x9 x19 6#12),
  .op (.ldr32Imm x24 x9 4#12),            -- x24 = kvSlot
  .op (.ldr64Imm x10 x19 15#12),          -- maxSlots
  .op (.cmpReg64 x24 x10),
  .bCondTo .hs "err_bad_slot",

  -- Zero KV cache and slotPos[kvSlot]
  .op (.movReg64 x0 x24),
  .blTo "fn_zero_kv_slot",
  .op (.ldr64Imm x9 x19 9#12),            -- slotPosAddr
  .op (.addRegLsl64 x9 x9 x24 3#6),
  .op (.str64Imm xzr x9 0#12),

  -- Reply TAG_FREE_OK (20 B)
  .op (.ldr64Imm x9 x19 6#12),            -- reqBufAddr
  .op (.ldr64Imm x10 x19 7#12),           -- respBufAddr
  .op (.movz64 x11 0x84#16 0#2),          -- TAG_FREE_OK
  .op (.str32Imm x11 x10 0#12),
  .op (.str32Imm xzr x10 1#12),
  .op (.ldr64Imm x11 x9 1#12),            -- reqId
  .op (.str64Imm x11 x10 1#12),
  .op (.str32Imm x24 x10 4#12),           -- kvSlot
  .op (.movReg64 x0 x10),
  .op (.movz64 x1 20#16 0#2),
  .bTo "send_resp_and_loop",

  -- ==========================================================================
  -- Handler B: TAG_PREFILL_CHUNK (2)
  -- ==========================================================================
  .label "handle_prefill",
  .op (.ldr64Imm x0 x19 6#12),
  .op (.addImm64 x0 x0 16#12),            -- reqBuf + 16
  .op (.movz64 x1 12#16 0#2),             -- kvSlot, pos, count
  .op (.movz64 x2 0#16 0#2),
  .blTo "fn_read_exact",
  .cbnzTo x0 "shutdown_trunc",

  -- Bound count <= maxPrefillTokens before reading tokens into reqBuf + 28
  .op (.ldr64Imm x9 x19 6#12),
  .op (.ldr32Imm x10 x9 6#12),            -- count (+24)
  .op (.ldr64Imm x11 x19 17#12),          -- maxPrefillTokens
  .op (.cmpReg64 x10 x11),
  .bCondTo .hi "shutdown_trunc",

  -- Read 4 * count token bytes into reqBuf + 28
  .op (.addImm64 x0 x9 28#12),
  .op (.addRegLsl64 x1 xzr x10 2#6),      -- 4 * count
  .op (.movz64 x2 0#16 0#2),
  .blTo "fn_read_exact",
  .cbnzTo x0 "shutdown_trunc",

  -- Validate kvSlot < maxSlots -> ERR_BAD_SLOT
  .op (.ldr64Imm x9 x19 6#12),
  .op (.ldr32Imm x10 x9 4#12),            -- kvSlot (+16)
  .op (.ldr64Imm x11 x19 15#12),          -- maxSlots
  .op (.cmpReg64 x10 x11),
  .bCondTo .hs "err_bad_slot",

  -- Validate count > 0, pos == slotPos[kvSlot], pos + count <= ctxLen, all tok < vocabSize -> ERR_BAD_POS
  .op (.ldr32Imm x11 x9 5#12),            -- pos (+20)
  .op (.ldr32Imm x12 x9 6#12),            -- count (+24)
  .cbzTo x12 "err_bad_pos",
  .op (.ldr64Imm x13 x19 9#12),           -- slotPosAddr
  .op (.addRegLsl64 x13 x13 x10 3#6),
  .op (.ldr64Imm x14 x13 0#12),           -- slotPos[kvSlot]
  .op (.cmpReg64 x11 x14),
  .bCondTo .ne "err_bad_pos",
  .op (.addRegLsl64 x14 x11 x12 0#6),     -- pos + count
  .op (.ldr64Imm x15 x19 18#12),          -- ctxLen
  .op (.cmpReg64 x14 x15),
  .bCondTo .hi "err_bad_pos",
  -- Check all tokens[0..count-1] < vocabSize
  .op (.addImm64 x13 x9 28#12),           -- tokPtr
  .op (.movReg64 x14 x12),                -- rem = count
  .op (.ldr64Imm x15 x19 20#12),          -- vocabSize
  .label "prefill_val_tok_loop",
  .cbzTo x14 "prefill_val_ok",
  .op (.ldr32Imm x0 x13 0#12),
  .op (.cmpReg64 x0 x15),
  .bCondTo .hs "err_bad_pos",
  .op (.addImm64 x13 x13 4#12),
  .op (.subImm64 x14 x14 1#12),
  .bTo "prefill_val_tok_loop",

  .label "prefill_val_ok",
  -- Compute kvSlotBase into x26
  .op (.ldr64Imm x0 x19 38#12),           -- kvSlotStride
  .op (.mul64 x26 x10 x0),
  .op (.ldr64Imm x0 x19 37#12),           -- kvBaseAddr
  .op (.addRegLsl64 x26 x26 x0 0#6),

  -- Decide fast prefillChunks path vs sequential decode fallback
  .op (.ldr64Imm x0 x19 46#12),           -- numPrefillChunks
  .cbzTo x0 "prefill_fallback_start",
  .op (.ldr64Imm x1 x19 19#12),           -- prefillLen
  .op (.cmpReg64 x12 x1),                 -- count == prefillLen?
  .bCondTo .ne "prefill_fallback_start",

  -- Fast prefillChunks path: pack embed, RoPE, mask once for [pos .. pos + prefillLen)
  .op (.addImm64 x0 x9 28#12),            -- tokensPtr
  .op (.movReg64 x1 x12),                 -- prefillLen
  .blTo "fn_pack_embed_prefill",
  .op (.ldr64Imm x9 x19 6#12),
  .op (.ldr32Imm x0 x9 5#12),             -- pos
  .op (.ldr32Imm x1 x9 6#12),             -- prefillLen
  .blTo "fn_pack_rope_prefill",
  .op (.ldr64Imm x9 x19 6#12),
  .op (.ldr32Imm x0 x9 5#12),             -- pos
  .blTo "fn_fill_prefill_mask",

  .op (.movz64 x24 0#16 0#2),             -- x24 = ci = 0
  .op (.ldr64Imm x25 x19 47#12),          -- x25 = prefillChunkTableAddr
  .label "prefill_chunk_loop",
  .op (.ldr64Imm x0 x19 46#12),           -- numPrefillChunks
  .op (.cmpReg64 x24 x0),
  .bCondTo .hs "prefill_all_ok",
  -- copy_kv_to_prefill(layerStart, layerCount, p0)
  .op (.ldr64Imm x0 x25 5#12),            -- layerStart
  .op (.ldr64Imm x1 x25 6#12),            -- layerCount
  .op (.ldr64Imm x9 x19 6#12),
  .op (.ldr32Imm x2 x9 5#12),             -- p0 = pos
  .blTo "fn_copy_kv_to_prefill",
  -- run_chunk_chain(prefillChunkDesc)
  .op (.movReg64 x0 x25),
  .blTo "fn_run_chunk_chain",
  -- Check NaN + canon on xOut
  .op (.ldr64Imm x0 x25 4#12),            -- chunk.xOutAddr
  .op (.ldr64Imm x1 x19 45#12),           -- xPreBytes
  .blTo "fn_check_nan_canon",
  .cbnzTo x0 "prefill_nan_poison",
  -- Check NaN + canon on kvNewScratch[0..2*layerCount)
  .op (.ldr64Imm x0 x19 34#12),           -- kvNewScratchAddr
  .op (.ldr64Imm x1 x25 6#12),            -- layerCount
  .op (.addRegLsl64 x1 x1 x1 0#6),        -- 2 * layerCount
  .op (.ldr64Imm x2 x19 42#12),           -- kvNewPreBytes
  .op (.mul64 x1 x1 x2),
  .blTo "fn_check_nan_canon",
  .cbnzTo x0 "prefill_nan_poison",
  -- write_kv_prefill(layerStart, layerCount, p0)
  .op (.ldr64Imm x0 x25 5#12),
  .op (.ldr64Imm x1 x25 6#12),
  .op (.ldr64Imm x9 x19 6#12),
  .op (.ldr32Imm x2 x9 5#12),
  .blTo "fn_write_kv_prefill",
  .op (.addImm64 x24 x24 1#12),
  .op (.addImm64 x25 x25 64#12),
  .bTo "prefill_chunk_loop",

  -- Fallback token-by-token decode path (noLogits = true, SHM untouched)
  .label "prefill_fallback_start",
  .op (.movz64 x24 0#16 0#2),             -- x24 = ti = 0
  .op (.movReg64 x25 x12),                -- x25 = count
  .label "prefill_fallback_loop",
  .op (.cmpReg64 x24 x25),
  .bCondTo .hs "prefill_all_ok",
  .op (.ldr64Imm x9 x19 6#12),
  .op (.ldr32Imm x0 x9 5#12),             -- base pos
  .op (.addRegLsl64 x0 x0 x24 0#6),       -- curPos = pos + ti
  .op (.addImm64 x10 x9 28#12),
  .op (.addRegLsl64 x10 x10 x24 2#6),
  .op (.ldr32Imm x1 x10 0#12),            -- tokens[ti]
  .blTo "fn_decode_one_core",
  .cbnzTo x0 "prefill_nan_poison",
  .op (.addImm64 x24 x24 1#12),
  .bTo "prefill_fallback_loop",

  -- Prefill NaN fault: auto-reset kvSlot, reply TAG_PREFILL_OK(reqId, kvSlot, POS_POISONED)
  .label "prefill_nan_poison",
  .op (.ldr64Imm x9 x19 6#12),
  .op (.ldr32Imm x24 x9 4#12),            -- kvSlot
  .op (.movReg64 x0 x24),
  .blTo "fn_zero_kv_slot",
  .op (.ldr64Imm x10 x19 9#12),           -- slotPosAddr
  .op (.addRegLsl64 x10 x10 x24 3#6),
  .op (.str64Imm xzr x10 0#12),           -- slotPos[kvSlot] = 0
  .op (.movn64 x12 0#16 0#2),             -- newPos = 0xFFFFFFFF (POS_POISONED)
  .bTo "prefill_send_ok",

  -- Prefill success: slotPos[kvSlot] = pos + count
  .label "prefill_all_ok",
  .op (.ldr64Imm x9 x19 6#12),
  .op (.ldr32Imm x24 x9 4#12),            -- kvSlot
  .op (.ldr32Imm x11 x9 5#12),            -- pos
  .op (.ldr32Imm x12 x9 6#12),            -- count
  .op (.addRegLsl64 x12 x11 x12 0#6),     -- newPos = pos + count
  .op (.ldr64Imm x10 x19 9#12),           -- slotPosAddr
  .op (.addRegLsl64 x10 x10 x24 3#6),
  .op (.str64Imm x12 x10 0#12),

  .label "prefill_send_ok",
  .op (.ldr64Imm x9 x19 6#12),
  .op (.ldr64Imm x10 x19 7#12),           -- respBufAddr
  .op (.movz64 x11 0x82#16 0#2),          -- TAG_PREFILL_OK
  .op (.str32Imm x11 x10 0#12),
  .op (.str32Imm xzr x10 1#12),
  .op (.ldr64Imm x11 x9 1#12),            -- reqId
  .op (.str64Imm x11 x10 1#12),
  .op (.str32Imm x24 x10 4#12),           -- kvSlot (+16)
  .op (.str32Imm x12 x10 5#12),           -- newPos (+20)
  .op (.movReg64 x0 x10),
  .op (.movz64 x1 24#16 0#2),
  .bTo "send_resp_and_loop",

  -- ==========================================================================
  -- Handler C: TAG_DECODE_BATCH (3)
  -- ==========================================================================
  .label "handle_decode",
  .op (.ldr64Imm x0 x19 6#12),
  .op (.addImm64 x0 x0 16#12),            -- reqBuf + 16
  .op (.movz64 x1 16#16 0#2),             -- count (u32), reserved (u32), seed (u64)
  .op (.movz64 x2 0#16 0#2),
  .blTo "fn_read_exact",
  .cbnzTo x0 "shutdown_trunc",

  -- Bound count <= maxSlots before reading 16 * count item bytes into reqBuf + 32
  .op (.ldr64Imm x9 x19 6#12),
  .op (.ldr32Imm x10 x9 4#12),            -- count (+16)
  .op (.ldr64Imm x11 x19 15#12),          -- maxSlots
  .op (.cmpReg64 x10 x11),
  .bCondTo .hi "shutdown_trunc",

  -- Read 16 * count item bytes into reqBuf + 32
  .op (.addImm64 x0 x9 32#12),
  .op (.addRegLsl64 x1 xzr x10 4#6),      -- 16 * count
  .op (.movz64 x2 0#16 0#2),
  .blTo "fn_read_exact",
  .cbnzTo x0 "shutdown_trunc",

  -- Upfront validation Pass 1: count > 0, all kvSlot < maxSlots, pairwise distinct -> ERR_BAD_SLOT
  .op (.ldr64Imm x9 x19 6#12),
  .op (.ldr32Imm x25 x9 4#12),            -- x25 = count
  .cbzTo x25 "err_bad_slot",
  -- Clear seenSlots[0..maxSlots-1]
  .op (.ldr64Imm x10 x19 8#12),           -- seenSlotsAddr
  .op (.ldr64Imm x11 x19 15#12),          -- maxSlots
  .label "dec_clear_seen",
  .cbzTo x11 "dec_val_slots_start",
  .op (.strbImm xzr x10 0#12),
  .op (.addImm64 x10 x10 1#12),
  .op (.subImm64 x11 x11 1#12),
  .bTo "dec_clear_seen",

  .label "dec_val_slots_start",
  .op (.addImm64 x10 x9 32#12),           -- itemPtr
  .op (.movReg64 x11 x25),                -- rem = count
  .op (.ldr64Imm x12 x19 15#12),          -- maxSlots
  .op (.ldr64Imm x13 x19 8#12),           -- seenSlotsAddr
  .op (.movz64 x14 1#16 0#2),
  .label "dec_val_slots_loop",
  .cbzTo x11 "dec_val_pos_start",
  .op (.ldr32Imm x0 x10 0#12),            -- item.kvSlot
  .op (.cmpReg64 x0 x12),
  .bCondTo .hs "err_bad_slot",
  .op (.addRegLsl64 x1 x13 x0 0#6),
  .op (.ldrbImm x2 x1 0#12),
  .cbnzTo x2 "err_bad_slot",              -- duplicate kvSlot!
  .op (.strbImm x14 x1 0#12),
  .op (.addImm64 x10 x10 16#12),
  .op (.subImm64 x11 x11 1#12),
  .bTo "dec_val_slots_loop",

  -- Upfront validation Pass 2: pos == slotPos[s], pos < ctxLen, token < vocabSize, flags <= 1 -> ERR_BAD_POS
  .label "dec_val_pos_start",
  .op (.addImm64 x10 x9 32#12),           -- itemPtr
  .op (.movReg64 x11 x25),                -- rem = count
  .op (.ldr64Imm x12 x19 9#12),           -- slotPosAddr
  .op (.ldr64Imm x13 x19 18#12),          -- ctxLen
  .op (.ldr64Imm x14 x19 20#12),          -- vocabSize
  .label "dec_val_pos_loop",
  .cbzTo x11 "dec_exec_start",
  .op (.ldr32Imm x0 x10 0#12),            -- kvSlot
  .op (.ldr32Imm x1 x10 1#12),            -- pos
  .op (.ldr32Imm x2 x10 2#12),            -- token
  .op (.ldr32Imm x3 x10 3#12),            -- flags
  .op (.addRegLsl64 x4 x12 x0 3#6),
  .op (.ldr64Imm x4 x4 0#12),             -- slotPos[kvSlot]
  .op (.cmpReg64 x1 x4),
  .bCondTo .ne "err_bad_pos",
  .op (.cmpReg64 x1 x13),
  .bCondTo .hs "err_bad_pos",
  .op (.cmpReg64 x2 x14),
  .bCondTo .hs "err_bad_pos",
  .op (.cmpImm64 x3 1#12),
  .bCondTo .hi "err_bad_pos",
  .op (.addImm64 x10 x10 16#12),
  .op (.subImm64 x11 x11 1#12),
  .bTo "dec_val_pos_loop",

  -- Execute validated batch items sequentially (x24 = itemIdx, x25 = count)
  .label "dec_exec_start",
  .op (.movz64 x24 0#16 0#2),
  .label "dec_item_loop",
  .op (.cmpReg64 x24 x25),
  .bCondTo .hs "dec_send_tokens",

  -- Load item[x24] and compute x26 = kvSlotBase
  .op (.ldr64Imm x9 x19 6#12),
  .op (.addImm64 x9 x9 32#12),
  .op (.addRegLsl64 x9 x9 x24 4#6),       -- &items[x24]
  .op (.ldr32Imm x10 x9 0#12),            -- kvSlot
  .op (.ldr32Imm x0 x9 1#12),             -- pos
  .op (.ldr32Imm x1 x9 2#12),             -- token
  .op (.ldr64Imm x11 x19 38#12),          -- kvSlotStride
  .op (.mul64 x26 x10 x11),
  .op (.ldr64Imm x11 x19 37#12),          -- kvBaseAddr
  .op (.addRegLsl64 x26 x26 x11 0#6),

  -- Run decode chunks for item[x24]
  .blTo "fn_decode_one_core",
  .cbnzTo x0 "dec_item_nan",              -- x1 = faultStage, x2 = faultOffset

  -- Reload item flags; if DECODE_FLAG_NO_LOGITS (1), advance slotPos & emit tokOut = 0
  .op (.ldr64Imm x9 x19 6#12),
  .op (.addImm64 x9 x9 32#12),
  .op (.addRegLsl64 x9 x9 x24 4#6),
  .op (.ldr32Imm x10 x9 3#12),            -- flags
  .cbnzTo x10 "dec_item_no_logits",

  -- Optional finalNorm
  .op (.ldr64Imm x0 x19 50#12),           -- finalNormDescAddr
  .cbzTo x0 "dec_lm_head_start",
  .blTo "fn_run_chunk_chain",
  .op (.ldr64Imm x0 x19 51#12),           -- finalNormOutAddr
  .op (.ldr64Imm x1 x19 44#12),           -- xDecBytes
  .blTo "fn_check_nan_canon",
  .cbzTo x0 "dec_lm_head_start",
  -- finalNorm NaN: faultStage = numDecodeChunks, faultOffset = x1
  .op (.movReg64 x2 x1),
  .op (.ldr64Imm x1 x19 48#12),
  .bTo "dec_item_nan",

  -- Initialize topKBuf[0..topK-1] = (tok=0xFFFFFFFF, logit=0, key=0)
  .label "dec_lm_head_start",
  .op (.ldr64Imm x10 x19 10#12),          -- topKBufAddr
  .op (.ldr64Imm x11 x19 16#12),          -- topK
  .op (.movn64 x12 0#16 0#2),             -- 0xFFFFFFFFFFFFFFFF (lo32 = TOKEN_INVALID)
  .label "dec_init_topk_loop",
  .cbzTo x11 "dec_lm_loop_init",
  .op (.str64Imm xzr x10 0#12),           -- zero all 8 B (logit=0, key=0)
  .op (.str32Imm x12 x10 0#12),           -- tok = TOKEN_INVALID
  .op (.addImm64 x10 x10 8#12),
  .op (.subImm64 x11 x11 1#12),
  .bTo "dec_init_topk_loop",

  -- Loop over lmHeadChunks[0..numLmHeadChunks-1] (using x16, x17)
  .label "dec_lm_loop_init",
  .op (.movz64 x16 0#16 0#2),
  .op (.ldr64Imm x17 x19 53#12),          -- lmHeadChunkTableAddr
  .label "dec_lm_loop",
  .op (.ldr64Imm x0 x19 52#12),           -- numLmHeadChunks
  .op (.cmpReg64 x16 x0),
  .bCondTo .hs "dec_item_write_shm_ok",
  .op (.movReg64 x0 x17),
  .blTo "fn_run_chunk_chain",
  .op (.ldr64Imm x0 x19 36#12),           -- lmOutScratchAddr
  .op (.ldr64Imm x1 x17 5#12),            -- vocabStart
  .op (.ldr64Imm x2 x17 6#12),            -- vocabCount
  .blTo "fn_topk_scan_chunk",
  .cbnzTo x0 "dec_item_nan_lm",
  .op (.addImm64 x16 x16 1#12),
  .op (.addImm64 x17 x17 64#12),
  .bTo "dec_lm_loop",

  .label "dec_item_nan_lm",
  .op (.movReg64 x2 x1),                  -- faultOffset = badTok
  .op (.movn64 x1 0#16 0#2),              -- faultStage = 0xFFFFFFFF (LLM_FAULT_STAGE_LM_HEAD)
  .bTo "dec_item_nan",

  -- Clean decode with logits: write SHM_SLOT[kvSlot] OK header + topK entries
  .label "dec_item_write_shm_ok",
  .op (.ldr64Imm x9 x19 6#12),
  .op (.addImm64 x9 x9 32#12),
  .op (.addRegLsl64 x9 x9 x24 4#6),
  .op (.ldr32Imm x16 x9 0#12),            -- x16 = kvSlot
  .op (.ldr32Imm x18 x9 1#12),            -- x18 = pos
  -- Compute shmOutPtr into x17
  .op (.ldr64Imm x0 x19 11#12),           -- shmSlotStride
  .op (.mul64 x17 x16 x0),
  .op (.addRegLsl64 x17 x17 x28 0#6),     -- shmBase + kvSlot * shmSlotStride
  .op (.ldr64Imm x0 x19 12#12),           -- shmOutOffset (64)
  .op (.addRegLsl64 x17 x17 x0 0#6),      -- x17 = shmOutPtr
  -- Zero full shmOutBytes window
  .op (.movReg64 x0 x17),
  .op (.ldr64Imm x1 x19 13#12),           -- shmOutBytes
  .blTo "fn_memzero8",
  -- Write 16B OK header: status=0, topKCount=topK, 0, 0
  .op (.ldr64Imm x10 x19 16#12),          -- topK
  .op (.str32Imm x10 x17 1#12),           -- +4 = topKCount
  -- Copy topK entries from topKBuf -> shmOutPtr + 16 (zeroing pad at +6)
  .op (.ldr64Imm x11 x19 10#12),          -- src = topKBufAddr
  .op (.addImm64 x12 x17 16#12),          -- dst = shmOutPtr + 16
  .label "dec_copy_topk_loop",
  .cbzTo x10 "dec_copy_topk_done",
  .op (.ldr32Imm x13 x11 0#12),           -- tokenId
  .op (.str32Imm x13 x12 0#12),
  .op (.ldrhImm x13 x11 2#12),            -- logitFp16 (+4)
  .op (.strhImm x13 x12 2#12),            -- (+4; +6 already 0)
  .op (.addImm64 x11 x11 8#12),
  .op (.addImm64 x12 x12 8#12),
  .op (.subImm64 x10 x10 1#12),
  .bTo "dec_copy_topk_loop",
  .label "dec_copy_topk_done",
  -- Advance slotPos[kvSlot] = pos + 1
  .op (.addImm64 x18 x18 1#12),
  .op (.ldr64Imm x10 x19 9#12),           -- slotPosAddr
  .op (.addRegLsl64 x10 x10 x16 3#6),
  .op (.str64Imm x18 x10 0#12),
  -- Store topKBuf[0].tok into respBuf + 20 + 4 * x24
  .op (.ldr64Imm x10 x19 10#12),
  .op (.ldr32Imm x11 x10 0#12),
  .op (.ldr64Imm x12 x19 7#12),           -- respBufAddr
  .op (.addImm64 x12 x12 20#12),
  .op (.addRegLsl64 x12 x12 x24 2#6),
  .op (.str32Imm x11 x12 0#12),
  .bTo "dec_item_next",

  -- Clean decode with DECODE_FLAG_NO_LOGITS: advance slotPos, tokOut = 0, SHM untouched
  .label "dec_item_no_logits",
  .op (.ldr32Imm x16 x9 0#12),            -- kvSlot
  .op (.ldr32Imm x18 x9 1#12),            -- pos
  .op (.addImm64 x18 x18 1#12),
  .op (.ldr64Imm x10 x19 9#12),
  .op (.addRegLsl64 x10 x10 x16 3#6),
  .op (.str64Imm x18 x10 0#12),
  .op (.ldr64Imm x12 x19 7#12),
  .op (.addImm64 x12 x12 20#12),
  .op (.addRegLsl64 x12 x12 x24 2#6),
  .op (.str32Imm xzr x12 0#12),           -- tokOut = 0
  .bTo "dec_item_next",

  -- NaN fault in decode item: x1 = faultStage, x2 = faultOffset
  .label "dec_item_nan",
  .op (.movReg64 x16 x1),                 -- save faultStage
  .op (.movReg64 x18 x2),                 -- save faultOffset
  .op (.ldr64Imm x9 x19 6#12),
  .op (.addImm64 x9 x9 32#12),
  .op (.addRegLsl64 x9 x9 x24 4#6),
  .op (.ldr32Imm x17 x9 0#12),            -- x17 = kvSlot
  -- Auto-reset kvSlot KV cache & slotPos
  .op (.movReg64 x0 x17),
  .blTo "fn_zero_kv_slot",
  .op (.ldr64Imm x10 x19 9#12),
  .op (.addRegLsl64 x10 x10 x17 3#6),
  .op (.str64Imm xzr x10 0#12),           -- slotPos[kvSlot] = 0
  -- Write STATUS_NAN_RESET header + zeroed entries to SHM_SLOT[kvSlot]
  .op (.ldr64Imm x0 x19 11#12),           -- shmSlotStride
  .op (.mul64 x17 x17 x0),
  .op (.addRegLsl64 x17 x17 x28 0#6),
  .op (.ldr64Imm x0 x19 12#12),           -- shmOutOffset
  .op (.addRegLsl64 x17 x17 x0 0#6),      -- x17 = shmOutPtr
  .op (.movReg64 x0 x17),
  .op (.ldr64Imm x1 x19 13#12),           -- shmOutBytes
  .blTo "fn_memzero8",
  .op (.movz64 x10 1#16 0#2),             -- LLM_STATUS_NAN_RESET = 1
  .op (.str32Imm x10 x17 0#12),           -- +0 = status
  .op (.str32Imm xzr x17 1#12),           -- +4 = topKCount = 0
  .op (.str32Imm x16 x17 2#12),           -- +8 = faultStage
  .op (.str32Imm x18 x17 3#12),           -- +12 = faultOffset
  -- Store TOKEN_INVALID into respBuf + 20 + 4 * x24
  .op (.movn64 x10 0#16 0#2),             -- TOKEN_INVALID = 0xFFFFFFFF
  .op (.ldr64Imm x12 x19 7#12),
  .op (.addImm64 x12 x12 20#12),
  .op (.addRegLsl64 x12 x12 x24 2#6),
  .op (.str32Imm x10 x12 0#12),

  .label "dec_item_next",
  .op (.addImm64 x24 x24 1#12),
  .bTo "dec_item_loop",

  -- Reply TAG_DECODE_TOKENS (20 + 4 * count bytes)
  .label "dec_send_tokens",
  .op (.ldr64Imm x9 x19 6#12),
  .op (.ldr64Imm x10 x19 7#12),           -- respBufAddr
  .op (.movz64 x11 0x83#16 0#2),          -- TAG_DECODE_TOKENS
  .op (.str32Imm x11 x10 0#12),
  .op (.str32Imm xzr x10 1#12),
  .op (.ldr64Imm x11 x9 1#12),            -- reqId
  .op (.str64Imm x11 x10 1#12),
  .op (.str32Imm x25 x10 4#12),           -- count (+16)
  .op (.movReg64 x0 x10),
  .op (.addRegLsl64 x1 xzr x25 2#6),      -- 4 * count
  .op (.addImm64 x1 x1 20#12),            -- 20 + 4 * count
  .bTo "send_resp_and_loop",

  -- ==========================================================================
  -- Phase 4b: In-Band TAG_ERR Builder & Common Response Writer
  -- ==========================================================================
  .label "err_bad_slot",
  .op (.movz64 x11 3#16 0#2),             -- ERR_BAD_SLOT
  .bTo "send_err_resp",
  .label "err_bad_pos",
  .op (.movz64 x11 4#16 0#2),             -- ERR_BAD_POS

  .label "send_err_resp",
  .op (.ldr64Imm x9 x19 6#12),
  .op (.ldr64Imm x10 x19 7#12),
  .op (.movz64 x12 0xff#16 0#2),          -- TAG_ERR
  .op (.str32Imm x12 x10 0#12),
  .op (.str32Imm xzr x10 1#12),
  .op (.ldr64Imm x12 x9 1#12),            -- reqId
  .op (.str64Imm x12 x10 1#12),
  .op (.str32Imm x11 x10 4#12),           -- errCode (+16)
  .op (.movReg64 x0 x10),
  .op (.movz64 x1 20#16 0#2),

  .label "send_resp_and_loop",
  .blTo "fn_write_exact",
  .cbnzTo x0 "shutdown_err_3",
  .bTo "req_loop",

  -- ==========================================================================
  -- Phase 5: Clean Shutdown — munmap SHM_SLOT ONLY (NEVER weightsBase!), close ANE fds, exit
  -- ==========================================================================
  .label "shutdown_eof",
  .op (.movz64 x24 0#16 0#2),
  .bTo "cleanup_and_exit",
  .label "shutdown_trunc",
  .op (.movz64 x24 1#16 0#2),
  .bTo "cleanup_and_exit",
  .label "shutdown_err_3",
  .op (.movz64 x24 3#16 0#2),

  .label "cleanup_and_exit",
  .cbzTo x28 "close_fds_start",
  .op (.movReg64 x0 x28),                 -- addr = shmBase
  .op (.ldr64Imm x1 x19 14#12),           -- len = shmTotalSize
  .op (.movz64 x8 ABI_SYS_MUNMAP 0#2),
  .op .svc0,

  .label "close_fds_start",
  .op (.movz64 x9 0#16 0#2),
  .label "close_loop",
  .op (.cmpReg64 x9 x21),
  .bCondTo .hs "do_exit",
  .op (.addRegLsl64 x10 x20 x9 3#6),
  .op (.ldr64Imm x0 x10 0#12),
  .op (.movz64 x8 ABI_SYS_CLOSE 0#2),
  .op .svc0,
  .op (.addImm64 x9 x9 1#12),
  .bTo "close_loop",

  .label "do_exit",
  .op (.movReg64 x0 x24),
  .op (.movz64 x8 ABI_SYS_EXIT_GROUP 0#2),
  .op .svc0
] ++ llmLeafSubroutinesAsm

-- ============================================================================
-- 2. `.rodata` Table Layout & Pure Serialization Helpers
-- ============================================================================

private structure LlmStepRodataLayout where
  progIdx      : Nat
  bufTableOff  : Nat
  bufCount     : Nat
  copyTableOff : Nat
  copyCount    : Nat
  bufs         : List LlmBufDesc
  copies       : List LlmCopyOp

private structure LlmChunkRodataLayout where
  stepTableOff    : Nat
  numSteps        : Nat
  outCopyTableOff : Nat
  outCopyCount    : Nat
  xOutBssOff      : Nat
  startIdx        : Nat
  count           : Nat
  steps           : List LlmStepRodataLayout
  outCopies       : List LlmCopyOp

private def layoutLlmStepsRodataAux (steps : List LlmStepPlan) (curOff : Nat)
    (acc : List LlmStepRodataLayout) : List LlmStepRodataLayout × Nat :=
  match steps with
  | [] => (acc.reverse, curOff)
  | st :: rest =>
    let bufTableOff := alignUpNat curOff 8
    let afterBufs := bufTableOff + st.bufs.length * 24
    let (copyTableOff, nextOff) :=
      if st.copies.isEmpty then (0, afterBufs)
      else
        let co := alignUpNat afterBufs 8
        (co, co + st.copies.length * 32)
    let lay : LlmStepRodataLayout := {
      progIdx      := st.progIdx
      bufTableOff  := bufTableOff
      bufCount     := st.bufs.length
      copyTableOff := copyTableOff
      copyCount    := st.copies.length
      bufs         := st.bufs
      copies       := st.copies
    }
    layoutLlmStepsRodataAux rest nextOff (lay :: acc)

private def layoutOneLlmChunkRodata (plan : LlmChunkExecPlan) (curOff : Nat) :
    LlmChunkRodataLayout × Nat :=
  let (stepLays, afterStepPayloads) := layoutLlmStepsRodataAux plan.steps curOff []
  let stepTableOff := alignUpNat afterStepPayloads 8
  let afterStepTable := stepTableOff + stepLays.length * 48
  let (outCopyTableOff, nextOff) :=
    if plan.outCopies.isEmpty then (0, afterStepTable)
    else
      let oco := alignUpNat afterStepTable 8
      (oco, oco + plan.outCopies.length * 32)
  let lay : LlmChunkRodataLayout := {
    stepTableOff    := stepTableOff
    numSteps        := stepLays.length
    outCopyTableOff := outCopyTableOff
    outCopyCount    := plan.outCopies.length
    xOutBssOff      := plan.xOutBssOff
    startIdx        := plan.startIdx
    count           := plan.count
    steps           := stepLays
    outCopies       := plan.outCopies
  }
  (lay, nextOff)

private def layoutLlmChunksRodataAux (plans : List LlmChunkExecPlan) (curOff : Nat)
    (acc : List LlmChunkRodataLayout) : List LlmChunkRodataLayout × Nat :=
  match plans with
  | [] => (acc.reverse, curOff)
  | p :: rest =>
    let (lay, nextOff) := layoutOneLlmChunkRodata p curOff
    layoutLlmChunksRodataAux rest nextOff (lay :: acc)

private def emitLlmProgTableAux (buf : ByteArray) : List LlmProgBundleLayout → ByteArray
  | [] => buf
  | p :: rest =>
    let buf := pushU64LE buf p.hwxRelOff
    let buf := pushU64LE buf p.hwxSize
    let buf := pushU64LE buf p.genRelOff
    let buf := pushU64LE buf p.genSize
    let buf := pushU64LE buf p.opRelOff
    let buf := pushU64LE buf p.opSize
    let buf := pushU64LE buf p.procRelOff
    let buf := pushU64LE buf p.procSize
    let buf := pushU64LE buf p.tpropRelOff
    let buf := pushU64LE buf p.tpropSize
    emitLlmProgTableAux buf rest

private def emitLlmBufDescsAux (buf : ByteArray) (seg1Vaddr : Nat) : List LlmBufDesc → ByteArray
  | [] => buf
  | b :: rest =>
    let off := if b.baseKind == LLM_BASE_BSS then seg1Vaddr + b.offset else b.offset
    let buf := pushU64LE buf b.baseKind
    let buf := pushU64LE buf off
    let buf := pushU64LE buf b.size
    emitLlmBufDescsAux buf seg1Vaddr rest

private def emitLlmCopyOpsAux (buf : ByteArray) (seg1Vaddr : Nat) : List LlmCopyOp → ByteArray
  | [] => buf
  | cp :: rest =>
    let srcOff := if cp.srcBaseKind == LLM_BASE_BSS then seg1Vaddr + cp.srcOffset else cp.srcOffset
    let buf := pushU64LE buf (seg1Vaddr + cp.dstBssOff)
    let buf := pushU64LE buf cp.srcBaseKind
    let buf := pushU64LE buf srcOff
    let buf := pushU64LE buf cp.byteLen
    emitLlmCopyOpsAux buf seg1Vaddr rest

private def emitLlmStepPayloadsAux (buf : ByteArray) (seg1Vaddr : Nat) :
    List LlmStepRodataLayout → ByteArray
  | [] => buf
  | st :: rest =>
    let buf := padToAlign buf 8
    let buf := emitLlmBufDescsAux buf seg1Vaddr st.bufs
    let buf :=
      if st.copies.isEmpty then buf
      else emitLlmCopyOpsAux (padToAlign buf 8) seg1Vaddr st.copies
    emitLlmStepPayloadsAux buf seg1Vaddr rest

private def emitLlmStepTableAux (buf : ByteArray) : List LlmStepRodataLayout → ByteArray
  | [] => buf
  | st :: rest =>
    let buf := pushU64LE buf st.progIdx
    let buf := pushU64LE buf (SEG0_VADDR + st.bufTableOff)
    let buf := pushU64LE buf st.bufCount
    let buf := pushU64LE buf (if st.copyCount == 0 then 0 else SEG0_VADDR + st.copyTableOff)
    let buf := pushU64LE buf st.copyCount
    let buf := pushU64LE buf 0
    emitLlmStepTableAux buf rest

private def emitOneLlmChunkPayloads (buf : ByteArray) (seg1Vaddr : Nat)
    (lay : LlmChunkRodataLayout) : ByteArray :=
  let buf := emitLlmStepPayloadsAux buf seg1Vaddr lay.steps
  let buf := padToAlign buf 8
  let buf := emitLlmStepTableAux buf lay.steps
  if lay.outCopies.isEmpty then buf
  else emitLlmCopyOpsAux (padToAlign buf 8) seg1Vaddr lay.outCopies

private def emitLlmChunkPayloadsAux (buf : ByteArray) (seg1Vaddr : Nat) :
    List LlmChunkRodataLayout → ByteArray
  | [] => buf
  | lay :: rest =>
    emitLlmChunkPayloadsAux (emitOneLlmChunkPayloads buf seg1Vaddr lay) seg1Vaddr rest

private def emitOneLlmChunkDesc (buf : ByteArray) (seg1Vaddr : Nat)
    (lay : LlmChunkRodataLayout) : ByteArray :=
  let buf := pushU64LE buf (SEG0_VADDR + lay.stepTableOff)
  let buf := pushU64LE buf lay.numSteps
  let buf := pushU64LE buf (if lay.outCopyCount == 0 then 0 else SEG0_VADDR + lay.outCopyTableOff)
  let buf := pushU64LE buf lay.outCopyCount
  let buf := pushU64LE buf (seg1Vaddr + lay.xOutBssOff)
  let buf := pushU64LE buf lay.startIdx
  let buf := pushU64LE buf lay.count
  pushU64LE buf 0

private def emitLlmChunkTableAux (buf : ByteArray) (seg1Vaddr : Nat) :
    List LlmChunkRodataLayout → ByteArray
  | [] => buf
  | lay :: rest =>
    emitLlmChunkTableAux (emitOneLlmChunkDesc buf seg1Vaddr lay) seg1Vaddr rest

-- ============================================================================
-- 3. Top-Level Assembly & Compilation Entrypoints
-- ============================================================================

/-- Pure static ELF64 + `fd 4` bundle assembler from a validated `LlmModelSpec` and precompiled
    `CompiledChunkPlan` arrays (shared identically by sequential `compileLlmToServerElf` and
    parallel CLI compilation). -/
def assembleLlmServerRaw
    (spec : LlmModelSpec)
    (prefillPlans decodePlans : Array CompiledChunkPlan)
    (finalNormPlan : Option CompiledChunkPlan)
    (lmHeadPlans : Array CompiledChunkPlan) :
    Except String (ByteArray × CompiledLlmServer) := do
  let bundle ← assembleLlmBundle spec prefillPlans decodePlans finalNormPlan lmHeadPlans
  if bundle.bundleBytes.size == 0 || bundle.bundleBytes.size > MAX_LLM_BUNDLE_BYTES then
    .error s!"compile-llm-server: bundleBytes size {bundle.bundleBytes.size} out of bounds"
  else do
    -- 1. Assemble fixed LLM `_start` + leaf subroutines and verify it fits before `LLM_CFG_OFFSET`
    let startInsns ← assemble llmServerStartAsmItems
    let startBytes := encodeInstrs startInsns
    if ENTRY_OFFSET + startBytes.size > LLM_CFG_OFFSET then
      .error s!"compile-llm-server: internal error: _start ({startBytes.size}B) overflows LLM_CFG_OFFSET ({LLM_CFG_OFFSET})"

    -- 2. Lay out Segment 0 `.rodata` tables
    let hdrEnd := LLM_CFG_OFFSET + LLM_CFG_U64_COUNT * 8
    let devPathOff := hdrEnd
    let afterDevPath := devPathOff + ABI_ANE_DEV_PATH.toUTF8.size + 1
    let progTableOff := alignUpNat afterDevPath 8
    let afterProgTable := progTableOff + bundle.numProgs * 80

    let (preChunkLays, afterPrePayloads) := layoutLlmChunksRodataAux bundle.prefillPlans afterProgTable []
    let (preTableOff, afterPreTable) :=
      if preChunkLays.isEmpty then (0, afterPrePayloads)
      else
        let off := alignUpNat afterPrePayloads 8
        (off, off + preChunkLays.length * 64)

    let (decChunkLays, afterDecPayloads) := layoutLlmChunksRodataAux bundle.decodePlans afterPreTable []
    let decTableOff := alignUpNat afterDecPayloads 8
    let afterDecTable := decTableOff + decChunkLays.length * 64

    let (fnChunkLay?, fnDescOff, afterFnDesc) :=
      match bundle.finalNormPlan with
      | none => (none, 0, afterDecTable)
      | some fnp =>
        let (fl, afterFnPayloads) := layoutOneLlmChunkRodata fnp afterDecTable
        let fdo := alignUpNat afterFnPayloads 8
        (some fl, fdo, fdo + 64)

    let (lmChunkLays, afterLmPayloads) := layoutLlmChunksRodataAux bundle.lmHeadPlans afterFnDesc []
    let lmTableOff := alignUpNat afterLmPayloads 8
    let seg0Len := lmTableOff + lmChunkLays.length * 64

    let seg1Vaddr := alignUpNat (SEG0_VADDR + seg0Len) PAGE_ALIGN
    let seg1MemSz := alignUpNat (Nat.max 1 bundle.bss.totalBssUsed) PAGE_ALIGN
    if seg1Vaddr + seg1MemSz > MAX_USER_END then
      .error s!"compile-llm-server: virtual address end 0x{Nat.toDigits 16 (seg1Vaddr + seg1MemSz) |> String.ofList} exceeds limit"

    -- 3. Emit Segment 0 bytes
    let bss := bundle.bss
    let lay := bundle.shmLayout
    let hasPrefill := !spec.prefillChunks.isEmpty
    let xPreRowBytes := if hasPrefill then llmSurfRow spec.prefillLen else 0
    let maskRowBytes := llmSurfRow spec.ctxLen
    let persistPlaneBytes := (spec.ctxLen - 1) * bss.kvRowBytes
    let prefillCachePlaneBytes := if hasPrefill then (spec.ctxLen - spec.prefillLen) * bss.kvRowBytes else 0
    let prefillNewPlaneBytes := if hasPrefill then spec.prefillLen * bss.kvRowBytes else 0

    let buf := ByteArray.emptyWithCapacity seg0Len
    let buf := emitElfHeader buf
    let buf := emitPhdr buf 5 0 SEG0_VADDR seg0Len seg0Len        -- PT_LOAD RX
    let buf := emitPhdr buf 6 0 seg1Vaddr 0 seg1MemSz             -- PT_LOAD RW (.bss)
    let buf := pushZeroBytes buf (ENTRY_OFFSET - buf.size)
    let buf := buf ++ startBytes
    let buf := pushZeroBytes buf (LLM_CFG_OFFSET - buf.size)

    -- LlmConfigHeader (63 u64s at LLM_CFG_VADDR = 0x404000)
    let buf := pushU64LE buf (SEG0_VADDR + devPathOff)            -- 0: devPathAddr
    let buf := pushU64LE buf bundle.numProgs                      -- 1: numProgs
    let buf := pushU64LE buf (SEG0_VADDR + progTableOff)          -- 2: progTableAddr
    let buf := pushU64LE buf bundle.bundleBytes.size              -- 3: bundleSize
    let buf := pushU64LE buf (seg1Vaddr + bss.slotFdsOff)         -- 4: slotFdsAddr
    let buf := pushU64LE buf (seg1Vaddr + bss.loadArgsOff)        -- 5: loadArgsAddr
    let buf := pushU64LE buf (seg1Vaddr + bss.reqBufOff)          -- 6: reqBufAddr
    let buf := pushU64LE buf (seg1Vaddr + bss.respBufOff)         -- 7: respBufAddr
    let buf := pushU64LE buf (seg1Vaddr + bss.seenSlotsOff)       -- 8: seenSlotsAddr
    let buf := pushU64LE buf (seg1Vaddr + bss.slotPosOff)         -- 9: slotPosAddr
    let buf := pushU64LE buf (seg1Vaddr + bss.topKBufOff)         -- 10: topKBufAddr
    let buf := pushU64LE buf lay.slotStride                       -- 11: shmSlotStride
    let buf := pushU64LE buf lay.outOffset                        -- 12: shmOutOffset
    let buf := pushU64LE buf lay.outBytes                         -- 13: shmOutBytes
    let buf := pushU64LE buf lay.totalSize                        -- 14: shmTotalSize
    let buf := pushU64LE buf spec.maxSlots                        -- 15: maxSlots
    let buf := pushU64LE buf spec.topK                            -- 16: topK
    let buf := pushU64LE buf spec.maxPrefillTokens                -- 17: maxPrefillTokens
    let buf := pushU64LE buf spec.ctxLen                          -- 18: ctxLen
    let buf := pushU64LE buf spec.prefillLen                      -- 19: prefillLen
    let buf := pushU64LE buf spec.vocabSize                       -- 20: vocabSize
    let buf := pushU64LE buf spec.hiddenSize                      -- 21: hiddenSize
    let buf := pushU64LE buf spec.numLayers                       -- 22: numLayers
    let buf := pushU64LE buf spec.numKVHeads                      -- 23: numKVHeads
    let buf := pushU64LE buf (spec.headDim / 2)                   -- 24: halfHeadDim
    let buf := pushU64LE buf spec.maskFP16.toNat                  -- 25: maskFP16
    let buf := pushU64LE buf bundle.embedRelOff                   -- 26: embedRelOff
    let buf := pushU64LE buf bundle.cosRelOff                     -- 27: cosRelOff
    let buf := pushU64LE buf bundle.sinRelOff                     -- 28: sinRelOff
    let buf := pushU64LE buf (seg1Vaddr + bss.xBufAOff)           -- 29: xBufAAddr
    let buf := pushU64LE buf (seg1Vaddr + bss.xBufBOff)           -- 30: xBufBAddr
    let buf := pushU64LE buf (seg1Vaddr + bss.cosScratchOff)      -- 31: cosScratchAddr
    let buf := pushU64LE buf (seg1Vaddr + bss.sinScratchOff)      -- 32: sinScratchAddr
    let buf := pushU64LE buf (seg1Vaddr + bss.maskScratchOff)     -- 33: maskScratchAddr
    let buf := pushU64LE buf (seg1Vaddr + bss.kvNewScratchOff)    -- 34: kvNewScratchAddr
    let buf := pushU64LE buf (seg1Vaddr + bss.prefillKvScratchOff)-- 35: prefillKvScratchAddr
    let buf := pushU64LE buf (seg1Vaddr + bss.lmOutScratchOff)    -- 36: lmOutScratchAddr
    let buf := pushU64LE buf (seg1Vaddr + bss.kvBaseOff)          -- 37: kvBaseAddr
    let buf := pushU64LE buf bss.kvSlotStride                     -- 38: kvSlotStride
    let buf := pushU64LE buf bss.kvPersistBytes                   -- 39: kvPersistBytes
    let buf := pushU64LE buf bss.kvPrefillCacheBytes              -- 40: kvPrefillCacheBytes
    let buf := pushU64LE buf bss.kvNewDecBytes                    -- 41: kvNewDecBytes
    let buf := pushU64LE buf bss.kvNewPreBytes                    -- 42: kvNewPreBytes
    let buf := pushU64LE buf bss.kvRowBytes                       -- 43: kvRowBytes
    let buf := pushU64LE buf bss.xDecBytes                        -- 44: xDecBytes
    let buf := pushU64LE buf bss.xPreBytes                        -- 45: xPreBytes
    let buf := pushU64LE buf preChunkLays.length                  -- 46: numPrefillChunks
    let buf := pushU64LE buf (if preChunkLays.isEmpty then 0 else SEG0_VADDR + preTableOff)
    let buf := pushU64LE buf decChunkLays.length                  -- 48: numDecodeChunks
    let buf := pushU64LE buf (SEG0_VADDR + decTableOff)           -- 49: decodeChunkTableAddr
    let buf := pushU64LE buf (if fnChunkLay?.isSome then SEG0_VADDR + fnDescOff else 0)
    let buf := pushU64LE buf (seg1Vaddr + bundle.finalNormOutBssOff)
    let buf := pushU64LE buf lmChunkLays.length                   -- 52: numLmHeadChunks
    let buf := pushU64LE buf (SEG0_VADDR + lmTableOff)            -- 53: lmHeadChunkTableAddr
    let buf := pushU64LE buf bss.ropeDecBytes                     -- 54: ropeDecBytes
    let buf := pushU64LE buf bss.ropePreBytes                     -- 55: ropePreBytes
    let buf := pushU64LE buf bss.maskDecBytes                     -- 56: maskDecBytes
    let buf := pushU64LE buf bss.maskPreBytes                     -- 57: maskPreBytes
    let buf := pushU64LE buf xPreRowBytes                         -- 58: xPreRowBytes
    let buf := pushU64LE buf maskRowBytes                         -- 59: maskRowBytes
    let buf := pushU64LE buf persistPlaneBytes                    -- 60: persistPlaneBytes
    let buf := pushU64LE buf prefillCachePlaneBytes               -- 61: prefillCachePlaneBytes
    let buf := pushU64LE buf prefillNewPlaneBytes                 -- 62: prefillNewPlaneBytes

    -- .rodata payloads & descriptor tables
    let buf := pushCString buf ABI_ANE_DEV_PATH
    let buf := padToAlign buf 8
    let buf := emitLlmProgTableAux buf bundle.progs

    let buf := emitLlmChunkPayloadsAux buf seg1Vaddr preChunkLays
    let buf :=
      if preChunkLays.isEmpty then buf
      else emitLlmChunkTableAux (padToAlign buf 8) seg1Vaddr preChunkLays

    let buf := emitLlmChunkPayloadsAux buf seg1Vaddr decChunkLays
    let buf := emitLlmChunkTableAux (padToAlign buf 8) seg1Vaddr decChunkLays

    let buf :=
      match fnChunkLay? with
      | none => buf
      | some fl =>
        let buf := emitOneLlmChunkPayloads buf seg1Vaddr fl
        emitOneLlmChunkDesc (padToAlign buf 8) seg1Vaddr fl

    let buf := emitLlmChunkPayloadsAux buf seg1Vaddr lmChunkLays
    let buf := emitLlmChunkTableAux (padToAlign buf 8) seg1Vaddr lmChunkLays

    if buf.size != seg0Len then
      .error s!"compile-llm-server: internal layout size mismatch ({buf.size} != {seg0Len})"
    else
      let compiled : CompiledLlmServer := {
        elfBytes      := buf.data.toList.map fun b => BitVec.ofNat 8 b.toNat
        bundleBytes   := bundle.bundleBytes
        shmSlotLayout := lay
        maxSlots      := spec.maxSlots
        topK          := spec.topK
        numProgs      := bundle.numProgs
        execCounts    := bundle.execCounts
      }
      .ok (buf, compiled)

/-- Assemble precompiled `CompiledChunkPlan` arrays into a sealed `VerifiedLlmServerElf` for disk
    emission via `Vane.Cli.writeVerifiedLlmServer`. -/
def assembleVerifiedLlmServerElf
    (spec : LlmModelSpec)
    (prefillPlans decodePlans : Array CompiledChunkPlan)
    (finalNormPlan : Option CompiledChunkPlan)
    (lmHeadPlans : Array CompiledChunkPlan) :
    Except String VerifiedLlmServerElf := do
  let (elfBytes, compiled) ← assembleLlmServerRaw spec prefillPlans decodePlans finalNormPlan lmHeadPlans
  .ok (VerifiedLlmServerElf.mk elfBytes compiled)

private def compileLayerChunksAux (spec : LlmModelSpec) (wLen : Nat)
    (chunks : List LlmLayerChunkSpec) (acc : List CompiledChunkPlan) :
    Except String (Array CompiledChunkPlan) :=
  match chunks with
  | [] => .ok acc.reverse.toArray
  | c :: rest => do
    let plan ← compileOneLlmChunk c.rawOnnx spec.compileOpts
      (llmLayerChunkExpectedInDims spec wLen c.layerCount)
      (llmLayerChunkExpectedOutDims spec wLen c.layerCount)
    compileLayerChunksAux spec wLen rest (plan :: acc)

private def compileLmHeadChunksAux (spec : LlmModelSpec)
    (chunks : List LlmLmHeadChunkSpec) (acc : List CompiledChunkPlan) :
    Except String (Array CompiledChunkPlan) :=
  match chunks with
  | [] => .ok acc.reverse.toArray
  | c :: rest => do
    let plan ← compileOneLlmChunk c.rawOnnx spec.compileOpts
      (llmLmHeadChunkExpectedInDims spec)
      (llmLmHeadChunkExpectedOutDims c.vocabCount)
    compileLmHeadChunksAux spec rest (plan :: acc)

/-- Top-level pure LLM model → persistent `VaneServer` static `aarch64-linux` ELF64 + 16 KiB-padded
    weights bundle compiler matching the exact signature of
    `Vane.Spec.S_compileLlmToServerElf_e2e_sound`. -/
def compileLlmToServerElf (spec : LlmModelSpec) : Except String CompiledLlmServer := do
  validateLlmModelSpec spec
  let prefillPlans ← compileLayerChunksAux spec spec.prefillLen spec.prefillChunks.toList []
  let decodePlans ← compileLayerChunksAux spec 1 spec.decodeChunks.toList []
  let finalNormPlan ←
    match spec.finalNorm with
    | none => .ok none
    | some fnOnnx =>
      let fnDims := llmFinalNormExpectedDims spec
      let p ← compileOneLlmChunk fnOnnx spec.compileOpts fnDims fnDims
      .ok (some p)
  let lmHeadPlans ← compileLmHeadChunksAux spec spec.lmHeadChunks.toList []
  let (_, compiled) ← assembleLlmServerRaw spec prefillPlans decodePlans finalNormPlan lmHeadPlans
  .ok compiled

/-- Sequential compile entrypoint returning a sealed `VerifiedLlmServerElf` for disk emission via
    `Vane.Cli.writeVerifiedLlmServer`. -/
def compileLlmToVerifiedServerElf (spec : LlmModelSpec) : Except String VerifiedLlmServerElf := do
  let compiled ← compileLlmToServerElf spec
  .ok (VerifiedLlmServerElf.mk (bytesToByteArray compiled.elfBytes) compiled)

end Vane.Elf
