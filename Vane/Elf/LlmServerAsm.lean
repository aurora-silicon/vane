module

public import Vane.Elf.AArch64Emit
import Vane.Elf.Common

public section

/-!
# Persistent Multi-Slot LLM `VaneServer` Leaf & Mid-Level Subroutines (`Vane.Elf.LlmServerAsm`)

Zero-stack AArch64 assembly subroutines (`Level 3` leaf helpers touching `x0..x15`, `Level 2`
host/KV/Top-K helpers saving `x30` in `x29`, and `Level 1` `decode_one_core` saving `x30` in `x27`)
appended to `Vane.Elf.llmServerStartAsmItems` in `Vane.Elf.LlmServerEmit`.
-/

namespace Vane.Elf

open Vane.Elf.AArch64

/-- Leaf subroutines (`Level 3`: zero `bl`, only touch `x0..x15`) + mid-level helpers
    (`Level 2`: save `x30` in `x29`, preserve `x16..x28`) + shared `decode_one_core`
    (`Level 1`: save `x30` in `x27`, use `x16, x17, x18`). -/
def llmLeafSubroutinesAsm : List AsmItem := [
  -- --------------------------------------------------------------------------
  -- Level 3: fn_memzero8 (x0 = dst, x1 = byteLen [multiple of 8])
  -- Clobbers: x0, x1
  -- --------------------------------------------------------------------------
  .label "fn_memzero8",
  .cbzTo x1 "fn_memzero8_done",
  .op (.str64Imm xzr x0 0#12),
  .op (.addImm64 x0 x0 8#12),
  .op (.subImm64 x1 x1 8#12),
  .bTo "fn_memzero8",
  .label "fn_memzero8_done",
  .op .ret,

  -- --------------------------------------------------------------------------
  -- Level 3: fn_memcpy8 (x0 = dst, x1 = src, x2 = byteLen [multiple of 8])
  -- Clobbers: x0, x1, x2, x9
  -- --------------------------------------------------------------------------
  .label "fn_memcpy8",
  .cbzTo x2 "fn_memcpy8_done",
  .op (.ldr64Imm x9 x1 0#12),
  .op (.str64Imm x9 x0 0#12),
  .op (.addImm64 x0 x0 8#12),
  .op (.addImm64 x1 x1 8#12),
  .op (.subImm64 x2 x2 8#12),
  .bTo "fn_memcpy8",
  .label "fn_memcpy8_done",
  .op .ret,

  -- --------------------------------------------------------------------------
  -- Level 3: fn_read_exact (x0 = dst, x1 = len, x2 = allowCleanEof)
  -- Returns: x0 = 0 (ok), 1 (clean EOF at byte 0), 2 (truncated / error)
  -- Clobbers: x0, x1, x2, x8, x9, x10, x11, x12, x14
  -- --------------------------------------------------------------------------
  .label "fn_read_exact",
  .op (.movReg64 x9 x0),
  .op (.movReg64 x10 x1),
  .op (.movz64 x11 0#16 0#2),
  .op (.movReg64 x12 x2),
  .op (.movn64 x14 3#16 0#2),             -- -4 (-EINTR)
  .label "fn_read_loop",
  .cbzTo x10 "fn_read_ok",
  .op (.movz64 x0 0#16 0#2),              -- fd = 0 (stdin)
  .op (.movReg64 x1 x9),
  .op (.movReg64 x2 x10),
  .op (.movz64 x8 ABI_SYS_READ 0#2),
  .op .svc0,
  .op (.cmpReg64 x0 x14),                 -- ret == -EINTR?
  .bCondTo .eq "fn_read_loop",
  .cbzTo x0 "fn_read_eof",
  .op (.cmpImm64 x0 0#12),
  .bCondTo .lt "fn_read_trunc",
  .op (.addRegLsl64 x9 x9 x0 0#6),
  .op (.addRegLsl64 x11 x11 x0 0#6),
  .op (.subReg64 x10 x10 x0),
  .bTo "fn_read_loop",
  .label "fn_read_eof",
  .cbzTo x12 "fn_read_trunc",
  .cbnzTo x11 "fn_read_trunc",
  .op (.movz64 x0 1#16 0#2),
  .op .ret,
  .label "fn_read_trunc",
  .op (.movz64 x0 2#16 0#2),
  .op .ret,
  .label "fn_read_ok",
  .op (.movz64 x0 0#16 0#2),
  .op .ret,

  -- --------------------------------------------------------------------------
  -- Level 3: fn_write_exact (x0 = src, x1 = len)
  -- Returns: x0 = 0 (ok), 1 (error)
  -- Clobbers: x0, x1, x2, x8, x9, x10, x14
  -- --------------------------------------------------------------------------
  .label "fn_write_exact",
  .op (.movReg64 x9 x0),
  .op (.movReg64 x10 x1),
  .op (.movn64 x14 3#16 0#2),             -- -4 (-EINTR)
  .label "fn_write_loop",
  .cbzTo x10 "fn_write_ok",
  .op (.movz64 x0 1#16 0#2),              -- fd = 1 (stdout)
  .op (.movReg64 x1 x9),
  .op (.movReg64 x2 x10),
  .op (.movz64 x8 ABI_SYS_WRITE 0#2),
  .op .svc0,
  .op (.cmpReg64 x0 x14),                 -- ret == -EINTR?
  .bCondTo .eq "fn_write_loop",
  .op (.cmpImm64 x0 0#12),
  .bCondTo .le "fn_write_err",
  .op (.addRegLsl64 x9 x9 x0 0#6),
  .op (.subReg64 x10 x10 x0),
  .bTo "fn_write_loop",
  .label "fn_write_err",
  .op (.movz64 x0 1#16 0#2),
  .op .ret,
  .label "fn_write_ok",
  .op (.movz64 x0 0#16 0#2),
  .op .ret,

  -- --------------------------------------------------------------------------
  -- Level 3: fn_check_nan_canon (x0 = ptr, x1 = byteLen [even])
  -- Scans FP16 halfwords: canonicalizes -0.0 (0x8000) -> +0.0 (0x0000) in place.
  -- Returns: x0 = 0 (clean) with x1 = halfwordCount, OR x0 = 1 (NaN) with x1 = firstNaNIdx.
  -- Clobbers: x0, x1, x3, x4, x9..x14 (preserves x15..x29)
  -- --------------------------------------------------------------------------
  .label "fn_check_nan_canon",
  .op (.movReg64 x9 x0),
  .op (.movReg64 x10 x1),
  .op (.movz64 x11 0#16 0#2),             -- elemIdx = 0
  .op (.movz64 x12 0x7fff#16 0#2),
  .op (.movz64 x13 0x7c00#16 0#2),
  .op (.movz64 x14 0x8000#16 0#2),
  .label "fn_nan_loop",
  .cbzTo x10 "fn_nan_clean",
  .op (.ldrhImm x3 x9 0#12),
  .op (.andReg64 x4 x3 x12),
  .op (.cmpReg64 x4 x13),
  .bCondTo .hi "fn_nan_found",
  .op (.cmpReg64 x3 x14),
  .bCondTo .ne "fn_nan_next",
  .op (.strhImm xzr x9 0#12),
  .label "fn_nan_next",
  .op (.addImm64 x9 x9 2#12),
  .op (.addImm64 x11 x11 1#12),
  .op (.subImm64 x10 x10 2#12),
  .bTo "fn_nan_loop",
  .label "fn_nan_found",
  .op (.movz64 x0 1#16 0#2),
  .op (.movReg64 x1 x11),
  .op .ret,
  .label "fn_nan_clean",
  .op (.movz64 x0 0#16 0#2),
  .op (.movReg64 x1 x11),
  .op .ret,

  -- --------------------------------------------------------------------------
  -- Level 3: fn_topk_scan_chunk (x0 = lmOutPtr, x1 = vocabStart, x2 = vocabCount)
  -- Scans lm_head output at 64B stride into topKBuf[0..topK-1] (8B: tok:u32, logit:u16, key:u16).
  -- Returns: x0 = 0 (clean) OR x0 = 1 with x1 = badTok (first NaN tokenId).
  -- Clobbers: x0..x15
  -- --------------------------------------------------------------------------
  .label "fn_topk_scan_chunk",
  .op (.movReg64 x3 x0),                  -- x3 = lmOutPtr
  .op (.movReg64 x4 x1),                  -- x4 = candTok
  .op (.movReg64 x5 x2),                  -- x5 = remVocab
  .op (.ldr64Imm x6 x19 16#12),           -- x6 = topK
  .op (.subImm64 x7 x6 1#12),             -- topK - 1
  .op (.ldr64Imm x8 x19 10#12),           -- topKBufAddr
  .op (.addRegLsl64 x7 x8 x7 3#6),        -- x7 = lastSlotPtr = topKBufAddr + (topK - 1) * 8
  .op (.movz64 x12 0x7fff#16 0#2),
  .op (.movz64 x13 0x7c00#16 0#2),
  .op (.movz64 x14 0x8000#16 0#2),
  .op (.movz64 x15 0xffff#16 0#2),
  .label "topk_loop",
  .cbzTo x5 "topk_clean",
  .op (.ldrhImm x9 x3 0#12),              -- u
  .op (.andReg64 x10 x9 x12),             -- u & 0x7fff
  .op (.cmpReg64 x10 x13),
  .bCondTo .hi "topk_nan",
  .op (.cmpReg64 x9 x14),                 -- u == -0.0?
  .bCondTo .ne "topk_canon_done",
  .op (.movz64 x9 0#16 0#2),
  .label "topk_canon_done",
  .op (.andReg64 x11 x9 x14),             -- sign bit
  .cbnzTo x11 "topk_neg_key",
  .op (.eorReg64 x10 x9 x14),             -- +val -> u ^ 0x8000
  .bTo "topk_key_done",
  .label "topk_neg_key",
  .op (.mvn64 x10 x9),                    -- -val -> (~u) & 0xffff
  .op (.andReg64 x10 x10 x15),
  .label "topk_key_done",
  -- Fast-path reject against last slot (topK - 1)
  .op (.ldrhImm x11 x7 3#12),             -- lastKey = [x7 + 6]
  .op (.cmpReg64 x10 x11),
  .bCondTo .lo "topk_next",
  .bCondTo .hi "topk_insert",
  .op (.ldr32Imm x11 x7 0#12),            -- lastTok = [x7 + 0]
  .op (.cmpReg64 x4 x11),
  .bCondTo .hs "topk_next",
  -- Insert (x4=candTok, x9=u', x10=key) by shifting backward from lastSlotPtr
  .label "topk_insert",
  .op (.movReg64 x0 x7),                  -- ptr = lastSlotPtr
  .op (.subImm64 x1 x6 1#12),             -- rem = topK - 1
  .label "topk_shift_loop",
  .cbzTo x1 "topk_store",
  .op (.subImm64 x2 x0 8#12),             -- prevPtr = ptr - 8
  .op (.ldrhImm x11 x2 3#12),             -- prevKey = [prevPtr + 6]
  .op (.cmpReg64 x10 x11),
  .bCondTo .lo "topk_store",
  .bCondTo .hi "topk_do_shift",
  .op (.ldr32Imm x11 x2 0#12),            -- prevTok = [prevPtr + 0]
  .op (.cmpReg64 x4 x11),
  .bCondTo .hs "topk_store",
  .label "topk_do_shift",
  .op (.ldr64Imm x11 x2 0#12),
  .op (.str64Imm x11 x0 0#12),
  .op (.movReg64 x0 x2),
  .op (.subImm64 x1 x1 1#12),
  .bTo "topk_shift_loop",
  .label "topk_store",
  .op (.str32Imm x4 x0 0#12),             -- tok (+0)
  .op (.strhImm x9 x0 2#12),              -- logit (+4)
  .op (.strhImm x10 x0 3#12),             -- key (+6)
  .label "topk_next",
  .op (.addImm64 x3 x3 64#12),
  .op (.addImm64 x4 x4 1#12),
  .op (.subImm64 x5 x5 1#12),
  .bTo "topk_loop",
  .label "topk_nan",
  .op (.movz64 x0 1#16 0#2),
  .op (.movReg64 x1 x4),
  .op .ret,
  .label "topk_clean",
  .op (.movz64 x0 0#16 0#2),
  .op .ret,

  -- --------------------------------------------------------------------------
  -- Level 2: fn_run_chunk_chain (x0 = chunkDescAddr; uses x22=weightsBase, x26=kvSlotBase)
  -- Saves x30 in x29. Fails closed -> shutdown_err_3 on H16_EXEC error.
  -- --------------------------------------------------------------------------
  .label "fn_run_chunk_chain",
  .op (.movReg64 x29 x30),
  .op (.movReg64 x6 x0),                  -- x6 = chunkDescAddr
  .op (.ldr64Imm x7 x6 0#12),             -- x7 = stepPtr
  .op (.ldr64Imm x15 x6 1#12),            -- x15 = stepRem
  .label "chunk_step_loop",
  .cbzTo x15 "chunk_out_copies",
  -- Optional pre-step copies & gap/tail zero-fills (for .packed inputs)
  .op (.ldr64Imm x3 x7 3#12),             -- copyPtr
  .op (.ldr64Imm x4 x7 4#12),             -- copyRem
  .label "chunk_precopy_loop",
  .cbzTo x4 "chunk_precopy_done",
  .op (.ldr64Imm x0 x3 0#12),             -- dstAddr
  .op (.ldr64Imm x5 x3 1#12),             -- srcBaseKind (0=BSS, 1=WEIGHTS, 2=KVSLOT, 3=ZERO)
  .op (.ldr64Imm x1 x3 2#12),             -- srcOffset
  .op (.ldr64Imm x2 x3 3#12),             -- byteLen
  .op (.cmpImm64 x5 3#12),
  .bCondTo .ne "chunk_precopy_not_zero",
  .op (.movReg64 x1 x2),                  -- byteLen -> x1 for fn_memzero8
  .blTo "fn_memzero8",
  .bTo "chunk_precopy_next",
  .label "chunk_precopy_not_zero",
  .cbzTo x5 "chunk_precopy_src_ok",
  .op (.cmpImm64 x5 1#12),
  .bCondTo .ne "chunk_precopy_src_kv",
  .op (.addRegLsl64 x1 x1 x22 0#6),
  .bTo "chunk_precopy_src_ok",
  .label "chunk_precopy_src_kv",
  .op (.addRegLsl64 x1 x1 x26 0#6),
  .label "chunk_precopy_src_ok",
  .blTo "fn_memcpy8",
  .label "chunk_precopy_next",
  .op (.addImm64 x3 x3 32#12),
  .op (.subImm64 x4 x4 1#12),
  .bTo "chunk_precopy_loop",

  -- Build H16Buffer[bufCount] in bufsScratch = x23 + 336
  .label "chunk_precopy_done",
  .op (.ldr64Imm x10 x7 1#12),            -- bufDescPtr (24B each)
  .op (.ldr64Imm x11 x7 2#12),            -- bufRem
  .op (.addImm64 x12 x23 336#12),         -- dst = bufsScratch
  .label "chunk_buf_loop",
  .cbzTo x11 "chunk_do_exec",
  .op (.ldr64Imm x13 x10 0#12),           -- baseKind
  .op (.ldr64Imm x14 x10 1#12),           -- offset
  .cbzTo x13 "chunk_buf_ptr_ok",
  .op (.cmpImm64 x13 1#12),
  .bCondTo .ne "chunk_buf_ptr_kv",
  .op (.addRegLsl64 x14 x14 x22 0#6),     -- weightsBase + offset
  .bTo "chunk_buf_ptr_ok",
  .label "chunk_buf_ptr_kv",
  .op (.addRegLsl64 x14 x14 x26 0#6),     -- kvSlotBase + offset
  .label "chunk_buf_ptr_ok",
  .op (.str64Imm x14 x12 0#12),           -- H16Buffer.ptr
  .op (.ldr64Imm x14 x10 2#12),           -- size
  .op (.str64Imm x14 x12 1#12),           -- H16Buffer.size
  .op (.addImm64 x10 x10 24#12),
  .op (.addImm64 x12 x12 16#12),
  .op (.subImm64 x11 x11 1#12),
  .bTo "chunk_buf_loop",

  -- Populate H16ExecArgs at x23 + 320 and invoke IOCTL_ANE_H16_EXEC
  .label "chunk_do_exec",
  .op (.addImm64 x12 x23 336#12),         -- bufsScratch
  .op (.str64Imm x12 x23 40#12),          -- execArgs.buffersPtr (+320)
  .op (.ldr64Imm x11 x7 2#12),            -- count (lo32), flags = 0 (hi32)
  .op (.str64Imm x11 x23 41#12),          -- execArgs.count / flags (+328)
  .op (.ldr64Imm x10 x7 0#12),            -- progIdx
  .op (.addRegLsl64 x10 x20 x10 3#6),
  .op (.ldr64Imm x0 x10 0#12),            -- fd = slotFds[progIdx]
  .op (.movz64 x1 (lo16 ABI_IOCTL_H16_EXEC) 0#2),
  .op (.movk64 x1 (hi16 ABI_IOCTL_H16_EXEC) 1#2),
  .op (.addImm64 x2 x23 320#12),          -- execArgsAddr
  .op (.movz64 x8 ABI_SYS_IOCTL 0#2),
  .op .svc0,
  .op (.cmpImm64 x0 0#12),
  .bCondTo .lt "shutdown_err_3",
  .op (.addImm64 x7 x7 48#12),
  .op (.subImm64 x15 x15 1#12),
  .bTo "chunk_step_loop",

  -- Chunk logical output copies into xOutBuf / kvNewScratch / lmOutScratch
  .label "chunk_out_copies",
  .op (.ldr64Imm x3 x6 2#12),             -- outCopyTableAddr
  .op (.ldr64Imm x4 x6 3#12),             -- outCopyCount
  .label "chunk_outcopy_loop",
  .cbzTo x4 "chunk_chain_done",
  .op (.ldr64Imm x0 x3 0#12),             -- dstAddr
  .op (.ldr64Imm x1 x3 2#12),             -- srcAddr (always BSS)
  .op (.ldr64Imm x2 x3 3#12),             -- byteLen
  .blTo "fn_memcpy8",
  .op (.addImm64 x3 x3 32#12),
  .op (.subImm64 x4 x4 1#12),
  .bTo "chunk_outcopy_loop",
  .label "chunk_chain_done",
  .op (.movReg64 x30 x29),
  .op .ret,

  -- --------------------------------------------------------------------------
  -- Level 2: fn_zero_kv_slot (x0 = kvSlot)
  -- --------------------------------------------------------------------------
  .label "fn_zero_kv_slot",
  .op (.movReg64 x29 x30),
  .op (.ldr64Imm x1 x19 38#12),           -- kvSlotStride
  .op (.mul64 x2 x0 x1),
  .op (.ldr64Imm x0 x19 37#12),           -- kvBaseAddr
  .op (.addRegLsl64 x0 x0 x2 0#6),
  .blTo "fn_memzero8",
  .op (.movReg64 x30 x29),
  .op .ret,

  -- --------------------------------------------------------------------------
  -- Level 2: fn_pack_embed_decode (x0 = tokenId)
  -- --------------------------------------------------------------------------
  .label "fn_pack_embed_decode",
  .op (.movReg64 x29 x30),
  .op (.movReg64 x3 x0),
  .op (.ldr64Imm x0 x19 29#12),           -- xBufAAddr
  .op (.ldr64Imm x1 x19 44#12),           -- xDecBytes
  .blTo "fn_memzero8",
  .op (.ldr64Imm x4 x19 21#12),           -- hiddenSize
  .op (.addRegLsl64 x5 x4 x4 0#6),        -- rowBytes = hiddenSize * 2
  .op (.mul64 x6 x3 x5),
  .op (.ldr64Imm x7 x19 26#12),           -- embedRelOff
  .op (.addRegLsl64 x6 x6 x7 0#6),
  .op (.addRegLsl64 x6 x6 x22 0#6),       -- srcPtr
  .op (.ldr64Imm x7 x19 29#12),           -- dstPtr = xBufAAddr
  .label "pack_emb_dec_loop",
  .cbzTo x4 "pack_emb_dec_done",
  .op (.ldrhImm x9 x6 0#12),
  .op (.strhImm x9 x7 0#12),
  .op (.addImm64 x6 x6 2#12),
  .op (.addImm64 x7 x7 64#12),
  .op (.subImm64 x4 x4 1#12),
  .bTo "pack_emb_dec_loop",
  .label "pack_emb_dec_done",
  .op (.movReg64 x30 x29),
  .op .ret,

  -- --------------------------------------------------------------------------
  -- Level 2: fn_pack_embed_prefill (x0 = tokensPtr, x1 = prefillLen)
  -- --------------------------------------------------------------------------
  .label "fn_pack_embed_prefill",
  .op (.movReg64 x29 x30),
  .op (.movReg64 x3 x0),                  -- tokensPtr
  .op (.movReg64 x4 x1),                  -- prefillLen
  .op (.ldr64Imm x0 x19 29#12),           -- xBufAAddr
  .op (.ldr64Imm x1 x19 45#12),           -- xPreBytes
  .blTo "fn_memzero8",
  .op (.ldr64Imm x5 x19 21#12),           -- hiddenSize
  .op (.addRegLsl64 x6 x5 x5 0#6),        -- rowBytes = hiddenSize * 2
  .op (.ldr64Imm x7 x19 26#12),           -- embedRelOff
  .op (.addRegLsl64 x7 x7 x22 0#6),       -- embedBase
  .op (.ldr64Imm x8 x19 58#12),           -- xPreRowBytes
  .op (.ldr64Imm x15 x19 29#12),          -- xBufAAddr
  .op (.movz64 x10 0#16 0#2),             -- t = 0
  .label "pack_emb_pre_outer",
  .op (.cmpReg64 x10 x4),
  .bCondTo .hs "pack_emb_pre_done",
  .op (.addRegLsl64 x11 x3 x10 2#6),
  .op (.ldr32Imm x11 x11 0#12),           -- tokId
  .op (.mul64 x11 x11 x6),
  .op (.addRegLsl64 x11 x11 x7 0#6),      -- srcPtr
  .op (.addRegLsl64 x12 x15 x10 1#6),     -- dstPtr = xBufAAddr + 2 * t
  .op (.movReg64 x13 x5),                 -- remD = hiddenSize
  .label "pack_emb_pre_inner",
  .cbzTo x13 "pack_emb_pre_next_t",
  .op (.ldrhImm x14 x11 0#12),
  .op (.strhImm x14 x12 0#12),
  .op (.addImm64 x11 x11 2#12),
  .op (.addRegLsl64 x12 x12 x8 0#6),
  .op (.subImm64 x13 x13 1#12),
  .bTo "pack_emb_pre_inner",
  .label "pack_emb_pre_next_t",
  .op (.addImm64 x10 x10 1#12),
  .bTo "pack_emb_pre_outer",
  .label "pack_emb_pre_done",
  .op (.movReg64 x30 x29),
  .op .ret,

  -- --------------------------------------------------------------------------
  -- Level 2: fn_pack_rope_decode (x0 = pos)
  -- --------------------------------------------------------------------------
  .label "fn_pack_rope_decode",
  .op (.movReg64 x29 x30),
  .op (.movReg64 x3 x0),
  .op (.ldr64Imm x0 x19 31#12),           -- cosScratchAddr
  .op (.ldr64Imm x1 x19 54#12),           -- ropeDecBytes
  .blTo "fn_memzero8",
  .op (.ldr64Imm x0 x19 32#12),           -- sinScratchAddr
  .op (.ldr64Imm x1 x19 54#12),           -- ropeDecBytes
  .blTo "fn_memzero8",
  .op (.ldr64Imm x4 x19 24#12),           -- halfHeadDim
  .op (.mul64 x5 x3 x4),
  .op (.addRegLsl64 x5 x5 x5 0#6),        -- byteOff = 2 * pos * halfHeadDim
  .op (.ldr64Imm x6 x19 27#12),           -- cosRelOff
  .op (.addRegLsl64 x6 x6 x22 0#6),
  .op (.addRegLsl64 x6 x6 x5 0#6),        -- cosSrc
  .op (.ldr64Imm x7 x19 28#12),           -- sinRelOff
  .op (.addRegLsl64 x7 x7 x22 0#6),
  .op (.addRegLsl64 x7 x7 x5 0#6),        -- sinSrc
  .op (.ldr64Imm x10 x19 31#12),          -- cosDst
  .op (.ldr64Imm x11 x19 32#12),          -- sinDst
  .label "pack_rope_dec_loop",
  .cbzTo x4 "pack_rope_dec_done",
  .op (.ldrhImm x12 x6 0#12),
  .op (.strhImm x12 x10 0#12),
  .op (.ldrhImm x12 x7 0#12),
  .op (.strhImm x12 x11 0#12),
  .op (.addImm64 x6 x6 2#12),
  .op (.addImm64 x7 x7 2#12),
  .op (.addImm64 x10 x10 64#12),
  .op (.addImm64 x11 x11 64#12),
  .op (.subImm64 x4 x4 1#12),
  .bTo "pack_rope_dec_loop",
  .label "pack_rope_dec_done",
  .op (.movReg64 x30 x29),
  .op .ret,

  -- --------------------------------------------------------------------------
  -- Level 2: fn_pack_rope_prefill (x0 = startPos, x1 = prefillLen)
  -- --------------------------------------------------------------------------
  .label "fn_pack_rope_prefill",
  .op (.movReg64 x29 x30),
  .op (.movReg64 x3 x0),                  -- startPos
  .op (.movReg64 x4 x1),                  -- prefillLen
  .op (.ldr64Imm x0 x19 31#12),           -- cosScratchAddr
  .op (.ldr64Imm x1 x19 55#12),           -- ropePreBytes
  .blTo "fn_memzero8",
  .op (.ldr64Imm x0 x19 32#12),           -- sinScratchAddr
  .op (.ldr64Imm x1 x19 55#12),           -- ropePreBytes
  .blTo "fn_memzero8",
  .op (.ldr64Imm x5 x19 24#12),           -- halfHeadDim
  .op (.ldr64Imm x6 x19 58#12),           -- ropePreRowBytes (= xPreRowBytes)
  .op (.ldr64Imm x7 x19 27#12),
  .op (.addRegLsl64 x7 x7 x22 0#6),       -- cosBase
  .op (.ldr64Imm x8 x19 28#12),
  .op (.addRegLsl64 x8 x8 x22 0#6),       -- sinBase
  .op (.movz64 x10 0#16 0#2),             -- t = 0
  .label "pack_rope_pre_outer",
  .op (.cmpReg64 x10 x4),
  .bCondTo .hs "pack_rope_pre_done",
  .op (.addRegLsl64 x11 x3 x10 0#6),      -- startPos + t
  .op (.mul64 x11 x11 x5),
  .op (.addRegLsl64 x11 x11 x11 0#6),     -- byteOff
  .op (.addRegLsl64 x12 x7 x11 0#6),      -- cosSrc
  .op (.addRegLsl64 x13 x8 x11 0#6),      -- sinSrc
  .op (.ldr64Imm x0 x19 31#12),
  .op (.addRegLsl64 x0 x0 x10 1#6),       -- cosDst
  .op (.ldr64Imm x1 x19 32#12),
  .op (.addRegLsl64 x1 x1 x10 1#6),       -- sinDst
  .op (.movReg64 x2 x5),                  -- remJ = halfHeadDim
  .label "pack_rope_pre_inner",
  .cbzTo x2 "pack_rope_pre_next_t",
  .op (.ldrhImm x14 x12 0#12),
  .op (.strhImm x14 x0 0#12),
  .op (.ldrhImm x14 x13 0#12),
  .op (.strhImm x14 x1 0#12),
  .op (.addImm64 x12 x12 2#12),
  .op (.addImm64 x13 x13 2#12),
  .op (.addRegLsl64 x0 x0 x6 0#6),
  .op (.addRegLsl64 x1 x1 x6 0#6),
  .op (.subImm64 x2 x2 1#12),
  .bTo "pack_rope_pre_inner",
  .label "pack_rope_pre_next_t",
  .op (.addImm64 x10 x10 1#12),
  .bTo "pack_rope_pre_outer",
  .label "pack_rope_pre_done",
  .op (.movReg64 x30 x29),
  .op .ret,

  -- --------------------------------------------------------------------------
  -- Level 2: fn_fill_decode_mask (x0 = pos)
  -- --------------------------------------------------------------------------
  .label "fn_fill_decode_mask",
  .op (.movReg64 x29 x30),
  .op (.movReg64 x3 x0),                  -- col = pos
  .op (.ldr64Imm x0 x19 33#12),           -- maskScratchAddr
  .op (.ldr64Imm x1 x19 56#12),           -- maskDecBytes
  .blTo "fn_memzero8",
  .op (.ldr64Imm x4 x19 18#12),           -- ctxLen
  .op (.subImm64 x4 x4 1#12),             -- limit = ctxLen - 1
  .op (.ldr64Imm x5 x19 25#12),           -- maskFP16
  .op (.ldr64Imm x6 x19 33#12),           -- maskScratchAddr
  .label "fill_dec_mask_loop",
  .op (.cmpReg64 x3 x4),
  .bCondTo .hs "fill_dec_mask_done",
  .op (.addRegLsl64 x7 x6 x3 1#6),
  .op (.strhImm x5 x7 0#12),
  .op (.addImm64 x3 x3 1#12),
  .bTo "fill_dec_mask_loop",
  .label "fill_dec_mask_done",
  .op (.movReg64 x30 x29),
  .op .ret,

  -- --------------------------------------------------------------------------
  -- Level 2: fn_fill_prefill_mask (x0 = p0)
  -- --------------------------------------------------------------------------
  .label "fn_fill_prefill_mask",
  .op (.movReg64 x29 x30),
  .op (.movReg64 x3 x0),                  -- p0
  .op (.ldr64Imm x0 x19 33#12),           -- maskScratchAddr
  .op (.ldr64Imm x1 x19 57#12),           -- maskPreBytes
  .blTo "fn_memzero8",
  .op (.ldr64Imm x4 x19 18#12),           -- ctxLen
  .op (.ldr64Imm x5 x19 19#12),           -- prefillLen
  .op (.subReg64 x6 x4 x5),               -- pPre = ctxLen - prefillLen
  .op (.ldr64Imm x7 x19 25#12),           -- maskFP16
  .op (.ldr64Imm x8 x19 59#12),           -- maskRowBytes
  .op (.ldr64Imm x10 x19 33#12),          -- rowPtr
  .op (.movz64 x11 0#16 0#2),             -- r = 0
  .label "fill_pre_mask_row",
  .op (.cmpReg64 x11 x5),
  .bCondTo .hs "fill_pre_mask_done",
  .op (.movReg64 x12 x3),                 -- col = p0
  .label "fill_pre_mask_p1",
  .op (.cmpReg64 x12 x6),
  .bCondTo .hs "fill_pre_mask_p2_init",
  .op (.addRegLsl64 x13 x10 x12 1#6),
  .op (.strhImm x7 x13 0#12),
  .op (.addImm64 x12 x12 1#12),
  .bTo "fill_pre_mask_p1",
  .label "fill_pre_mask_p2_init",
  .op (.addRegLsl64 x12 x6 x11 0#6),
  .op (.addImm64 x12 x12 1#12),           -- col = pPre + r + 1
  .label "fill_pre_mask_p2",
  .op (.cmpReg64 x12 x4),
  .bCondTo .hs "fill_pre_mask_next_row",
  .op (.addRegLsl64 x13 x10 x12 1#6),
  .op (.strhImm x7 x13 0#12),
  .op (.addImm64 x12 x12 1#12),
  .bTo "fill_pre_mask_p2",
  .label "fill_pre_mask_next_row",
  .op (.addRegLsl64 x10 x10 x8 0#6),
  .op (.addImm64 x11 x11 1#12),
  .bTo "fill_pre_mask_row",
  .label "fill_pre_mask_done",
  .op (.movReg64 x30 x29),
  .op .ret,

  -- --------------------------------------------------------------------------
  -- Level 2: fn_write_kv_decode (x0 = layerStart, x1 = layerCount, x2 = pos; x26 = kvSlotBase)
  -- Explicit no-op when pos >= ctxLen - 1.
  -- --------------------------------------------------------------------------
  .label "fn_write_kv_decode",
  .op (.movReg64 x29 x30),
  .op (.ldr64Imm x3 x19 18#12),           -- ctxLen
  .op (.subImm64 x3 x3 1#12),             -- cacheSlots = ctxLen - 1
  .op (.cmpReg64 x2 x3),
  .bCondTo .hs "write_kv_dec_done",
  .op (.addRegLsl64 x3 x1 x1 0#6),        -- x3 = totalSurfs = 2 * layerCount
  .op (.ldr64Imm x4 x19 43#12),           -- x4 = kvRowBytes
  .op (.mul64 x5 x2 x4),                  -- x5 = posRowOff = pos * kvRowBytes
  .op (.ldr64Imm x6 x19 60#12),           -- x6 = persistPlaneBytes
  .op (.ldr64Imm x7 x19 34#12),           -- x7 = srcSurf = kvNewScratchAddr
  .op (.addRegLsl64 x8 x0 x0 0#6),        -- 2 * layerStart
  .op (.ldr64Imm x13 x19 39#12),          -- x13 = kvPersistBytes
  .op (.mul64 x8 x8 x13),
  .op (.addRegLsl64 x8 x8 x26 0#6),       -- x8 = dstSurf
  .op (.ldr64Imm x14 x19 41#12),          -- x14 = kvNewDecBytes
  .op (.ldr64Imm x15 x19 23#12),          -- x15 = numKVHeads
  .label "write_kv_dec_surf",
  .cbzTo x3 "write_kv_dec_done",
  .op (.movReg64 x10 x15),                -- headRem = numKVHeads
  .op (.movReg64 x11 x7),                 -- headSrc
  .op (.addRegLsl64 x12 x8 x5 0#6),       -- headDst = dstSurf + posRowOff
  .label "write_kv_dec_head",
  .cbzTo x10 "write_kv_dec_next_surf",
  .op (.movReg64 x0 x12),
  .op (.movReg64 x1 x11),
  .op (.movReg64 x2 x4),
  .blTo "fn_memcpy8",
  .op (.addRegLsl64 x11 x11 x4 0#6),      -- headSrc += kvRowBytes
  .op (.addRegLsl64 x12 x12 x6 0#6),      -- headDst += persistPlaneBytes
  .op (.subImm64 x10 x10 1#12),
  .bTo "write_kv_dec_head",
  .label "write_kv_dec_next_surf",
  .op (.addRegLsl64 x7 x7 x14 0#6),
  .op (.addRegLsl64 x8 x8 x13 0#6),
  .op (.subImm64 x3 x3 1#12),
  .bTo "write_kv_dec_surf",
  .label "write_kv_dec_done",
  .op (.movReg64 x30 x29),
  .op .ret,

  -- --------------------------------------------------------------------------
  -- Level 2: fn_write_kv_prefill (x0 = layerStart, x1 = layerCount, x2 = p0; x26 = kvSlotBase)
  -- --------------------------------------------------------------------------
  .label "fn_write_kv_prefill",
  .op (.movReg64 x29 x30),
  .op (.ldr64Imm x3 x19 18#12),           -- ctxLen
  .op (.subImm64 x3 x3 1#12),             -- cacheSlots = ctxLen - 1
  .op (.cmpReg64 x2 x3),
  .bCondTo .hs "write_kv_pre_done",
  .op (.subReg64 x4 x3 x2),               -- avail = cacheSlots - p0
  .op (.ldr64Imm x5 x19 19#12),           -- prefillLen
  .op (.cmpReg64 x5 x4),
  .bCondTo .ls "write_kv_pre_rows_ok",
  .op (.movReg64 x5 x4),
  .label "write_kv_pre_rows_ok",
  .op (.ldr64Imm x4 x19 43#12),           -- kvRowBytes
  .op (.mul64 x13 x5 x4),                 -- x13 = copyBytes = rowsToCopy * kvRowBytes
  .op (.mul64 x5 x2 x4),                  -- x5 = p0RowOff = p0 * kvRowBytes
  .op (.addRegLsl64 x3 x1 x1 0#6),        -- x3 = totalSurfs = 2 * layerCount
  .op (.ldr64Imm x6 x19 60#12),           -- x6 = persistPlaneBytes
  .op (.ldr64Imm x14 x19 62#12),          -- x14 = prefillNewPlaneBytes
  .op (.ldr64Imm x7 x19 34#12),           -- x7 = srcSurf = kvNewScratchAddr
  .op (.addRegLsl64 x8 x0 x0 0#6),        -- 2 * layerStart
  .op (.ldr64Imm x4 x19 39#12),           -- x4 = kvPersistBytes
  .op (.mul64 x8 x8 x4),
  .op (.addRegLsl64 x8 x8 x26 0#6),       -- x8 = dstSurf
  .op (.ldr64Imm x15 x19 23#12),          -- x15 = numKVHeads
  .label "write_kv_pre_surf",
  .cbzTo x3 "write_kv_pre_done",
  .op (.movReg64 x10 x15),                -- headRem
  .op (.movReg64 x11 x7),                 -- headSrc
  .op (.addRegLsl64 x12 x8 x5 0#6),       -- headDst = dstSurf + p0RowOff
  .label "write_kv_pre_head",
  .cbzTo x10 "write_kv_pre_next_surf",
  .op (.movReg64 x0 x12),
  .op (.movReg64 x1 x11),
  .op (.movReg64 x2 x13),
  .blTo "fn_memcpy8",
  .op (.addRegLsl64 x11 x11 x14 0#6),     -- headSrc += prefillNewPlaneBytes
  .op (.addRegLsl64 x12 x12 x6 0#6),      -- headDst += persistPlaneBytes
  .op (.subImm64 x10 x10 1#12),
  .bTo "write_kv_pre_head",
  .label "write_kv_pre_next_surf",
  .op (.ldr64Imm x9 x19 42#12),           -- kvNewPreBytes
  .op (.addRegLsl64 x7 x7 x9 0#6),
  .op (.addRegLsl64 x8 x8 x4 0#6),        -- dstSurf += kvPersistBytes
  .op (.subImm64 x3 x3 1#12),
  .bTo "write_kv_pre_surf",
  .label "write_kv_pre_done",
  .op (.movReg64 x30 x29),
  .op .ret,

  -- --------------------------------------------------------------------------
  -- Level 2: fn_copy_kv_to_prefill (x0 = layerStart, x1 = layerCount, x2 = p0; x26 = kvSlotBase)
  -- Always zeroes entire prefillKvScratch[0..2*layerCount) first, then copies rows [0..p0).
  -- --------------------------------------------------------------------------
  .label "fn_copy_kv_to_prefill",
  .op (.movReg64 x29 x30),
  .op (.movReg64 x3 x0),                  -- layerStart
  .op (.addRegLsl64 x6 x1 x1 0#6),        -- x6 = totalSurfs = 2 * layerCount
  .op (.movReg64 x5 x2),                  -- x5 = p0
  .op (.ldr64Imm x7 x19 40#12),           -- kvPrefillCacheBytes
  .op (.mul64 x1 x6 x7),                  -- totalZeroBytes
  .op (.ldr64Imm x0 x19 35#12),           -- prefillKvScratchAddr
  .blTo "fn_memzero8",
  .cbzTo x5 "copy_kv_pre_done",
  .op (.ldr64Imm x8 x19 18#12),           -- ctxLen
  .op (.ldr64Imm x9 x19 19#12),           -- prefillLen
  .op (.subReg64 x8 x8 x9),               -- prefillSlots = ctxLen - prefillLen
  .op (.cmpReg64 x5 x8),
  .bCondTo .ls "copy_kv_pre_rows_ok",
  .op (.movReg64 x5 x8),
  .label "copy_kv_pre_rows_ok",
  .op (.ldr64Imm x8 x19 43#12),           -- kvRowBytes
  .op (.mul64 x13 x5 x8),                 -- x13 = copyBytes = rows * kvRowBytes
  .op (.addRegLsl64 x3 x3 x3 0#6),        -- 2 * layerStart
  .op (.ldr64Imm x4 x19 39#12),           -- x4 = kvPersistBytes
  .op (.mul64 x8 x3 x4),
  .op (.addRegLsl64 x8 x8 x26 0#6),       -- x8 = srcSurf
  .op (.ldr64Imm x7 x19 35#12),           -- x7 = dstSurf = prefillKvScratchAddr
  .op (.ldr64Imm x14 x19 60#12),          -- x14 = persistPlaneBytes
  .op (.ldr64Imm x15 x19 61#12),          -- x15 = prefillCachePlaneBytes
  .label "copy_kv_pre_surf",
  .cbzTo x6 "copy_kv_pre_done",
  .op (.ldr64Imm x10 x19 23#12),          -- headRem = numKVHeads
  .op (.movReg64 x11 x8),                 -- headSrc
  .op (.movReg64 x12 x7),                 -- headDst
  .label "copy_kv_pre_head",
  .cbzTo x10 "copy_kv_pre_next_surf",
  .op (.movReg64 x0 x12),
  .op (.movReg64 x1 x11),
  .op (.movReg64 x2 x13),
  .blTo "fn_memcpy8",
  .op (.addRegLsl64 x11 x11 x14 0#6),
  .op (.addRegLsl64 x12 x12 x15 0#6),
  .op (.subImm64 x10 x10 1#12),
  .bTo "copy_kv_pre_head",
  .label "copy_kv_pre_next_surf",
  .op (.ldr64Imm x9 x19 40#12),           -- kvPrefillCacheBytes
  .op (.addRegLsl64 x7 x7 x9 0#6),
  .op (.addRegLsl64 x8 x8 x4 0#6),
  .op (.subImm64 x6 x6 1#12),
  .bTo "copy_kv_pre_surf",
  .label "copy_kv_pre_done",
  .op (.movReg64 x30 x29),
  .op .ret,

  -- --------------------------------------------------------------------------
  -- Level 1: fn_decode_one_core (x0 = pos, x1 = token; x26 = kvSlotBase)
  -- Saves x30 in x27, uses x16 (ci), x17 (chunkDescPtr), x18 (pos).
  -- Returns: x0 = 0 (ok), OR x0 = 1 with x1 = faultStage, x2 = faultOffset.
  -- --------------------------------------------------------------------------
  .label "fn_decode_one_core",
  .op (.movReg64 x27 x30),
  .op (.movReg64 x18 x0),                 -- x18 = pos
  .op (.movReg64 x0 x1),                  -- token
  .blTo "fn_pack_embed_decode",
  .op (.movReg64 x0 x18),
  .blTo "fn_pack_rope_decode",
  .op (.movReg64 x0 x18),
  .blTo "fn_fill_decode_mask",
  .op (.movz64 x16 0#16 0#2),             -- ci = 0
  .op (.ldr64Imm x17 x19 49#12),          -- decodeChunkTableAddr
  .label "dec_core_chunk_loop",
  .op (.ldr64Imm x0 x19 48#12),           -- numDecodeChunks
  .op (.cmpReg64 x16 x0),
  .bCondTo .hs "dec_core_ok",
  .op (.movReg64 x0 x17),
  .blTo "fn_run_chunk_chain",
  -- Check NaN + canon on xOut
  .op (.ldr64Imm x0 x17 4#12),            -- chunk.xOutAddr
  .op (.ldr64Imm x1 x19 44#12),           -- xDecBytes
  .blTo "fn_check_nan_canon",
  .cbnzTo x0 "dec_core_nan_x",
  .op (.movReg64 x15 x1),                 -- x15 = xDecHalfwords (preserved by fn_check_nan_canon)
  -- Check NaN + canon on kvNewScratch[0..2*layerCount)
  .op (.ldr64Imm x0 x19 34#12),           -- kvNewScratchAddr
  .op (.ldr64Imm x1 x17 6#12),            -- chunk.count = layerCount
  .op (.addRegLsl64 x1 x1 x1 0#6),        -- 2 * layerCount
  .op (.ldr64Imm x2 x19 41#12),           -- kvNewDecBytes
  .op (.mul64 x1 x1 x2),
  .blTo "fn_check_nan_canon",
  .cbnzTo x0 "dec_core_nan_kv",
  -- Write KV decode slots
  .op (.ldr64Imm x0 x17 5#12),            -- layerStart
  .op (.ldr64Imm x1 x17 6#12),            -- layerCount
  .op (.movReg64 x2 x18),                 -- pos
  .blTo "fn_write_kv_decode",
  .op (.addImm64 x16 x16 1#12),
  .op (.addImm64 x17 x17 64#12),
  .bTo "dec_core_chunk_loop",
  .label "dec_core_nan_x",
  .op (.movReg64 x2 x1),                  -- faultOffset = elemIdx
  .op (.movReg64 x1 x16),                 -- faultStage = ci
  .op (.movz64 x0 1#16 0#2),
  .op (.movReg64 x30 x27),
  .op .ret,
  .label "dec_core_nan_kv",
  .op (.addRegLsl64 x2 x15 x1 0#6),       -- faultOffset = xDecHalfwords + elemIdx
  .op (.movReg64 x1 x16),                 -- faultStage = ci
  .op (.movz64 x0 1#16 0#2),
  .op (.movReg64 x30 x27),
  .op .ret,
  .label "dec_core_ok",
  .op (.movz64 x0 0#16 0#2),
  .op (.movReg64 x30 x27),
  .op .ret
]

end Vane.Elf
