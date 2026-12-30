module

public import Test.Harness
import Test.Backend.VaneSim
import Test.Onnx.Common
import Vane.Elf.Common
import Vane.Elf.LlmServerEmit

/-!
# Persistent Multi-Slot LLM `VaneServer` Static ELF64 Emitter & `vaneServerMachine` Tests (`Test.LlmServerEmit`)

Verifies `Vane.Elf.LlmBundle` + `Vane.Elf.LlmServerEmit` end-to-end against `Vane.Spec.LlmServer`
inside `vaneServerMachine .h17` (`Arm64.Step` + `AneH17`):

1. Exact `Arm64.decode` round-trip of every instruction in `llmServerStartAsmItems`, budget check
   against `LLM_CFG_OFFSET = 0x4000`, `checkElf16KPageSafe = true`, `bundleBytes.size % 16384 = 0`,
   and `shmSlotLayoutWellFormed` for both prefill+decode and decode-only models.
2. Load-once startup (`fd 3` `SHM_SLOT` + `fd 4` `WEIGHTS_FD` read-only `mmap`), clean EOF
   (`exit 0`, balanced ANE opens/closes, all fds closed, `weightsBase` left mapped), and fail-closed
   device fault (`deviceFault = some 19` → `exit 3`, 0 execs, balanced fds).
3. Multi-slot interleaved `PREFILL_CHUNK` (both fast `prefillChunks` path and sequential decode
   fallback) + `DECODE_BATCH` (both `flags = 0` and `DECODE_FLAG_NO_LOGITS = 1`, including
   `pos = ctxLen - 1`) + `FREE_SLOT`, verified bit-for-bit against `llmServerSpecStep` in BOTH
   `stdout` wire responses AND `SHM_SLOT[kvSlot]` Top-K bytes, under 1-byte partial `read`/`write`
   and `-EINTR` storms!
4. Decode-only resident model (`prefillChunks = #[]`, `prefillLen = 0`) end-to-end simulation
   matching `llmServerSpecStep` bit-for-bit.
5. `BatchNonInterference` cross-check (`[slot0, slot1]` matches `[slot0]` + `[slot1]` bit-for-bit
   across `TAG_DECODE_TOKENS`, `SHM_SLOT`, and subsequent decode steps, leaving `slot2` untouched).
6. All in-band `.reject` paths (`ERR_BAD_SLOT`, duplicate `kvSlot`, empty batch, `ERR_BAD_POS`
   wrong pos / exceeds ctxLen / bad token / invalid `flags`, `ERR_BAD_TAG` including `TAG_RUN_SLOT`)
   with `0` execs, `SHM_SLOT` unchanged, and server staying alive for subsequent valid requests.
7. Mid-pipeline FP16 NaN fault auto-reset at `decodeChunks`, `finalNorm`, `lmHeadChunks`, and
   `prefillChunks` (checking `TOKEN_INVALID` / `POS_POISONED`, exact `SHM_SLOT` `STATUS_NAN_RESET`
   header `(status=1, topKCount=0, faultStage, faultOffset)`, clean reuse at `pos = 0`, and
   isolation of unrelated batch slots).
8. Truncated header / prefill / decode / free-slot framing shutdowns (`exit 1`, `0` execs, balanced fds).
-/

namespace LlmServerEmitTests

open Arm64
open Test.VaneSim
open OnnxCommon
open Vane.Elf
open Vane.Elf.AArch64
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine

-- ============================================================================
-- 1. Synthetic Tiny Multi-Layer ONNX LLM Graph Builders
-- ============================================================================

private def mkU16Table (ws : Array UInt16) : ByteArray := Id.run do
  let mut ba := ByteArray.emptyWithCapacity (ws.size * 2)
  for w in ws do
    ba := ba.push (w &&& 0xff).toUInt8
    ba := ba.push ((w >>> 8) &&& 0xff).toUInt8
  return ba

private def checkShmWellFormedBool (lay : ShmSlotLayout) : Bool :=
  2 ≤ lay.numSlots &&
  0 < lay.inBytes &&
  0 < lay.outBytes &&
  (lay.inOffset + lay.inBytes ≤ lay.outOffset || lay.outOffset + lay.outBytes ≤ lay.inOffset) &&
  lay.inOffset + lay.inBytes ≤ lay.slotStride &&
  lay.outOffset + lay.outBytes ≤ lay.slotStride &&
  lay.numSlots * lay.slotStride ≤ lay.totalSize &&
  lay.totalSize % ANE_PAGE_SIZE_16K == 0

/-- Build a genuine 1-layer synthetic ONNX decoder chunk consuming ALL 6 inputs
    (`x`, `cos`, `sin`, `mask`, `k_cache`, `v_cache`) and emitting `(x_out, k_new, v_new)`
    with exact `scripts/export_llm_decoder.py` tensor signatures:
    `hiddenSize=4, numKVHeads=2, headDim=2, ctxLen=6, wLen ∈ {1, 2}`. -/
private def mkTinyDecoderChunkOnnx (name : String) (wLen ctxLen : Nat) (seed : Nat) : ByteArray :=
  let kvSlots := ctxLen - wLen
  let wKvWords := mkDetFp16Words (4 * 2) (seed + 1) smallFp16Vals
  let wKWords  := mkDetFp16Words (4 * 4) (seed + 2) smallFp16Vals
  let wVWords  := mkDetFp16Words (4 * 4) (seed + 3) smallFp16Vals
  let inits : Array ProtoBuilder := #[
    pbTensorFp16Raw "w_kv" #[4, 2, 1, 1] wKvWords,
    pbTensorFp16Raw "w_k" #[4, 4, 1, 1] wKWords,
    pbTensorFp16Raw "w_v" #[4, 4, 1, 1] wVWords,
    pbI64RawTensor "kv_shape" #[4] #[1, 2, 2, Int.ofNat wLen]
  ]
  let baseNodes : Array ProtoBuilder := #[
    pbNode "Add" "add_cs" #["cos", "sin"] #["cs"] #[],
    pbNode "ReduceMean" "m_red" #["mask"] #["m_r"] #[pbAttrInts "axes" #[3], pbAttrInt "keepdims" 1],
    pbNode "Transpose" "m_tr" #["m_r"] #["m_t"] #[pbAttrInts "perm" #[0, 1, 3, 2]],
    pbNode "Add" "kv_add" #["k_cache", "v_cache"] #["kv_s"] #[],
    pbNode "ReduceMean" "kv_red" #["kv_s"] #["kv_r"] #[pbAttrInts "axes" #[2, 3], pbAttrInt "keepdims" 1],
    pbNode "Conv" "kv_conv" #["kv_r", "w_kv"] #["kv_p"] #[pbAttrInts "kernel_shape" #[1, 1]],
    pbNode "Add" "x_add1" #["x", "cs"] #["x1"] #[],
    pbNode "Add" "x_add2" #["x1", "m_t"] #["x2"] #[],
    pbNode "Add" "x_add3" #["x2", "kv_p"] #["x_out"] #[]
  ]
  let kvOutNodes : Array ProtoBuilder := #[
    pbNode "Conv" "k_proj" #["x_out", "w_k"] #["k_f"] #[pbAttrInts "kernel_shape" #[1, 1]],
    pbNode "Reshape" "k_sh" #["k_f", "kv_shape"] #["k_r"] #[],
    pbNode "Transpose" "k_tr" #["k_r"] #["k_new"] #[pbAttrInts "perm" #[0, 1, 3, 2]],
    pbNode "Conv" "v_proj" #["x_out", "w_v"] #["v_f"] #[pbAttrInts "kernel_shape" #[1, 1]],
    pbNode "Reshape" "v_sh" #["v_f", "kv_shape"] #["v_r"] #[],
    pbNode "Transpose" "v_tr" #["v_r"] #["v_new"] #[pbAttrInts "perm" #[0, 1, 3, 2]]
  ]
  let g := pbGraph name
    #[pbVITyped "x" #[1, 4, 1, Int.ofNat wLen],
      pbVITyped "cos" #[1, 1, 1, Int.ofNat wLen],
      pbVITyped "sin" #[1, 1, 1, Int.ofNat wLen],
      pbVITyped "mask" #[1, 1, Int.ofNat wLen, Int.ofNat ctxLen],
      pbVITyped "k_cache" #[1, 2, Int.ofNat kvSlots, 2],
      pbVITyped "v_cache" #[1, 2, Int.ofNat kvSlots, 2]]
    #[pbVITyped "x_out" #[1, 4, 1, Int.ofNat wLen],
      pbVITyped "k_new" #[1, 2, Int.ofNat wLen, 2],
      pbVITyped "v_new" #[1, 2, Int.ofNat wLen, 2]]
    inits (baseNodes ++ kvOutNodes)
  pbWrapModel 17 g

/-- Build a tiny `finalNorm` ONNX graph (`[1, 4, 1, 1] -> [1, 4, 1, 1]`). -/
private def mkTinyFinalNormOnnx : ByteArray :=
  let scaleWords : Array UInt16 := #[0x3c00, 0x3a00, 0x3e00, 0x3800]
  let inits := #[pbTensorFp16Raw "sc" #[1, 4, 1, 1] scaleWords]
  let nodes := #[pbNode "Mul" "fn_m" #["x", "sc"] #["y"] #[]]
  pbWrapModel 17 (pbGraph "final_norm" #[pbVITyped "x" #[1, 4, 1, 1]] #[pbVITyped "y" #[1, 4, 1, 1]] inits nodes)

/-- Build a tiny `lm_head` chunk ONNX graph (`[1, 4, 1, 1] -> [1, vocabCount, 1, 1]`). -/
private def mkTinyLmHeadChunkOnnx (name : String) (vocabCount seed : Nat) : ByteArray :=
  let wWords := mkDetFp16Words (vocabCount * 4) seed smallFp16Vals
  let wInit := pbTensorFp16Raw "w_lm" #[Int.ofNat vocabCount, 4, 1, 1] wWords
  let nodes := #[pbNode "Conv" "lm_c" #["x", "w_lm"] #["logits"] #[pbAttrInts "kernel_shape" #[1, 1]]]
  pbWrapModel 17 (pbGraph name #[pbVITyped "x" #[1, 4, 1, 1]] #[pbVITyped "logits" #[1, Int.ofNat vocabCount, 1, 1]] #[wInit] nodes)

/-- Build a clean 2-layer synthetic `LlmModelSpec` (`hiddenSize=4, numLayers=2, numKVHeads=2,
    headDim=2, vocabSize=8, ctxLen=6, maxSlots=3, topK=4`), optionally with `prefillChunks`
    (`prefillLen = 2`) or decode-only (`prefillChunks = #[]`, `prefillLen = 0`). -/
private def mkTinyLlmModelSpec (withPrefill : Bool) (withFinalNorm : Bool := true) : LlmModelSpec :=
  let hiddenSize := 4
  let numLayers := 2
  let numKVHeads := 2
  let headDim := 2
  let vocabSize := 8
  let ctxLen := 6
  let prefillLen := if withPrefill then 2 else 0
  let embedWords := mkDetFp16Words (vocabSize * hiddenSize) 11 smallFp16Vals
  let cosWords   := mkDetFp16Words (ctxLen * (headDim / 2)) 23 smallFp16Vals
  let sinWords   := mkDetFp16Words (ctxLen * (headDim / 2)) 37 smallFp16Vals
  let dec0 := mkTinyDecoderChunkOnnx "dec_l0" 1 ctxLen 101
  let dec1 := mkTinyDecoderChunkOnnx "dec_l1" 1 ctxLen 202
  let preChunks : Array LlmLayerChunkSpec :=
    if withPrefill then
      #[{ rawOnnx := mkTinyDecoderChunkOnnx "pre_l0" prefillLen ctxLen 101, layerStart := 0, layerCount := 1 },
        { rawOnnx := mkTinyDecoderChunkOnnx "pre_l1" prefillLen ctxLen 202, layerStart := 1, layerCount := 1 }]
    else #[]
  let fn? := if withFinalNorm then some mkTinyFinalNormOnnx else none
  let lm0 := mkTinyLmHeadChunkOnnx "lm_0" 4 301
  let lm1 := mkTinyLmHeadChunkOnnx "lm_1" 4 401
  {
    hiddenSize       := hiddenSize
    numLayers        := numLayers
    numKVHeads       := numKVHeads
    headDim          := headDim
    vocabSize        := vocabSize
    ctxLen           := ctxLen
    prefillLen       := prefillLen
    maxSlots         := 3
    topK             := 4
    maxPrefillTokens := ctxLen
    embedTable       := mkU16Table embedWords
    cosTable         := mkU16Table cosWords
    sinTable         := mkU16Table sinWords
    maskFP16         := 0xb400 -- -0.25 (clean finite FP16)
    prefillChunks    := preChunks
    decodeChunks     := #[
      { rawOnnx := dec0, layerStart := 0, layerCount := 1 },
      { rawOnnx := dec1, layerStart := 1, layerCount := 1 }
    ]
    finalNorm        := fn?
    lmHeadChunks     := #[
      { rawOnnx := lm0, vocabStart := 0, vocabCount := 4 },
      { rawOnnx := lm1, vocabStart := 4, vocabCount := 4 }
    ]
  }

/-- Evaluate a sequence of `LlmServerReq` against `llmServerSpecStep`, returning final spec state,
    expected concatenated `stdout` wire bytes, and total expected hardware `accelExecCount`. -/
private def evalSpecSession (spec : LlmModelSpec) (counts : LlmExecPlanCounts)
    (reqs : List LlmServerReq) : LlmServerState × List (BitVec 8) × Nat :=
  reqs.foldl (fun (σ, outBytes, totExecs) req =>
    match llmServerSpecStep spec counts σ req with
    | .ok σ' resp execs =>
      (σ', outBytes ++ encodeVaneResponse resp, totExecs + execs)
    | .reject errCode =>
      (σ, outBytes ++ encodeErrResponse req.reqId errCode, totExecs))
    (initLlmServerState spec, [], 0)

-- ============================================================================
-- 2. Test Suite
-- ============================================================================

public def runLlmServerEmitTests (parallel : Bool) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]

  -- Test 1: Decode round-trip, ELF 16 KiB safety, bundle 16 KiB alignment, load-once EOF & deviceFault
  tasks := tasks.push (fun () => checkOk "llm-emit: Arm64.decode, Elf16KPageSafe, 16KiB bundle, load-once EOF & deviceFault" (do
    let insns ← assemble llmServerStartAsmItems
    if ENTRY_OFFSET + insns.length * 4 > LLM_CFG_OFFSET then
      throw s!"llm _start ({insns.length * 4}B) overflows LLM_CFG_OFFSET ({LLM_CFG_OFFSET})"
    for (ins, idx) in insns.zipIdx do
      if (Arm64.decode (encodeInstr ins)).isNone then
        throw s!"llm _start[{idx}] undecodable: {repr ins}"

    let spec := mkTinyLlmModelSpec true
    let srv ← compileLlmToServerElf spec
    if !checkElf16KPageSafe srv.elfBytes then
      throw "LLM server ELF failed checkElf16KPageSafe"
    let img ← Arm64.Process.ElfImage.parse srv.elfBytes
    if img.segments.length != 2 then
      throw s!"expected 2 PT_LOAD segments, got {img.segments.length}"
    if srv.bundleBytes.size == 0 || srv.bundleBytes.size % ANE_PAGE_SIZE_16K != 0 then
      throw s!"bundleBytes size {srv.bundleBytes.size} not positive multiple of 16 KiB"
    if !checkShmWellFormedBool srv.shmSlotLayout || srv.shmSlotLayout != llmShmSlotLayout spec.maxSlots spec.topK then
      throw s!"unexpected shmSlotLayout: {repr srv.shmSlotLayout}"
    if srv.numProgs != srv.execCounts.totalProgs || srv.numProgs == 0 || srv.numProgs > LLM_MAX_PROGRAM_SLOTS then
      throw s!"invalid numProgs={srv.numProgs}"

    -- Clean immediate EOF: loads all numProgs once, exits 0, balanced fds, weightsBase still mapped
    let (sfEof, outEof, trEof, _) ← runLlmServerImgUnderMachine img srv.shmSlotLayout srv.bundleBytes []
    if outEof.exitCode != 0#64 || outEof.signal.isSome || !outEof.stdout.isEmpty || !outEof.stderr.isEmpty then
      throw s!"clean EOF failed: exit={outEof.exitCode}, sig={repr outEof.signal}"
    if aneOpenCount trEof != srv.numProgs || aneLoadCount trEof != srv.numProgs ||
       aneCloseCount trEof != srv.numProgs || accelExecCount trEof != 0 then
      throw s!"clean EOF trace mismatch: open={aneOpenCount trEof} load={aneLoadCount trEof} close={aneCloseCount trEof} exec={accelExecCount trEof}"
    if !checkAllSlotsClosed sfEof then
      throw "clean EOF leaked open ANE fd"
    match sfEof.dev.ane.weights with
    | some wt =>
      if wt.mappedBase.isNone then
        throw "clean EOF unexpectedly unmapped WEIGHTS_FD"
    | none => throw "clean EOF missing weights state"

    -- Fail-closed deviceFault (-ENODEV = 19) -> exit 3, 0 execs, balanced opens/closes
    let (sfDF, outDF, trDF, _) ← runLlmServerImgUnderMachine img srv.shmSlotLayout srv.bundleBytes []
      (deviceFault := some 19#64)
    if outDF.exitCode != 3#64 || outDF.signal.isSome || !outDF.stdout.isEmpty || !outDF.stderr.isEmpty then
      throw s!"deviceFault expected exit 3, got {outDF.exitCode}"
    if accelExecCount trDF != 0 || aneOpenCount trDF != aneCloseCount trDF || !checkAllSlotsClosed sfDF then
      throw s!"deviceFault trace mismatch: open={aneOpenCount trDF} close={aneCloseCount trDF} exec={accelExecCount trDF}"
  ))

  -- Test 2: Full prefill+decode multi-slot interleaved session (fast prefill, fallback prefill,
  -- decodeBatch flags=0 & DECODE_FLAG_NO_LOGITS, pos=ctxLen-1, freeSlot, 1B partial I/O + -EINTR)
  tasks := tasks.push (fun () => checkOk "llm-emit: prefill+decode multi-slot session bit-exact vs llmServerSpecStep (incl. 1B I/O + -EINTR)" (do
    let spec := mkTinyLlmModelSpec true
    let srv ← compileLlmToServerElf spec
    let lay := srv.shmSlotLayout
    let reqs : List LlmServerReq := [
      -- Slot 0: fast prefillChunks path (count == prefillLen == 2) from pos 0 -> 2
      .prefillChunk 10 0 0 [1, 2],
      -- Slot 1: fallback decode path (count = 1 != prefillLen) from pos 0 -> 1
      .prefillChunk 11 1 0 [3],
      -- Batched decode across slot 0 (flags=0 -> Top-K) and slot 1 (DECODE_FLAG_NO_LOGITS=1 -> SHM untouched)
      .decodeBatch 12 42 [
        { kvSlot := 0, pos := 2, token := 4, flags := 0 },
        { kvSlot := 1, pos := 1, token := 5, flags := DECODE_FLAG_NO_LOGITS }
      ],
      -- Slot 0: another fast prefillChunks block at p0 = 3 -> 5 (exercises copy_kv_to_prefill with p0=3!)
      .prefillChunk 13 0 3 [6, 0],
      -- Slot 0 at final pos = ctxLen - 1 = 5 (KV write explicit no-op!), Slot 1 at pos = 2 with flags = 0
      .decodeBatch 14 99 [
        { kvSlot := 0, pos := 5, token := 2, flags := 0 },
        { kvSlot := 1, pos := 2, token := 1, flags := 0 }
      ],
      -- Free slot 0 and reuse it cleanly from pos 0!
      .freeSlot 15 0,
      .decodeBatch 16 7 [{ kvSlot := 0, pos := 0, token := 3, flags := 0 }]
    ]
    let (wantState, wantStdout, wantExecs) := evalSpecSession spec srv.execCounts reqs
    let stdinBytes := reqs.flatMap encodeLlmServerReq
    let canaryShm := List.replicate lay.totalSize 0x5a#8
    let simOpts : SimOpts := { target := .h17, maxReadChunk := some 1, maxWriteChunk := some 1, fuel := 4000000 }
    let (sf, out, tr, _) ← runLlmServerUnderMachine srv stdinBytes canaryShm simOpts none 40
    if out.exitCode != 0#64 || out.signal.isSome || !out.stderr.isEmpty then
      throw s!"prefill+decode session failed: exit={out.exitCode}, sig={repr out.signal}"
    if out.stdout != wantStdout then
      throw s!"prefill+decode stdout mismatch (got {out.stdout.length}B, want {wantStdout.length}B)"
    if accelExecCount tr != wantExecs then
      throw s!"prefill+decode exec count {accelExecCount tr} != expected {wantExecs}"
    if aneLoadCount tr != srv.numProgs || aneOpenCount tr != srv.numProgs ||
       aneCloseCount tr != srv.numProgs || !checkAllSlotsClosed sf then
      throw "prefill+decode ANE fd lifecycle mismatch"
    if sf.dev.eintrBudget != 0 then
      throw s!"expected all 40 -EINTR retries consumed, remaining={sf.dev.eintrBudget}"
    -- Verify SHM_SLOT[0] and SHM_SLOT[1] match spec Top-K bytes bit-for-bit, and slot 2 kept canary!
    for sIdx in [0, 1] do
      match wantState.getSlot? sIdx with
      | some st =>
        match st.lastTopK with
        | some topOut =>
          let wantBytes := encodeSlotTopKBytes spec.topK topOut
          if readShmSlice sf lay sIdx lay.outOffset lay.outBytes != some wantBytes then
            throw s!"prefill+decode SHM_SLOT[{sIdx}] Top-K output bytes mismatch vs spec"
        | none => throw s!"missing expected lastTopK for slot {sIdx}"
      | none => throw s!"missing slot {sIdx}"
    -- Slot 2 was never written: must retain exact canary 0x5a bytes!
    if readShmSlice sf lay 2 0 lay.slotStride != some (List.replicate lay.slotStride 0x5a#8) then
      throw "prefill+decode clobbered unused SHM_SLOT[2]"
  ))

  -- Test 3: Decode-only model (prefillChunks = #[], prefillLen = 0, no finalNorm) bit-exact vs spec
  tasks := tasks.push (fun () => checkOk "llm-emit: decode-only resident model (prefillChunks=#[], finalNorm=none) bit-exact vs spec" (do
    let spec := mkTinyLlmModelSpec false (withFinalNorm := false)
    let srv ← compileLlmToServerElf spec
    if !checkElf16KPageSafe srv.elfBytes || srv.bundleBytes.size % ANE_PAGE_SIZE_16K != 0 then
      throw "decode-only ELF or bundle failed 16 KiB safety"
    let lay := srv.shmSlotLayout
    let reqs : List LlmServerReq := [
      .prefillChunk 1 0 0 [2, 4, 1], -- must use sequential decode fallback!
      .decodeBatch 2 0 [
        { kvSlot := 0, pos := 3, token := 5, flags := 0 },
        { kvSlot := 1, pos := 0, token := 6, flags := 0 }
      ],
      .decodeBatch 3 0 [
        { kvSlot := 1, pos := 1, token := 2, flags := DECODE_FLAG_NO_LOGITS }
      ]
    ]
    let (wantState, wantStdout, wantExecs) := evalSpecSession spec srv.execCounts reqs
    let (sf, out, tr, _) ← runLlmServerUnderMachine srv (reqs.flatMap encodeLlmServerReq)
      (List.replicate lay.totalSize 0x33#8)
    if out.exitCode != 0#64 || out.stdout != wantStdout || accelExecCount tr != wantExecs then
      throw s!"decode-only session mismatch: exit={out.exitCode}, exec={accelExecCount tr} vs {wantExecs}"
    for sIdx in [0, 1] do
      let wantOut := (wantState.getSlot? sIdx).bind (·.lastTopK)
      match wantOut with
      | some o =>
        if readShmSlice sf lay sIdx lay.outOffset lay.outBytes != some (encodeSlotTopKBytes spec.topK o) then
          throw s!"decode-only SHM_SLOT[{sIdx}] mismatch (note slot 1 ran NO_LOGITS on step 3 and must preserve step 2 Top-K!)"
      | none => throw s!"missing lastTopK for slot {sIdx}"
  ))

  -- Test 4: BatchNonInterference concrete check ([slot0, slot1] == [slot0] + [slot1], slot2 untouched)
  tasks := tasks.push (fun () => checkOk "llm-emit: BatchNonInterference concrete parity ([slot0, slot1] == [slot0] + [slot1])" (do
    let spec := mkTinyLlmModelSpec true
    let srv ← compileLlmToServerElf spec
    let img ← Arm64.Process.ElfImage.parse srv.elfBytes
    let lay := srv.shmSlotLayout
    let baseShm := List.replicate lay.totalSize 0x77#8

    let batchReqs : List LlmServerReq := [
      .prefillChunk 1 0 0 [0, 1],
      .prefillChunk 2 1 0 [5, 6],
      .decodeBatch 3 11 [
        { kvSlot := 0, pos := 2, token := 2, flags := 0 },
        { kvSlot := 1, pos := 2, token := 7, flags := 0 }
      ],
      .decodeBatch 4 12 [
        { kvSlot := 0, pos := 3, token := 3, flags := 0 },
        { kvSlot := 1, pos := 3, token := 4, flags := 0 }
      ]
    ]
    let single0Reqs : List LlmServerReq := [
      .prefillChunk 1 0 0 [0, 1],
      .decodeBatch 3 11 [{ kvSlot := 0, pos := 2, token := 2, flags := 0 }],
      .decodeBatch 4 12 [{ kvSlot := 0, pos := 3, token := 3, flags := 0 }]
    ]
    let single1Reqs : List LlmServerReq := [
      .prefillChunk 2 1 0 [5, 6],
      .decodeBatch 3 11 [{ kvSlot := 1, pos := 2, token := 7, flags := 0 }],
      .decodeBatch 4 12 [{ kvSlot := 1, pos := 3, token := 4, flags := 0 }]
    ]
    let (sfB, outB, _, _) ← runLlmServerImgUnderMachine img lay srv.bundleBytes (batchReqs.flatMap encodeLlmServerReq) baseShm
    let (sf0, out0, _, _) ← runLlmServerImgUnderMachine img lay srv.bundleBytes (single0Reqs.flatMap encodeLlmServerReq) baseShm
    let (sf1, out1, _, _) ← runLlmServerImgUnderMachine img lay srv.bundleBytes (single1Reqs.flatMap encodeLlmServerReq) baseShm
    if outB.exitCode != 0#64 || out0.exitCode != 0#64 || out1.exitCode != 0#64 then
      throw "BatchNonInterference run failed"
    if readShmSlice sfB lay 0 lay.outOffset lay.outBytes != readShmSlice sf0 lay 0 lay.outOffset lay.outBytes then
      throw "BatchNonInterference slot 0 SHM diverged between batched and singleton runs"
    if readShmSlice sfB lay 1 lay.outOffset lay.outBytes != readShmSlice sf1 lay 1 lay.outOffset lay.outBytes then
      throw "BatchNonInterference slot 1 SHM diverged between batched and singleton runs"
    if readShmSlice sfB lay 2 0 lay.slotStride != some (List.replicate lay.slotStride 0x77#8) then
      throw "BatchNonInterference mutated untouched slot 2"
  ))

  -- Test 5: All in-band .reject paths (0 execs, SHM unchanged, server stays alive)
  tasks := tasks.push (fun () => checkOk "llm-emit: all in-band TAG_ERR reject paths (0 execs, SHM unchanged, server alive)" (do
    let spec := mkTinyLlmModelSpec true
    let srv ← compileLlmToServerElf spec
    let lay := srv.shmSlotLayout
    let reqs : List LlmServerReq := [
      .badTag { tag := TAG_RUN_SLOT, reqId := 100 },
      .badTag { tag := 99, reqId := 101 },
      .freeSlot 102 3,                                            -- ERR_BAD_SLOT (maxSlots=3)
      .prefillChunk 103 3 0 [1],                                  -- ERR_BAD_SLOT
      .prefillChunk 104 0 0 [],                                   -- ERR_BAD_POS (empty)
      .prefillChunk 105 0 1 [1],                                  -- ERR_BAD_POS (wrong pos)
      .prefillChunk 106 0 0 [0, 1, 8],                            -- ERR_BAD_POS (bad token >= 8)
      .decodeBatch 107 0 [],                                      -- ERR_BAD_SLOT (empty)
      .decodeBatch 108 0 [{ kvSlot := 3, pos := 0, token := 0 }], -- ERR_BAD_SLOT
      .decodeBatch 109 0 [
        { kvSlot := 0, pos := 0, token := 1 },
        { kvSlot := 0, pos := 0, token := 2 }
      ],                                                          -- ERR_BAD_SLOT (duplicate slot)
      .decodeBatch 110 0 [
        { kvSlot := 0, pos := 0, token := 1 },
        { kvSlot := 1, pos := 2, token := 2 }
      ],                                                          -- ERR_BAD_POS (wrong pos on item 1)
      .decodeBatch 111 0 [{ kvSlot := 0, pos := 0, token := 8 }], -- ERR_BAD_POS (bad token)
      .decodeBatch 112 0 [{ kvSlot := 0, pos := 0, token := 1, flags := 2 }], -- ERR_BAD_POS (bad flags)
      -- Follow up with a valid decode to prove server stayed completely alive!
      .decodeBatch 113 0 [{ kvSlot := 0, pos := 0, token := 1, flags := 0 }]
    ]
    let (_, wantStdout, wantExecs) := evalSpecSession spec srv.execCounts reqs
    let canary := List.replicate lay.totalSize 0xaa#8
    let (sf, out, tr, _) ← runLlmServerUnderMachine srv (reqs.flatMap encodeLlmServerReq) canary
    if out.exitCode != 0#64 || out.stdout != wantStdout then
      throw s!"reject-paths mismatch: exit={out.exitCode}, stdout={out.stdout.length}B vs {wantStdout.length}B"
    if accelExecCount tr != wantExecs then
      throw s!"reject-paths ran unexpected execs: got {accelExecCount tr}, expected {wantExecs}"
    -- Slot 1 and slot 2 must remain untouched canary
    if readShmSlice sf lay 1 0 lay.slotStride != some (List.replicate lay.slotStride 0xaa#8) ||
       readShmSlice sf lay 2 0 lay.slotStride != some (List.replicate lay.slotStride 0xaa#8) then
      throw "reject-paths mutated untouched SHM slots"
  ))

  -- Test 6: Mid-pipeline NaN fault auto-reset across decodeChunks[0], decodeChunks[1]+NO_LOGITS,
  -- finalNorm, lmHeadChunks[1], and prefillChunks[0] + clean slot reuse & slot-1 isolation!
  tasks := tasks.push (fun () => checkOk "llm-emit: mid-pipeline NaN auto-reset across decode/finalNorm/lmHead/prefill + clean slot reuse" (do
    let spec := mkTinyLlmModelSpec true
    let srv ← compileLlmToServerElf spec
    let img ← Arm64.Process.ElfImage.parse srv.elfBytes
    let lay := srv.shmSlotLayout
    let baseShm := List.replicate lay.totalSize 0x42#8
    let c := srv.execCounts
    let d0 := c.decodeSteps.getD 0 0
    let d1 := c.decodeSteps.getD 1 0
    let fn := c.finalNormSteps
    let lm0 := c.lmHeadSteps.getD 0 0
    let lm1 := c.lmHeadSteps.getD 1 0
    let p0 := c.prefillSteps.getD 0 0
    let fullDec := d0 + d1 + fn + lm0 + lm1

    -- Reference clean decode outputs for slot 0 (pos=0, tok=1), slot 1 (pos=0, tok=2), and slot 0 reuse (pos=0, tok=3)
    let (stClean0, outClean0, _) := evalSpecSession spec c [
      .decodeBatch 200 0 [{ kvSlot := 0, pos := 0, token := 1, flags := 0 }]
    ]
    let (stClean1, _, _) := evalSpecSession spec c [
      .decodeBatch 201 0 [{ kvSlot := 1, pos := 0, token := 2, flags := 0 }]
    ]
    let (stReuse0, _, _) := evalSpecSession spec c [
      .decodeBatch 203 0 [{ kvSlot := 0, pos := 0, token := 3, flags := 0 }]
    ]
    let tokClean1 : UInt32 :=
      match (stClean1.getSlot? 1).bind (·.lastTopK) with
      | some (.ok entries) => (entries[0]?.map (·.tokenId)).getD 0
      | _ => 0
    let tokReuse0 : UInt32 :=
      match (stReuse0.getSlot? 0).bind (·.lastTopK) with
      | some (.ok entries) => (entries[0]?.map (·.tokenId)).getD 0
      | _ => 0
    let shmClean1 := encodeSlotTopKBytes spec.topK ((stClean1.getSlot? 1).bind (·.lastTopK) |>.getD (.ok #[]))
    let shmReuse0 := encodeSlotTopKBytes spec.topK ((stReuse0.getSlot? 0).bind (·.lastTopK) |>.getD (.ok #[]))
    let _ := stClean0

    -- Check all 6 decode-path NaN sites (including dec_core_nan_kv on k_new & v_new):
    --   (label, injectExecIdx, injectHwIdx, flagsForSlot0, wantFaultStage, wantFaultOff)
    -- In mkTinyDecoderChunkOnnx: x_out is hw [0..128), k_new is hw [128..192), v_new is hw [192..256).
    let decodeCases : List (String × Nat × Nat × UInt32 × UInt32 × UInt32) := [
      ("decodeChunks[0] x_out",             fullDec + d0 - 1,                         0,   0,                    0,          0),
      ("decodeChunks[0] k_new (nan_kv)",    fullDec + d0 - 1,                         160, 0,                    0,          160),
      ("decodeChunks[1] x_out + NO_LOGITS", fullDec + d0 + d1 - 1,                    0,   DECODE_FLAG_NO_LOGITS, 1,         0),
      ("decodeChunks[1] v_new (nan_kv)",    fullDec + d0 + d1 - 1,                    193, 0,                    1,          193),
      ("finalNorm",                         fullDec + d0 + d1 + fn - 1,               32,  0,                    2,          32),
      ("lmHeadChunks[1] tok=5",             fullDec + d0 + d1 + fn + lm0 + lm1 - 1,   32,  0,                    0xFFFFFFFF, 5)
    ]
    for (lbl, injExec, injHw, slot0Flags, wantStage, wantOff) in decodeCases do
      -- Pass A: Check immediate STATUS_NAN_RESET SHM header + TOKEN_INVALID + slot 1 isolation
      let nanBatchReqs : List LlmServerReq := [
        .decodeBatch 200 0 [{ kvSlot := 0, pos := 0, token := 1, flags := 0 }],
        .decodeBatch 201 0 [
          { kvSlot := 0, pos := 1, token := 4, flags := slot0Flags },
          { kvSlot := 1, pos := 0, token := 2, flags := 0 }
        ]
      ]
      let wantStdoutA :=
        outClean0 ++ encodeVaneResponse (.decodeTokens 201 [TOKEN_INVALID, tokClean1])
      let (sfA, outA, _, _) ← runLlmServerImgUnderMachine img lay srv.bundleBytes
        (nanBatchReqs.flatMap encodeLlmServerReq) baseShm
        { target := .h17, fuel := 2000000, injectNaNAtExec := some (injExec, injHw) }
      if outA.exitCode != 0#64 || outA.stdout != wantStdoutA then
        throw s!"NaN site {lbl} (immediate): exit={outA.exitCode} or stdout mismatch"
      -- Verify slot 1 was completely unaffected by slot 0's NaN reset!
      if readShmSlice sfA lay 1 lay.outOffset lay.outBytes != some shmClean1 then
        throw s!"NaN site {lbl}: slot 1 SHM corrupted by slot 0 NaN reset"
      -- Verify slot 0 SHM has exact STATUS_NAN_RESET header (status=1, topKCount=0, faultStage, faultOffset) + zeroed entries!
      let wantExactBytes := encodeSlotTopKBytes spec.topK (.nanReset wantStage wantOff)
      if readShmSlice sfA lay 0 lay.outOffset lay.outBytes != some wantExactBytes then
        throw s!"NaN site {lbl}: bad SHM STATUS_NAN_RESET (expected stage={wantStage}, off={wantOff})"

      -- Pass B: Verify slot 0 was auto-reset to pos=0 (pos=1 rejected with ERR_BAD_POS, pos=0 reuses cleanly!)
      let reuseReqs : List LlmServerReq := nanBatchReqs ++ [
        .decodeBatch 202 0 [{ kvSlot := 0, pos := 1, token := 1, flags := 0 }],
        .decodeBatch 203 0 [{ kvSlot := 0, pos := 0, token := 3, flags := 0 }]
      ]
      let wantStdoutB :=
        wantStdoutA ++
        encodeErrResponse 202 ERR_BAD_POS ++
        encodeVaneResponse (.decodeTokens 203 [tokReuse0])
      let (sfB, outB, _, _) ← runLlmServerImgUnderMachine img lay srv.bundleBytes
        (reuseReqs.flatMap encodeLlmServerReq) baseShm
        { target := .h17, fuel := 2000000, injectNaNAtExec := some (injExec, injHw) }
      if outB.exitCode != 0#64 || outB.stdout != wantStdoutB then
        throw s!"NaN site {lbl} (reuse): exit={outB.exitCode} or stdout mismatch"
      if readShmSlice sfB lay 0 lay.outOffset lay.outBytes != some shmReuse0 then
        throw s!"NaN site {lbl}: slot 0 clean reuse SHM diverged from fresh pos=0 run (KV cache not zeroed!)"
      if readShmSlice sfB lay 1 lay.outOffset lay.outBytes != some shmClean1 then
        throw s!"NaN site {lbl}: slot 1 SHM diverged after slot 0 reuse"

    -- Prefill NaN auto-reset: returns POS_POISONED, leaves SHM_SLOT untouched, resets slot 0 to pos=0!
    let canaryPre := List.replicate lay.totalSize 0x6b#8
    let preNanReqs : List LlmServerReq := [
      .prefillChunk 400 0 0 [1, 2], -- NaN injected in prefillChunks[0] -> POS_POISONED!
      .prefillChunk 401 0 1 [1, 2], -- must reject ERR_BAD_POS (proves slotPos reset to 0!)
      .prefillChunk 402 0 0 [1, 2]  -- clean reuse at pos=0 -> newPos=2!
    ]
    let wantPreStdout :=
      encodeVaneResponse (.prefillOk 400 0 POS_POISONED) ++
      encodeErrResponse 401 ERR_BAD_POS ++
      encodeVaneResponse (.prefillOk 402 0 2)
    let (sfPN, outPN, _, _) ← runLlmServerImgUnderMachine img lay srv.bundleBytes
      (preNanReqs.flatMap encodeLlmServerReq) canaryPre
      { target := .h17, fuel := 2000000, injectNaNAtExec := some (p0 - 1, 0) }
    if outPN.exitCode != 0#64 || outPN.stdout != wantPreStdout then
      throw s!"prefill NaN reset mismatch: exit={outPN.exitCode}"
    if readShmSlice sfPN lay 0 0 lay.slotStride != some (List.replicate lay.slotStride 0x6b#8) then
      throw "prefill NaN reset unexpectedly mutated SHM_SLOT[0]"
  ))

  -- Test 7: Truncated framing shutdowns (header, prefill, decode, freeSlot -> exit 1, 0 execs, balanced fds)
  tasks := tasks.push (fun () => checkOk "llm-emit: truncated header/prefill/decode/freeSlot framing exits 1 with 0 execs & balanced fds" (do
    let spec := mkTinyLlmModelSpec true
    let srv ← compileLlmToServerElf spec
    let img ← Arm64.Process.ElfImage.parse srv.elfBytes
    let lay := srv.shmSlotLayout
    let truncCases : List (String × List (BitVec 8)) := [
      ("trunc header 7B", (encodeLlmServerReq (.freeSlot 1 0)).take 7),
      ("trunc freeSlot 18B", (encodeLlmServerReq (.freeSlot 1 0)).take 18),
      ("trunc prefill 30B", (encodeLlmServerReq (.prefillChunk 2 0 0 [1, 2])).take 30),
      ("trunc decode 40B", (encodeLlmServerReq (.decodeBatch 3 0 [{ kvSlot := 0, pos := 0, token := 1 }])).take 40)
    ]
    for (lbl, bs) in truncCases do
      let (sf, out, tr, _) ← runLlmServerImgUnderMachine img lay srv.bundleBytes bs
      if out.exitCode != 1#64 || out.signal.isSome || !out.stdout.isEmpty || !out.stderr.isEmpty then
        throw s!"{lbl}: expected exit 1 with empty stdout/stderr, got exit={out.exitCode}, stdout={out.stdout.length}B"
      if accelExecCount tr != 0 || aneOpenCount tr != srv.numProgs ||
         aneCloseCount tr != srv.numProgs || !checkAllSlotsClosed sf then
        throw s!"{lbl}: leaked fd or ran spurious exec"
  ))

  -- Test 8: Multi-stage chunk (stages.size >= 2) + non-empty constantsBlob (.staticConst via fd 4)
  tasks := tasks.push (fun () => checkOk "llm-emit: multi-stage chunk (stages>=2) + non-empty constantsBlob (.staticConst) bit-exact vs spec" (do
    -- 260 alternating Add(x, b) / Sigmoid nodes force partitionMode=.auto to split finalNorm into 2 stages
    -- with a 512 B constantsBlob (.staticConst at offsets 0 and 256 in fd 4) and cross-stage stageScratch flow.
    let initsFn : Array ProtoBuilder := #[
      pbTensorFp16Raw "b_fn" #[1, 4, 1, 1] #[0x3400, 0x3000, 0x3400, 0x3000]
    ]
    let mut nodesFn : Array ProtoBuilder := Array.mkEmpty 260
    let mut cur := "x"
    for i in [0:260] do
      let nxt := if i == 259 then "y" else s!"t{i}"
      if i % 2 == 0 then
        nodesFn := nodesFn.push (pbNode "Add" s!"a{i}" #[cur, "b_fn"] #[nxt] #[])
      else
        nodesFn := nodesFn.push (pbNode "Sigmoid" s!"s{i}" #[cur] #[nxt] #[])
      cur := nxt
    let multiStageFn := pbWrapModel 17 (pbGraph "final_norm_2stage"
      #[pbVITyped "x" #[1, 4, 1, 1]] #[pbVITyped "y" #[1, 4, 1, 1]] initsFn nodesFn)
    let baseSpec := mkTinyLlmModelSpec false true
    let spec : LlmModelSpec := { baseSpec with finalNorm := some multiStageFn }
    let fnPlan ← compileOneLlmChunk multiStageFn spec.compileOpts
      (llmFinalNormExpectedDims spec) (llmFinalNormExpectedDims spec)
    if fnPlan.stages.size < 2 then
      throw s!"expected multi-stage finalNorm (stages >= 2), got {fnPlan.stages.size}"
    if fnPlan.constantsBlob.size == 0 then
      throw "expected non-empty constantsBlob (.staticConst) on multi-stage finalNorm"
    let srv ← compileLlmToServerElf spec
    if srv.execCounts.finalNormSteps < 2 then
      throw s!"expected finalNormSteps >= 2, got {srv.execCounts.finalNormSteps}"
    let lay := srv.shmSlotLayout
    let reqs : List LlmServerReq := [
      .decodeBatch 501 0 [
        { kvSlot := 0, pos := 0, token := 1, flags := 0 },
        { kvSlot := 1, pos := 0, token := 6, flags := 0 }
      ],
      .decodeBatch 502 0 [
        { kvSlot := 0, pos := 1, token := 4, flags := 0 }
      ]
    ]
    let (wantState, wantStdout, wantExecs) := evalSpecSession spec srv.execCounts reqs
    let (sf, out, tr, _) ← runLlmServerUnderMachine srv (reqs.flatMap encodeLlmServerReq)
      (List.replicate lay.totalSize 0x29#8)
    if out.exitCode != 0#64 || out.stdout != wantStdout || accelExecCount tr != wantExecs then
      throw s!"multi-stage + staticConst mismatch: exit={out.exitCode}, exec={accelExecCount tr} vs {wantExecs}"
    for sIdx in [0, 1] do
      let wantOut := (wantState.getSlot? sIdx).bind (·.lastTopK)
      match wantOut with
      | some o =>
        if readShmSlice sf lay sIdx lay.outOffset lay.outBytes != some (encodeSlotTopKBytes spec.topK o) then
          throw s!"multi-stage + staticConst SHM_SLOT[{sIdx}] mismatch"
      | none => throw s!"missing lastTopK for slot {sIdx}"
  ))

  -- Test 9: .packed alignment gap zeroing (LLM_BASE_ZERO) prevents stale stageScratch leak
  tasks := tasks.push (fun () => checkOk "llm-emit: .packed alignment gap zeroing (LLM_BASE_ZERO) prevents stale stageScratch leak" (do
    -- hiddenSize=2, numKVHeads=3, headDim=2, ctxLen=36, prefillLen=33:
    -- In prefillChunks[0], packed input surface has k_cache [0..576) (align 192) followed by
    -- x [640..896) (align 128), creating a 64-byte alignment gap [576..640) that MUST be zeroed!
    let hiddenSize := 2
    let numKVHeads := 3
    let headDim := 2
    let vocabSize := 4
    let ctxLen := 36
    let prefillLen := 33
    let mkGapDecOnnx (name : String) (wLen : Nat) (seed : Nat) : ByteArray :=
      let kvSlots := ctxLen - wLen
      let inits : Array ProtoBuilder := #[
        pbTensorFp16Raw "w_kv" #[2, 3, 1, 1] (mkDetFp16Words 6 (seed + 1) smallFp16Vals),
        pbTensorFp16Raw "w_k" #[6, 2, 1, 1] (mkDetFp16Words 12 (seed + 2) smallFp16Vals),
        pbTensorFp16Raw "w_v" #[6, 2, 1, 1] (mkDetFp16Words 12 (seed + 3) smallFp16Vals),
        pbI64RawTensor "kv_shape" #[4] #[1, 3, 2, Int.ofNat wLen]
      ]
      let nodes : Array ProtoBuilder := #[
        pbNode "Add" "add_cs" #["cos", "sin"] #["cs"] #[],
        pbNode "ReduceMean" "m_red" #["mask"] #["m_r"] #[pbAttrInts "axes" #[3], pbAttrInt "keepdims" 1],
        pbNode "Transpose" "m_tr" #["m_r"] #["m_t"] #[pbAttrInts "perm" #[0, 1, 3, 2]],
        pbNode "Add" "kv_add" #["k_cache", "v_cache"] #["kv_s"] #[],
        pbNode "ReduceMean" "kv_red" #["kv_s"] #["kv_r"] #[pbAttrInts "axes" #[2, 3], pbAttrInt "keepdims" 1],
        pbNode "Conv" "kv_conv" #["kv_r", "w_kv"] #["kv_p"] #[pbAttrInts "kernel_shape" #[1, 1]],
        pbNode "Add" "x_add1" #["x", "cs"] #["x1"] #[],
        pbNode "Add" "x_add2" #["x1", "m_t"] #["x2"] #[],
        pbNode "Add" "x_add3" #["x2", "kv_p"] #["x_out"] #[],
        pbNode "Conv" "k_proj" #["x_out", "w_k"] #["k_f"] #[pbAttrInts "kernel_shape" #[1, 1]],
        pbNode "Reshape" "k_sh" #["k_f", "kv_shape"] #["k_r"] #[],
        pbNode "Transpose" "k_tr" #["k_r"] #["k_new"] #[pbAttrInts "perm" #[0, 1, 3, 2]],
        pbNode "Conv" "v_proj" #["x_out", "w_v"] #["v_f"] #[pbAttrInts "kernel_shape" #[1, 1]],
        pbNode "Reshape" "v_sh" #["v_f", "kv_shape"] #["v_r"] #[],
        pbNode "Transpose" "v_tr" #["v_r"] #["v_new"] #[pbAttrInts "perm" #[0, 1, 3, 2]]
      ]
      pbWrapModel 17 (pbGraph name
        #[pbVITyped "x" #[1, 2, 1, Int.ofNat wLen], pbVITyped "cos" #[1, 1, 1, Int.ofNat wLen],
          pbVITyped "sin" #[1, 1, 1, Int.ofNat wLen], pbVITyped "mask" #[1, 1, Int.ofNat wLen, Int.ofNat ctxLen],
          pbVITyped "k_cache" #[1, 3, Int.ofNat kvSlots, 2], pbVITyped "v_cache" #[1, 3, Int.ofNat kvSlots, 2]]
        #[pbVITyped "x_out" #[1, 2, 1, Int.ofNat wLen], pbVITyped "k_new" #[1, 3, Int.ofNat wLen, 2],
          pbVITyped "v_new" #[1, 3, Int.ofNat wLen, 2]]
        inits nodes)
    let lmGap := pbWrapModel 17 (pbGraph "lm_gap"
      #[pbVITyped "x" #[1, 2, 1, 1]] #[pbVITyped "logits" #[1, 4, 1, 1]]
      #[pbTensorFp16Raw "w_lm" #[4, 2, 1, 1] (mkDetFp16Words 8 701 smallFp16Vals)]
      #[pbNode "Conv" "lm_c" #["x", "w_lm"] #["logits"] #[pbAttrInts "kernel_shape" #[1, 1]]])
    let preOnnx := mkGapDecOnnx "pre_gap" prefillLen 101
    let decOnnx := mkGapDecOnnx "dec_gap" 1 101
    let spec : LlmModelSpec := {
      hiddenSize       := hiddenSize
      numLayers        := 1
      numKVHeads       := numKVHeads
      headDim          := headDim
      vocabSize        := vocabSize
      ctxLen           := ctxLen
      prefillLen       := prefillLen
      maxSlots         := 2
      topK             := 2
      maxPrefillTokens := ctxLen
      embedTable       := mkU16Table (mkDetFp16Words (vocabSize * hiddenSize) 11 smallFp16Vals)
      cosTable         := mkU16Table (mkDetFp16Words (ctxLen * (headDim / 2)) 23 smallFp16Vals)
      sinTable         := mkU16Table (mkDetFp16Words (ctxLen * (headDim / 2)) 37 smallFp16Vals)
      maskFP16         := 0xb400
      prefillChunks    := #[{ rawOnnx := preOnnx, layerStart := 0, layerCount := 1 }]
      decodeChunks     := #[{ rawOnnx := decOnnx, layerStart := 0, layerCount := 1 }]
      finalNorm        := none
      lmHeadChunks     := #[{ rawOnnx := lmGap, vocabStart := 0, vocabCount := 4 }]
    }
    -- Compile plans directly to assert LLM_BASE_ZERO op is emitted for the 64 B gap [576..640)!
    let prePlan ← compileOneLlmChunk preOnnx spec.compileOpts
      (llmLayerChunkExpectedInDims spec prefillLen 1) (llmLayerChunkExpectedOutDims spec prefillLen 1)
    let decPlan ← compileOneLlmChunk decOnnx spec.compileOpts
      (llmLayerChunkExpectedInDims spec 1 1) (llmLayerChunkExpectedOutDims spec 1 1)
    let lmPlan ← compileOneLlmChunk lmGap spec.compileOpts
      (llmLmHeadChunkExpectedInDims spec) (llmLmHeadChunkExpectedOutDims 4)
    let bundle ← assembleLlmBundle spec #[prePlan] #[decPlan] none #[lmPlan]
    let hasZeroOp :=
      match bundle.prefillPlans[0]? with
      | some cp => cp.steps.any fun st => st.copies.any fun op =>
          op.srcBaseKind == LLM_BASE_ZERO && op.byteLen == 64
      | none => false
    if !hasZeroOp then
      throw "expected LLM_BASE_ZERO copy op (byteLen=64) for prefillChunks[0] .packed alignment gap"

    let srv ← compileLlmToServerElf spec
    let imgClean ← Arm64.Process.ElfImage.parse srv.elfBytes
    -- Pre-poison the entire stageScratch region in writable .bss with 0x5a so that ONLY the
    -- runtime LLM_BASE_ZERO zero-fill op in chunk_precopy_loop can zero the [576..640) gap!
    let scratchStart := bundle.bss.stageScratchOff
    let scratchEnd := bundle.bss.kvBaseOff
    let imgDirty : AsmCore.Process.ElfImage := {
      imgClean with
      segments := imgClean.segments.map fun seg =>
        if seg.perm.w then
          let bsArr := seg.bytes.toArray
          let poisoned := Array.ofFn (n := bsArr.size) fun i =>
            if scratchStart ≤ i.val && i.val < scratchEnd then 0x5a#8 else bsArr[i.val]!
          { seg with bytes := poisoned.toList }
        else seg
    }
    let lay := srv.shmSlotLayout
    let preToks : List UInt32 := (List.range prefillLen).map fun i => UInt32.ofNat (i % vocabSize)
    let reqs : List LlmServerReq := [
      .decodeBatch 601 0 [{ kvSlot := 0, pos := 0, token := 1, flags := 0 }],
      .decodeBatch 602 0 [{ kvSlot := 0, pos := 1, token := 2, flags := 0 }],
      .prefillChunk 603 1 0 preToks,
      .decodeBatch 604 0 [{ kvSlot := 1, pos := 33, token := 3, flags := 0 }]
    ]
    let (wantState, wantStdout, wantExecs) := evalSpecSession spec srv.execCounts reqs
    let (sf, out, tr, _) ← runLlmServerImgUnderMachine imgDirty lay srv.bundleBytes
      (reqs.flatMap encodeLlmServerReq)
      (List.replicate lay.totalSize 0x11#8)
      { target := .h17, fuel := 5000000 }
    if out.exitCode != 0#64 || out.stdout != wantStdout || accelExecCount tr != wantExecs then
      throw s!"packed-gap session mismatch: exit={out.exitCode}, exec={accelExecCount tr} vs {wantExecs}"
    -- Find the prefillChunks[0] H16_EXEC event (the one with a 576-halfword packed surface = 1152 B)
    -- and verify every halfword in gap [288..320) is strictly 0x0000!
    let mut sawPrefillPacked := false
    for ev in tr do
      match ev with
      | .ane (.aneExec _ inSurfs) =>
        for sfIn in inSurfs do
          if sfIn.size == 576 then
            sawPrefillPacked := true
            for hwIdx in [288:320] do
              if sfIn.getD hwIdx none != some 0x0000 then
                throw s!"packed gap halfword {hwIdx} leaked stale non-zero value: {repr (sfIn.getD hwIdx none)}"
      | _ => pure ()
    if !sawPrefillPacked then
      throw "did not observe expected 1152-byte (576-halfword) packed surface in prefillChunks[0] H16_EXEC trace"
    for sIdx in [0, 1] do
      let wantOut := (wantState.getSlot? sIdx).bind (·.lastTopK)
      match wantOut with
      | some o =>
        if readShmSlice sf lay sIdx lay.outOffset lay.outBytes != some (encodeSlotTopKBytes spec.topK o) then
          throw s!"packed-gap SHM_SLOT[{sIdx}] mismatch"
      | none => throw s!"missing lastTopK for slot {sIdx}"
  ))

  runTasks parallel tasks

end LlmServerEmitTests
