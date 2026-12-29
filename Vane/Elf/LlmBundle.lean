module

public import Vane.Spec.LlmServer
import Vane.Elf.Common
import Vane.Frontend.Lower

public section

/-!
# Streaming LLM Chunk Compiler & Sealed 16 KiB-Padded `fd 4` Bundle (`Vane.Elf.LlmBundle`)

Pure Lean 4 stdlib (zero `Lean.Loop.forIn` / `while`, zero `partial`/`unsafe`, zero `Float`)
streaming compiler and deterministic bundle/memory planner for persistent multi-slot LLM
`VaneServer` executables (`Vane.Spec.LlmServer`):

1. **`CompiledChunkPlan` (private constructor)**: lean projection of a semantically verified
   `VerifiedUnifiedChain` retaining only HWX bytes, the 4 ABI v3 sections, `constantsBlob`,
   surface spans, and stage wiring, immediately discarding heavy `AneProgram`/`MachineProgram`
   ASTs so peak compilation memory stays bounded.
2. **`compileOneLlmChunk`**: compiles one ONNX chunk with `Vane.Frontend.Lower.compileOnnxBytes`
   (strictly `target := .h17`, `partitionMode := .auto`, rejecting `spatial_tile`) and validates
   exact input/output surface counts, 4D shapes, and 64-byte-aligned byte spans.
3. **`assembleLlmBundle`**: validates every `LlmModelSpec.Valid` invariant (including compile-time
   FP16 non-NaN and `neNorm` checks on `embedTable`, `cosTable`, `sinTable`, and `maskFP16`),
   packs all host tables, stage HWX blobs, sections, and static constants into a deterministic
   16 KiB-padded `bundleBytes` (`fd 4`), and computes exact `.bss` / `SHM_SLOT` / stage execution
   plans for `Vane.Elf.LlmServerEmit`.
-/

namespace Vane.Elf

open Vane.Hwx
open Vane.Sections
open Vane.Backend.Partition
open Vane.VerifyChain
open Vane.VerifiedHwx
open Vane.UnifiedChain
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Drivers.AneH17

-- ============================================================================
-- 1. Lean Sealed Chunk Projection (`CompiledStagePlan`, `CompiledChunkPlan`)
-- ============================================================================

/-- Minimal per-stage compilation projection extracted from a `VerifiedUnifiedChain`. -/
structure CompiledStagePlan where
  hwxBytes     : ByteArray
  genBytes     : ByteArray
  opBytes      : ByteArray
  procBytes    : ByteArray
  tpropBytes   : ByteArray
  /-- Physical HWX surfaces in exact order: `(isOutput, spanBytes)` (`2..4` surfaces, 1 output). -/
  surfaces     : Array (Bool × Nat)
  /-- Logical input references matching physical `.input` surfaces in order. -/
  inputRefs    : Array StageInputRef
  /-- Logical stage outputs: `(relOffBytes, byteSize)` inside the stage's physical output surface. -/
  outputSlices : Array (Nat × Nat)
  outSpanBytes : Nat
  deriving BEq, Inhabited

/-- Unsealed minimal-RAM projection of one compiled DAG `VerifiedUnifiedChain` for an LLM chunk,
    produced exclusively by `compileOneLlmChunkRaw`. Callers outside `Vane.Elf.LlmBundle` must hold
    a sealed `CompiledChunkPlan` carrying the erased `provenance` witness. -/
structure CompiledChunkPlanData where
  stages        : Array CompiledStagePlan
  constantsBlob : ByteArray
  inputDims     : Array (Nat × Nat × Nat)
  inputBytes    : Array Nat
  outputDims    : Array (Nat × Nat × Nat)
  /-- `(stageIdx, outputIdx, relOffBytes, byteSize)` for each logical graph output. -/
  outputRefs    : Array (Nat × Nat × Nat × Nat)
  reqNonNaN     : Bool
  reqNeNorm     : Bool
  deriving BEq, Inhabited

-- ============================================================================
-- 2. Expected Chunk Surface Dimensions (Matching `Vane.Spec.LlmServer`)
-- ============================================================================

private def replicatePairsAux {α : Type} (a b : α) : Nat → List α → List α
  | 0, acc => acc.reverse
  | n + 1, acc => replicatePairsAux a b n (b :: a :: acc)

/-- Expected input `(c, h, w)` dimensions for one decoder chunk (`wLen = 1` decode,
    `wLen = spec.prefillLen` prefill). -/
def llmLayerChunkExpectedInDims (spec : LlmModelSpec) (wLen layerCount : Nat) :
    Array (Nat × Nat × Nat) :=
  let kvDim : Nat × Nat × Nat := (spec.numKVHeads, spec.ctxLen - wLen, spec.headDim)
  let base : List (Nat × Nat × Nat) := [
    (spec.hiddenSize, 1, wLen),
    (1, spec.headDim / 2, wLen),
    (1, spec.headDim / 2, wLen),
    (1, wLen, spec.ctxLen)
  ]
  (base ++ replicatePairsAux kvDim kvDim layerCount []).toArray

/-- Expected output `(c, h, w)` dimensions for one decoder chunk (`wLen = 1` decode,
    `wLen = spec.prefillLen` prefill). -/
def llmLayerChunkExpectedOutDims (spec : LlmModelSpec) (wLen layerCount : Nat) :
    Array (Nat × Nat × Nat) :=
  let kvNewDim : Nat × Nat × Nat := (spec.numKVHeads, wLen, spec.headDim)
  ((spec.hiddenSize, 1, wLen) :: replicatePairsAux kvNewDim kvNewDim layerCount []).toArray

/-- Expected single-surface `(c, h, w)` dimension for `finalNorm`. -/
def llmFinalNormExpectedDims (spec : LlmModelSpec) : Array (Nat × Nat × Nat) :=
  #[(spec.hiddenSize, 1, 1)]

/-- Expected input `(c, h, w)` dimension for one `lmHead` chunk. -/
def llmLmHeadChunkExpectedInDims (spec : LlmModelSpec) : Array (Nat × Nat × Nat) :=
  #[(spec.hiddenSize, 1, 1)]

/-- Expected output `(c, h, w)` dimension for one `lmHead` chunk covering `vocabCount` tokens. -/
def llmLmHeadChunkExpectedOutDims (vocabCount : Nat) : Array (Nat × Nat × Nat) :=
  #[(vocabCount, 1, 1)]

-- ============================================================================
-- 3. Streaming Chunk Compilation & Dimension Validation
-- ============================================================================

private def checkExpectedDimsAux (kind : String)
    (actual : List (Nat × Nat × Nat)) (expected : List (Nat × Nat × Nat)) (idx : Nat) :
    Except String Unit :=
  match actual, expected with
  | [], [] => .ok ()
  | a :: ar, e :: er =>
    if a != e then
      .error s!"llm-bundle: {kind}[{idx}] shape {a} != expected {e}"
    else
      checkExpectedDimsAux kind ar er (idx + 1)
  | _, _ =>
    .error s!"llm-bundle: {kind} count mismatch"

private def collectInputMetaAux (inputs : List ChainInputInfo) (idx : Nat)
    (accDims : List (Nat × Nat × Nat)) (accBytes : List Nat) :
    Except String (Array (Nat × Nat × Nat) × Array Nat) :=
  match inputs with
  | [] => .ok (accDims.reverse.toArray, accBytes.reverse.toArray)
  | inp :: rest =>
    let sh := inp.shape
    let wantBytes := llmSurfSpan sh.c sh.h sh.w
    if sh.n != 1 then
      .error s!"llm-bundle: graph input[{idx}] '{inp.name}' has batch n={sh.n} (expected 1)"
    else if inp.bytes == 0 || inp.bytes % 64 != 0 || inp.bytes != wantBytes then
      .error s!"llm-bundle: graph input[{idx}] '{inp.name}' bytes {inp.bytes} != expected span {wantBytes}"
    else
      collectInputMetaAux rest (idx + 1) ((sh.c, sh.h, sh.w) :: accDims) (inp.bytes :: accBytes)

private def collectStageOutputSlicesAux (outs : Array StageOutputInfo) (idx : Nat) (outSpan : Nat)
    (acc : List (Nat × Nat)) : Except String (Array (Nat × Nat)) :=
  if h : idx < outs.size then
    let outInfo := outs[idx]'h
    let relOff := stagePackedOutOffset outs idx
    let sz := alignedSurfaceBytes4D outInfo.shape
    if relOff % 64 != 0 || sz == 0 || sz % 64 != 0 || relOff + sz > outSpan then
      .error s!"llm-bundle: stage output[{idx}] slice [{relOff}, {relOff + sz}) out of bounds ({outSpan})"
    else
      collectStageOutputSlicesAux outs (idx + 1) outSpan ((relOff, sz) :: acc)
  else
    .ok acc.reverse.toArray
termination_by outs.size - idx

private def projectStagesAux (stages : Array CompiledStage) (stageHwx : Array VerifiedHwx)
    (idx : Nat) (acc : List CompiledStagePlan) : Except String (Array CompiledStagePlan) :=
  if h : idx < stageHwx.size then
    match stages[idx]? with
    | none => .error s!"llm-bundle: stage index {idx} out of range"
    | some st =>
      let vh := stageHwx[idx]'h
      let info := vh.info
      if info.surfaces.size < 2 || info.surfaces.size > 4 then
        .error s!"llm-bundle: stage_{idx} has {info.surfaces.size} HWX surfaces (supported: 2..4)"
      else if vh.hwx.isEmpty || vh.hwx.size > maxFileSize then
        .error s!"llm-bundle: stage_{idx} HWX size {vh.hwx.size} out of bounds"
      else do
        checkSectionValid "generic" vh.sections.generic
        checkSectionValid "operation" vh.sections.operation
        checkSectionValid "procedure" vh.sections.procedure
        checkSectionValid "textProperties" vh.sections.textProperties
        let outSpan ← findSingleOutSpan info.surfaces.toList none
        if outSpan == 0 || outSpan % 64 != 0 then
          .error s!"llm-bundle: stage_{idx} output span {outSpan} invalid"
        else do
          let outSlices ← collectStageOutputSlicesAux st.outputs 0 outSpan []
          let surfs := info.surfaces.map fun sf => (sf.direction == .output, sf.span.toNat)
          let plan : CompiledStagePlan := {
            hwxBytes     := vh.hwx
            genBytes     := vh.sections.generic
            opBytes      := vh.sections.operation
            procBytes    := vh.sections.procedure
            tpropBytes   := vh.sections.textProperties
            surfaces     := surfs
            inputRefs    := st.inputRefs
            outputSlices := outSlices
            outSpanBytes := outSpan
          }
          projectStagesAux stages stageHwx (idx + 1) (plan :: acc)
  else
    .ok acc.reverse.toArray
termination_by stageHwx.size - idx

private def collectOutputRefsAux (stages : Array CompiledStage) (stagePlans : Array CompiledStagePlan)
    (outs : List ChainOutputRef) (idx : Nat)
    (accDims : List (Nat × Nat × Nat)) (accRefs : List (Nat × Nat × Nat × Nat)) :
    Except String (Array (Nat × Nat × Nat) × Array (Nat × Nat × Nat × Nat)) :=
  match outs with
  | [] => .ok (accDims.reverse.toArray, accRefs.reverse.toArray)
  | o :: rest =>
    match stages[o.stageIdx]?, stagePlans[o.stageIdx]? with
    | some st, some sp =>
      match st.outputs[o.outputIdx]?, sp.outputSlices[o.outputIdx]? with
      | some outInfo, some (relOff, sz) =>
        let sh := outInfo.shape
        let wantBytes := llmSurfSpan sh.c sh.h sh.w
        if sh.n != 1 then
          .error s!"llm-bundle: graph output[{idx}] '{o.name}' has batch n={sh.n} (expected 1)"
        else if sz != wantBytes then
          .error s!"llm-bundle: graph output[{idx}] '{o.name}' bytes {sz} != expected span {wantBytes}"
        else
          collectOutputRefsAux stages stagePlans rest (idx + 1)
            ((sh.c, sh.h, sh.w) :: accDims)
            ((o.stageIdx, o.outputIdx, relOff, sz) :: accRefs)
      | _, _ => .error s!"llm-bundle: graph output[{idx}] '{o.name}' outputIdx {o.outputIdx} out of range"
    | _, _ => .error s!"llm-bundle: graph output[{idx}] '{o.name}' stageIdx {o.stageIdx} out of range"

/-- Pure chunk compilation core: compiles `rawOnnx` under `opts` (strictly targeting `.h17` with
    `spatialTileMode = .off`, rejecting `spatial_tile`) and projects the verified DAG chain into
    `CompiledChunkPlanData`. -/
def compileOneLlmChunkRaw (rawOnnx : ByteArray) (opts : CompileOnnxOpts) :
    Except String CompiledChunkPlanData := do
  if opts.target != .h17 then
    .error s!"llm-bundle: LLM servers require target h17 (got {opts.target.name})"
  else if opts.spatialTileMode != .off then
    .error "llm-bundle: spatial_tile is unsupported for persistent LLM servers"
  else do
    let chain ← compileOnnxBytes rawOnnx opts
    match chain.kind with
    | .spatialTile _ =>
      .error "llm-bundle: spatial_tile chain is unsupported for persistent LLM servers"
    | .dag vc =>
      let part := vc.part
      if chain.stageHwx.isEmpty then
        .error "llm-bundle: compiled chunk has 0 stages"
      else if part.stages.size != chain.stageHwx.size then
        .error s!"llm-bundle: stage count mismatch ({part.stages.size} != {chain.stageHwx.size})"
      else do
        let (inDims, inBytes) ← collectInputMetaAux part.inputs.toList 0 [] []
        let stagePlans ← projectStagesAux part.stages chain.stageHwx 0 []
        let (outDims, outRefs) ← collectOutputRefsAux part.stages stagePlans part.outputs.toList 0 [] []
        .ok {
          stages        := stagePlans
          constantsBlob := part.constantsBlob
          inputDims     := inDims
          inputBytes    := inBytes
          outputDims    := outDims
          outputRefs    := outRefs
          reqNonNaN     := unifiedChainRequiresNonNaNInputs chain
          reqNeNorm     := unifiedChainRequiresNeNormInputs chain
        }

/-- Sealed minimal-RAM projection of one compiled DAG `VerifiedUnifiedChain` for an LLM chunk.
    Its `mk` constructor is private and carries an erased `Prop` provenance witness (0 runtime
    bytes) locking every field to `compileOneLlmChunkRaw rawOnnx compileOpts`. Storing `rawOnnx`
    adds zero extra heap allocation because `LlmModelSpec` retains the identical `ByteArray` RC
    pointer. -/
structure CompiledChunkPlan where
  private mk ::
  rawOnnx       : ByteArray
  compileOpts   : CompileOnnxOpts
  stages        : Array CompiledStagePlan
  constantsBlob : ByteArray
  inputDims     : Array (Nat × Nat × Nat)
  inputBytes    : Array Nat
  outputDims    : Array (Nat × Nat × Nat)
  /-- `(stageIdx, outputIdx, relOffBytes, byteSize)` for each logical graph output. -/
  outputRefs    : Array (Nat × Nat × Nat × Nat)
  reqNonNaN     : Bool
  reqNeNorm     : Bool
  provenance    :
    compileOneLlmChunkRaw rawOnnx compileOpts = .ok {
      stages        := stages
      constantsBlob := constantsBlob
      inputDims     := inputDims
      inputBytes    := inputBytes
      outputDims    := outputDims
      outputRefs    := outputRefs
      reqNonNaN     := reqNonNaN
      reqNeNorm     := reqNeNorm
    }

/-- Compile one ONNX LLM chunk strictly targeting `.h17` with `partitionMode := .auto` (rejecting
    `spatial_tile`), validate exact input/output surface counts and `(c, h, w)` dimensions, and
    immediately project into a sealed low-RAM `CompiledChunkPlan`. -/
def compileOneLlmChunk (rawOnnx : ByteArray) (opts : CompileOnnxOpts)
    (expectedInDims expectedOutDims : Array (Nat × Nat × Nat)) :
    Except String CompiledChunkPlan :=
  match hRaw : compileOneLlmChunkRaw rawOnnx opts with
  | .error e => .error e
  | .ok d =>
    if d.inputDims.size != expectedInDims.size then
      .error s!"llm-bundle: chunk input count {d.inputDims.size} != expected {expectedInDims.size}"
    else
      match checkExpectedDimsAux "input" d.inputDims.toList expectedInDims.toList 0 with
      | .error e => .error e
      | .ok () =>
        if d.outputDims.size != expectedOutDims.size then
          .error s!"llm-bundle: chunk output count {d.outputDims.size} != expected {expectedOutDims.size}"
        else
          match checkExpectedDimsAux "output" d.outputDims.toList expectedOutDims.toList 0 with
          | .error e => .error e
          | .ok () =>
            .ok (CompiledChunkPlan.mk
              rawOnnx opts
              d.stages d.constantsBlob d.inputDims d.inputBytes d.outputDims d.outputRefs
              d.reqNonNaN d.reqNeNorm hRaw)

-- ============================================================================
-- 4. Spec Validation, `fd 4` Bundle Packing, & `.bss` / Stage Execution Plans
-- ============================================================================

/-- Computable validation matching every conjunct of `Vane.Spec.LlmModelSpec.Valid`. -/
def validateLlmModelSpec (spec : LlmModelSpec) : Except String Unit := do
  if spec.hiddenSize == 0 then
    .error "llm-bundle: hiddenSize must be > 0"
  else if spec.numLayers == 0 then
    .error "llm-bundle: numLayers must be > 0"
  else if spec.numKVHeads == 0 then
    .error "llm-bundle: numKVHeads must be > 0"
  else if spec.headDim == 0 || spec.headDim % 2 != 0 then
    .error s!"llm-bundle: headDim ({spec.headDim}) must be a positive even integer"
  else if spec.vocabSize == 0 || spec.vocabSize >= TOKEN_INVALID.toNat then
    .error s!"llm-bundle: vocabSize ({spec.vocabSize}) out of range"
  else if spec.ctxLen < 2 || spec.ctxLen >= POS_POISONED.toNat then
    .error s!"llm-bundle: ctxLen ({spec.ctxLen}) must satisfy 2 <= ctxLen < POS_POISONED"
  else if spec.maxSlots < 2 || spec.maxSlots >= TOKEN_INVALID.toNat then
    .error s!"llm-bundle: maxSlots ({spec.maxSlots}) must satisfy 2 <= maxSlots < TOKEN_INVALID"
  else if spec.topK == 0 || spec.topK > spec.vocabSize then
    .error s!"llm-bundle: topK ({spec.topK}) must satisfy 1 <= topK <= vocabSize ({spec.vocabSize})"
  else if spec.maxPrefillTokens == 0 || spec.maxPrefillTokens > spec.ctxLen then
    .error s!"llm-bundle: maxPrefillTokens ({spec.maxPrefillTokens}) must satisfy 1 <= maxPrefillTokens <= ctxLen ({spec.ctxLen})"
  else if spec.prefillChunks.isEmpty && spec.prefillLen != 0 then
    .error s!"llm-bundle: prefillLen ({spec.prefillLen}) must be 0 when prefillChunks is empty"
  else if !spec.prefillChunks.isEmpty &&
      (spec.prefillLen <= 1 || spec.prefillLen >= spec.ctxLen ||
       spec.prefillLen > spec.maxPrefillTokens ||
       !layerChunksContiguous spec.prefillChunks.toList 0 spec.numLayers) then
    .error "llm-bundle: invalid prefillLen or non-contiguous prefillChunks"
  else if spec.decodeChunks.isEmpty || !layerChunksContiguous spec.decodeChunks.toList 0 spec.numLayers then
    .error "llm-bundle: decodeChunks must be non-empty and cover 0..numLayers-1 contiguously"
  else if spec.lmHeadChunks.isEmpty || !lmHeadChunksContiguous spec.lmHeadChunks.toList 0 spec.vocabSize then
    .error "llm-bundle: lmHeadChunks must be non-empty and cover 0..vocabSize-1 contiguously"
  else if spec.embedTable.size != spec.vocabSize * spec.hiddenSize * 2 then
    .error s!"llm-bundle: embedTable size {spec.embedTable.size} != {spec.vocabSize * spec.hiddenSize * 2}"
  else if spec.cosTable.size != spec.ctxLen * (spec.headDim / 2) * 2 then
    .error s!"llm-bundle: cosTable size {spec.cosTable.size} != {spec.ctxLen * (spec.headDim / 2) * 2}"
  else if spec.sinTable.size != spec.ctxLen * (spec.headDim / 2) * 2 then
    .error s!"llm-bundle: sinTable size {spec.sinTable.size} != {spec.ctxLen * (spec.headDim / 2) * 2}"
  else if !fp16TableCleanBool spec.embedTable then
    .error "llm-bundle: embedTable contains FP16 NaN or -0.0"
  else if !fp16TableCleanBool spec.cosTable then
    .error "llm-bundle: cosTable contains FP16 NaN or -0.0"
  else if !fp16TableCleanBool spec.sinTable then
    .error "llm-bundle: sinTable contains FP16 NaN or -0.0"
  else if !isCleanFp16Word spec.maskFP16 then
    .error s!"llm-bundle: maskFP16 (0x{Nat.toDigits 16 spec.maskFP16.toNat |> String.ofList}) is NaN or -0.0"
  else
    .ok ()

/-- Base-address kind for `LlmBufDesc` / `LlmCopyOp`:
    `0` = absolute `.bss` (`seg1Vaddr + offset`),
    `1` = `weightsBase + offset` (inside `fd 4`),
    `2` = `kvSlotBase + offset` (inside current slot's persistent KV block). -/
def LLM_BASE_BSS     : Nat := 0
def LLM_BASE_WEIGHTS : Nat := 1
def LLM_BASE_KVSLOT  : Nat := 2
def LLM_BASE_ZERO    : Nat := 3

/-- Relative offsets inside `fd 4` `bundleBytes` for one resident ANE stage program. -/
structure LlmProgBundleLayout where
  hwxRelOff   : Nat
  hwxSize     : Nat
  genRelOff   : Nat
  genSize     : Nat
  opRelOff    : Nat
  opSize      : Nat
  procRelOff  : Nat
  procSize    : Nat
  tpropRelOff : Nat
  tpropSize   : Nat
  deriving BEq, Inhabited

/-- Buffer descriptor resolved at runtime as `baseOf(baseKind) + offset`. -/
structure LlmBufDesc where
  baseKind : Nat
  offset   : Nat
  size     : Nat
  deriving BEq, Inhabited

/-- 8-byte-aligned copy operation (`dstBssOff` relative to `seg1Vaddr`, `src` by `srcBaseKind`). -/
structure LlmCopyOp where
  dstBssOff   : Nat
  srcBaseKind : Nat
  srcOffset   : Nat
  byteLen     : Nat
  deriving BEq, Inhabited

/-- Single stage execution step inside a compiled LLM chunk. -/
structure LlmStepPlan where
  progIdx : Nat
  bufs    : List LlmBufDesc
  copies  : List LlmCopyOp
  deriving BEq, Inhabited

/-- Complete runtime execution descriptor for one compiled LLM chunk. -/
structure LlmChunkExecPlan where
  steps      : List LlmStepPlan
  outCopies  : List LlmCopyOp
  xOutBssOff : Nat
  startIdx   : Nat
  count      : Nat
  deriving BEq, Inhabited

/-- Complete `.bss` virtual layout (all offsets relative to `seg1Vaddr`). -/
structure LlmBssLayout where
  slotFdsOff          : Nat
  loadArgsOff         : Nat
  reqBufOff           : Nat
  respBufOff          : Nat
  seenSlotsOff        : Nat
  slotPosOff          : Nat
  topKBufOff          : Nat
  xBufAOff            : Nat
  xBufBOff            : Nat
  cosScratchOff       : Nat
  sinScratchOff       : Nat
  maskScratchOff      : Nat
  kvNewScratchOff     : Nat
  prefillKvScratchOff : Nat
  lmOutScratchOff     : Nat
  stageScratchOff     : Nat
  kvBaseOff           : Nat
  kvSlotStride        : Nat
  kvPersistBytes      : Nat
  kvPrefillCacheBytes : Nat
  kvNewDecBytes       : Nat
  kvNewPreBytes       : Nat
  kvRowBytes          : Nat
  xDecBytes           : Nat
  xPreBytes           : Nat
  ropeDecBytes        : Nat
  ropePreBytes        : Nat
  maskDecBytes        : Nat
  maskPreBytes        : Nat
  totalBssUsed        : Nat
  deriving BEq, Inhabited

/-- Assembled external weights bundle (`fd 4`) + complete `.bss` & chunk execution plans. -/
structure AssembledLlmBundle where
  bundleBytes        : ByteArray
  embedRelOff        : Nat
  cosRelOff          : Nat
  sinRelOff          : Nat
  progs              : List LlmProgBundleLayout
  prefillPlans       : List LlmChunkExecPlan
  decodePlans        : List LlmChunkExecPlan
  finalNormPlan      : Option LlmChunkExecPlan
  finalNormOutBssOff : Nat
  lmHeadPlans        : List LlmChunkExecPlan
  bss                : LlmBssLayout
  shmLayout          : ShmSlotLayout
  execCounts         : LlmExecPlanCounts
  numProgs           : Nat
  deriving BEq, Inhabited

-- Intermediate stage scratch sizing (local offsets starting at 0 inside `stageScratch`).

private structure ChunkStageLocalLayout where
  progStartIdx : Nat
  constRelOff  : Nat
  stageOutLocs : Array (Nat × Nat)  -- (localOff, outSpan)
  stagePackLocs : Array (Array Nat) -- per-stage packed input local offsets
  scratchBytes : Nat

private def sizePackedInputsAux (inRefs : List StageInputRef) (curOff : Nat) (acc : List Nat) :
    Array Nat × Nat :=
  match inRefs with
  | [] => (acc.reverse.toArray, curOff)
  | .packed physBytes _ :: rest =>
    let off := alignUpNat curOff 64
    sizePackedInputsAux rest (off + physBytes) (off :: acc)
  | _ :: rest =>
    sizePackedInputsAux rest curOff (0 :: acc)

private def sizeChunkStagesAux (stages : Array CompiledStagePlan) (idx : Nat) (curOff : Nat)
    (accOut : List (Nat × Nat)) (accPack : List (Array Nat)) :
    Array (Nat × Nat) × Array (Array Nat) × Nat :=
  if h : idx < stages.size then
    let sp := stages[idx]'h
    let outOff := alignUpNat curOff 64
    let afterOut := outOff + sp.outSpanBytes
    let (packLocs, nextOff) := sizePackedInputsAux sp.inputRefs.toList afterOut []
    sizeChunkStagesAux stages (idx + 1) nextOff ((outOff, sp.outSpanBytes) :: accOut) (packLocs :: accPack)
  else
    (accOut.reverse.toArray, accPack.reverse.toArray, curOff)
termination_by stages.size - idx

-- Pack chunk blobs into `bundleBytes` while assigning sequential `progIdx` and `constRelOff`.

private def packStageBlobsAux (stages : Array CompiledStagePlan) (idx : Nat) (buf : ByteArray)
    (accProgs : List LlmProgBundleLayout) : ByteArray × List LlmProgBundleLayout :=
  if h : idx < stages.size then
    let sp := stages[idx]'h
    let buf := padToAlign buf 64
    let hwxRelOff := buf.size
    let buf := buf ++ sp.hwxBytes
    let buf := padToAlign buf 8
    let genRelOff := buf.size
    let buf := buf ++ sp.genBytes
    let buf := padToAlign buf 8
    let opRelOff := buf.size
    let buf := buf ++ sp.opBytes
    let buf := padToAlign buf 8
    let procRelOff := buf.size
    let buf := buf ++ sp.procBytes
    let buf := padToAlign buf 8
    let tpropRelOff := buf.size
    let buf := buf ++ sp.tpropBytes
    let lay : LlmProgBundleLayout := {
      hwxRelOff   := hwxRelOff
      hwxSize     := sp.hwxBytes.size
      genRelOff   := genRelOff
      genSize     := sp.genBytes.size
      opRelOff    := opRelOff
      opSize      := sp.opBytes.size
      procRelOff  := procRelOff
      procSize    := sp.procBytes.size
      tpropRelOff := tpropRelOff
      tpropSize   := sp.tpropBytes.size
    }
    packStageBlobsAux stages (idx + 1) buf (lay :: accProgs)
  else
    (buf, accProgs)
termination_by stages.size - idx

private def packOneChunkBundle (plan : CompiledChunkPlan) (progStart : Nat) (buf : ByteArray)
    (accProgs : List LlmProgBundleLayout) :
    ByteArray × List LlmProgBundleLayout × ChunkStageLocalLayout × Nat :=
  let (buf1, progs1) := packStageBlobsAux plan.stages 0 buf accProgs
  let (buf2, constRelOff) :=
    if plan.constantsBlob.isEmpty then
      (buf1, 0)
    else
      let b := padToAlign buf1 64
      (b ++ plan.constantsBlob, b.size)
  let (outLocs, packLocs, scratchBytes) := sizeChunkStagesAux plan.stages 0 0 [] []
  let localLay : ChunkStageLocalLayout := {
    progStartIdx  := progStart
    constRelOff   := constRelOff
    stageOutLocs  := outLocs
    stagePackLocs := packLocs
    scratchBytes  := scratchBytes
  }
  (buf2, progs1, localLay, progStart + plan.stages.size)

private def packChunkListAux (plans : List CompiledChunkPlan) (progStart : Nat) (buf : ByteArray)
    (accProgs : List LlmProgBundleLayout) (accLays : List ChunkStageLocalLayout) :
    ByteArray × List LlmProgBundleLayout × List ChunkStageLocalLayout × Nat :=
  match plans with
  | [] => (buf, accProgs, accLays.reverse, progStart)
  | p :: rest =>
    let (buf', progs', lay, nextProg) := packOneChunkBundle p progStart buf accProgs
    packChunkListAux rest nextProg buf' progs' (lay :: accLays)

private def maxNatList (xs : List Nat) (cur : Nat) : Nat :=
  match xs with
  | [] => cur
  | x :: rest => maxNatList rest (Nat.max cur x)

private def compileOnnxOptsEq (a b : CompileOnnxOpts) : Bool :=
  decide (a.target = b.target) &&
  decide (a.placement = b.placement) &&
  decide (a.stripMode = b.stripMode) &&
  decide (a.partitionMode = b.partitionMode) &&
  decide (a.spatialTileMode = b.spatialTileMode) &&
  (a.allowWStrip == b.allowWStrip)

private def validateChunkPlanListAux (label : String)
    (plans : List CompiledChunkPlan)
    (expected : List (ByteArray × CompileOnnxOpts × Array (Nat × Nat × Nat) × Array (Nat × Nat × Nat)))
    (idx : Nat) : Except String Unit :=
  match plans, expected with
  | [], [] => .ok ()
  | p :: pr, (expOnnx, expOpts, expIn, expOut) :: er =>
    if p.rawOnnx.data != expOnnx.data then
      .error s!"llm-bundle: {label}[{idx}] rawOnnx provenance mismatch"
    else if !compileOnnxOptsEq p.compileOpts expOpts then
      .error s!"llm-bundle: {label}[{idx}] compileOpts provenance mismatch"
    else if p.stages.isEmpty then
      .error s!"llm-bundle: {label}[{idx}] has 0 stages"
    else if p.inputDims.size != expIn.size then
      .error s!"llm-bundle: {label}[{idx}] input count {p.inputDims.size} != {expIn.size}"
    else if p.outputDims.size != expOut.size then
      .error s!"llm-bundle: {label}[{idx}] output count {p.outputDims.size} != {expOut.size}"
    else do
      checkExpectedDimsAux s!"{label}[{idx}].input" p.inputDims.toList expIn.toList 0
      checkExpectedDimsAux s!"{label}[{idx}].output" p.outputDims.toList expOut.toList 0
      validateChunkPlanListAux label pr er (idx + 1)
  | _, _ =>
    .error s!"llm-bundle: {label} chunk count mismatch"

-- Resolve logical graph input / stage output leaves into `(baseKind, offset, byteSize)`.

private def resolveChunkLeaf
    (graphInLocs : Array (Nat × Nat × Nat)) -- (baseKind, offset, byteSize)
    (stagePlans : Array CompiledStagePlan)
    (stageOutLocs : Array (Nat × Nat))
    (stageScratchOff : Nat)
    (curStage : Nat) : StageInputLeafRef → Except String (Nat × Nat × Nat)
  | .graphInput gi =>
    match graphInLocs[gi]? with
    | some loc => .ok loc
    | none => .error s!"llm-bundle: stage_{curStage} graphInput({gi}) out of range"
  | .stageOutput srcStage srcOut =>
    if srcStage >= curStage then
      .error s!"llm-bundle: stage_{curStage} references non-earlier stage_{srcStage}"
    else
      match stagePlans[srcStage]?, stageOutLocs[srcStage]? with
      | some sp, some (outLocOff, outSpan) =>
        match sp.outputSlices[srcOut]? with
        | some (relOff, sz) =>
          if relOff + sz > outSpan then
            .error s!"llm-bundle: stage_{srcStage} output[{srcOut}] exceeds span"
          else
            .ok (LLM_BASE_BSS, stageScratchOff + outLocOff + relOff, sz)
        | none => .error s!"llm-bundle: stage_{srcStage} output[{srcOut}] out of range"
      | _, _ => .error s!"llm-bundle: missing stage_{srcStage} output layout"

private def resolveChunkPackedSlotsAux
    (graphInLocs : Array (Nat × Nat × Nat))
    (stagePlans : Array CompiledStagePlan)
    (stageOutLocs : Array (Nat × Nat))
    (stageScratchOff : Nat)
    (curStage packBssOff physBytes prevEnd : Nat)
    (slots : List StageInputSlot)
    (acc : List LlmCopyOp) : Except String (List LlmCopyOp) :=
  match slots with
  | [] =>
    let acc' :=
      if prevEnd < physBytes then
        { dstBssOff   := packBssOff + prevEnd
          srcBaseKind := LLM_BASE_ZERO
          srcOffset   := 0
          byteLen     := physBytes - prevEnd } :: acc
      else acc
    .ok acc'.reverse
  | sl :: rest =>
    if sl.offsetBytes % 64 != 0 || sl.byteSize == 0 || sl.byteSize % 8 != 0 ||
       prevEnd > sl.offsetBytes || sl.offsetBytes + sl.byteSize > physBytes then
      .error s!"llm-bundle: stage_{curStage} packed input slot invalid"
    else do
      let (bk, off, sz) ← resolveChunkLeaf graphInLocs stagePlans stageOutLocs stageScratchOff curStage sl.src
      if sz != sl.byteSize then
        .error s!"llm-bundle: stage_{curStage} packed slot size {sl.byteSize} != source {sz}"
      else
        let accWithGap :=
          if prevEnd < sl.offsetBytes then
            { dstBssOff   := packBssOff + prevEnd
              srcBaseKind := LLM_BASE_ZERO
              srcOffset   := 0
              byteLen     := sl.offsetBytes - prevEnd } :: acc
          else acc
        let op : LlmCopyOp := {
          dstBssOff   := packBssOff + sl.offsetBytes
          srcBaseKind := bk
          srcOffset   := off
          byteLen     := sl.byteSize
        }
        resolveChunkPackedSlotsAux graphInLocs stagePlans stageOutLocs stageScratchOff
          curStage packBssOff physBytes (sl.offsetBytes + sl.byteSize) rest (op :: accWithGap)

private def resolveChunkStageSurfacesAux
    (constRelOff constBlobSize : Nat)
    (graphInLocs : Array (Nat × Nat × Nat))
    (stagePlans : Array CompiledStagePlan)
    (stageOutLocs : Array (Nat × Nat))
    (packLocs : Array Nat)
    (stageScratchOff curStage stageOutBssOff stageOutSpan : Nat)
    (inRefs : Array StageInputRef)
    (surfs : List (Bool × Nat))
    (inIdx outCount : Nat)
    (accBufs : List LlmBufDesc)
    (accCopies : List LlmCopyOp) :
    Except String (List LlmBufDesc × List LlmCopyOp × Nat × Nat) :=
  match surfs with
  | [] => .ok (accBufs.reverse, accCopies.reverse, inIdx, outCount)
  | (isOut, span) :: rest =>
    if span == 0 || span % 64 != 0 then
      .error s!"llm-bundle: stage_{curStage} surface has invalid span {span}"
    else if isOut then
      if outCount != 0 then
        .error s!"llm-bundle: stage_{curStage} has multiple HWX outputs"
      else if span != stageOutSpan then
        .error s!"llm-bundle: stage_{curStage} output span {span} != {stageOutSpan}"
      else
        let b : LlmBufDesc := { baseKind := LLM_BASE_BSS, offset := stageOutBssOff, size := span }
        resolveChunkStageSurfacesAux constRelOff constBlobSize graphInLocs stagePlans stageOutLocs
          packLocs stageScratchOff curStage stageOutBssOff stageOutSpan inRefs rest
          inIdx (outCount + 1) (b :: accBufs) accCopies
    else
      match inRefs[inIdx]? with
      | none =>
        .error s!"llm-bundle: stage_{curStage} input surface #{inIdx} exceeds inputRefs ({inRefs.size})"
      | some (.graphInput gi) => do
        let (bk, off, sz) ← resolveChunkLeaf graphInLocs stagePlans stageOutLocs stageScratchOff curStage (.graphInput gi)
        if sz != span then
          .error s!"llm-bundle: stage_{curStage} input #{inIdx} graphInput({gi}) size {sz} != span {span}"
        else
          let b : LlmBufDesc := { baseKind := bk, offset := off, size := span }
          resolveChunkStageSurfacesAux constRelOff constBlobSize graphInLocs stagePlans stageOutLocs
            packLocs stageScratchOff curStage stageOutBssOff stageOutSpan inRefs rest
            (inIdx + 1) outCount (b :: accBufs) accCopies
      | some (.stageOutput srcStage srcOut) => do
        let (bk, off, sz) ← resolveChunkLeaf graphInLocs stagePlans stageOutLocs stageScratchOff curStage (.stageOutput srcStage srcOut)
        if sz != span then
          .error s!"llm-bundle: stage_{curStage} input #{inIdx} stageOutput({srcStage},{srcOut}) size {sz} != span {span}"
        else
          let b : LlmBufDesc := { baseKind := bk, offset := off, size := span }
          resolveChunkStageSurfacesAux constRelOff constBlobSize graphInLocs stagePlans stageOutLocs
            packLocs stageScratchOff curStage stageOutBssOff stageOutSpan inRefs rest
            (inIdx + 1) outCount (b :: accBufs) accCopies
      | some (.staticConst off bytes) =>
        if off % 64 != 0 || bytes != span || off + bytes > constBlobSize then
          .error s!"llm-bundle: stage_{curStage} input #{inIdx} staticConst out of bounds"
        else
          let b : LlmBufDesc := { baseKind := LLM_BASE_WEIGHTS, offset := constRelOff + off, size := span }
          resolveChunkStageSurfacesAux constRelOff constBlobSize graphInLocs stagePlans stageOutLocs
            packLocs stageScratchOff curStage stageOutBssOff stageOutSpan inRefs rest
            (inIdx + 1) outCount (b :: accBufs) accCopies
      | some (.packed physBytes slots) =>
        if physBytes != span || slots.isEmpty then
          .error s!"llm-bundle: stage_{curStage} input #{inIdx} packed physBytes={physBytes} invalid"
        else do
          let packBssOff := stageScratchOff + packLocs.getD inIdx 0
          let slotCopies ← resolveChunkPackedSlotsAux graphInLocs stagePlans stageOutLocs
            stageScratchOff curStage packBssOff physBytes 0 slots.toList []
          let b : LlmBufDesc := { baseKind := LLM_BASE_BSS, offset := packBssOff, size := span }
          resolveChunkStageSurfacesAux constRelOff constBlobSize graphInLocs stagePlans stageOutLocs
            packLocs stageScratchOff curStage stageOutBssOff stageOutSpan inRefs rest
            (inIdx + 1) outCount (b :: accBufs) (slotCopies.reverse ++ accCopies)

private def buildChunkStepsAux
    (plan : CompiledChunkPlan) (localLay : ChunkStageLocalLayout)
    (graphInLocs : Array (Nat × Nat × Nat)) (stageScratchOff : Nat)
    (idx : Nat) (accSteps : List LlmStepPlan) : Except String (List LlmStepPlan) :=
  if h : idx < plan.stages.size then
    let sp := plan.stages[idx]'h
    let (outLocOff, outSpan) := localLay.stageOutLocs.getD idx (0, 0)
    let packLocs := localLay.stagePackLocs.getD idx #[]
    do
      let (bufs, copies, inIdx, outCount) ←
        resolveChunkStageSurfacesAux localLay.constRelOff plan.constantsBlob.size
          graphInLocs plan.stages localLay.stageOutLocs packLocs stageScratchOff
          idx (stageScratchOff + outLocOff) outSpan sp.inputRefs sp.surfaces.toList
          0 0 [] []
      if outCount != 1 then
        .error s!"llm-bundle: stage_{idx} expected 1 output surface, got {outCount}"
      else if inIdx != sp.inputRefs.size then
        .error s!"llm-bundle: stage_{idx} input surface count {inIdx} != {sp.inputRefs.size}"
      else
        let step : LlmStepPlan := {
          progIdx := localLay.progStartIdx + idx
          bufs    := bufs
          copies  := copies
        }
        buildChunkStepsAux plan localLay graphInLocs stageScratchOff (idx + 1) (step :: accSteps)
  else
    .ok accSteps.reverse
termination_by plan.stages.size - idx

private def buildChunkOutCopiesAux
    (outRefs : List (Nat × Nat × Nat × Nat))
    (dstBssOffs : List (Nat × Nat))
    (stageOutLocs : Array (Nat × Nat))
    (stageScratchOff : Nat)
    (acc : List LlmCopyOp) : Except String (List LlmCopyOp) :=
  match outRefs, dstBssOffs with
  | [], [] => .ok acc.reverse
  | (stIdx, _, relOff, sz) :: rRest, (dstOff, expSz) :: dRest =>
    if sz != expSz then
      .error s!"llm-bundle: chunk output copy size {sz} != expected {expSz}"
    else
      match stageOutLocs[stIdx]? with
      | none => .error s!"llm-bundle: chunk output stageIdx {stIdx} out of range"
      | some (outLocOff, _) =>
        let cp : LlmCopyOp := {
          dstBssOff   := dstOff
          srcBaseKind := LLM_BASE_BSS
          srcOffset   := stageScratchOff + outLocOff + relOff
          byteLen     := sz
        }
        buildChunkOutCopiesAux rRest dRest stageOutLocs stageScratchOff (cp :: acc)
  | _, _ => .error "llm-bundle: chunk output copy count mismatch"

private def buildLayerKvDstsAux (baseOff kvBytes : Nat) (k rem : Nat)
    (acc : List (Nat × Nat)) : List (Nat × Nat) :=
  match rem with
  | 0 => acc.reverse
  | r + 1 =>
    let kOff := baseOff + (2 * k) * kvBytes
    let vOff := baseOff + (2 * k + 1) * kvBytes
    buildLayerKvDstsAux baseOff kvBytes (k + 1) r ((vOff, kvBytes) :: (kOff, kvBytes) :: acc)

private def buildDecodeKvInsAux (kvPersistBytes layerStart k rem : Nat)
    (acc : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) :=
  match rem with
  | 0 => acc.reverse
  | r + 1 =>
    let layer := layerStart + k
    let kOff := (2 * layer) * kvPersistBytes
    let vOff := (2 * layer + 1) * kvPersistBytes
    buildDecodeKvInsAux kvPersistBytes layerStart (k + 1) r
      ((LLM_BASE_KVSLOT, vOff, kvPersistBytes) :: (LLM_BASE_KVSLOT, kOff, kvPersistBytes) :: acc)

private def buildPrefillKvInsAux (prefillKvScratchOff kvPrefillCacheBytes k rem : Nat)
    (acc : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) :=
  match rem with
  | 0 => acc.reverse
  | r + 1 =>
    let kOff := prefillKvScratchOff + (2 * k) * kvPrefillCacheBytes
    let vOff := prefillKvScratchOff + (2 * k + 1) * kvPrefillCacheBytes
    buildPrefillKvInsAux prefillKvScratchOff kvPrefillCacheBytes (k + 1) r
      ((LLM_BASE_BSS, vOff, kvPrefillCacheBytes) :: (LLM_BASE_BSS, kOff, kvPrefillCacheBytes) :: acc)

private def buildDecodeChunkExecPlansAux
    (bss : LlmBssLayout)
    (specs : List LlmLayerChunkSpec)
    (plans : List CompiledChunkPlan)
    (locals : List ChunkStageLocalLayout)
    (ci : Nat)
    (acc : List LlmChunkExecPlan) : Except String (List LlmChunkExecPlan) :=
  match specs, plans, locals with
  | [], [], [] => .ok acc.reverse
  | c :: cs, p :: ps, l :: ls => do
    let xInOff := if ci % 2 == 0 then bss.xBufAOff else bss.xBufBOff
    let xOutOff := if ci % 2 == 0 then bss.xBufBOff else bss.xBufAOff
    let baseIns : List (Nat × Nat × Nat) := [
      (LLM_BASE_BSS, xInOff, bss.xDecBytes),
      (LLM_BASE_BSS, bss.cosScratchOff, bss.ropeDecBytes),
      (LLM_BASE_BSS, bss.sinScratchOff, bss.ropeDecBytes),
      (LLM_BASE_BSS, bss.maskScratchOff, bss.maskDecBytes)
    ]
    let kvIns := buildDecodeKvInsAux bss.kvPersistBytes c.layerStart 0 c.layerCount []
    let graphInLocs := (baseIns ++ kvIns).toArray
    let steps ← buildChunkStepsAux p l graphInLocs bss.stageScratchOff 0 []
    let dstOffs := (xOutOff, bss.xDecBytes) :: buildLayerKvDstsAux bss.kvNewScratchOff bss.kvNewDecBytes 0 c.layerCount []
    let outCopies ← buildChunkOutCopiesAux p.outputRefs.toList dstOffs l.stageOutLocs bss.stageScratchOff []
    let ep : LlmChunkExecPlan := {
      steps      := steps
      outCopies  := outCopies
      xOutBssOff := xOutOff
      startIdx   := c.layerStart
      count      := c.layerCount
    }
    buildDecodeChunkExecPlansAux bss cs ps ls (ci + 1) (ep :: acc)
  | _, _, _ => .error "llm-bundle: decode chunk list mismatch"

private def buildPrefillChunkExecPlansAux
    (bss : LlmBssLayout)
    (specs : List LlmLayerChunkSpec)
    (plans : List CompiledChunkPlan)
    (locals : List ChunkStageLocalLayout)
    (ci : Nat)
    (acc : List LlmChunkExecPlan) : Except String (List LlmChunkExecPlan) :=
  match specs, plans, locals with
  | [], [], [] => .ok acc.reverse
  | c :: cs, p :: ps, l :: ls => do
    let xInOff := if ci % 2 == 0 then bss.xBufAOff else bss.xBufBOff
    let xOutOff := if ci % 2 == 0 then bss.xBufBOff else bss.xBufAOff
    let baseIns : List (Nat × Nat × Nat) := [
      (LLM_BASE_BSS, xInOff, bss.xPreBytes),
      (LLM_BASE_BSS, bss.cosScratchOff, bss.ropePreBytes),
      (LLM_BASE_BSS, bss.sinScratchOff, bss.ropePreBytes),
      (LLM_BASE_BSS, bss.maskScratchOff, bss.maskPreBytes)
    ]
    let kvIns := buildPrefillKvInsAux bss.prefillKvScratchOff bss.kvPrefillCacheBytes 0 c.layerCount []
    let graphInLocs := (baseIns ++ kvIns).toArray
    let steps ← buildChunkStepsAux p l graphInLocs bss.stageScratchOff 0 []
    let dstOffs := (xOutOff, bss.xPreBytes) :: buildLayerKvDstsAux bss.kvNewScratchOff bss.kvNewPreBytes 0 c.layerCount []
    let outCopies ← buildChunkOutCopiesAux p.outputRefs.toList dstOffs l.stageOutLocs bss.stageScratchOff []
    let ep : LlmChunkExecPlan := {
      steps      := steps
      outCopies  := outCopies
      xOutBssOff := xOutOff
      startIdx   := c.layerStart
      count      := c.layerCount
    }
    buildPrefillChunkExecPlansAux bss cs ps ls (ci + 1) (ep :: acc)
  | _, _, _ => .error "llm-bundle: prefill chunk list mismatch"

private def buildLmHeadChunkExecPlansAux
    (bss : LlmBssLayout) (xNormBssOff : Nat)
    (specs : List LlmLmHeadChunkSpec)
    (plans : List CompiledChunkPlan)
    (locals : List ChunkStageLocalLayout)
    (acc : List LlmChunkExecPlan) : Except String (List LlmChunkExecPlan) :=
  match specs, plans, locals with
  | [], [], [] => .ok acc.reverse
  | c :: cs, p :: ps, l :: ls => do
    let graphInLocs : Array (Nat × Nat × Nat) := #[(LLM_BASE_BSS, xNormBssOff, bss.xDecBytes)]
    let steps ← buildChunkStepsAux p l graphInLocs bss.stageScratchOff 0 []
    let lmOutBytes := llmSurfSpan c.vocabCount 1 1
    let outCopies ← buildChunkOutCopiesAux p.outputRefs.toList [(bss.lmOutScratchOff, lmOutBytes)] l.stageOutLocs bss.stageScratchOff []
    let ep : LlmChunkExecPlan := {
      steps      := steps
      outCopies  := outCopies
      xOutBssOff := bss.lmOutScratchOff
      startIdx   := c.vocabStart
      count      := c.vocabCount
    }
    buildLmHeadChunkExecPlansAux bss xNormBssOff cs ps ls (ep :: acc)
  | _, _, _ => .error "llm-bundle: lmHead chunk list mismatch"

/-- Validate `spec` and all precompiled chunk plans, pack the deterministic 16 KiB-padded `fd 4`
    weights bundle (`bundleBytes`), and compute exact `.bss`, `SHM_SLOT`, and stage execution plans. -/
def assembleLlmBundle
    (spec : LlmModelSpec)
    (prefillPlans decodePlans : Array CompiledChunkPlan)
    (finalNormPlan : Option CompiledChunkPlan)
    (lmHeadPlans : Array CompiledChunkPlan) :
    Except String AssembledLlmBundle := do
  validateLlmModelSpec spec
  let hasPrefill := !spec.prefillChunks.isEmpty
  -- Validate chunk counts, provenance (`rawOnnx` + `compileOpts`), and exact surface dims against `spec`
  let preExp := spec.prefillChunks.toList.map fun c =>
    (c.rawOnnx, spec.compileOpts,
     llmLayerChunkExpectedInDims spec spec.prefillLen c.layerCount,
     llmLayerChunkExpectedOutDims spec spec.prefillLen c.layerCount)
  let decExp := spec.decodeChunks.toList.map fun c =>
    (c.rawOnnx, spec.compileOpts,
     llmLayerChunkExpectedInDims spec 1 c.layerCount,
     llmLayerChunkExpectedOutDims spec 1 c.layerCount)
  let lmExp := spec.lmHeadChunks.toList.map fun c =>
    (c.rawOnnx, spec.compileOpts,
     llmLmHeadChunkExpectedInDims spec, llmLmHeadChunkExpectedOutDims c.vocabCount)
  validateChunkPlanListAux "prefill" prefillPlans.toList preExp 0
  validateChunkPlanListAux "decode" decodePlans.toList decExp 0
  validateChunkPlanListAux "lmHead" lmHeadPlans.toList lmExp 0
  match spec.finalNorm, finalNormPlan with
  | some fnOnnx, some fp =>
    let fnDims := llmFinalNormExpectedDims spec
    validateChunkPlanListAux "finalNorm" [fp] [(fnOnnx, spec.compileOpts, fnDims, fnDims)] 0
  | none, none => pure ()
  | some _, none => .error "llm-bundle: spec.finalNorm is present but finalNormPlan is none"
  | none, some _ => .error "llm-bundle: spec.finalNorm is none but finalNormPlan is present"

  -- Compute execution counts & enforce resident fd ceiling (`LLM_MAX_PROGRAM_SLOTS = 1019`)
  let execCounts : LlmExecPlanCounts := {
    prefillSteps   := prefillPlans.map fun p => p.stages.size
    decodeSteps    := decodePlans.map fun p => p.stages.size
    finalNormSteps := match finalNormPlan with | some p => p.stages.size | none => 0
    lmHeadSteps    := lmHeadPlans.map fun p => p.stages.size
  }
  let numProgs := execCounts.totalProgs
  if numProgs == 0 || numProgs > LLM_MAX_PROGRAM_SLOTS then
    .error s!"llm-bundle: total resident stages {numProgs} out of range (1..{LLM_MAX_PROGRAM_SLOTS})"
  else do
    -- Pack `fd 4` bundle: embedTable, cosTable, sinTable, then prefill/decode/finalNorm/lmHead blobs
    let buf0 := ByteArray.empty
    let embedRelOff := 0
    let buf1 := padToAlign (buf0 ++ spec.embedTable) 64
    let cosRelOff := buf1.size
    let buf2 := padToAlign (buf1 ++ spec.cosTable) 64
    let sinRelOff := buf2.size
    let buf3 := padToAlign (buf2 ++ spec.sinTable) 64

    let (buf4, progsRev1, preLocals, nextProg1) :=
      packChunkListAux prefillPlans.toList 0 buf3 [] []
    let (buf5, progsRev2, decLocals, nextProg2) :=
      packChunkListAux decodePlans.toList nextProg1 buf4 progsRev1 []
    let (buf6, progsRev3, fnLocal?, nextProg3) :=
      match finalNormPlan with
      | none => (buf5, progsRev2, none, nextProg2)
      | some fp =>
        let (b, pr, loc, np) := packOneChunkBundle fp nextProg2 buf5 progsRev2
        (b, pr, some loc, np)
    let (buf7, progsRev4, lmLocals, nextProg4) :=
      packChunkListAux lmHeadPlans.toList nextProg3 buf6 progsRev3 []

    if nextProg4 != numProgs then
      .error s!"llm-bundle: internal prog count mismatch ({nextProg4} != {numProgs})"
    else do
      -- Pad `bundleBytes` to a non-empty multiple of 16 KiB (`ANE_PAGE_SIZE_16K`)
      let targetBundleSize := alignUp16K (Nat.max 1 buf7.size)
      let bundleBytes := pushZeroBytes buf7 (targetBundleSize - buf7.size)
      let progs := progsRev4.reverse

      -- Compute surface geometries and `.bss` layout
      let kvRowBytes := llmSurfRow spec.headDim
      let kvPersistBytes := llmSurfSpan spec.numKVHeads (spec.ctxLen - 1) spec.headDim
      let kvPrefillCacheBytes :=
        if hasPrefill then llmSurfSpan spec.numKVHeads (spec.ctxLen - spec.prefillLen) spec.headDim
        else 0
      let kvNewDecBytes := llmSurfSpan spec.numKVHeads 1 spec.headDim
      let kvNewPreBytes :=
        if hasPrefill then llmSurfSpan spec.numKVHeads spec.prefillLen spec.headDim
        else 0
      let xDecBytes := llmSurfSpan spec.hiddenSize 1 1
      let xPreBytes := if hasPrefill then llmSurfSpan spec.hiddenSize 1 spec.prefillLen else 0
      let ropeDecBytes := llmSurfSpan 1 (spec.headDim / 2) 1
      let ropePreBytes := if hasPrefill then llmSurfSpan 1 (spec.headDim / 2) spec.prefillLen else 0
      let maskDecBytes := llmSurfSpan 1 1 spec.ctxLen
      let maskPreBytes := if hasPrefill then llmSurfSpan 1 spec.prefillLen spec.ctxLen else 0

      let maxDecLayerCount := maxNatList (spec.decodeChunks.toList.map (·.layerCount)) 0
      let maxPreLayerCount := maxNatList (spec.prefillChunks.toList.map (·.layerCount)) 0
      let maxLmVocab := maxNatList (spec.lmHeadChunks.toList.map (·.vocabCount)) 0

      let xBufBytes := Nat.max xDecBytes xPreBytes
      let ropeBufBytes := Nat.max ropeDecBytes ropePreBytes
      let maskBufBytes := Nat.max maskDecBytes maskPreBytes
      let kvNewScratchBytes := Nat.max (2 * maxDecLayerCount * kvNewDecBytes) (2 * maxPreLayerCount * kvNewPreBytes)
      let prefillKvScratchBytes := if hasPrefill then 2 * maxPreLayerCount * kvPrefillCacheBytes else 0
      let lmOutScratchBytes := llmSurfSpan maxLmVocab 1 1

      let allStageScratches :=
        (preLocals.map (·.scratchBytes)) ++
        (decLocals.map (·.scratchBytes)) ++
        (match fnLocal? with | some l => [l.scratchBytes] | none => []) ++
        (lmLocals.map (·.scratchBytes))
      let stageScratchBytes := alignUpNat (Nat.max 64 (maxNatList allStageScratches 0)) 64

      let reqBufBytes := alignUpNat
        (Nat.max 64 (Nat.max (28 + 4 * spec.maxPrefillTokens) (32 + 16 * spec.maxSlots))) 64
      let respBufBytes := alignUpNat (Nat.max 64 (20 + 4 * spec.maxSlots)) 64
      let seenSlotsBytes := alignUpNat spec.maxSlots 64
      let slotPosBytes := alignUpNat (spec.maxSlots * 8) 64
      let topKBufBytes := alignUpNat (spec.topK * 8) 64

      let slotFdsOff : Nat := 0
      let loadArgsOff := alignUpNat (numProgs * 8) 64
      -- loadArgs[248] (+0), secScratch[64] (+256), execArgs[16] (+320), bufsScratch[64] (+336) -> 400 B -> 448 B
      let reqBufOff := alignUpNat (loadArgsOff + 448) 64
      let respBufOff := alignUpNat (reqBufOff + reqBufBytes) 64
      let seenSlotsOff := alignUpNat (respBufOff + respBufBytes) 64
      let slotPosOff := alignUpNat (seenSlotsOff + seenSlotsBytes) 64
      let topKBufOff := alignUpNat (slotPosOff + slotPosBytes) 64
      let xBufAOff := alignUpNat (topKBufOff + topKBufBytes) 64
      let xBufBOff := alignUpNat (xBufAOff + xBufBytes) 64
      let cosScratchOff := alignUpNat (xBufBOff + xBufBytes) 64
      let sinScratchOff := alignUpNat (cosScratchOff + ropeBufBytes) 64
      let maskScratchOff := alignUpNat (sinScratchOff + ropeBufBytes) 64
      let kvNewScratchOff := alignUpNat (maskScratchOff + maskBufBytes) 64
      let prefillKvScratchOff := alignUpNat (kvNewScratchOff + kvNewScratchBytes) 64
      let lmOutScratchOff := alignUpNat (prefillKvScratchOff + prefillKvScratchBytes) 64
      let stageScratchOff := alignUpNat (lmOutScratchOff + lmOutScratchBytes) 64
      let kvBaseOff := alignUpNat (stageScratchOff + stageScratchBytes) 64
      let kvSlotStride := spec.numLayers * 2 * kvPersistBytes
      let totalBssUsed := kvBaseOff + spec.maxSlots * kvSlotStride

      let bss : LlmBssLayout := {
        slotFdsOff          := slotFdsOff
        loadArgsOff         := loadArgsOff
        reqBufOff           := reqBufOff
        respBufOff          := respBufOff
        seenSlotsOff        := seenSlotsOff
        slotPosOff          := slotPosOff
        topKBufOff          := topKBufOff
        xBufAOff            := xBufAOff
        xBufBOff            := xBufBOff
        cosScratchOff       := cosScratchOff
        sinScratchOff       := sinScratchOff
        maskScratchOff      := maskScratchOff
        kvNewScratchOff     := kvNewScratchOff
        prefillKvScratchOff := prefillKvScratchOff
        lmOutScratchOff     := lmOutScratchOff
        stageScratchOff     := stageScratchOff
        kvBaseOff           := kvBaseOff
        kvSlotStride        := kvSlotStride
        kvPersistBytes      := kvPersistBytes
        kvPrefillCacheBytes := kvPrefillCacheBytes
        kvNewDecBytes       := kvNewDecBytes
        kvNewPreBytes       := kvNewPreBytes
        kvRowBytes          := kvRowBytes
        xDecBytes           := xDecBytes
        xPreBytes           := xPreBytes
        ropeDecBytes        := ropeDecBytes
        ropePreBytes        := ropePreBytes
        maskDecBytes        := maskDecBytes
        maskPreBytes        := maskPreBytes
        totalBssUsed        := totalBssUsed
      }

      -- Build chunk execution plans bound to concrete `.bss` & `fd 4` offsets
      let prefillExecPlans ←
        buildPrefillChunkExecPlansAux bss spec.prefillChunks.toList prefillPlans.toList preLocals 0 []
      let decodeExecPlans ←
        buildDecodeChunkExecPlansAux bss spec.decodeChunks.toList decodePlans.toList decLocals 0 []
      let xAfterDecodeOff := if spec.decodeChunks.size % 2 == 0 then bss.xBufAOff else bss.xBufBOff
      let (fnExecPlan?, xNormBssOff) ←
        match finalNormPlan, fnLocal? with
        | none, none => pure (none, xAfterDecodeOff)
        | some fp, some fl => do
          let xOutOff := if xAfterDecodeOff == bss.xBufAOff then bss.xBufBOff else bss.xBufAOff
          let graphInLocs : Array (Nat × Nat × Nat) := #[(LLM_BASE_BSS, xAfterDecodeOff, bss.xDecBytes)]
          let steps ← buildChunkStepsAux fp fl graphInLocs bss.stageScratchOff 0 []
          let outCopies ← buildChunkOutCopiesAux fp.outputRefs.toList [(xOutOff, bss.xDecBytes)] fl.stageOutLocs bss.stageScratchOff []
          pure (some { steps := steps, outCopies := outCopies, xOutBssOff := xOutOff, startIdx := 0, count := 0 }, xOutOff)
        | _, _ => .error "llm-bundle: internal finalNorm plan mismatch"
      let lmHeadExecPlans ←
        buildLmHeadChunkExecPlansAux bss xNormBssOff spec.lmHeadChunks.toList lmHeadPlans.toList lmLocals []

      let shmLayout := llmShmSlotLayout spec.maxSlots spec.topK
      if shmLayout.totalSize == 0 || shmLayout.totalSize > 256 * 1024 * 1024 then
        .error s!"llm-bundle: shmTotalSize {shmLayout.totalSize} out of bounds (1..256 MiB)"
      else
        .ok {
          bundleBytes        := bundleBytes
          embedRelOff        := embedRelOff
          cosRelOff          := cosRelOff
          sinRelOff          := sinRelOff
          progs              := progs
          prefillPlans       := prefillExecPlans
          decodePlans        := decodeExecPlans
          finalNormPlan      := fnExecPlan?
          finalNormOutBssOff := xNormBssOff
          lmHeadPlans        := lmHeadExecPlans
          bss                := bss
          shmLayout          := shmLayout
          execCounts         := execCounts
          numProgs           := numProgs
        }

end Vane.Elf
