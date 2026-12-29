module

public import Vane.Spec.VaneServer

@[expose] public section

/-!
# Permanent Persistent `VaneServer` LLM Specification (`Vane.Spec.LlmServer`)

Definitions-only specification (zero theorems, zero proof tactics) establishing the permanent
whole-process soundness contract for persistent multi-slot autoregressive LLM static
`aarch64-linux` ELF64 servers over `Vane.Spec.VaneServer.S_vaneServer_e2e_sound` and
`Vane.Spec.VaneMachine.vaneServerMachine .h17`:

1. **Constants, Geometry & Model Specification (`LlmModelSpec`, `LlmModelSpec.Valid`,
   `llmShmSlotLayout`)**:
   - Exact ANE CHW 64-byte row-aligned surface byte helpers (`llmSurfRow`, `llmSurfPlane`,
     `llmSurfSpan`) matching `cmd/vane-llm/manifest.go` and `Vane.Spec.PeAneDesc`.
   - Support for both prefill+decode models (`prefillChunks` non-empty, `1 < prefillLen < ctxLen`)
     and decode-only resident models (`prefillChunks = #[]`, `prefillLen = 0`).
   - Compile-time FP16 cleanliness (`!isF16NaN u ∧ neNorm u = u`) across `embedTable`,
     `cosTable`, `sinTable`, and `maskFP16`.
   - Canonical ping-pong `SHM_SLOT` Top-K output layout (`llmShmSlotLayout`) with a 64-byte
     reserved unused input window so `shmSlotLayoutWellFormed` holds unconditionally.
2. **Bit-Exact Pure Functional Host Operations** matching `cmd/vane-llm/engine.go` and
   `Vane.Spec.PeAneDesc.surfaceOf`:
   - `canonicalizeNegZeroU16`, `canonicalizeNegZeroSurface`, `firstNaNInSurface`, `llmZeroSurface`.
   - `packEmbedDecode`, `packEmbedPrefill`, `packRoPEDecode`, `packRoPEPrefill`,
     `fillDecodeMask`, `fillPrefillMask`.
   - `writeKVDecodeSlot` (explicit no-op at `pos ≥ ctxLen - 1`), `writeKVPrefillBlock`,
     `copyKVCacheToPrefill` (always freshly zeroed above `p0`), `unpackLmHeadChunkLogits`.
   - Exact IEEE-754 binary16 total order key (`fp16OrderKey`, canonicalizing `-0.0 → +0.0`),
     deterministic Top-K selection (`exactTopKFromLogits`, descending `fp16OrderKey` / ascending
     `tokenId`, immediate `.error tokId` on NaN), and `SHM_SLOT` Top-K payload encoding
     (`SlotTopKOut`, `encodeSlotTopKBytes`).
3. **Per-Slot KV State & Pure Functional LLM Server Transitions**:
   - Multi-slot `LlmKvSlotState` / `LlmServerState`, per-chunk hardware execution counts
     (`LlmExecPlanCounts`), `runDecodeOneToken`, `runPrefillSlot`, `LlmServerReq`,
     `validLlmServerReq`, `llmServerSpecStep` (upfront validation + in-band `TAG_ERR` + per-slot
     NaN auto-reset), `llmServerShmPost`, and `llmDecodeBatchForNonInterference`.
4. **Top-Level End-to-End Soundness Contract (`CompiledLlmServer`,
   `S_compileLlmToServerElf_e2e_sound`)**:
   - Binds `S_vaneServer_e2e_sound (target := .h17)` with inherited `SHM_SLOT` (`fd 3`) and
     16 KiB-aligned external weights bundle (`fd 4`), chunk evaluation totality, and
     `BatchNonInterference` (full per-slot KV + `SHM_SLOT` Top-K isolation and singleton
     equivalence).
-/

namespace Vane.Spec

open Vane.Binary
open Vane.Float16
open Vane.Pe
open Vane.Spec.Machine
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine

-- ============================================================================
-- 1. Constants, Surface Geometry, Model Specification & `SHM_SLOT` Layout
-- ============================================================================

/-- ANE surface row alignment in bytes (`RowAlignBytes` in `cmd/vane-llm/manifest.go`). -/
def LLM_ROW_ALIGN_BYTES : Nat := 64

/-- Fixed `SHM_SLOT` per-slot Top-K output header size in bytes
    (`status : u32`, `topKCount : u32`, `faultStage : u32`, `faultOffset : u32`). -/
def LLM_SHM_HEADER_BYTES : Nat := 16

/-- Fixed `SHM_SLOT` per-entry Top-K record size in bytes
    (`tokenId : u32`, `logitFp16 : u16`, `pad : u16`). -/
def LLM_TOPK_ENTRY_BYTES : Nat := 8

/-- Reserved unused `SHM_SLOT` input window size in bytes so `shmSlotLayoutWellFormed` holds. -/
def LLM_SHM_RESERVED_IN_BYTES : Nat := 64

/-- Maximum simultaneously loaded ANE program fds (`1024 - 5`: fds `0..2` stdio, `3` `SHM_SLOT`,
    `4` `WEIGHTS_FD`, so ANE fds start at `5`). -/
def LLM_MAX_PROGRAM_SLOTS : Nat := 1019

/-- Sentinel token ID returned in `TAG_DECODE_TOKENS` when a slot faults on FP16 NaN and
    auto-resets. -/
def TOKEN_INVALID : UInt32 := 0xFFFFFFFF

/-- Sentinel sequence position returned in `TAG_PREFILL_OK` when a slot faults on FP16 NaN and
    auto-resets. -/
def POS_POISONED : UInt32 := 0xFFFFFFFF

/-- Per-item `DecodeBatchItem.flags` bit suppressing `finalNorm` + `lmHead` and `SHM_SLOT`
    writeback (returning `0#32` on success while still advancing the slot's KV cache). -/
def DECODE_FLAG_NO_LOGITS : UInt32 := 1

/-- `SHM_SLOT` Top-K header status for a clean decode step. -/
def LLM_STATUS_OK : UInt32 := 0

/-- `SHM_SLOT` Top-K header status after a NaN-triggered per-slot auto-reset. -/
def LLM_STATUS_NAN_RESET : UInt32 := 1

/-- Canonical `faultStage` value recorded in `SHM_SLOT` when a NaN occurs in `lmHeadChunks`. -/
def LLM_FAULT_STAGE_LM_HEAD : UInt32 := 0xFFFFFFFF

/-- Round `n` up to a multiple of `LLM_ROW_ALIGN_BYTES` (`64`). -/
def alignUp64 (n : Nat) : Nat :=
  alignUp n LLM_ROW_ALIGN_BYTES

/-- 64-byte-aligned row stride in bytes for `w` FP16 elements (`SurfRow` in `manifest.go`). -/
def llmSurfRow (w : Nat) : Nat :=
  alignUp64 (2 * w)

/-- Byte stride of one `[h, w]` FP16 spatial plane (`SurfPlane` in `manifest.go`). -/
def llmSurfPlane (h w : Nat) : Nat :=
  h * llmSurfRow w

/-- Total byte span of a `[1, c, h, w]` FP16 ANE CHW surface (`SurfSpan` in `manifest.go`). -/
def llmSurfSpan (c h w : Nat) : Nat :=
  c * llmSurfPlane h w

/-- One ONNX decoder chunk covering a contiguous range of transformer layers. -/
structure LlmLayerChunkSpec where
  rawOnnx    : ByteArray
  layerStart : Nat
  layerCount : Nat
  deriving BEq, Inhabited

/-- One ONNX LM-head projection chunk covering a contiguous slice of vocabulary logits. -/
structure LlmLmHeadChunkSpec where
  rawOnnx    : ByteArray
  vocabStart : Nat
  vocabCount : Nat
  deriving BEq, Inhabited

/-- Complete self-contained specification of a persistent multi-slot ANE LLM server model. -/
structure LlmModelSpec where
  hiddenSize       : Nat
  numLayers        : Nat
  numKVHeads       : Nat
  headDim          : Nat
  vocabSize        : Nat
  ctxLen           : Nat
  prefillLen       : Nat
  maxSlots         : Nat
  topK             : Nat
  maxPrefillTokens : Nat
  embedTable       : ByteArray
  cosTable         : ByteArray
  sinTable         : ByteArray
  maskFP16         : UInt16
  prefillChunks    : Array LlmLayerChunkSpec
  decodeChunks     : Array LlmLayerChunkSpec
  finalNorm        : Option ByteArray
  lmHeadChunks     : Array LlmLmHeadChunkSpec
  deriving BEq, Inhabited

/-- Canonical ONNX compilation options for persistent LLM server chunks: targets `.h17`
    (required for multi-program residency) with automatic multi-stage partitioning enabled. -/
def LlmModelSpec.compileOpts (_spec : LlmModelSpec) : CompileOnnxOpts :=
  { target := .h17, partitionMode := .auto }

/-- Bounds-safe little-endian `UInt16` read from `ba` at byte offset `byteOff` (missing bytes
    read as `0`). -/
def readU16LE (ba : ByteArray) (byteOff : Nat) : UInt16 :=
  let lo : UInt8 := if h : byteOff < ba.size then ba[byteOff]'h else 0
  let hi : UInt8 := if h : byteOff + 1 < ba.size then ba[byteOff + 1]'h else 0
  lo.toUInt16 ||| (hi.toUInt16 <<< 8)

/-- Computable FP16 cleanliness check: non-NaN and fixed point of `neNorm` (no NaN, no `-0.0`). -/
def isCleanFp16Word (u : UInt16) : Bool :=
  !isF16NaN u && neNorm u == u

/-- Check that every 16-bit LE FP16 word in `ba` is non-NaN and `neNorm`-clean (`Prop`). -/
def fp16TableClean (ba : ByteArray) : Prop :=
  ba.size % 2 = 0 ∧
  ∀ i : Nat, i < ba.size / 2 →
    let u := readU16LE ba (2 * i)
    isF16NaN u = false ∧ neNorm u = u

/-- Computable auxiliary checking `isCleanFp16Word` for word indices `idx .. ba.size / 2 - 1`. -/
def fp16TableCleanBoolAux (ba : ByteArray) (idx : Nat) : Bool :=
  if idx < ba.size / 2 then
    isCleanFp16Word (readU16LE ba (2 * idx)) && fp16TableCleanBoolAux ba (idx + 1)
  else
    true
termination_by ba.size / 2 - idx

/-- Computable FP16 table cleanliness check matching `fp16TableClean`. -/
def fp16TableCleanBool (ba : ByteArray) : Bool :=
  ba.size % 2 == 0 && fp16TableCleanBoolAux ba 0

/-- Verify that a list of layer chunks covers `[next, total)` contiguously with positive counts. -/
def layerChunksContiguous : List LlmLayerChunkSpec → Nat → Nat → Bool
  | [], next, total => next == total
  | c :: rest, next, total =>
    c.layerCount > 0 && c.layerStart == next &&
    layerChunksContiguous rest (next + c.layerCount) total

/-- Verify that a list of LM-head chunks covers `[next, total)` contiguously with positive counts. -/
def lmHeadChunksContiguous : List LlmLmHeadChunkSpec → Nat → Nat → Bool
  | [], next, total => next == total
  | c :: rest, next, total =>
    c.vocabCount > 0 && c.vocabStart == next &&
    lmHeadChunksContiguous rest (next + c.vocabCount) total

/-- Well-formedness of an `LlmModelSpec`: positive/consistent model geometry, sentinel-safe
    `UInt32` bounds, contiguous chunk coverage (with optional `prefillChunks`), exact table byte
    lengths, and compile-time FP16 cleanliness across all host tables and `maskFP16`. -/
def LlmModelSpec.Valid (spec : LlmModelSpec) : Prop :=
  0 < spec.hiddenSize ∧
  0 < spec.numLayers ∧
  0 < spec.numKVHeads ∧
  0 < spec.headDim ∧
  spec.headDim % 2 = 0 ∧
  0 < spec.vocabSize ∧
  spec.vocabSize < TOKEN_INVALID.toNat ∧
  2 ≤ spec.ctxLen ∧
  spec.ctxLen < POS_POISONED.toNat ∧
  2 ≤ spec.maxSlots ∧
  spec.maxSlots < TOKEN_INVALID.toNat ∧
  1 ≤ spec.topK ∧
  spec.topK ≤ spec.vocabSize ∧
  1 ≤ spec.maxPrefillTokens ∧
  spec.maxPrefillTokens ≤ spec.ctxLen ∧
  (if spec.prefillChunks.isEmpty then
     spec.prefillLen = 0
   else
     1 < spec.prefillLen ∧
     spec.prefillLen < spec.ctxLen ∧
     spec.prefillLen ≤ spec.maxPrefillTokens ∧
     layerChunksContiguous spec.prefillChunks.toList 0 spec.numLayers = true) ∧
  !spec.decodeChunks.isEmpty ∧
  layerChunksContiguous spec.decodeChunks.toList 0 spec.numLayers = true ∧
  !spec.lmHeadChunks.isEmpty ∧
  lmHeadChunksContiguous spec.lmHeadChunks.toList 0 spec.vocabSize = true ∧
  spec.embedTable.size = spec.vocabSize * spec.hiddenSize * 2 ∧
  spec.cosTable.size = spec.ctxLen * (spec.headDim / 2) * 2 ∧
  spec.sinTable.size = spec.ctxLen * (spec.headDim / 2) * 2 ∧
  fp16TableClean spec.embedTable ∧
  fp16TableClean spec.cosTable ∧
  fp16TableClean spec.sinTable ∧
  isF16NaN spec.maskFP16 = false ∧
  neNorm spec.maskFP16 = spec.maskFP16

/-- Canonical `SHM_SLOT` layout for a persistent LLM server with `maxSlots` KV slots and
    Top-`topK` output records per slot:
    - `[0, 64)`: reserved unused input window (`inBytes = 64`),
    - `[64, 64 + alignUp64 (16 + 8 * topK))`: Top-K output header + entries,
    - `totalSize = alignUp16K (maxSlots * slotStride)`. -/
def llmShmSlotLayout (maxSlots topK : Nat) : ShmSlotLayout :=
  let outBytes := alignUp64 (LLM_SHM_HEADER_BYTES + LLM_TOPK_ENTRY_BYTES * topK)
  let slotStride := LLM_SHM_RESERVED_IN_BYTES + outBytes
  {
    numSlots   := maxSlots
    slotStride := slotStride
    inOffset   := 0
    inBytes    := LLM_SHM_RESERVED_IN_BYTES
    outOffset  := LLM_SHM_RESERVED_IN_BYTES
    outBytes   := outBytes
    totalSize  := alignUp16K (maxSlots * slotStride)
  }

-- ============================================================================
-- 2. Bit-Exact Pure Functional Host Operations & Top-K Encoding
-- ============================================================================

/-- Canonicalize IEEE-754 binary16 `-0.0` (`0x8000`) to `+0.0` (`0x0000`). -/
def canonicalizeNegZeroU16 (u : UInt16) : UInt16 :=
  if u == 0x8000 then 0x0000 else u

/-- Canonicalize `-0.0 → +0.0` on every populated cell of a `Machine.Surface UInt16`, leaving
    64-byte row-padding cells (`none`) unchanged. -/
def canonicalizeNegZeroSurface (s : Machine.Surface UInt16) : Machine.Surface UInt16 :=
  s.map (Option.map canonicalizeNegZeroU16)

/-- Scan `s` in canonical linear halfword order starting at `idx`, returning the first populated
    cell index holding an FP16 NaN. -/
def firstNaNInSurfaceAux (s : Machine.Surface UInt16) (idx : Nat) : Option Nat :=
  if h : idx < s.size then
    match s[idx]'h with
    | some u => if isF16NaN u then some idx else firstNaNInSurfaceAux s (idx + 1)
    | none => firstNaNInSurfaceAux s (idx + 1)
  else
    none
termination_by s.size - idx

/-- Return the first populated halfword index in `s` where `isF16NaN u` holds, if any. -/
def firstNaNInSurface (s : Machine.Surface UInt16) : Option Nat :=
  firstNaNInSurfaceAux s 0

/-- Scan a list of output surfaces in order, returning the cumulative halfword offset of the
    first populated FP16 NaN cell, if any. -/
def firstNaNInSurfacesAux (surfs : List (Machine.Surface UInt16)) (baseOff : Nat) : Option Nat :=
  match surfs with
  | [] => none
  | sf :: rest =>
    match firstNaNInSurface sf with
    | some idx => some (baseOff + idx)
    | none => firstNaNInSurfacesAux rest (baseOff + sf.size)

/-- Return the first cumulative halfword offset holding an FP16 NaN across `surfs`, if any. -/
def firstNaNInSurfaces (surfs : Array (Machine.Surface UInt16)) : Option Nat :=
  firstNaNInSurfacesAux surfs.toList 0

/-- Construct a canonical 64-byte-aligned `[1, c, h, w]` surface filled with `+0.0` (`0x0000`)
    at every active coordinate and `none` in row-padding cells. -/
def llmZeroSurface (c h w : Nat) : Machine.Surface UInt16 :=
  surfaceOf { c := c, h := h, w := w } fun _ _ _ => 0x0000

/-- Pack a single token's FP16 embedding row into a `[1, hiddenSize, 1, 1]` ANE surface,
    canonicalizing `-0.0 → +0.0` (matching `PackEmbedDecode` in `cmd/vane-llm/engine.go`). -/
def packEmbedDecode (embedTable : ByteArray) (hiddenSize tokenId : Nat) : Machine.Surface UInt16 :=
  let srcOff := tokenId * (hiddenSize * 2)
  surfaceOf { c := hiddenSize, h := 1, w := 1 } fun d _ _ =>
    canonicalizeNegZeroU16 (readU16LE embedTable (srcOff + 2 * d.val))

/-- Pack `tokens.size` token embeddings into a `[1, hiddenSize, 1, tokens.size]` ANE surface,
    canonicalizing `-0.0 → +0.0` (matching `PackEmbedPrefill` in `cmd/vane-llm/engine.go`). -/
def packEmbedPrefill (embedTable : ByteArray) (hiddenSize : Nat) (tokens : Array UInt32) :
    Machine.Surface UInt16 :=
  let rowBytes := hiddenSize * 2
  surfaceOf { c := hiddenSize, h := 1, w := tokens.size } fun d _ t =>
    let tokId := (tokens[t.val]'t.isLt).toNat
    canonicalizeNegZeroU16 (readU16LE embedTable (tokId * rowBytes + 2 * d.val))

/-- Pack one RoPE table (`[ctxLen, headDim/2]` LE FP16) for decode position `pos` into a
    `[1, 1, headDim/2, 1]` ANE surface, canonicalizing `-0.0 → +0.0`. -/
def packRoPETableDecode (table : ByteArray) (pos headDim : Nat) : Machine.Surface UInt16 :=
  let half := headDim / 2
  let base := pos * half
  surfaceOf { c := 1, h := half, w := 1 } fun _ j _ =>
    canonicalizeNegZeroU16 (readU16LE table (2 * (base + j.val)))

/-- Pack `(cos, sin)` for decode position `pos` into `[1, 1, headDim/2, 1]` ANE surfaces
    (matching `PackRoPEDecode` in `cmd/vane-llm/engine.go`). -/
def packRoPEDecode (cosTable sinTable : ByteArray) (pos headDim : Nat) :
    Machine.Surface UInt16 × Machine.Surface UInt16 :=
  (packRoPETableDecode cosTable pos headDim, packRoPETableDecode sinTable pos headDim)

/-- Pack one RoPE table (`[ctxLen, headDim/2]` LE FP16) for positions `[startPos, startPos + width)`
    into a `[1, 1, headDim/2, width]` ANE surface, canonicalizing `-0.0 → +0.0`. -/
def packRoPETablePrefill (table : ByteArray) (startPos width headDim : Nat) :
    Machine.Surface UInt16 :=
  let half := headDim / 2
  surfaceOf { c := 1, h := half, w := width } fun _ j t =>
    let base := (startPos + t.val) * half
    canonicalizeNegZeroU16 (readU16LE table (2 * (base + j.val)))

/-- Pack `(cos, sin)` for prefill positions `[startPos, startPos + width)` into
    `[1, 1, headDim/2, width]` ANE surfaces (matching `PackRoPEPrefill`). -/
def packRoPEPrefill (cosTable sinTable : ByteArray) (startPos width headDim : Nat) :
    Machine.Surface UInt16 × Machine.Surface UInt16 :=
  (packRoPETablePrefill cosTable startPos width headDim,
   packRoPETablePrefill sinTable startPos width headDim)

/-- Build the `[1, 1, 1, ctxLen]` causal attention mask for decode position `pos`:
    `+0.0` at `[0..pos-1]` and `ctxLen - 1`, `canonicalizeNegZeroU16 maskFP16` at
    `[pos..ctxLen-2]` (matching `FillDecodeMask`). -/
def fillDecodeMask (pos ctxLen : Nat) (maskFP16 : UInt16) : Machine.Surface UInt16 :=
  let mv := canonicalizeNegZeroU16 maskFP16
  surfaceOf { c := 1, h := 1, w := ctxLen } fun _ _ col =>
    if pos ≤ col.val && col.val + 1 < ctxLen then mv else 0x0000

/-- Build the `[1, 1, prefillLen, ctxLen]` causal attention mask starting at cache position `p0`
    (`pPre = ctxLen - prefillLen`): row `r` has `+0.0` at `[0..p0-1]` and `[pPre..pPre+r]`, and
    `canonicalizeNegZeroU16 maskFP16` elsewhere (matching `FillPrefillMask`). -/
def fillPrefillMask (p0 prefillLen ctxLen : Nat) (maskFP16 : UInt16) : Machine.Surface UInt16 :=
  let mv := canonicalizeNegZeroU16 maskFP16
  let pPre := ctxLen - prefillLen
  surfaceOf { c := 1, h := prefillLen, w := ctxLen } fun _ r col =>
    if (p0 ≤ col.val && col.val < pPre) || pPre + r.val + 1 ≤ col.val then mv else 0x0000

/-- Write one newly computed decode KV token `[1, numKVHeads, 1, headDim]` into row `pos` of the
    persistent KV cache `[1, numKVHeads, cacheSlots, headDim]`. Explicit no-op when
    `pos ≥ cacheSlots` (i.e., `pos ≥ ctxLen - 1`, matching `WriteKVDecodeSlot`). -/
def writeKVDecodeSlot (cache newKV : Machine.Surface UInt16)
    (pos numKVHeads cacheSlots headDim : Nat) : Machine.Surface UInt16 :=
  if pos ≥ cacheSlots then
    cache
  else
    let dCache : TensorDims := { c := numKVHeads, h := cacheSlots, w := headDim }
    let dNew : TensorDims := { c := numKVHeads, h := 1, w := headDim }
    surfaceOf dCache fun h r col =>
      if r.val == pos then
        canonicalizeNegZeroU16 ((elem dNew newKV h ⟨0, Nat.zero_lt_one⟩ col).getD 0x0000)
      else
        (elem dCache cache h r col).getD 0x0000

/-- Write up to `prefillLen` rows from `prefillNew` (`[1, numKVHeads, prefillLen, headDim]`) into
    persistent KV cache rows `[p0 .. min(p0 + prefillLen, cacheSlots) - 1]`, skipping any row
    `≥ cacheSlots` (matching `WriteKVPrefillSlots`). -/
def writeKVPrefillBlock (cache prefillNew : Machine.Surface UInt16)
    (p0 prefillLen numKVHeads cacheSlots headDim : Nat) : Machine.Surface UInt16 :=
  if p0 ≥ cacheSlots then
    cache
  else
    let dCache : TensorDims := { c := numKVHeads, h := cacheSlots, w := headDim }
    let dNew : TensorDims := { c := numKVHeads, h := prefillLen, w := headDim }
    surfaceOf dCache fun h r col =>
      if p0 ≤ r.val then
        let srcRow := r.val - p0
        if hLt : srcRow < prefillLen then
          canonicalizeNegZeroU16 ((elem dNew prefillNew h ⟨srcRow, hLt⟩ col).getD 0x0000)
        else
          (elem dCache cache h r col).getD 0x0000
      else
        (elem dCache cache h r col).getD 0x0000

/-- Construct a freshly zeroed `[1, numKVHeads, prefillSlots, headDim]` prefill KV cache surface
    and copy prefix rows `[0 .. min(p0, persistSlots) - 1]` from `persistCache`, ensuring all
    rows `≥ p0` hold clean `+0.0` (matching `CopyKVCacheRowsToPrefill` on a zeroed buffer). -/
def copyKVCacheToPrefill (persistCache : Machine.Surface UInt16)
    (p0 numKVHeads persistSlots prefillSlots headDim : Nat) : Machine.Surface UInt16 :=
  let dPersist : TensorDims := { c := numKVHeads, h := persistSlots, w := headDim }
  let dPrefill : TensorDims := { c := numKVHeads, h := prefillSlots, w := headDim }
  surfaceOf dPrefill fun h r col =>
    if hCopy : r.val < p0 ∧ r.val < persistSlots then
      (elem dPersist persistCache h ⟨r.val, hCopy.2⟩ col).getD 0x0000
    else
      0x0000

/-- Unpack FP16 logits from an LM-head chunk output surface `[1, vocabCount, 1, 1]` into
    `(tokenId, logitFp16)` pairs starting at `vocabStart` (matching `UnpackLMHeadChunk`). -/
def unpackLmHeadChunkLogits (surf : Machine.Surface UInt16) (vocabStart vocabCount : Nat) :
    Array (UInt32 × UInt16) :=
  let d : TensorDims := { c := vocabCount, h := 1, w := 1 }
  Array.ofFn (n := vocabCount) fun v =>
    let u := (elem d surf v ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩).getD 0x0000
    ((vocabStart + v.val).toUInt32, u)

/-- Order-preserving unsigned 16-bit key for non-NaN IEEE-754 binary16 values:
    canonicalizes `-0.0 → +0.0` so `-0.0` and `+0.0` share key `0x8000`, and maps
    `[-Inf, +Inf]` injectively and monotonically into `[0x03FF, 0xFC00]` (strictly above
    sentinel `0x0000`). -/
def fp16OrderKey (u : UInt16) : UInt16 :=
  let u' := canonicalizeNegZeroU16 u
  if (u' &&& 0x8000) == 0 then u' ^^^ 0x8000 else ~~~u'

/-- Single entry in the deterministic Top-K result table written to `SHM_SLOT`. -/
structure TopKEntry where
  tokenId   : UInt32
  logitFp16 : UInt16
  deriving DecidableEq, Repr, Inhabited

/-- Compare `(candKey, candTok)` against `(slotKey, slotTok)` in descending `fp16OrderKey`
    order with ascending `tokenId` tie-breaking. -/
def topKBetter (candKey : UInt16) (candTok : UInt32) (slotKey : UInt16) (slotTok : UInt32) : Bool :=
  candKey > slotKey || (candKey == slotKey && candTok < slotTok)

/-- Insert one `(key, entry)` into a fixed-length descending Top-K list, shifting displaced
    entries down by one and discarding the overflowed tail. -/
def insertTopKList (candKey : UInt16) (candEntry : TopKEntry) :
    List (UInt16 × TopKEntry) → List (UInt16 × TopKEntry)
  | [] => []
  | (sk, se) :: rest =>
    if topKBetter candKey candEntry.tokenId sk se.tokenId then
      (candKey, candEntry) :: insertTopKList sk se rest
    else
      (sk, se) :: insertTopKList candKey candEntry rest

/-- Stream `(tokenId, logitFp16)` pairs into a running Top-K accumulator, immediately returning
    `.error tokId` on the first FP16 NaN. -/
def exactTopKStepList (acc : List (UInt16 × TopKEntry)) :
    List (UInt32 × UInt16) → Except UInt32 (List (UInt16 × TopKEntry))
  | [] => .ok acc
  | (tokId, u) :: rest =>
    if isF16NaN u then
      .error tokId
    else
      let u' := canonicalizeNegZeroU16 u
      exactTopKStepList (insertTopKList (fp16OrderKey u') { tokenId := tokId, logitFp16 := u' } acc) rest

/-- Initial sentinel Top-K accumulator of length `topK` (`key = 0 < 0x03FF`,
    `tokenId = TOKEN_INVALID`). -/
def initTopKAcc (topK : Nat) : List (UInt16 × TopKEntry) :=
  List.replicate topK (0, { tokenId := TOKEN_INVALID, logitFp16 := 0 })

/-- Compute exact deterministic Top-`topK` entries ordered by `(fp16OrderKey DESC, tokenId ASC)`.
    Returns `.error tokId` immediately upon encountering the first FP16 NaN logit. -/
def exactTopKFromLogits (topK : Nat) (logits : Array (UInt32 × UInt16)) :
    Except UInt32 (Array TopKEntry) :=
  match exactTopKStepList (initTopKAcc topK) logits.toList with
  | .error badTok => .error badTok
  | .ok finalAcc => .ok (finalAcc.map Prod.snd).toArray

/-- Structured per-slot Top-K output payload written into `SHM_SLOT[kvSlot]` at
    `[outOffset, outOffset + outBytes)`. -/
inductive SlotTopKOut where
  | ok       (entries : Array TopKEntry)
  | nanReset (faultStage : UInt32) (faultOffset : UInt32)
  deriving DecidableEq, Repr

/-- Encode a `UInt16` as 2 little-endian bytes. -/
def encodeU16LE (v : UInt16) : List (BitVec 8) :=
  let n := v.toNat
  [ BitVec.ofNat 8 (n &&& 0xff), BitVec.ofNat 8 ((n >>> 8) &&& 0xff) ]

/-- Encode one 8-byte little-endian `TopKEntry` (`tokenId : u32`, `logitFp16 : u16`, `pad : u16 = 0`). -/
def encodeTopKEntry (e : TopKEntry) : List (BitVec 8) :=
  encodeU32LE e.tokenId ++ encodeU16LE e.logitFp16 ++ encodeU16LE 0

/-- Encode a `SlotTopKOut` into the exact `alignUp64 (16 + 8 * topK)` bytes written into
    `SHM_SLOT[kvSlot]`'s output window. -/
def encodeSlotTopKBytes (topK : Nat) (out : SlotTopKOut) : List (BitVec 8) :=
  let rawBytes := LLM_SHM_HEADER_BYTES + LLM_TOPK_ENTRY_BYTES * topK
  let outBytes := alignUp64 rawBytes
  let padBytes := List.replicate (outBytes - rawBytes) 0#8
  match out with
  | .ok entries =>
    let hdr :=
      encodeU32LE LLM_STATUS_OK ++
      encodeU32LE topK.toUInt32 ++
      encodeU32LE 0 ++
      encodeU32LE 0
    let body := (entries.toList.take topK).flatMap encodeTopKEntry
    let bodyPad := List.replicate (LLM_TOPK_ENTRY_BYTES * (topK - min entries.size topK)) 0#8
    hdr ++ body ++ bodyPad ++ padBytes
  | .nanReset faultStage faultOffset =>
    let hdr :=
      encodeU32LE LLM_STATUS_NAN_RESET ++
      encodeU32LE 0 ++
      encodeU32LE faultStage ++
      encodeU32LE faultOffset
    let body := List.replicate (LLM_TOPK_ENTRY_BYTES * topK) 0#8
    hdr ++ body ++ padBytes

-- ============================================================================
-- 3. Per-Slot KV State & Pure Functional LLM Server Transitions
-- ============================================================================

/-- Logical state of one persistent KV-cache slot (`0 .. maxSlots - 1`). -/
structure LlmKvSlotState where
  pos      : Nat
  kCache   : Array (Machine.Surface UInt16)
  vCache   : Array (Machine.Surface UInt16)
  lastTopK : Option SlotTopKOut
  deriving DecidableEq, Repr, Inhabited

/-- Fresh zero-initialized KV slot state (`pos = 0`, `numLayers` zeroed
    `[1, numKVHeads, ctxLen - 1, headDim]` K/V caches, `lastTopK = none`). -/
def initLlmKvSlotState (spec : LlmModelSpec) : LlmKvSlotState :=
  let emptyKv := llmZeroSurface spec.numKVHeads (spec.ctxLen - 1) spec.headDim
  {
    pos      := 0
    kCache   := Array.replicate spec.numLayers emptyKv
    vCache   := Array.replicate spec.numLayers emptyKv
    lastTopK := none
  }

/-- Complete logical state of a multi-slot persistent LLM server (`maxSlots` independent slots). -/
structure LlmServerState where
  slots : Array LlmKvSlotState
  deriving DecidableEq, Repr, Inhabited

/-- Initial server state with `spec.maxSlots` freshly initialized KV slots. -/
def initLlmServerState (spec : LlmModelSpec) : LlmServerState :=
  { slots := Array.replicate spec.maxSlots (initLlmKvSlotState spec) }

/-- Look up slot `slot` in `σ`. -/
def LlmServerState.getSlot? (σ : LlmServerState) (slot : Nat) : Option LlmKvSlotState :=
  σ.slots[slot]?

/-- Replace slot `slot` in `σ` (no-op if out of bounds). -/
def LlmServerState.setSlot (σ : LlmServerState) (slot : Nat) (st : LlmKvSlotState) :
    LlmServerState :=
  if h : slot < σ.slots.size then
    { slots := σ.slots.set slot st h }
  else
    σ

/-- Per-chunk hardware `H16_EXEC` stage counts for a compiled LLM server (accounts for
    multi-stage `partitionMode := .auto` chunks and exact mid-pipeline NaN short-circuiting). -/
structure LlmExecPlanCounts where
  prefillSteps   : Array Nat
  decodeSteps    : Array Nat
  finalNormSteps : Nat
  lmHeadSteps    : Array Nat
  deriving DecidableEq, Repr, Inhabited

/-- Well-formedness of `counts` against `spec`: matching chunk counts and strictly positive
    stage count per compiled chunk (`0` for `finalNormSteps` iff `finalNorm = none`). -/
def LlmExecPlanCounts.ValidFor (counts : LlmExecPlanCounts) (spec : LlmModelSpec) : Prop :=
  counts.prefillSteps.size = spec.prefillChunks.size ∧
  (∀ i : Fin counts.prefillSteps.size, 0 < counts.prefillSteps[i]'i.isLt) ∧
  counts.decodeSteps.size = spec.decodeChunks.size ∧
  (∀ i : Fin counts.decodeSteps.size, 0 < counts.decodeSteps[i]'i.isLt) ∧
  (match spec.finalNorm with
   | some _ => 0 < counts.finalNormSteps
   | none => counts.finalNormSteps = 0) ∧
  counts.lmHeadSteps.size = spec.lmHeadChunks.size ∧
  (∀ i : Fin counts.lmHeadSteps.size, 0 < counts.lmHeadSteps[i]'i.isLt)

/-- Total number of resident ANE program stages loaded once at server startup. -/
def LlmExecPlanCounts.totalProgs (counts : LlmExecPlanCounts) : Nat :=
  counts.prefillSteps.foldl (· + ·) 0 +
  counts.decodeSteps.foldl (· + ·) 0 +
  counts.finalNormSteps +
  counts.lmHeadSteps.foldl (· + ·) 0

/-- Build the `4 + 2 * layerCount` input surface array for one decode chunk (`[x, cos, sin, mask]`
    followed by `(kCache[layerStart+k], vCache[layerStart+k])`). -/
def buildDecodeChunkInputsAux (kCache vCache : Array (Machine.Surface UInt16))
    (layerStart k rem : Nat) (acc : Array (Machine.Surface UInt16)) :
    Array (Machine.Surface UInt16) :=
  match rem with
  | 0 => acc
  | r + 1 =>
    let layer := layerStart + k
    let acc' := (acc.push (kCache.getD layer #[])).push (vCache.getD layer #[])
    buildDecodeChunkInputsAux kCache vCache layerStart (k + 1) r acc'

/-- Write `layerCount` newly computed decode KV surfaces from `outs[1 + 2*k]`, `outs[2 + 2*k]`
    into persistent `kCache`/`vCache` at row `pos`. -/
def applyDecodeKVUpdatesAux (spec : LlmModelSpec) (outs : Array (Machine.Surface UInt16))
    (pos layerStart k rem : Nat) (kCache vCache : Array (Machine.Surface UInt16)) :
    Array (Machine.Surface UInt16) × Array (Machine.Surface UInt16) :=
  match rem with
  | 0 => (kCache, vCache)
  | r + 1 =>
    let layer := layerStart + k
    let kNew := outs.getD (1 + 2 * k) #[]
    let vNew := outs.getD (2 + 2 * k) #[]
    let kCache' :=
      if h : layer < kCache.size then
        kCache.set layer
          (writeKVDecodeSlot (kCache[layer]'h) kNew pos spec.numKVHeads (spec.ctxLen - 1) spec.headDim) h
      else
        kCache
    let vCache' :=
      if h : layer < vCache.size then
        vCache.set layer
          (writeKVDecodeSlot (vCache[layer]'h) vNew pos spec.numKVHeads (spec.ctxLen - 1) spec.headDim) h
      else
        vCache
    applyDecodeKVUpdatesAux spec outs pos layerStart (k + 1) r kCache' vCache'

/-- Outcome of running all `decodeChunks` for one token. -/
inductive DecodeChunksOutcome where
  | ok       (xOut : Machine.Surface UInt16)
             (kCache vCache : Array (Machine.Surface UInt16))
             (execs : Nat)
  | nanFault (faultStage faultOffset : UInt32) (execs : Nat)

/-- Execute `spec.decodeChunks` sequentially from chunk index `ci`, checking NaN on every chunk
    output, canonicalizing `-0.0 → +0.0`, and updating `kCache`/`vCache` at `pos`. -/
def runDecodeChunksAux (spec : LlmModelSpec) (counts : LlmExecPlanCounts)
    (cos sin mask : Machine.Surface UInt16) (pos : Nat) (ci : Nat)
    (xCur : Machine.Surface UInt16) (kCache vCache : Array (Machine.Surface UInt16))
    (execs : Nat) : Option DecodeChunksOutcome :=
  if h : ci < spec.decodeChunks.size then
    let c := spec.decodeChunks[ci]'h
    let baseIn : Array (Machine.Surface UInt16) := #[xCur, cos, sin, mask]
    let chunkIn := buildDecodeChunkInputsAux kCache vCache c.layerStart 0 c.layerCount baseIn
    match evalOnnxBytes c.rawOnnx spec.compileOpts chunkIn with
    | .error _ => none
    | .ok outs =>
      if outs.size != 1 + 2 * c.layerCount then
        none
      else
        let execs' := execs + counts.decodeSteps.getD ci 0
        match firstNaNInSurfaces outs with
        | some elemOff =>
          some (.nanFault ci.toUInt32 elemOff.toUInt32 execs')
        | none =>
          let xNext := canonicalizeNegZeroSurface (outs.getD 0 #[])
          let (kCache', vCache') :=
            applyDecodeKVUpdatesAux spec outs pos c.layerStart 0 c.layerCount kCache vCache
          runDecodeChunksAux spec counts cos sin mask pos (ci + 1) xNext kCache' vCache' execs'
  else
    some (.ok xCur kCache vCache execs)
termination_by spec.decodeChunks.size - ci

/-- Outcome of running `lmHeadChunks` and streaming into `exactTopKStepList`. -/
inductive LmHeadOutcome where
  | ok       (entries : Array TopKEntry) (execs : Nat)
  | nanFault (faultStage faultOffset : UInt32) (execs : Nat)

/-- Execute `spec.lmHeadChunks` sequentially from index `ci`, streaming each chunk's unpacked
    logits into `exactTopKStepList` and short-circuiting immediately on the first FP16 NaN. -/
def runLmHeadChunksAux (spec : LlmModelSpec) (counts : LlmExecPlanCounts)
    (xNormed : Machine.Surface UInt16) (ci : Nat) (acc : List (UInt16 × TopKEntry))
    (execs : Nat) : Option LmHeadOutcome :=
  if h : ci < spec.lmHeadChunks.size then
    let c := spec.lmHeadChunks[ci]'h
    match evalOnnxBytes c.rawOnnx spec.compileOpts #[xNormed] with
    | .error _ => none
    | .ok outs =>
      if outs.size != 1 then
        none
      else
        let execs' := execs + counts.lmHeadSteps.getD ci 0
        let chunkLogits := unpackLmHeadChunkLogits (outs.getD 0 #[]) c.vocabStart c.vocabCount
        match exactTopKStepList acc chunkLogits.toList with
        | .error badTok =>
          some (.nanFault LLM_FAULT_STAGE_LM_HEAD badTok execs')
        | .ok acc' =>
          runLmHeadChunksAux spec counts xNormed (ci + 1) acc' execs'
  else
    some (.ok (acc.map Prod.snd).toArray execs)
termination_by spec.lmHeadChunks.size - ci

/-- Execute one single-token decode step on `slot` at `(pos, token)`:
    - Runs `decodeChunks` via `evalOnnxBytes`, short-circuiting on NaN with auto-reset
      (`lastTopK := some (.nanReset stage off)`, returned token `TOKEN_INVALID`, exact `execs`).
    - When `noLogits = true`: returns `(slotWithPosPlus1, 0, execs)` preserving `slot.lastTopK`.
    - When `noLogits = false`: runs optional `finalNorm` (NaN fault stage `decodeChunks.size`)
      and `lmHeadChunks` (NaN fault stage `LLM_FAULT_STAGE_LM_HEAD`, fault offset `badTok`),
      returning `(slotWithPosPlus1AndTopK, entries[0].tokenId, execs)` on success or
      auto-reset with `TOKEN_INVALID` on NaN. -/
def runDecodeOneToken (spec : LlmModelSpec) (counts : LlmExecPlanCounts)
    (slot : LlmKvSlotState) (pos token : Nat) (noLogits : Bool) :
    Option (LlmKvSlotState × UInt32 × Nat) :=
  let x0 := packEmbedDecode spec.embedTable spec.hiddenSize token
  let (cos, sin) := packRoPEDecode spec.cosTable spec.sinTable pos spec.headDim
  let mask := fillDecodeMask pos spec.ctxLen spec.maskFP16
  match runDecodeChunksAux spec counts cos sin mask pos 0 x0 slot.kCache slot.vCache 0 with
  | none => none
  | some (.nanFault stage off execs) =>
    let resetSlot := { initLlmKvSlotState spec with lastTopK := some (.nanReset stage off) }
    some (resetSlot, TOKEN_INVALID, execs)
  | some (.ok xHidden kCache' vCache' execs0) =>
    if noLogits then
      let slot' : LlmKvSlotState := {
        pos      := pos + 1
        kCache   := kCache'
        vCache   := vCache'
        lastTopK := slot.lastTopK
      }
      some (slot', (0 : UInt32), execs0)
    else
      let normRes : Option (Except (UInt32 × UInt32 × Nat) (Machine.Surface UInt16 × Nat)) :=
        match spec.finalNorm with
        | none => some (.ok (xHidden, execs0))
        | some fnOnnx =>
          match evalOnnxBytes fnOnnx spec.compileOpts #[xHidden] with
          | .error _ => none
          | .ok outs =>
            if outs.size != 1 then
              none
            else
              let execs1 := execs0 + counts.finalNormSteps
              let fnSurf := outs.getD 0 #[]
              match firstNaNInSurface fnSurf with
              | some elemOff =>
                some (.error (spec.decodeChunks.size.toUInt32, elemOff.toUInt32, execs1))
              | none =>
                some (.ok (canonicalizeNegZeroSurface fnSurf, execs1))
      match normRes with
      | none => none
      | some (.error (stage, off, execs1)) =>
        let resetSlot := { initLlmKvSlotState spec with lastTopK := some (.nanReset stage off) }
        some (resetSlot, TOKEN_INVALID, execs1)
      | some (.ok (xNormed, execs1)) =>
        match runLmHeadChunksAux spec counts xNormed 0 (initTopKAcc spec.topK) execs1 with
        | none => none
        | some (.nanFault stage off execs2) =>
          let resetSlot := { initLlmKvSlotState spec with lastTopK := some (.nanReset stage off) }
          some (resetSlot, TOKEN_INVALID, execs2)
        | some (.ok entries execs2) =>
          let topTok : UInt32 := match entries[0]? with | some e => e.tokenId | none => (0 : UInt32)
          let slot' : LlmKvSlotState := {
            pos      := pos + 1
            kCache   := kCache'
            vCache   := vCache'
            lastTopK := some (.ok entries)
          }
          some (slot', topTok, execs2)

/-- Build the `4 + 2 * layerCount` input surface array for one prefill chunk, copying rows
    `[0..p0-1]` of each layer's persistent KV cache into freshly zeroed
    `[1, numKVHeads, ctxLen - prefillLen, headDim]` prefill KV cache surfaces. -/
def buildPrefillChunkInputsAux (spec : LlmModelSpec)
    (kCache vCache : Array (Machine.Surface UInt16)) (p0 layerStart k rem : Nat)
    (acc : Array (Machine.Surface UInt16)) : Array (Machine.Surface UInt16) :=
  match rem with
  | 0 => acc
  | r + 1 =>
    let layer := layerStart + k
    let persistSlots := spec.ctxLen - 1
    let prefillSlots := spec.ctxLen - spec.prefillLen
    let kPre := copyKVCacheToPrefill (kCache.getD layer #[]) p0 spec.numKVHeads persistSlots prefillSlots spec.headDim
    let vPre := copyKVCacheToPrefill (vCache.getD layer #[]) p0 spec.numKVHeads persistSlots prefillSlots spec.headDim
    buildPrefillChunkInputsAux spec kCache vCache p0 layerStart (k + 1) r ((acc.push kPre).push vPre)

/-- Write `layerCount` newly computed prefill KV blocks (`W_p` rows starting at `p0`) into
    persistent `kCache`/`vCache`, skipping rows `≥ ctxLen - 1`. -/
def applyPrefillKVUpdatesAux (spec : LlmModelSpec) (outs : Array (Machine.Surface UInt16))
    (p0 layerStart k rem : Nat) (kCache vCache : Array (Machine.Surface UInt16)) :
    Array (Machine.Surface UInt16) × Array (Machine.Surface UInt16) :=
  match rem with
  | 0 => (kCache, vCache)
  | r + 1 =>
    let layer := layerStart + k
    let kNew := outs.getD (1 + 2 * k) #[]
    let vNew := outs.getD (2 + 2 * k) #[]
    let persistSlots := spec.ctxLen - 1
    let kCache' :=
      if h : layer < kCache.size then
        kCache.set layer
          (writeKVPrefillBlock (kCache[layer]'h) kNew p0 spec.prefillLen spec.numKVHeads persistSlots spec.headDim) h
      else
        kCache
    let vCache' :=
      if h : layer < vCache.size then
        vCache.set layer
          (writeKVPrefillBlock (vCache[layer]'h) vNew p0 spec.prefillLen spec.numKVHeads persistSlots spec.headDim) h
      else
        vCache
    applyPrefillKVUpdatesAux spec outs p0 layerStart (k + 1) r kCache' vCache'

/-- Outcome of running all `prefillChunks` for one `W_p`-token prefill block. -/
inductive PrefillChunksOutcome where
  | ok       (kCache vCache : Array (Machine.Surface UInt16)) (execs : Nat)
  | nanFault (execs : Nat)

/-- Execute `spec.prefillChunks` sequentially from chunk index `ci`, checking NaN on every chunk
    output, canonicalizing `-0.0 → +0.0`, and writing `W_p` rows to persistent `kCache`/`vCache`. -/
def runPrefillChunksAux (spec : LlmModelSpec) (counts : LlmExecPlanCounts)
    (cos sin mask : Machine.Surface UInt16) (p0 ci : Nat)
    (xCur : Machine.Surface UInt16) (kCache vCache : Array (Machine.Surface UInt16))
    (execs : Nat) : Option PrefillChunksOutcome :=
  if h : ci < spec.prefillChunks.size then
    let c := spec.prefillChunks[ci]'h
    let baseIn : Array (Machine.Surface UInt16) := #[xCur, cos, sin, mask]
    let chunkIn := buildPrefillChunkInputsAux spec kCache vCache p0 c.layerStart 0 c.layerCount baseIn
    match evalOnnxBytes c.rawOnnx spec.compileOpts chunkIn with
    | .error _ => none
    | .ok outs =>
      if outs.size != 1 + 2 * c.layerCount then
        none
      else
        let execs' := execs + counts.prefillSteps.getD ci 0
        match firstNaNInSurfaces outs with
        | some _ => some (.nanFault execs')
        | none =>
          let xNext := canonicalizeNegZeroSurface (outs.getD 0 #[])
          let (kCache', vCache') :=
            applyPrefillKVUpdatesAux spec outs p0 c.layerStart 0 c.layerCount kCache vCache
          runPrefillChunksAux spec counts cos sin mask p0 (ci + 1) xNext kCache' vCache' execs'
  else
    some (.ok kCache vCache execs)
termination_by spec.prefillChunks.size - ci

/-- Sequential `noLogits := true` decode fallback for prefill chunks whose length does not match
    `prefillLen` (or for decode-only models with `prefillChunks = #[]`). Preserves `origLastTopK`
    on NaN auto-reset since `TAG_PREFILL_CHUNK` never mutates `SHM_SLOT`. -/
def runPrefillDecodeFallbackAux (spec : LlmModelSpec) (counts : LlmExecPlanCounts)
    (origLastTopK : Option SlotTopKOut) (slot : LlmKvSlotState) (pos : Nat) (execs : Nat) :
    List UInt32 → Option (LlmKvSlotState × UInt32 × Nat)
  | [] => some (slot, pos.toUInt32, execs)
  | tok :: rest =>
    match runDecodeOneToken spec counts slot pos tok.toNat true with
    | none => none
    | some (slot', outTok, stepExecs) =>
      let execs' := execs + stepExecs
      if outTok == TOKEN_INVALID then
        some ({ initLlmKvSlotState spec with lastTopK := origLastTopK }, POS_POISONED, execs')
      else
        runPrefillDecodeFallbackAux spec counts origLastTopK slot' (pos + 1) execs' rest

/-- Execute one `TAG_PREFILL_CHUNK` request on `slot` at `pos` for `tokens`:
    - Uses `prefillChunks` when `!spec.prefillChunks.isEmpty && tokens.length == spec.prefillLen`.
    - Otherwise falls back to sequential `runDecodeOneToken (noLogits := true)`.
    - On any NaN output, auto-resets `slot` (`pos := 0`, zeroed K/V, preserved `lastTopK`) and
      returns `newPos = POS_POISONED` with exact `execsSoFar`. -/
def runPrefillSlot (spec : LlmModelSpec) (counts : LlmExecPlanCounts)
    (slot : LlmKvSlotState) (pos : Nat) (tokens : List UInt32) :
    Option (LlmKvSlotState × UInt32 × Nat) :=
  if !spec.prefillChunks.isEmpty && tokens.length == spec.prefillLen then
    let x0 := packEmbedPrefill spec.embedTable spec.hiddenSize tokens.toArray
    let (cos, sin) := packRoPEPrefill spec.cosTable spec.sinTable pos spec.prefillLen spec.headDim
    let mask := fillPrefillMask pos spec.prefillLen spec.ctxLen spec.maskFP16
    match runPrefillChunksAux spec counts cos sin mask pos 0 x0 slot.kCache slot.vCache 0 with
    | none => none
    | some (.nanFault execs) =>
      some ({ initLlmKvSlotState spec with lastTopK := slot.lastTopK }, POS_POISONED, execs)
    | some (.ok kCache' vCache' execs) =>
      let newPos := pos + spec.prefillLen
      let slot' : LlmKvSlotState := {
        pos      := newPos
        kCache   := kCache'
        vCache   := vCache'
        lastTopK := slot.lastTopK
      }
      some (slot', newPos.toUInt32, execs)
  else
    runPrefillDecodeFallbackAux spec counts slot.lastTopK slot pos 0 tokens

/-- Wire-level requests handled by a persistent LLM `VaneServer`. -/
inductive LlmServerReq where
  | prefillChunk (reqId : UInt64) (kvSlot pos : UInt32) (tokens : List UInt32)
  | decodeBatch  (reqId : UInt64) (seed : UInt64) (items : List DecodeBatchItem)
  | freeSlot     (reqId : UInt64) (kvSlot : UInt32)
  | badTag       (hdr : VanePacketHeader)
  deriving DecidableEq, Repr

/-- Extract the correlation `reqId` from an `LlmServerReq`. -/
def LlmServerReq.reqId : LlmServerReq → UInt64
  | .prefillChunk id _ _ _ => id
  | .decodeBatch id _ _    => id
  | .freeSlot id _         => id
  | .badTag hdr            => hdr.reqId

/-- Wire encoding of an `LlmServerReq` via the canonical `VaneRequest` packet encoder. -/
def encodeLlmServerReq : LlmServerReq → List (BitVec 8)
  | .prefillChunk reqId kvSlot pos tokens => encodeVaneRequest (.prefillChunk reqId kvSlot pos tokens)
  | .decodeBatch reqId seed items         => encodeVaneRequest (.decodeBatch reqId seed items)
  | .freeSlot reqId kvSlot                => encodeVaneRequest (.freeSlot reqId kvSlot)
  | .badTag hdr                           => encodeVaneRequest (.badTag hdr)

/-- Wire-level request well-formedness against `spec`. -/
def validLlmServerReq (spec : LlmModelSpec) (_σ : LlmServerState) : LlmServerReq → Prop
  | .prefillChunk _ _ _ tokens =>
    tokens.length ≤ spec.maxPrefillTokens
  | .decodeBatch _ _ items =>
    items.length ≤ spec.maxSlots
  | .freeSlot _ _ =>
    True
  | .badTag hdr =>
    hdr.tag ≠ TAG_PREFILL_CHUNK ∧ hdr.tag ≠ TAG_DECODE_BATCH ∧ hdr.tag ≠ TAG_FREE_SLOT

/-- Check pairwise distinctness of a `List UInt32`. -/
def hasDistinctU32Aux (seen : List UInt32) : List UInt32 → Bool
  | [] => true
  | x :: rest => !seen.contains x && hasDistinctU32Aux (x :: seen) rest

/-- Check that every item in a `DECODE_BATCH` targets a distinct `kvSlot`. -/
def hasDistinctDecodeSlots (items : List DecodeBatchItem) : Bool :=
  hasDistinctU32Aux [] (items.map (·.kvSlot))

/-- Upfront per-item validation for `TAG_DECODE_BATCH` after slot-bounds and uniqueness checks
    have passed. -/
def decodeBatchItemsPosOk (spec : LlmModelSpec) (σ : LlmServerState) :
    List DecodeBatchItem → Bool
  | [] => true
  | item :: rest =>
    match σ.getSlot? item.kvSlot.toNat with
    | none => false
    | some slot =>
      item.pos.toNat == slot.pos &&
      item.pos.toNat < spec.ctxLen &&
      item.token.toNat < spec.vocabSize &&
      (item.flags &&& ~~~DECODE_FLAG_NO_LOGITS) == 0 &&
      decodeBatchItemsPosOk spec σ rest

/-- Execute a validated `DECODE_BATCH` item list sequentially across pairwise-distinct slots. -/
def runDecodeBatchItemsAux (spec : LlmModelSpec) (counts : LlmExecPlanCounts)
    (σ : LlmServerState) (toksRev : List UInt32) (execs : Nat) :
    List DecodeBatchItem → Option (LlmServerState × List UInt32 × Nat)
  | [] => some (σ, toksRev.reverse, execs)
  | item :: rest =>
    match σ.getSlot? item.kvSlot.toNat with
    | none => none
    | some slot =>
      let noLogits := (item.flags &&& DECODE_FLAG_NO_LOGITS) != 0
      match runDecodeOneToken spec counts slot item.pos.toNat item.token.toNat noLogits with
      | none => none
      | some (slot', outTok, stepExecs) =>
        let σ' := σ.setSlot item.kvSlot.toNat slot'
        runDecodeBatchItemsAux spec counts σ' (outTok :: toksRev) (execs + stepExecs) rest

/-- Logical per-request step outcome for a persistent multi-slot LLM `VaneServer`:
    upfront validation rejects invalid slots/positions/tokens/flags/tags in-band with `TAG_ERR`
    and `0` hardware executions; accepted requests advance state and return exact responses and
    hardware execution counts. -/
def llmServerSpecStep (spec : LlmModelSpec) (counts : LlmExecPlanCounts)
    (σ : LlmServerState) : LlmServerReq → ServerStepOutcome LlmServerState VaneResponse
  | .prefillChunk reqId kvSlot pos tokens =>
    if kvSlot.toNat ≥ spec.maxSlots then
      .reject ERR_BAD_SLOT
    else
      match σ.getSlot? kvSlot.toNat with
      | none => .reject ERR_BAD_SLOT
      | some slot =>
        if tokens.isEmpty ||
           pos.toNat != slot.pos ||
           pos.toNat + tokens.length > spec.ctxLen ||
           tokens.any (fun t => t.toNat ≥ spec.vocabSize) then
          .reject ERR_BAD_POS
        else
          match runPrefillSlot spec counts slot pos.toNat tokens with
          | some (slot', newPos, execs) =>
            .ok (σ.setSlot kvSlot.toNat slot') (.prefillOk reqId kvSlot newPos) execs
          | none => .reject ERR_BAD_POS
  | .decodeBatch reqId _seed items =>
    if items.isEmpty ||
       items.any (fun it => it.kvSlot.toNat ≥ spec.maxSlots || (σ.getSlot? it.kvSlot.toNat).isNone) ||
       !hasDistinctDecodeSlots items then
      .reject ERR_BAD_SLOT
    else if !decodeBatchItemsPosOk spec σ items then
      .reject ERR_BAD_POS
    else
      match runDecodeBatchItemsAux spec counts σ [] 0 items with
      | some (σ', toks, execs) =>
        .ok σ' (.decodeTokens reqId toks) execs
      | none => .reject ERR_BAD_POS
  | .freeSlot reqId kvSlot =>
    if kvSlot.toNat ≥ spec.maxSlots || (σ.getSlot? kvSlot.toNat).isNone then
      .reject ERR_BAD_SLOT
    else
      .ok (σ.setSlot kvSlot.toNat (initLlmKvSlotState spec)) (.freeOk reqId kvSlot) 0
  | .badTag _ => .reject ERR_BAD_TAG

/-- `SHM_SLOT` output postcondition for accepted `LlmServerReq` transitions:
    - `prefillChunk` and `freeSlot` leave `SHM_SLOT` bit-for-bit unchanged.
    - `decodeBatch` writes `encodeSlotTopKBytes spec.topK out` into `[outOffset, outOffset + outBytes)`
      for every item with `noLogits = false` or NaN fault, and preserves every non-written slot
      (all slots outside `items`, plus `noLogits = true` items that succeeded without NaN)
      bit-for-bit. -/
def llmServerShmPost (spec : LlmModelSpec) (counts : LlmExecPlanCounts) (lay : ShmSlotLayout)
    (σ : LlmServerState) (req : LlmServerReq) (resp : VaneResponse) (s0 s1 : VaneState) : Prop :=
  match req, resp with
  | .prefillChunk _ _ _ _, _ => shmUnchanged s0 s1
  | .freeSlot _ _, _ => shmUnchanged s0 s1
  | .decodeBatch _ _ items, .decodeTokens _ toks =>
    match llmServerSpecStep spec counts σ req with
    | .ok σ' _ _ =>
      let writtenSlots : List Nat :=
        (items.zip toks).filterMap fun (item, tok) =>
          if (item.flags &&& DECODE_FLAG_NO_LOGITS) == 0 || tok == TOKEN_INVALID then
            some item.kvSlot.toNat
          else
            none
      (∀ p ∈ items.zip toks,
        let item := p.1
        let tok := p.2
        ((item.flags &&& DECODE_FLAG_NO_LOGITS) == 0 || tok == TOKEN_INVALID) →
        ∃ slot' out,
          σ'.getSlot? item.kvSlot.toNat = some slot' ∧
          slot'.lastTopK = some out ∧
          readShmSlice s1 lay item.kvSlot.toNat lay.outOffset lay.outBytes =
            some (encodeSlotTopKBytes spec.topK out)) ∧
      (∀ j : Nat, j < lay.numSlots → j ∉ writtenSlots →
        readShmSlice s1 lay j 0 lay.slotStride = readShmSlice s0 lay j 0 lay.slotStride)
    | .reject _ => shmUnchanged s0 s1
  | _, _ => shmUnchanged s0 s1

/-- Batched decode transition wrapper for `Vane.Spec.BatchNonInterference`. -/
def llmDecodeBatchForNonInterference (spec : LlmModelSpec) (counts : LlmExecPlanCounts)
    (σ : LlmServerState) (seed : UInt64) (items : List DecodeBatchItem) :
    Except UInt32 (LlmServerState × List UInt32) :=
  match llmServerSpecStep spec counts σ (.decodeBatch 0 seed items) with
  | .ok σ' (.decodeTokens _ toks) _ => .ok (σ', toks)
  | .ok _ _ _                       => .error ERR_BAD_TAG
  | .reject errCode                 => .error errCode

-- ============================================================================
-- 4. Chunk Totality & Top-Level LLM Server End-to-End Soundness Specification
-- ============================================================================

/-- `s` is a canonical 64-byte-aligned `surfaceOf d t` surface of shape `d`. -/
def SurfaceHasDims (d : TensorDims) (s : Machine.Surface UInt16) : Prop :=
  ∃ t : Tensor UInt16 d, s = surfaceOf d t

/-- `surfs` matches the list of expected `TensorDims` elementwise via `SurfaceHasDims`. -/
def SurfacesHaveDims (ds : List TensorDims) (surfs : Array (Machine.Surface UInt16)) : Prop :=
  ∃ h : surfs.size = ds.length,
    ∀ i : Fin ds.length, SurfaceHasDims (ds[i]'i.isLt) (surfs[i.val]'(h.symm ▸ i.isLt))

/-- Expected input `TensorDims` list for one decoder chunk (`wLen = 1` for decode,
    `wLen = spec.prefillLen` for prefill). -/
def llmLayerChunkInDims (spec : LlmModelSpec) (wLen layerCount : Nat) : List TensorDims :=
  let kvDims : TensorDims := { c := spec.numKVHeads, h := spec.ctxLen - wLen, w := spec.headDim }
  [ { c := spec.hiddenSize, h := 1, w := wLen }
  , { c := 1, h := spec.headDim / 2, w := wLen }
  , { c := 1, h := spec.headDim / 2, w := wLen }
  , { c := 1, h := wLen, w := spec.ctxLen }
  ] ++ (List.replicate layerCount [kvDims, kvDims]).flatten

/-- Expected output `TensorDims` list for one decoder chunk (`wLen = 1` for decode,
    `wLen = spec.prefillLen` for prefill). -/
def llmLayerChunkOutDims (spec : LlmModelSpec) (wLen layerCount : Nat) : List TensorDims :=
  let kvNewDims : TensorDims := { c := spec.numKVHeads, h := wLen, w := spec.headDim }
  { c := spec.hiddenSize, h := 1, w := wLen } ::
    (List.replicate layerCount [kvNewDims, kvNewDims]).flatten

/-- Totality and output-shape contract of one ONNX chunk on clean (`InputsNonNaN ∧ InputsNeNorm`)
    inputs of shape `inDims`. -/
def LlmChunkTotal (rawOnnx : ByteArray) (opts : CompileOnnxOpts)
    (inDims outDims : List TensorDims) : Prop :=
  ∀ inputs : Array (Machine.Surface UInt16),
    SurfacesHaveDims inDims inputs →
    InputsNonNaN inputs →
    InputsNeNorm inputs →
    ValidOnnxInputs rawOnnx opts inputs ∧
    ∃ outs,
      evalOnnxBytes rawOnnx opts inputs = .ok outs ∧
      SurfacesHaveDims outDims outs

/-- Every ONNX chunk in `spec` (`prefillChunks`, `decodeChunks`, optional `finalNorm`, and
    `lmHeadChunks`) evaluates cleanly via `evalOnnxBytes` at `spec.compileOpts` on all clean
    inputs matching its declared geometry. -/
def LlmModelChunksTotal (spec : LlmModelSpec) : Prop :=
  let opts := spec.compileOpts
  let hiddenDim : TensorDims := { c := spec.hiddenSize, h := 1, w := 1 }
  (∀ i : Fin spec.prefillChunks.size,
    let c := spec.prefillChunks[i]'i.isLt
    LlmChunkTotal c.rawOnnx opts
      (llmLayerChunkInDims spec spec.prefillLen c.layerCount)
      (llmLayerChunkOutDims spec spec.prefillLen c.layerCount)) ∧
  (∀ i : Fin spec.decodeChunks.size,
    let c := spec.decodeChunks[i]'i.isLt
    LlmChunkTotal c.rawOnnx opts
      (llmLayerChunkInDims spec 1 c.layerCount)
      (llmLayerChunkOutDims spec 1 c.layerCount)) ∧
  (match spec.finalNorm with
   | none => True
   | some fnOnnx => LlmChunkTotal fnOnnx opts [hiddenDim] [hiddenDim]) ∧
  (∀ i : Fin spec.lmHeadChunks.size,
    let c := spec.lmHeadChunks[i]'i.isLt
    LlmChunkTotal c.rawOnnx opts
      [hiddenDim]
      [{ c := c.vocabCount, h := 1, w := 1 }])

/-- Static artifact returned by an LLM → persistent `VaneServer` ELF64 + external weights bundle
    compiler. -/
structure CompiledLlmServer where
  elfBytes      : List (BitVec 8)
  bundleBytes   : ByteArray
  shmSlotLayout : ShmSlotLayout
  maxSlots      : Nat
  topK          : Nat
  numProgs      : Nat
  execCounts    : LlmExecPlanCounts
  deriving BEq, Inhabited

/-- Permanent top-level end-to-end soundness specification for any persistent multi-slot LLM
    `VaneServer` ELF64 compiler:
    1. `spec.Valid` and `LlmModelChunksTotal spec`.
    2. Non-empty, 16 KiB-aligned external weights bundle (`bundleBytes` mapped on inherited `fd 4`).
    3. Well-formed canonical `SHM_SLOT` layout (`llmShmSlotLayout spec.maxSlots spec.topK` on `fd 3`).
    4. Valid per-chunk execution plan counts and resident program count in `1..LLM_MAX_PROGRAM_SLOTS`.
    5. Whole-process `S_vaneServer_e2e_sound (target := .h17)` over `vaneServerMachine .h17`
       (16 KiB ELF page safety, load-once startup, fail-closed device fault handling, per-request
       `Responsive` streaming under short `read`/`write` + `-EINTR`, clean `EOF` and truncated
       framing shutdowns).
    6. Full multi-slot `BatchNonInterference` across `(pos, kCache, vCache, lastTopK)`. -/
def S_compileLlmToServerElf_e2e_sound
    (compileLlmFn : LlmModelSpec → Except String CompiledLlmServer) : Prop :=
  ∀ (spec : LlmModelSpec) (srv : CompiledLlmServer),
    compileLlmFn spec = .ok srv →
      spec.Valid ∧
      LlmModelChunksTotal spec ∧
      0 < srv.bundleBytes.size ∧
      srv.bundleBytes.size % ANE_PAGE_SIZE_16K = 0 ∧
      shmSlotLayoutWellFormed srv.shmSlotLayout ∧
      srv.shmSlotLayout = llmShmSlotLayout spec.maxSlots spec.topK ∧
      srv.maxSlots = spec.maxSlots ∧
      srv.topK = spec.topK ∧
      srv.execCounts.ValidFor spec ∧
      srv.numProgs = srv.execCounts.totalProgs ∧
      0 < srv.numProgs ∧
      srv.numProgs ≤ LLM_MAX_PROGRAM_SLOTS ∧
      S_vaneServer_e2e_sound
        (target := .h17)
        (initSpecState := initLlmServerState spec)
        (numProgs := srv.numProgs)
        (validReq := validLlmServerReq spec)
        (reqIdOf := LlmServerReq.reqId)
        (encodeReq := encodeLlmServerReq)
        (encodeResp := encodeVaneResponse)
        (specStep := llmServerSpecStep spec srv.execCounts)
        (shmPre := fun _ _ _ => True)
        (shmPost := llmServerShmPost spec srv.execCounts srv.shmSlotLayout)
        (hostMutate := fun _ s s' => s' = s)
        (srvInitValid := fun srvInit =>
          (∃ shm, srvInit.shm = some shm ∧ shmSlotMatchesLayout shm srv.shmSlotLayout) ∧
          (∃ wt, srvInit.weights = some wt ∧
            wt.fd = 4#64 ∧
            wt.size = srv.bundleBytes.size ∧
            wt.bytes = byteArrayToBytes srv.bundleBytes ∧
            wt.mappedBase = none ∧
            wt.mappedLen = 0))
        srv.elfBytes ∧
      BatchNonInterference
        (slotView := fun σ slot => σ.getSlot? slot.toNat)
        (validState := fun σ => σ.slots.size = spec.maxSlots)
        (llmDecodeBatchForNonInterference spec srv.execCounts)

end Vane.Spec
