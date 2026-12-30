module

public import Test.Harness
import Vane.Spec.LlmServer

/-!
# Unit Tests for `Vane.Spec.LlmServer` (`Test.LlmServerSpec`)

Verifies all bit-exact pure functional host operations, Top-K ordering & NaN short-circuiting,
canonical `SHM_SLOT` geometry & byte codecs, and upfront request validation in
`Vane.Spec.LlmServer`:

1. `fp16OrderKey`: strict monotonicity across `-Inf`, `-65504`, `-1.0`, `-subnormal`,
   `-0.0 == +0.0`, `+subnormal`, `+1.0`, `+65504`, `+Inf`, minimum key `0x03FF > 0`, and
   full 65,536-pattern range & monotonicity equivalence with `f16Ord ∘ neNorm`.
2. `exactTopKFromLogits`: descending order, `-0.0`/`+0.0` canonicalization & tie-breaking by
   lowest `tokenId`, equal-logit tie-breaking, and immediate `.error tokId` on first FP16 NaN.
3. Host surface packers & KV cache ops: `packEmbedDecode`, `packEmbedPrefill`, `packRoPEDecode`,
   `packRoPEPrefill`, `fillDecodeMask`, `fillPrefillMask`, `writeKVDecodeSlot` (including explicit
   `pos = ctxLen - 1` no-op), `writeKVPrefillBlock`, `copyKVCacheToPrefill` (clean zeros above
   `p0`), `unpackLmHeadChunkLogits`, and `firstNaNInSurface`/`firstNaNInSurfaces`.
4. `llmShmSlotLayout`: concrete verification of every `shmSlotLayoutWellFormed` condition for
   `B_max ∈ {2, 4}` and `K ∈ {1, 8, 64}`.
5. `encodeSlotTopKBytes`: exact 16-byte LE header + `8 * K` LE entries + 64-byte alignment for
   both `.ok` and `.nanReset`.
6. `llmServerSpecStep`: upfront rejections (`ERR_BAD_SLOT`, duplicate `kvSlot`s, `ERR_BAD_POS`,
   unknown `flags`, `ERR_BAD_TAG`) and `freeSlot` state reset.
-/

namespace LlmServerSpecTests

open Vane.Float16
open Vane.Pe
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine

-- ============================================================================
-- Helpers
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

private def readBitsU32LE (bs : List (BitVec 8)) (off : Nat) : UInt32 :=
  let b0 := (bs.getD off 0#8).toNat
  let b1 := (bs.getD (off + 1) 0#8).toNat
  let b2 := (bs.getD (off + 2) 0#8).toNat
  let b3 := (bs.getD (off + 3) 0#8).toNat
  (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)).toUInt32

private def readBitsU16LE (bs : List (BitVec 8)) (off : Nat) : UInt16 :=
  let b0 := (bs.getD off 0#8).toNat
  let b1 := (bs.getD (off + 1) 0#8).toNat
  (b0 ||| (b1 <<< 8)).toUInt16

private def surfAt (d : TensorDims) (s : Machine.Surface UInt16) (ch r col : Nat) : Option UInt16 :=
  if h : ch < d.c ∧ r < d.h ∧ col < d.w then
    elem d s ⟨ch, h.1⟩ ⟨r, h.2.1⟩ ⟨col, h.2.2⟩
  else
    none

private def mkDummyModelSpec (maxSlots ctxLen vocabSize topK : Nat) : LlmModelSpec :=
  let hiddenSize := 4
  let headDim := 4
  let numLayers := 2
  let numKVHeads := 2
  {
    hiddenSize       := hiddenSize
    numLayers        := numLayers
    numKVHeads       := numKVHeads
    headDim          := headDim
    vocabSize        := vocabSize
    ctxLen           := ctxLen
    prefillLen       := 0
    maxSlots         := maxSlots
    topK             := topK
    maxPrefillTokens := ctxLen
    embedTable       := mkU16Table (Array.replicate (vocabSize * hiddenSize) 0x3c00)
    cosTable         := mkU16Table (Array.replicate (ctxLen * (headDim / 2)) 0x3c00)
    sinTable         := mkU16Table (Array.replicate (ctxLen * (headDim / 2)) 0x0000)
    maskFP16         := 0xe3d0
    prefillChunks    := #[]
    decodeChunks     := #[{ rawOnnx := ByteArray.empty, layerStart := 0, layerCount := numLayers }]
    finalNorm        := none
    lmHeadChunks     := #[{ rawOnnx := ByteArray.empty, vocabStart := 0, vocabCount := vocabSize }]
  }

private def dummyCounts : LlmExecPlanCounts :=
  { prefillSteps := #[], decodeSteps := #[1], finalNormSteps := 0, lmHeadSteps := #[1] }

-- ============================================================================
-- Test Suite
-- ============================================================================

public def runLlmServerSpecTests (parallel : Bool) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]

  -- Test 1: fp16OrderKey strict monotonicity & exhaustive 65,536-pattern range check
  tasks := tasks.push (fun () => checkOk "llm-spec: fp16OrderKey strict monotonicity & sentinel bound" (do
    let ordered : List (String × UInt16) := [
      ("-Inf", 0xfc00),
      ("-65504", 0xfbff),
      ("-1.0", 0xbc00),
      ("-minSubnormal", 0x8001),
      ("+0.0", 0x0000),
      ("+minSubnormal", 0x0001),
      ("+1.0", 0x3c00),
      ("+65504", 0x7bff),
      ("+Inf", 0x7c00)
    ]
    if fp16OrderKey 0xfc00 != 0x03ff then
      throw s!"fp16OrderKey(-Inf) = {fp16OrderKey 0xfc00}, expected 0x03ff"
    if fp16OrderKey 0x7c00 != 0xfc00 then
      throw s!"fp16OrderKey(+Inf) = {fp16OrderKey 0x7c00}, expected 0xfc00"
    if fp16OrderKey 0x8000 != fp16OrderKey 0x0000 || fp16OrderKey 0x8000 != 0x8000 then
      throw s!"fp16OrderKey(-0.0)={fp16OrderKey 0x8000} != fp16OrderKey(+0.0)={fp16OrderKey 0x0000}"
    let mut prevName := ""
    let mut prevKey : UInt16 := 0
    for (name, bits) in ordered do
      let k := fp16OrderKey bits
      if k <= prevKey then
        throw s!"non-monotonic fp16OrderKey: {prevName} ({prevKey}) >= {name} ({k})"
      prevName := name
      prevKey := k
    -- Exhaustive check over all 65,536 FP16 bit patterns:
    -- every non-NaN pattern maps into [0x03FF, 0xFC00] with exact monotonic correspondence
    -- to f16Ord (neNorm u) (negative values offset by +32767 since -0.0 maps to +0.0 at 0x8000).
    for n in [:65536] do
      let u := n.toUInt16
      if !isF16NaN u then
        let k := fp16OrderKey u
        if k < 0x03ff || k > 0xfc00 then
          throw s!"non-NaN fp16 0x{n} produced out-of-range key {k}"
        let ord := f16Ord (neNorm u)
        let expected : Int := if ord < 0 then ord + 32767 else ord + 32768
        if (k.toNat : Int) != expected then
          throw s!"fp16OrderKey(0x{n}) = {k.toNat} != expected {expected}"
  ))

  -- Test 2: exactTopKFromLogits ordering, tie-breaking (-0.0 vs +0.0 & equal logits), and NaN fault
  tasks := tasks.push (fun () => checkOk "llm-spec: exactTopKFromLogits tie-breaking & immediate NaN fault" (do
    let logits : Array (UInt32 × UInt16) := #[
      (0, 0xbc00), -- -1.0
      (1, 0x8000), -- -0.0 (canonicalized to +0.0)
      (2, 0x3c00), -- +1.0
      (3, 0x0000), -- +0.0 (ties with tok 1 -> tok 1 wins!)
      (4, 0x3c00), -- +1.0 (ties with tok 2 -> tok 2 wins!)
      (5, 0xfc00), -- -Inf
      (6, 0x7c00)  -- +Inf
    ]
    match exactTopKFromLogits 5 logits with
    | .error badTok => throw s!"unexpected NaN fault at tok {badTok}"
    | .ok got =>
      let want : Array TopKEntry := #[
        { tokenId := 6, logitFp16 := 0x7c00 },
        { tokenId := 2, logitFp16 := 0x3c00 },
        { tokenId := 4, logitFp16 := 0x3c00 },
        { tokenId := 1, logitFp16 := 0x0000 }, -- -0.0 canonicalized to +0.0, lower tokenId than 3
        { tokenId := 3, logitFp16 := 0x0000 }
      ]
      if got != want then
        throw s!"exactTopKFromLogits mismatch: got {repr got}, expected {repr want}"
    -- NaN short-circuiting: returns FIRST NaN token ID even when another NaN follows
    let nanLogits : Array (UInt32 × UInt16) := #[
      (10, 0x3c00),
      (11, 0x7c01), -- sNaN (first NaN)
      (12, 0x7e00), -- qNaN (second NaN)
      (13, 0xfe01)  -- neg NaN
    ]
    match exactTopKFromLogits 3 nanLogits with
    | .ok res => throw s!"expected NaN error, got {repr res}"
    | .error badTok =>
      if badTok != 11 then
        throw s!"expected first NaN token 11, got {badTok}"

    -- Edge cases: K=1 all-(-Inf), K=V, and subnormal ordering (-0x8002 < -0x8001 < 0 < +0x0001 < +0x0002)
    match exactTopKFromLogits 1 #[(0, 0xfc00), (1, 0xfc00), (2, 0xfc00)] with
    | .ok got =>
      if got != #[{ tokenId := 0, logitFp16 := 0xfc00 }] then
        throw s!"K=1 all-(-Inf) mismatch: got {repr got}"
    | .error e => throw s!"K=1 all-(-Inf) unexpected error {e}"

    let subLogits : Array (UInt32 × UInt16) := #[
      (0, 0x8002), -- -2*minSubnormal
      (1, 0x0001), -- +minSubnormal
      (2, 0x8001), -- -minSubnormal
      (3, 0x0002)  -- +2*minSubnormal
    ]
    match exactTopKFromLogits 4 subLogits with
    | .ok got =>
      let wantSub : Array TopKEntry := #[
        { tokenId := 3, logitFp16 := 0x0002 },
        { tokenId := 1, logitFp16 := 0x0001 },
        { tokenId := 2, logitFp16 := 0x8001 },
        { tokenId := 0, logitFp16 := 0x8002 }
      ]
      if got != wantSub then
        throw s!"K=V subnormal ordering mismatch: got {repr got}, want {repr wantSub}"
    | .error e => throw s!"K=V subnormal unexpected error {e}"
  ))

  -- Test 3: PackEmbedDecode / PackEmbedPrefill / PackRoPEDecode / PackRoPEPrefill
  tasks := tasks.push (fun () => checkOk "llm-spec: packEmbed & packRoPE decode/prefill layouts + -0.0 canon" (do
    -- vocab=3, hidden=3 (with -0.0 in token 1 dim 1)
    let embed := mkU16Table #[
      0x3c00, 0x4000, 0x4200, -- tok 0
      0x4400, 0x8000, 0x4500, -- tok 1 (dim 1 = -0.0)
      0xbc00, 0xc000, 0x0001  -- tok 2
    ]
    let decEmb := packEmbedDecode embed 3 1
    let decBytes := surfaceToBytes decEmb
    if decBytes.length != llmSurfSpan 3 1 1 || decBytes.length != 3 * 64 then
      throw s!"packEmbedDecode byte size {decBytes.length} != {3 * 64}"
    let dDec : TensorDims := { c := 3, h := 1, w := 1 }
    if surfAt dDec decEmb 0 0 0 != some 0x4400 ||
       surfAt dDec decEmb 1 0 0 != some 0x0000 ||
       surfAt dDec decEmb 2 0 0 != some 0x4500 then
      throw "packEmbedDecode values or -0.0 canonicalization mismatch"
    if readBitsU16LE decBytes 0 != 0x4400 ||
       readBitsU16LE decBytes 64 != 0x0000 ||
       readBitsU16LE decBytes 128 != 0x4500 then
      throw "packEmbedDecode flat byte offset mismatch"

    let preEmb := packEmbedPrefill embed 3 #[2, 1]
    let preBytes := surfaceToBytes preEmb
    if preBytes.length != llmSurfSpan 3 1 2 || preBytes.length != 3 * 64 then
      throw s!"packEmbedPrefill byte size {preBytes.length} != {3 * 64}"
    -- dim 1: col 0 = tok 2 (0xc000), col 1 = tok 1 (-0.0 -> 0x0000)
    if readBitsU16LE preBytes 64 != 0xc000 || readBitsU16LE preBytes 66 != 0x0000 then
      throw "packEmbedPrefill byte offset / -0.0 canon mismatch"

    -- RoPE: ctxLen=3, headDim=4 => half=2
    let cosTab := mkU16Table #[
      0x3c00, 0x3800, -- pos 0
      0x8000, 0x3400, -- pos 1 (j=0 is -0.0)
      0x3000, 0x2c00  -- pos 2
    ]
    let sinTab := mkU16Table #[
      0x0000, 0x8000, -- pos 0
      0x3c00, 0xbc00, -- pos 1
      0x4000, 0xc000  -- pos 2
    ]
    let (cosDec, sinDec) := packRoPEDecode cosTab sinTab 1 4
    let cosDecB := surfaceToBytes cosDec
    let sinDecB := surfaceToBytes sinDec
    if cosDecB.length != llmSurfSpan 1 2 1 || sinDecB.length != 128 then
      throw s!"packRoPEDecode byte size mismatch: {cosDecB.length}, {sinDecB.length}"
    if readBitsU16LE cosDecB 0 != 0x0000 || readBitsU16LE cosDecB 64 != 0x3400 then
      throw "packRoPEDecode cos bytes mismatch"
    if readBitsU16LE sinDecB 0 != 0x3c00 || readBitsU16LE sinDecB 64 != 0xbc00 then
      throw "packRoPEDecode sin bytes mismatch"

    let (cosPre, sinPre) := packRoPEPrefill cosTab sinTab 1 2 4
    let cosPreB := surfaceToBytes cosPre
    let sinPreB := surfaceToBytes sinPre
    if cosPreB.length != llmSurfSpan 1 2 2 || sinPreB.length != 128 then
      throw s!"packRoPEPrefill byte size mismatch: {cosPreB.length}, {sinPreB.length}"
    -- j=0: pos 1 -> +0.0 (canon), pos 2 -> 0x3000; j=1: pos 1 -> 0x3400, pos 2 -> 0x2c00
    if readBitsU16LE cosPreB 0 != 0x0000 || readBitsU16LE cosPreB 2 != 0x3000 ||
       readBitsU16LE cosPreB 64 != 0x3400 || readBitsU16LE cosPreB 66 != 0x2c00 then
      throw "packRoPEPrefill cos bytes mismatch"
    if readBitsU16LE sinPreB 0 != 0x3c00 || readBitsU16LE sinPreB 2 != 0x4000 ||
       readBitsU16LE sinPreB 64 != 0xbc00 || readBitsU16LE sinPreB 66 != 0xc000 then
      throw "packRoPEPrefill sin bytes mismatch"
  ))

  -- Test 4: fillDecodeMask & fillPrefillMask
  tasks := tasks.push (fun () => checkOk "llm-spec: fillDecodeMask & fillPrefillMask causal patterns" (do
    let mv : UInt16 := 0xe3d0 -- -1000.0 approx
    let dDec : TensorDims := { c := 1, h := 1, w := 6 }
    -- pos = 2, ctxLen = 6: cols 0,1 = 0.0; cols 2,3,4 = mv; col 5 = 0.0
    let m2 := fillDecodeMask 2 6 mv
    let want2 : Array UInt16 := #[0, 0, mv, mv, mv, 0]
    for c in [:6] do
      let got := surfAt dDec m2 0 0 c
      if got != some (want2[c]!) then
        throw s!"fillDecodeMask(pos=2) col {c}: got {repr got}, expected {want2[c]!}"
    -- pos = 0, ctxLen = 6: cols 0..4 = mv; col 5 = 0.0
    let m0 := fillDecodeMask 0 6 mv
    let want0 : Array UInt16 := #[mv, mv, mv, mv, mv, 0]
    for c in [:6] do
      if surfAt dDec m0 0 0 c != some (want0[c]!) then
        throw s!"fillDecodeMask(pos=0) col {c} mismatch"
    -- pos = 5 (ctxLen - 1): all cols 0.0
    let m5 := fillDecodeMask 5 6 mv
    for c in [:6] do
      if surfAt dDec m5 0 0 c != some 0 then
        throw s!"fillDecodeMask(pos=5) col {c} expected 0"

    -- fillPrefillMask: p0 = 1, prefillLen = 2, ctxLen = 6 => pPre = 4
    -- row 0: [0..0]=0, [1..3]=mv, [4..4]=0, [5..5]=mv
    -- row 1: [0..0]=0, [1..3]=mv, [4..5]=0
    let dPre : TensorDims := { c := 1, h := 2, w := 6 }
    let mp := fillPrefillMask 1 2 6 mv
    let wantR0 : Array UInt16 := #[0, mv, mv, mv, 0, mv]
    let wantR1 : Array UInt16 := #[0, mv, mv, mv, 0, 0]
    for c in [:6] do
      if surfAt dPre mp 0 0 c != some (wantR0[c]!) then
        throw s!"fillPrefillMask row 0 col {c} mismatch"
      if surfAt dPre mp 0 1 c != some (wantR1[c]!) then
        throw s!"fillPrefillMask row 1 col {c} mismatch"
    -- fillPrefillMask boundary p0 = 0 (all prefix slots masked) and p0 = pPre = 4 (no prefix slots masked)
    let mp0 := fillPrefillMask 0 2 6 mv
    let wantP0R0 : Array UInt16 := #[mv, mv, mv, mv, 0, mv]
    let wantP0R1 : Array UInt16 := #[mv, mv, mv, mv, 0, 0]
    for c in [:6] do
      if surfAt dPre mp0 0 0 c != some (wantP0R0[c]!) || surfAt dPre mp0 0 1 c != some (wantP0R1[c]!) then
        throw s!"fillPrefillMask(p0=0) col {c} mismatch"
    let mpFull := fillPrefillMask 4 2 6 mv
    let wantPFR0 : Array UInt16 := #[0, 0, 0, 0, 0, mv]
    let wantPFR1 : Array UInt16 := #[0, 0, 0, 0, 0, 0]
    for c in [:6] do
      if surfAt dPre mpFull 0 0 c != some (wantPFR0[c]!) || surfAt dPre mpFull 0 1 c != some (wantPFR1[c]!) then
        throw s!"fillPrefillMask(p0=pPre) col {c} mismatch"
  ))

  -- Test 5: writeKVDecodeSlot (incl. pos = ctxLen - 1 no-op!), writeKVPrefillBlock, copyKVCacheToPrefill, NaN scan
  tasks := tasks.push (fun () => checkOk "llm-spec: KV cache write/copy ops & pos=ctxLen-1 no-op" (do
    let hKv := 2
    let ctxLen := 5
    let cacheSlots := ctxLen - 1 -- 4
    let headDim := 2
    let dCache : TensorDims := { c := hKv, h := cacheSlots, w := headDim }
    let dNew1 : TensorDims := { c := hKv, h := 1, w := headDim }
    let cache0 := llmZeroSurface hKv cacheSlots headDim
    let newTok := surfaceOf dNew1 fun h _ col =>
      if h.val == 0 && col.val == 0 then 0x8000 -- -0.0 should canonicalize to +0.0
      else (0x3c00 + h.val * 0x100 + col.val).toUInt16
    let cache1 := writeKVDecodeSlot cache0 newTok 1 hKv cacheSlots headDim
    if surfAt dCache cache1 0 1 0 != some 0x0000 ||
       surfAt dCache cache1 0 1 1 != some 0x3c01 ||
       surfAt dCache cache1 1 1 0 != some 0x3d00 ||
       surfAt dCache cache1 1 1 1 != some 0x3d01 then
      throw "writeKVDecodeSlot at pos=1 wrote wrong values"
    -- Row 0 and Row 2 remain 0
    if surfAt dCache cache1 0 0 1 != some 0x0000 ||
       surfAt dCache cache1 1 2 0 != some 0x0000 then
      throw "writeKVDecodeSlot clobbered neighboring rows"
    -- Explicit no-op at pos = ctxLen - 1 (= cacheSlots = 4)
    let cacheNoOp := writeKVDecodeSlot cache1 newTok cacheSlots hKv cacheSlots headDim
    if cacheNoOp != cache1 then
      throw "writeKVDecodeSlot at pos = ctxLen - 1 was not a no-op"

    -- writeKVPrefillBlock: p0 = 3, prefillLen = 2, cacheSlots = 4 => writes only row 3 (with -0.0 canon), skips row 4
    let dNew2 : TensorDims := { c := hKv, h := 2, w := headDim }
    let preNew := surfaceOf dNew2 fun h r col =>
      if h.val == 0 && r.val == 0 && col.val == 0 then 0x8000
      else (0x4000 + h.val * 0x100 + r.val * 0x10 + col.val).toUInt16
    let cache2 := writeKVPrefillBlock cache1 preNew 3 2 hKv cacheSlots headDim
    if surfAt dCache cache2 0 3 0 != some 0x0000 ||
       surfAt dCache cache2 0 3 1 != some 0x4001 ||
       surfAt dCache cache2 1 3 1 != some 0x4101 ||
       surfAt dCache cache2 0 1 1 != some 0x3c01 then
      throw "writeKVPrefillBlock failed to write/canonicalize row 3 or clobbered row 1"

    -- copyKVCacheToPrefill: p0 = 2, prefillSlots = 3 => copies rows 0..1, zeroes row 2 (even if persist has data at row 2/3!)
    let cacheWithRow2 := writeKVDecodeSlot cache2 newTok 2 hKv cacheSlots headDim
    let preCopied := copyKVCacheToPrefill cacheWithRow2 2 hKv cacheSlots 3 headDim
    let dPre : TensorDims := { c := hKv, h := 3, w := headDim }
    if surfAt dPre preCopied 0 1 1 != some 0x3c01 ||
       surfAt dPre preCopied 1 1 0 != some 0x3d00 then
      throw "copyKVCacheToPrefill did not copy row 1"
    if surfAt dPre preCopied 0 2 1 != some 0x0000 ||
       surfAt dPre preCopied 1 2 0 != some 0x0000 then
      throw "copyKVCacheToPrefill failed to leave rows >= p0 cleanly zeroed"

    -- unpackLmHeadChunkLogits + firstNaNInSurface / firstNaNInSurfaces
    let dLog : TensorDims := { c := 3, h := 1, w := 1 }
    let logSurf := surfaceOf dLog fun c _ _ =>
      if c.val == 0 then 0x3c00 else if c.val == 1 then 0x7e00 else 0x4000
    let unpacked := unpackLmHeadChunkLogits logSurf 100 3
    if unpacked != #[(100, 0x3c00), (101, 0x7e00), (102, 0x4000)] then
      throw s!"unpackLmHeadChunkLogits mismatch: {repr unpacked}"
    if firstNaNInSurface logSurf != some 32 then -- ch=1 starts at byte 64 => cell index 32
      throw s!"firstNaNInSurface got {repr (firstNaNInSurface logSurf)}, expected some 32"
    if firstNaNInSurfaces #[cache0, logSurf] != some (cache0.size + 32) then
      throw "firstNaNInSurfaces cumulative offset mismatch"
    -- +-Inf and -0.0 are NOT NaN in firstNaNInSurface
    let infSurf := surfaceOf dLog fun c _ _ =>
      if c.val == 0 then 0x7c00 else if c.val == 1 then 0xfc00 else 0x8000
    if firstNaNInSurface infSurf != none then
      throw s!"firstNaNInSurface flagged +-Inf/-0.0 as NaN: {repr (firstNaNInSurface infSurf)}"
  ))

  -- Test 6: llmShmSlotLayout well-formedness for B_max ∈ {2, 4}, K ∈ {1, 8, 64}
  tasks := tasks.push (fun () => checkOk "llm-spec: llmShmSlotLayout satisfies shmSlotLayoutWellFormed" (do
    for maxSlots in [2, 4] do
      for topK in [1, 8, 64] do
        let lay := llmShmSlotLayout maxSlots topK
        if !checkShmWellFormedBool lay then
          throw s!"llmShmSlotLayout({maxSlots}, {topK}) failed shmSlotLayoutWellFormed: {repr lay}"
        if lay.inOffset != 0 || lay.inBytes != 64 || lay.outOffset != 64 then
          throw s!"llmShmSlotLayout({maxSlots}, {topK}) unexpected window offsets: {repr lay}"
        if lay.outBytes % 64 != 0 || lay.slotStride % 64 != 0 then
          throw s!"llmShmSlotLayout({maxSlots}, {topK}) not 64B-aligned: {repr lay}"
        let wantOut := alignUp64 (16 + 8 * topK)
        if lay.outBytes != wantOut then
          throw s!"llmShmSlotLayout({maxSlots}, {topK}) outBytes={lay.outBytes} != {wantOut}"
  ))

  -- Test 7: encodeSlotTopKBytes exact header + entries + alignment for .ok and .nanReset
  tasks := tasks.push (fun () => checkOk "llm-spec: encodeSlotTopKBytes exact layout for .ok and .nanReset" (do
    for topK in [1, 8, 64] do
      let wantLen := alignUp64 (16 + 8 * topK)
      let entries : Array TopKEntry := Array.ofFn (n := topK) fun i =>
        { tokenId := (1000 + i.val).toUInt32, logitFp16 := (0x3c00 + i.val).toUInt16 }
      let okBytes := encodeSlotTopKBytes topK (.ok entries)
      if okBytes.length != wantLen then
        throw s!"encodeSlotTopKBytes(.ok, K={topK}) len {okBytes.length} != {wantLen}"
      if readBitsU32LE okBytes 0 != LLM_STATUS_OK ||
         readBitsU32LE okBytes 4 != topK.toUInt32 ||
         readBitsU32LE okBytes 8 != 0 ||
         readBitsU32LE okBytes 12 != 0 then
        throw s!"encodeSlotTopKBytes(.ok, K={topK}) header mismatch"
      for i in [:topK] do
        let off := 16 + 8 * i
        if readBitsU32LE okBytes off != (1000 + i).toUInt32 ||
           readBitsU16LE okBytes (off + 4) != (0x3c00 + i).toUInt16 ||
           readBitsU16LE okBytes (off + 6) != 0 then
          throw s!"encodeSlotTopKBytes(.ok, K={topK}) entry {i} mismatch"
      for b in okBytes.drop (16 + 8 * topK) do
        if b != 0#8 then
          throw s!"encodeSlotTopKBytes(.ok, K={topK}) non-zero trailing pad"

      let nanBytes := encodeSlotTopKBytes topK (.nanReset 3 77)
      if nanBytes.length != wantLen then
        throw s!"encodeSlotTopKBytes(.nanReset, K={topK}) len {nanBytes.length} != {wantLen}"
      if readBitsU32LE nanBytes 0 != LLM_STATUS_NAN_RESET ||
         readBitsU32LE nanBytes 4 != 0 ||
         readBitsU32LE nanBytes 8 != 3 ||
         readBitsU32LE nanBytes 12 != 77 then
        throw s!"encodeSlotTopKBytes(.nanReset, K={topK}) header mismatch"
      for b in nanBytes.drop 16 do
        if b != 0#8 then
          throw s!"encodeSlotTopKBytes(.nanReset, K={topK}) non-zero body/pad"
  ))

  -- Test 8: llmServerSpecStep upfront rejections & freeSlot reset
  tasks := tasks.push (fun () => checkOk "llm-spec: llmServerSpecStep upfront rejections & freeSlot" (do
    let spec := mkDummyModelSpec 2 8 16 4
    let σ0 := initLlmServerState spec
    let expectReject (label : String) (req : LlmServerReq) (wantErr : UInt32) : Except String Unit :=
      match llmServerSpecStep spec dummyCounts σ0 req with
      | .reject got =>
        if got != wantErr then throw s!"{label}: got err {got}, expected {wantErr}"
        else pure ()
      | .ok _ _ _ => throw s!"{label}: expected reject {wantErr}, got ok"

    -- prefillChunk rejections
    expectReject "prefill bad slot" (.prefillChunk 1 2 0 [1]) ERR_BAD_SLOT
    expectReject "prefill empty tokens" (.prefillChunk 2 0 0 []) ERR_BAD_POS
    expectReject "prefill wrong pos" (.prefillChunk 3 0 1 [1]) ERR_BAD_POS
    expectReject "prefill exceeds ctxLen" (.prefillChunk 4 0 0 [0, 1, 2, 3, 4, 5, 6, 7, 8]) ERR_BAD_POS
    expectReject "prefill bad token id" (.prefillChunk 5 0 0 [1, 16]) ERR_BAD_POS

    -- decodeBatch rejections
    expectReject "decode empty batch" (.decodeBatch 10 0 []) ERR_BAD_SLOT
    expectReject "decode bad slot" (.decodeBatch 11 0 [{ kvSlot := 2, pos := 0, token := 1 }]) ERR_BAD_SLOT
    expectReject "decode duplicate slots" (.decodeBatch 12 0 [
      { kvSlot := 0, pos := 0, token := 1 },
      { kvSlot := 0, pos := 0, token := 2 }
    ]) ERR_BAD_SLOT
    expectReject "decode wrong pos on item 1" (.decodeBatch 13 0 [
      { kvSlot := 0, pos := 0, token := 1 },
      { kvSlot := 1, pos := 1, token := 2 }
    ]) ERR_BAD_POS
    expectReject "decode bad token on item 1" (.decodeBatch 14 0 [
      { kvSlot := 0, pos := 0, token := 1 },
      { kvSlot := 1, pos := 0, token := 16 }
    ]) ERR_BAD_POS
    expectReject "decode unknown flags=2" (.decodeBatch 15 0 [
      { kvSlot := 0, pos := 0, token := 1, flags := 2 }
    ]) ERR_BAD_POS
    expectReject "decode unknown flags=3" (.decodeBatch 16 0 [
      { kvSlot := 0, pos := 0, token := 1, flags := 3 }
    ]) ERR_BAD_POS

    -- Error-priority tie-breakers: ERR_BAD_SLOT takes precedence over ERR_BAD_POS
    expectReject "prefill bad slot + bad pos/empty -> ERR_BAD_SLOT"
      (.prefillChunk 17 2 99 []) ERR_BAD_SLOT
    expectReject "decode bad slot + bad pos -> ERR_BAD_SLOT"
      (.decodeBatch 18 0 [
        { kvSlot := 0, pos := 99, token := 999, flags := 7 },
        { kvSlot := 2, pos := 0, token := 0 }
      ]) ERR_BAD_SLOT
    expectReject "decode duplicate slots + bad pos -> ERR_BAD_SLOT"
      (.decodeBatch 19 0 [
        { kvSlot := 0, pos := 99, token := 0 },
        { kvSlot := 0, pos := 0, token := 0 }
      ]) ERR_BAD_SLOT

    -- freeSlot rejection & acceptance
    expectReject "freeSlot bad slot" (.freeSlot 20 2) ERR_BAD_SLOT
    let dirtySlot : LlmKvSlotState := {
      pos := 3
      kCache := (σ0.slots[1]!).kCache
      vCache := (σ0.slots[1]!).vCache
      lastTopK := some (.nanReset 0 5)
    }
    let σDirty := σ0.setSlot 1 dirtySlot
    match llmServerSpecStep spec dummyCounts σDirty (.freeSlot 21 1) with
    | .ok σ' resp execs =>
      if resp != .freeOk 21 1 || execs != 0 then
        throw s!"freeSlot unexpected resp/execs: {repr resp}, {execs}"
      if σ'.getSlot? 1 != some (initLlmKvSlotState spec) then
        throw "freeSlot did not reset slot 1 to initLlmKvSlotState"
      if σ'.getSlot? 0 != σDirty.getSlot? 0 then
        throw "freeSlot mutated unrelated slot 0"
    | .reject err => throw s!"freeSlot unexpectedly rejected with {err}"

    -- badTag rejections (including TAG_RUN_SLOT which is unsupported on LLM servers)
    expectReject "badTag TAG_RUN_SLOT" (.badTag { tag := TAG_RUN_SLOT, reqId := 30 }) ERR_BAD_TAG
    expectReject "badTag unknown 99" (.badTag { tag := 99, reqId := 31 }) ERR_BAD_TAG

    -- fp16TableCleanBool sanity check
    if !fp16TableCleanBool spec.embedTable then
      throw "clean embedTable failed fp16TableCleanBool"
    if fp16TableCleanBool (mkU16Table #[0x3c00, 0x8000]) then
      throw "table containing -0.0 passed fp16TableCleanBool"
    if fp16TableCleanBool (mkU16Table #[0x3c00, 0x7e00]) then
      throw "table containing NaN passed fp16TableCleanBool"
  ))

  runTasks parallel tasks

end LlmServerSpecTests
