module

public import Vane.Spec.OnnxGraphSem
public import Vane.WeightTemplate
public import Vane.IR.Rewrite
import Vane.IR.Passes.LayoutLift
import Vane.Spec.FrozenFusion

public section

/-!
# Verified ONNX Frontend Lowering (`Vane.Frontend.Lower`)

Verified ONNX → CoreIR → `layoutLiftCore` → `fuseConvActBitExactCore` → `dce` → `viewSimplify` →
`fuseMatmulTransposeBitExactLoop` → `lowerCoreToAne` → `VerifiedUnifiedChain` compiler pipeline
(`compileOnnxBytes`), supporting static FP16, `INT64`, `FLOAT32` (cast to FP16), and quantized
(`UINT8`/`INT8`/`UINT4`/`INT4`) initializers, zero-`Float` compile-time FP16/`INT64` constant and
shape folding, deferred rank-5 symbolic view-chain collapsing (`Reshape`, `Transpose`, `Identity`,
`Gather`, `Split` + `Squeeze`, `Slice` + `Reshape`), and 45 ONNX operators:
`DequantizeLinear` (opset ≥ 19 for FP16 scale/output, opset ≥ 21 for `INT4`/`UINT4` and
`block_size = 0`, 4D/3D/2D weights), `Cast` (static `UINT8`/`UINT4` → `INT64` with `to = 7`,
optional `saturate ∈ {0, 1}` for opset ≥ 19, opset ≥ 21 for `UINT4`, plus static/runtime
`FLOAT32` → `FLOAT16`, `FLOAT16` → `FLOAT16`, and `INT64` → `INT64`), `Gather` (palettized
`pal1`–`pal8` with 1D finite FP16 codebook, `INT64` or `Cast` indices, `axis ∈ {0, -1}`, 4D/3D/2D
weights consumed by native quantized `Conv`, 1D-`Conv`, and static `Gemm`, plus static `INT64`
shape-graph `Gather` and runtime activation `Gather` on 4D/3D/2D and rank-5 symbolic views),
`Constant` (opset ≥ 9, FP16/`INT64`/`FLOAT32`), `Shape` (opset ≥ 1, with `start`/`end` for opset
≥ 15), `Identity` (opset ≥ 1, across runtime, static FP16/`INT64`/`FLOAT32`, and rank-5 views),
`ConstantOfShape` (opset ≥ 9), `Expand` (opset ≥ 8, static `INT64`/FP16 and runtime FP16 4D/3D/2D),
`Relu`, `Clip`, `Sigmoid` (4D/3D/2D), `Tanh` (opset ≥ 6, 4D/3D/2D), `HardSigmoid`, `HardSwish`,
`Gelu` (opset ≥ 20), `Erf` (opset ≥ 9, 4D/3D/2D), `Pow` (opset ≥ 7, static scalar exponents
`{2.0, 1.0, 0.5, -0.5, -1.0, 3.0}`), `Reciprocal`, `Sqrt`, `Neg` (opset ≥ 6), `Sub`, `Add`, `Mul`,
`Div`, `Conv` (2D 4D, 1D 3D, and power-of-two patchify `4×4 s=4` / `8×8 s=8` / `16×16 s=16` FP16 +
quantized/palettized), `GlobalAveragePool`, `ReduceMean` (opset `< 18` & `≥ 18`), `Softmax`
(opset ≥ 13), `LayerNormalization` (opset ≥ 17), `RMSNormalization` (opset ≥ 23),
`GroupNormalization` (opset ≥ 21), `BatchNormalization` (opset ≥ 9), `MaxPool`, `AveragePool`
(`ceil_mode ∈ {0, 1}`), `Flatten`, `Gemm`, `Concat` (4D channel-axis and general normalized `axis`
with activation and/or FP16 initializer operands, plus static `INT64`), `Reshape` (opset ≥ 5,
including non-32-aligned W flatten and rank-5 symbolic views), `Transpose` (including proved
chunked 3D/4D `> 128` and rank-5 symbolic views), `Slice` (opset ≥ 10, including rank-5 symbolic
views), `Split` (opset ≥ 13 & ≥ 18, multi-output, including rank-5 symbolic views), `Unsqueeze`
(opset ≥ 13), `Squeeze` (opset ≥ 13), constant `Pad` (opset ≥ 11), and dynamic batched `MatMul`
(2D/3D/4D with activation and/or FP16 initializer operands).

No unproved IR pass runs inside `compileOnnxBytes`: `layoutLiftCore` selectively lifts static-weight
3D `MatMul` projections into channels-first `1×1` `Conv` with proved `0 ULP` twin propagation,
`fuseConvActBitExactCore` gates `Conv + Act` fusion on `isBitExactConvAct`,
`fuseMatmulTransposeBitExactLoop` gates 4D `MatMul + Transpose` fusion per-node on exact
`GraphBitExactMatmul4D` tile bounds (`m > 1 ∧ k ≤ 128` for LHS, `k > 1 ∧ n ≤ 128` for RHS,
`perm = #[0, 1, 3, 2]`), and `dce`/`viewSimplify` are composed into
`e2e_core_to_chain_concurrent_sound` and `e2e_core_to_tiledWithViews_concurrent_sound`.
Soundness of `compileOnnxBytes` against `Vane.Spec.evalOnnxBytes` is proved end-to-end in
`Vane/Proofs/E2E.lean`.
-/

namespace Vane.Frontend.Lower

open Vane.TaskStream
open Vane.Pe
open Vane.Quant
open Vane.IR
open Vane.Ane
open Vane.Backend.LayoutSelect
open Vane.Backend.SyncAndEmit
open Vane.Backend.Partition
open Vane.Backend.SpatialTile
open Vane.UnifiedChain
open Vane.Frontend.Onnx
open Vane.Pool
open Vane.Spec

/-- Association-list map from ONNX tensor name to `(CoreIR ValueId, static logical shape, isConst)`. -/
abbrev OnnxLowerMap := List (String × ValueId × List Nat × Bool)

/-- Look up an ONNX tensor name in the lowering symbol table. -/
def lookupLowerMap : OnnxLowerMap → String → Option (ValueId × List Nat × Bool)
  | [], _ => none
  | (k, v) :: rest, name => if k == name then some v else lookupLowerMap rest name

/-- Lowered dequantized quantized-weight entry produced by `DequantizeLinear`, tracking the
    emitted `CoreOp.dequantize` output `ValueId`, original ONNX weight shape (`[Cout, Cin, Kh, Kw]`
    or `[Cout, Cin]`), `QuantWeightSpec`, and validated `QuantConvWeights`. -/
structure OnnxDeqLowerEntry where
  vid : ValueId
  shape : List Nat
  qSpec : QuantWeightSpec
  qWeights : QuantConvWeights

/-- Association-list map from ONNX tensor name to lowered dequantized weight entry. -/
abbrev OnnxDeqLowerMap := List (String × OnnxDeqLowerEntry)

/-- Look up a lowered dequantized weight entry by `name`. -/
def lookupDeqLowerMap : OnnxDeqLowerMap → String → Option OnnxDeqLowerEntry
  | [], _ => none
  | (k, v) :: rest, name => if k == name then some v else lookupDeqLowerMap rest name

/-- Check that none of `outs` collides with a lowered dequantized weight name in `deqMp`. -/
def checkOutputsDisjointFromDeqLower (deqMp : OnnxDeqLowerMap) :
    List String → Except String Unit
  | [] => .ok ()
  | name :: rest =>
    if !name.isEmpty && (lookupDeqLowerMap deqMp name).isSome then
      .error s!"lowerOnnxToCore: duplicate SSA tensor name '{name}'"
    else
      checkOutputsDisjointFromDeqLower deqMp rest

/-- Register validated ONNX inputs sequentially as CoreIR SSA values `0 .. inSpecs.length - 1`. -/
def registerOnnxInputs :
    List OnnxInputSpec → Nat → OnnxLowerMap → List (ValueId × String × TensorType) →
    (Nat × OnnxLowerMap × List (ValueId × String × TensorType))
  | [], nextVid, mp, acc => (nextVid, mp, acc.reverse)
  | spec :: rest, nextVid, mp, acc =>
    let ty : TensorType := { shape := (onnxShapeToCoreShape spec.shape).toArray, dtype := .fp16 }
    registerOnnxInputs rest (nextVid + 1) ((spec.name, nextVid, spec.shape, false) :: mp)
      ((nextVid, spec.name, ty) :: acc)

/-- Register validated static FP16 ONNX initializers as `CoreOp.const (.fp16 bytes)` nodes.
    Returns `(nextVid', mp', revInitNodes)` ready to pass as `acc` to `lowerOnnxNodes`. -/
def registerOnnxInitializers :
    List OnnxInitSpec → Nat → OnnxLowerMap → List (IRNode CoreOp) →
    (Nat × OnnxLowerMap × List (IRNode CoreOp))
  | [], nextVid, mp, acc => (nextVid, mp, acc)
  | spec :: rest, nextVid, mp, acc =>
    let outTy : TensorType := { shape := spec.shape.toArray, dtype := .fp16 }
    let coreNode : IRNode CoreOp := {
      name := spec.name
      op := .const (.fp16 spec.fp16Bytes)
      inputs := #[]
      outputs := #[(nextVid, outTy)]
    }
    registerOnnxInitializers rest (nextVid + 1)
      ((spec.name, nextVid, spec.shape, true) :: mp) (coreNode :: acc)

/-- Validate that an output tensor name is non-empty and not already bound in `mp`. -/
def checkOutFresh (opName : String) (mp : OnnxLowerMap) (outName : String) : Except String Unit := do
  if outName.isEmpty then
    throw s!"lowerOnnxToCore: {opName} output name is empty"
  if (lookupLowerMap mp outName).isSome then
    throw s!"lowerOnnxToCore: duplicate SSA tensor name '{outName}'"

/-- Look up a non-constant activation tensor in `mp`. -/
def lookupActivation (opName : String) (mp : OnnxLowerMap) (name : String) :
    Except String (ValueId × List Nat) := do
  let some (vid, shape, isConst) := lookupLowerMap mp name
    | throw s!"lowerOnnxToCore: unknown {opName} input tensor '{name}'"
  if isConst then
    throw s!"lowerOnnxToCore: {opName} on constant initializer '{name}' is unsupported"
  pure (vid, shape)

/-- Look up any FP16 tensor (activation or static FP16 initializer) in `mp`. -/
def lookupAnyTensor (opName : String) (mp : OnnxLowerMap) (name : String) :
    Except String (ValueId × List Nat × Bool) := do
  let some info := lookupLowerMap mp name
    | throw s!"lowerOnnxToCore: unknown {opName} input tensor '{name}'"
  pure info

/-- Look up a list of FP16 tensors (activations and/or static FP16 initializers) in `mp`. -/
def lookupAnyTensors (opName : String) (mp : OnnxLowerMap) :
    List String → Except String (List (ValueId × List Nat × Bool))
  | [] => .ok []
  | name :: rest => do
    let info ← lookupAnyTensor opName mp name
    let tail ← lookupAnyTensors opName mp rest
    pure (info :: tail)

/-- Look up a static FP16 constant initializer tensor in `mp`. -/
def lookupConstTensor (opName : String) (mp : OnnxLowerMap) (name : String) :
    Except String (ValueId × List Nat) := do
  let some (vid, shape, isConst) := lookupLowerMap mp name
    | throw s!"lowerOnnxToCore: unknown {opName} constant tensor '{name}'"
  if !isConst then
    throw s!"lowerOnnxToCore: {opName} tensor '{name}' must be a static FP16 initializer"
  pure (vid, shape)

/-- Resolve an optional static FP16 initializer tensor name (e.g. `Conv` or `Gemm` bias). -/
def lookupOptionalConstInit (opName : String) (mp : OnnxLowerMap) (name? : Option String) :
    Except String (Option (ValueId × List Nat)) :=
  match name? with
  | none => pure none
  | some nm => do
    let info ← lookupConstTensor opName mp nm
    pure (some info)

/-- Extract the optional third input name of an ONNX node (e.g. `Conv` or `Gemm` bias). -/
def optionalInputName (nd : OnnxNode) : Option String :=
  if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none

/-- Extract `[1, C, H, W]` dimensions from a 4D unit-batch shape. -/
def expectShape1CHW (opName : String) (sh : List Nat) : Except String (Nat × Nat × Nat) :=
  match sh with
  | [1, c, h, w] => pure (c, h, w)
  | _ => throw s!"lowerOnnxToCore: {opName} expects 4D [1, C, H, W] input, got {sh}"

/-- Extract `C` from a `[1, C, 1, 1]` shape. -/
def expectShape1C11 (opName : String) (sh : List Nat) : Except String Nat :=
  match sh with
  | [1, c, 1, 1] => pure c
  | _ => throw s!"lowerOnnxToCore: {opName} expects 4D [1, C, 1, 1] input, got {sh}"

/-- Extract `C` from a 2D `[1, C]` shape. -/
def expectShape1C (opName : String) (sh : List Nat) : Except String Nat :=
  match sh with
  | [1, c] => pure c
  | _ => throw s!"lowerOnnxToCore: {opName} expects 2D [1, C] input, got {sh}"

/-- Extract `(R, C)` from a 2D `[R, C]` shape. -/
def expectShape2D (opName : String) (sh : List Nat) : Except String (Nat × Nat) :=
  match sh with
  | [r, c] => pure (r, c)
  | _ => throw s!"lowerOnnxToCore: {opName} expects 2D [R, C] tensor, got {sh}"

/-- Look up a validated static FP16 ONNX initializer descriptor by name. -/
def lookupOnnxInitSpec : List OnnxInitSpec → String → Option OnnxInitSpec
  | [], _ => none
  | spec :: rest, name => if spec.name == name then some spec else lookupOnnxInitSpec rest name

/-- Encode an array of FP16 words as a little-endian `ByteArray` of length `2 * words.size`. -/
def wordsToFp16Bytes (words : Array UInt16) : ByteArray :=
  ByteArray.mk (Array.ofFn (n := 2 * words.size) fun j =>
    let w := words[j.val / 2]'(by omega)
    if j.val % 2 == 0 then w.toUInt8 else (w >>> 8).toUInt8)

/-- Encode `n` repeated copies of FP16 word `fillWord` as a little-endian `ByteArray` of length `2 * n`. -/
def repeatFillBytes (fillWord : UInt16) (n : Nat) : ByteArray :=
  let lo := fillWord.toUInt8
  let hi := (fillWord >>> 8).toUInt8
  ByteArray.mk (Array.ofFn (n := 2 * n) fun j =>
    if j.val % 2 == 0 then lo else hi)

/-- Validate optional ONNX `Gemm` bias shape `[cout]`. -/
def checkGemmBiasShape (cInfo? : Option (ValueId × List Nat)) (cout : Nat) : Except String Unit :=
  match cInfo? with
  | none => pure ()
  | some (_, cShape) =>
    if cShape != [cout] then
      throw s!"lowerOnnxToCore: Gemm bias shape {cShape} != [{cout}]"
    else
      pure ()

/-- Maximum channel count for a single multi-pass ANE PE reduction task (`sH > 1 || W > 512`).
    Hardware partial-sum SRAM holds 384 channels (`0..383`). -/
def maxMultiPassPeReduceChannels : Nat := 384

/-- Recursively emit C-axis `slice` + `reduce .mean #[2, 3]` pairs covering `[c0, c)` in chunks of
    at most `maxMultiPassPeReduceChannels` (384) channels. Returns `(nextVid', nodesForward, redVidsForward)`. -/
def buildGapSplitChunks (baseName : String) (inVid : ValueId) (c h w c0 nextVid : Nat) :
    Nat × List (IRNode CoreOp) × List ValueId :=
  if c0 < c then
    let dc := min maxMultiPassPeReduceChannels (c - c0)
    let c1 := c0 + dc
    let sVid := nextVid
    let rVid := nextVid + 1
    let sliceNode : IRNode CoreOp := {
      name := s!"{baseName}_cslice_{c0}"
      op := .slice #[0, c0, 0, 0] #[1, c1, h, w] #[1, 1, 1, 1]
      inputs := #[inVid]
      outputs := #[(sVid, { shape := #[1, dc, h, w], dtype := .fp16 })]
    }
    let redNode : IRNode CoreOp := {
      name := s!"{baseName}_red_{c0}"
      op := .reduce .mean #[2, 3] true 0
      inputs := #[sVid]
      outputs := #[(rVid, { shape := #[1, dc, 1, 1], dtype := .fp16 })]
    }
    let (nvRest, nodesRest, rVidsRest) := buildGapSplitChunks baseName inVid c h w c1 (nextVid + 2)
    (nvRest, sliceNode :: redNode :: nodesRest, rVid :: rVidsRest)
  else
    (nextVid, [], [])
termination_by c - c0
decreasing_by
  simp only [maxMultiPassPeReduceChannels]
  omega

/-- Build chunked `.slice` (axis 2) + `.transpose #[0, 1, 3, 2]` nodes covering `[off, h)` in
    chunks of size `≤ 128` (every non-final chunk has size `128`, a multiple of 32), returning
    `(nextVid', chunkVids, chunkNodes)`. -/
def emitChunkedTransposeHWChunks (baseName : String) (inVid : ValueId) (c h w : Nat) :
    Nat → Nat → Nat → Nat × List ValueId × List (IRNode CoreOp)
  | 0, _, nextVid => (nextVid, [], [])
  | fuel + 1, off, nextVid =>
    if off >= h then (nextVid, [], [])
    else
      let chunk := min 128 (h - off)
      let slVid := nextVid
      let trVid := nextVid + 1
      let slNode : IRNode CoreOp := {
        name := s!"{baseName}_sl_{off}"
        op := .slice #[0, 0, off, 0] #[1, c, off + chunk, w] #[1, 1, 1, 1]
        inputs := #[inVid]
        outputs := #[(slVid, { shape := #[1, c, chunk, w], dtype := .fp16 })]
      }
      let trNode : IRNode CoreOp := {
        name := s!"{baseName}_tr_{off}"
        op := .transpose #[0, 1, 3, 2]
        inputs := #[slVid]
        outputs := #[(trVid, { shape := #[1, c, w, chunk], dtype := .fp16 })]
      }
      let (nv', vidsRest, ndsRest) :=
        emitChunkedTransposeHWChunks baseName inVid c h w fuel (off + chunk) (nextVid + 2)
      (nv', trVid :: vidsRest, slNode :: trNode :: ndsRest)

/-- Emit a 4D `[1, c, h, w] → [1, c, w, h]` transpose (`perm = #[0, 1, 3, 2]`).
    - When `h ≤ 128`: emits a single `.transpose #[0, 1, 3, 2]` (fast path preserving
      `fuseMatmulTransposeBitExactLoop`).
    - When `h > 128`: slices axis 2 into chunks of size `≤ 128` (non-final chunks have size
      `128`, keeping W-concat prefix offsets 32-element / 64-byte aligned), transposes each
      chunk (`tc ≤ 128`), and joins along axis 3 via `.concat 3`. -/
def emitChunkedTransposeHW (baseName : String) (inVid : ValueId) (c h w nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  if h <= 128 then
    let outVid := nextVid
    let trNode : IRNode CoreOp := {
      name := baseName
      op := .transpose #[0, 1, 3, 2]
      inputs := #[inVid]
      outputs := #[(outVid, { shape := #[1, c, w, h], dtype := .fp16 })]
    }
    (nextVid + 1, outVid, [trNode])
  else
    let (nv1, chunkVids, chunkNds) :=
      emitChunkedTransposeHWChunks baseName inVid c h w h 0 nextVid
    let outVid := nv1
    let catNode : IRNode CoreOp := {
      name := baseName
      op := .concat 3
      inputs := chunkVids.toArray
      outputs := #[(outVid, { shape := #[1, c, w, h], dtype := .fp16 })]
    }
    (nv1 + 1, outVid, chunkNds ++ [catNode])

/-- Build chunked `.slice` (axis 1) + `.transpose effPerm` nodes covering `[off, c)` in chunks
    of size `≤ 128` for 4D C-to-W transposes (`effPerm = #[0, 3, 2, 1]` with `outC = w, outH = h`
    or `effPerm = #[0, 2, 3, 1]` with `outC = h, outH = w`). -/
def emitChunkedTransposeC4DChunks (baseName : String) (inVid : ValueId) (c h w outC outH : Nat)
    (effPerm : Array Nat) : Nat → Nat → Nat → Nat × List ValueId × List (IRNode CoreOp)
  | 0, _, nextVid => (nextVid, [], [])
  | fuel + 1, off, nextVid =>
    if off >= c then (nextVid, [], [])
    else
      let chunk := min 128 (c - off)
      let slVid := nextVid
      let trVid := nextVid + 1
      let slNode : IRNode CoreOp := {
        name := s!"{baseName}_csl_{off}"
        op := .slice #[0, off, 0, 0] #[1, off + chunk, h, w] #[1, 1, 1, 1]
        inputs := #[inVid]
        outputs := #[(slVid, { shape := #[1, chunk, h, w], dtype := .fp16 })]
      }
      let trNode : IRNode CoreOp := {
        name := s!"{baseName}_ctr_{off}"
        op := .transpose effPerm
        inputs := #[slVid]
        outputs := #[(trVid, { shape := #[1, outC, outH, chunk], dtype := .fp16 })]
      }
      let (nv', vidsRest, ndsRest) :=
        emitChunkedTransposeC4DChunks baseName inVid c h w outC outH effPerm fuel (off + chunk) (nextVid + 2)
      (nv', trVid :: vidsRest, slNode :: trNode :: ndsRest)

/-- Emit a 4D C-to-W transpose (`effPerm = #[0, 3, 2, 1]` or `#[0, 2, 3, 1]`) on `[1, c, h, w]`,
    chunking axis 1 into `≤ 128`-channel slices when `c > 128`. -/
def emitChunkedTransposeC4D (baseName : String) (inVid : ValueId) (c h w outC outH : Nat)
    (effPerm : Array Nat) (nextVid : Nat) : Nat × ValueId × List (IRNode CoreOp) :=
  if c <= 128 then
    let outVid := nextVid
    let trNode : IRNode CoreOp := {
      name := baseName
      op := .transpose effPerm
      inputs := #[inVid]
      outputs := #[(outVid, { shape := #[1, outC, outH, c], dtype := .fp16 })]
    }
    (nextVid + 1, outVid, [trNode])
  else
    let (nv1, chunkVids, chunkNds) :=
      emitChunkedTransposeC4DChunks baseName inVid c h w outC outH effPerm c 0 nextVid
    let outVid := nv1
    let catNode : IRNode CoreOp := {
      name := baseName
      op := .concat 3
      inputs := chunkVids.toArray
      outputs := #[(outVid, { shape := #[1, outC, outH, c], dtype := .fp16 })]
    }
    (nv1 + 1, outVid, chunkNds ++ [catNode])

/-- Build chunked `.slice` (axis 2) + `.transpose #[0, 3, 1, 2]` nodes covering `[off, h)` in
    chunks of size `≤ 128` for `[1, c, h, w] → [1, w, c, h]`. -/
def emitChunkedTransposeH312Chunks (baseName : String) (inVid : ValueId) (c h w : Nat) :
    Nat → Nat → Nat → Nat × List ValueId × List (IRNode CoreOp)
  | 0, _, nextVid => (nextVid, [], [])
  | fuel + 1, off, nextVid =>
    if off >= h then (nextVid, [], [])
    else
      let chunk := min 128 (h - off)
      let slVid := nextVid
      let trVid := nextVid + 1
      let slNode : IRNode CoreOp := {
        name := s!"{baseName}_hsl_{off}"
        op := .slice #[0, 0, off, 0] #[1, c, off + chunk, w] #[1, 1, 1, 1]
        inputs := #[inVid]
        outputs := #[(slVid, { shape := #[1, c, chunk, w], dtype := .fp16 })]
      }
      let trNode : IRNode CoreOp := {
        name := s!"{baseName}_htr_{off}"
        op := .transpose #[0, 3, 1, 2]
        inputs := #[slVid]
        outputs := #[(trVid, { shape := #[1, w, c, chunk], dtype := .fp16 })]
      }
      let (nv', vidsRest, ndsRest) :=
        emitChunkedTransposeH312Chunks baseName inVid c h w fuel (off + chunk) (nextVid + 2)
      (nv', trVid :: vidsRest, slNode :: trNode :: ndsRest)

/-- Emit a 4D `[1, c, h, w] → [1, w, c, h]` transpose (`perm = #[0, 3, 1, 2]`), chunking axis 2
    into `≤ 128`-row slices when `h > 128`. -/
def emitChunkedTransposeH312 (baseName : String) (inVid : ValueId) (c h w nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  if h <= 128 then
    let outVid := nextVid
    let trNode : IRNode CoreOp := {
      name := baseName
      op := .transpose #[0, 3, 1, 2]
      inputs := #[inVid]
      outputs := #[(outVid, { shape := #[1, w, c, h], dtype := .fp16 })]
    }
    (nextVid + 1, outVid, [trNode])
  else
    let (nv1, chunkVids, chunkNds) :=
      emitChunkedTransposeH312Chunks baseName inVid c h w h 0 nextVid
    let outVid := nv1
    let catNode : IRNode CoreOp := {
      name := baseName
      op := .concat 3
      inputs := chunkVids.toArray
      outputs := #[(outVid, { shape := #[1, w, c, h], dtype := .fp16 })]
    }
    (nv1 + 1, outVid, chunkNds ++ [catNode])

/-- Emit a 3D `[1, m, k] → [1, k, m]` transpose when `m > 128` via
    `.reshape #[1, m, 1, k]` → `emitChunkedTransposeC4D #[0, 3, 2, 1]` → `.reshape #[1, k, m]`. -/
def emitChunkedTranspose3DCW (baseName : String) (inVid : ValueId) (m k nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  let v4d := nextVid
  let r1 : IRNode CoreOp := {
    name := s!"{baseName}_r4d"
    op := .reshape #[1, m, 1, k]
    inputs := #[inVid]
    outputs := #[(v4d, { shape := #[1, m, 1, k], dtype := .fp16 })]
  }
  let (nv1, vTr, trNds) :=
    emitChunkedTransposeC4D s!"{baseName}_c4d" v4d m 1 k k 1 #[0, 3, 2, 1] (nextVid + 1)
  let outVid := nv1
  let r2 : IRNode CoreOp := {
    name := baseName
    op := .reshape #[1, k, m]
    inputs := #[vTr]
    outputs := #[(outVid, { shape := #[1, k, m], dtype := .fp16 })]
  }
  (nv1 + 1, outVid, [r1] ++ trNds ++ [r2])

/-- Emit a batched 3D `[h, m, k] → [h, k, m]` transpose when `h > 1 && m > 128` via
    `.reshape #[1, h, m, k]` → `emitChunkedTransposeHW` → `.reshape #[h, k, m]`. -/
def emitChunkedTranspose3DBatched (baseName : String) (inVid : ValueId) (h m k nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  let v4d := nextVid
  let r1 : IRNode CoreOp := {
    name := s!"{baseName}_b4d"
    op := .reshape #[1, h, m, k]
    inputs := #[inVid]
    outputs := #[(v4d, { shape := #[1, h, m, k], dtype := .fp16 })]
  }
  let (nv1, vTr, trNds) := emitChunkedTransposeHW s!"{baseName}_btr" v4d h m k (nextVid + 1)
  let outVid := nv1
  let r2 : IRNode CoreOp := {
    name := baseName
    op := .reshape #[h, k, m]
    inputs := #[vTr]
    outputs := #[(outVid, { shape := #[h, k, m], dtype := .fp16 })]
  }
  (nv1 + 1, outVid, [r1] ++ trNds ++ [r2])

/-- Build `h` per-row `.slice` (axis 2, size 1) + `.transpose #[0, 1, 3, 2]` (`[1, c, 1, w] → [1, c, w, 1]`)
    pairs covering rows `[row, h)` for non-32-aligned W flatten. -/
def emitFlattenHWRows (baseName : String) (inVid : ValueId) (c h w : Nat) :
    Nat → Nat → Nat → Nat × List ValueId × List (IRNode CoreOp)
  | 0, _, nextVid => (nextVid, [], [])
  | fuel + 1, row, nextVid =>
    if row >= h then (nextVid, [], [])
    else
      let slVid := nextVid
      let trVid := nextVid + 1
      let slNode : IRNode CoreOp := {
        name := s!"{baseName}_fsl_{row}"
        op := .slice #[0, 0, row, 0] #[1, c, row + 1, w] #[1, 1, 1, 1]
        inputs := #[inVid]
        outputs := #[(slVid, { shape := #[1, c, 1, w], dtype := .fp16 })]
      }
      let trNode : IRNode CoreOp := {
        name := s!"{baseName}_ftr_{row}"
        op := .transpose #[0, 1, 3, 2]
        inputs := #[slVid]
        outputs := #[(trVid, { shape := #[1, c, w, 1], dtype := .fp16 })]
      }
      let (nv', vidsRest, ndsRest) :=
        emitFlattenHWRows baseName inVid c h w fuel (row + 1) (nextVid + 2)
      (nv', trVid :: vidsRest, slNode :: trNode :: ndsRest)

/-- Bridge a 4D `[1, c, h, w]` tensor with `h > 1` and non-32-aligned `w` (`w % 32 ≠ 0`) into
    flattened shape `outCoreSh` (`[1, c, h*w]` or `[1, c, 1, h*w]`) via per-row slice +
    `[1, c, 1, w] → [1, c, w, 1]` transpose + H-axis `.concat 2` (`[1, c, h*w, 1]`) +
    `emitChunkedTransposeHW` (`[1, c, 1, h*w]`) + optional `.reshape #[1, c, h*w]`. -/
def emitFlattenHW (baseName : String) (inVid : ValueId) (c h w : Nat) (outCoreSh : List Nat)
    (nextVid : Nat) : Nat × ValueId × List (IRNode CoreOp) :=
  let hw := h * w
  let (nv1, vFlatH, preNds) :=
    if w == 1 then
      (nextVid, inVid, [])
    else
      let (nvR, rowVids, rowNds) := emitFlattenHWRows baseName inVid c h w h 0 nextVid
      let catVid := nvR
      let catNode : IRNode CoreOp := {
        name := s!"{baseName}_fcat"
        op := .concat 2
        inputs := rowVids.toArray
        outputs := #[(catVid, { shape := #[1, c, hw, 1], dtype := .fp16 })]
      }
      (nvR + 1, catVid, rowNds ++ [catNode])
  let (nv2, v4d, trNds) :=
    emitChunkedTransposeHW (if outCoreSh.length == 4 then baseName else s!"{baseName}_f4d")
      vFlatH c hw 1 nv1
  if outCoreSh.length == 4 then
    (nv2, v4d, preNds ++ trNds)
  else
    let outVid := nv2
    let rNode : IRNode CoreOp := {
      name := baseName
      op := .reshape outCoreSh.toArray
      inputs := #[v4d]
      outputs := #[(outVid, { shape := outCoreSh.toArray, dtype := .fp16 })]
    }
    (nv2 + 1, outVid, preNds ++ trNds ++ [rNode])

/-- Fast constant-32 pure-view flatten of `[1, c, 32 * m, w]` into `[1, c, 1, 32 * m * w]`
    when `c * m ≤ 512` via zero-copy `.reshape [1, c * m, 32, w]` → `emitFlattenHW` on `H = 32`
    → zero-copy `.reshape [1, c, 1, 32 * m * w]`. -/
def emitFlattenHWBlock32Fast (baseName : String) (inVid : ValueId) (c m w nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  let cm := c * m
  let v0 := nextVid
  let r0Nd : IRNode CoreOp := {
    name := s!"{baseName}_r0"
    op := .reshape #[1, cm, 32, w]
    inputs := #[inVid]
    outputs := #[(v0, { shape := #[1, cm, 32, w], dtype := .fp16 })]
  }
  let (nv1, vFlat, flatNds) :=
    emitFlattenHW s!"{baseName}_f32" v0 cm 32 w [1, cm, 1, 32 * w] (nextVid + 1)
  let vOut := nv1
  let r1Nd : IRNode CoreOp := {
    name := baseName
    op := .reshape #[1, c, 1, 32 * m * w]
    inputs := #[vFlat]
    outputs := #[(vOut, { shape := #[1, c, 1, 32 * m * w], dtype := .fp16 })]
  }
  (nv1 + 1, vOut, r0Nd :: flatNds ++ [r1Nd])

/-- Slice axis 2 (`H = 32 * m`) into chunks of `32 * chunk` rows (`chunk ≤ chunkM`), flatten each
    chunk via `emitFlattenHWBlock32Fast` into `[1, c, 1, 32 * chunk * w]`, and return
    `(nextVid', chunkVids, chunkNodes)`. -/
def emitFlattenHWBlock32ChunkM (baseName : String) (inVid : ValueId) (c m w chunkM : Nat) :
    Nat → Nat → Nat → Nat × List ValueId × List (IRNode CoreOp)
  | 0, _, nextVid => (nextVid, [], [])
  | fuel + 1, offM, nextVid =>
    if offM >= m then (nextVid, [], [])
    else
      let chunk := min chunkM (m - offM)
      let slVid := nextVid
      let slNd : IRNode CoreOp := {
        name := s!"{baseName}_msl_{offM}"
        op := .slice #[0, 0, 32 * offM, 0] #[1, c, 32 * (offM + chunk), w] #[1, 1, 1, 1]
        inputs := #[inVid]
        outputs := #[(slVid, { shape := #[1, c, 32 * chunk, w], dtype := .fp16 })]
      }
      let (nv1, flVid, flNds) :=
        emitFlattenHWBlock32Fast s!"{baseName}_mf_{offM}" slVid c chunk w (nextVid + 1)
      let (nv2, vidsRest, ndsRest) :=
        emitFlattenHWBlock32ChunkM baseName inVid c m w chunkM fuel (offM + chunk) nv1
      (nv2, flVid :: vidsRest, slNd :: flNds ++ ndsRest)

/-- Flatten `[1, c, 32 * m, w]` into `[1, c, 1, 32 * m * w]` for `c ≤ 512`, chunking `m` into
    slices of `chunkM = max 1 (512 / c)` joined via 64-byte-aligned `.concat 3` when `c * m > 512`. -/
def emitFlattenHWBlock32SmallC (baseName : String) (inVid : ValueId) (c m w nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  if c * m <= 512 then
    emitFlattenHWBlock32Fast baseName inVid c m w nextVid
  else
    let chunkM := max 1 (512 / c)
    let (nv1, chunkVids, chunkNds) :=
      emitFlattenHWBlock32ChunkM baseName inVid c m w chunkM m 0 nextVid
    let outVid := nv1
    let catNd : IRNode CoreOp := {
      name := baseName
      op := .concat 3
      inputs := chunkVids.toArray
      outputs := #[(outVid, { shape := #[1, c, 1, 32 * m * w], dtype := .fp16 })]
    }
    (nv1 + 1, outVid, chunkNds ++ [catNd])

/-- Slice axis 1 (`C`) into chunks of size `≤ 512`, flatten each chunk `[1, chunk, 32 * m, w]`
    via `emitFlattenHWBlock32SmallC`, and return `(nextVid', chunkVids, chunkNodes)`. -/
def emitFlattenHWBlock32ChunkC (baseName : String) (inVid : ValueId) (c m w : Nat) :
    Nat → Nat → Nat → Nat × List ValueId × List (IRNode CoreOp)
  | 0, _, nextVid => (nextVid, [], [])
  | fuel + 1, offC, nextVid =>
    if offC >= c then (nextVid, [], [])
    else
      let chunk := min 512 (c - offC)
      let slVid := nextVid
      let slNd : IRNode CoreOp := {
        name := s!"{baseName}_csl_{offC}"
        op := .slice #[0, offC, 0, 0] #[1, offC + chunk, 32 * m, w] #[1, 1, 1, 1]
        inputs := #[inVid]
        outputs := #[(slVid, { shape := #[1, chunk, 32 * m, w], dtype := .fp16 })]
      }
      let (nv1, flVid, flNds) :=
        emitFlattenHWBlock32SmallC s!"{baseName}_cf_{offC}" slVid chunk m w (nextVid + 1)
      let (nv2, vidsRest, ndsRest) :=
        emitFlattenHWBlock32ChunkC baseName inVid c m w fuel (offC + chunk) nv1
      (nv2, flVid :: vidsRest, slNd :: flNds ++ ndsRest)

/-- Flatten `[1, c, 32 * m, w]` into `[1, c, 1, 32 * m * w]` using constant-32 pure-view
    blocking, keeping every reshape/flatten channel count `≤ 512`. -/
def emitFlattenHWBlock32 (baseName : String) (inVid : ValueId) (c m w nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  if c <= 512 then
    emitFlattenHWBlock32SmallC baseName inVid c m w nextVid
  else
    let (nv1, chunkVids, chunkNds) :=
      emitFlattenHWBlock32ChunkC baseName inVid c m w c 0 nextVid
    let outVid := nv1
    let catNd : IRNode CoreOp := {
      name := baseName
      op := .concat 1
      inputs := chunkVids.toArray
      outputs := #[(outVid, { shape := #[1, c, 1, 32 * m * w], dtype := .fp16 })]
    }
    (nv1 + 1, outVid, chunkNds ++ [catNd])

/-- C-as-W contiguous flatten `[1, c, h, w] → outCoreSh` (`[1, c, h * w]` or `[1, c, 1, h * w]`)
    when `c % 32 == 0`, `c ≤ 512`, and `h * w ≤ 32000`:
    `emitChunkedTransposeC4D #[0, 2, 3, 1]` (`[1, h, w, c]`, exact 64B-aligned `rowStride = 2 * c`)
    → single-task `.reshape #[1, h * w, 1, c]`
    → `emitChunkedTransposeC4D #[0, 3, 2, 1]` (`[1, c, 1, h * w]`)
    → optional zero-copy `.reshape outCoreSh`. -/
def emitFlattenHWCasW (baseName : String) (inVid : ValueId) (c h w : Nat)
    (outCoreSh : List Nat) (nextVid : Nat) : Nat × ValueId × List (IRNode CoreOp) :=
  let hw := h * w
  let (nv1, vTr1, tr1Nds) :=
    emitChunkedTransposeC4D s!"{baseName}_cw1" inVid c h w h w #[0, 2, 3, 1] nextVid
  let vFlat := nv1
  let rFlatNd : IRNode CoreOp := {
    name := s!"{baseName}_cwf"
    op := .reshape #[1, hw, 1, c]
    inputs := #[vTr1]
    outputs := #[(vFlat, { shape := #[1, hw, 1, c], dtype := .fp16 })]
  }
  let (nv2, v4d, tr2Nds) :=
    emitChunkedTransposeC4D (if outCoreSh.length == 4 then baseName else s!"{baseName}_cw2")
      vFlat hw 1 c c 1 #[0, 3, 2, 1] (nv1 + 1)
  if outCoreSh.length == 4 then
    (nv2, v4d, tr1Nds ++ [rFlatNd] ++ tr2Nds)
  else
    let outVid := nv2
    let rOutNd : IRNode CoreOp := {
      name := baseName
      op := .reshape outCoreSh.toArray
      inputs := #[v4d]
      outputs := #[(outVid, { shape := outCoreSh.toArray, dtype := .fp16 })]
    }
    (nv2 + 1, outVid, tr1Nds ++ [rFlatNd] ++ tr2Nds ++ [rOutNd])

/-- Scalable bit-exact pure-view flattening of `[1, c, h, w]` into `outCoreSh` (`[1, c, h * w]`
    or `[1, c, 1, h * w]`):
    - `h == 1 || w % 32 == 0`: single `.reshape outCoreSh`
    - `c % 32 == 0 && c ≤ 512 && h * w ≤ 32000`: C-as-W contiguous flatten (`emitFlattenHWCasW`)
    - `h > 32 && h % 32 == 0`: constant-32 blocked pure-view flatten (`emitFlattenHWBlock32`)
      + optional `.reshape outCoreSh`
    - otherwise: `emitFlattenHW`. -/
def emitFlattenHWScalable (baseName : String) (inVid : ValueId) (c h w : Nat)
    (outCoreSh : List Nat) (nextVid : Nat) : Nat × ValueId × List (IRNode CoreOp) :=
  if h == 1 || w % 32 == 0 then
    let outVid := nextVid
    let rNd : IRNode CoreOp := {
      name := baseName
      op := .reshape outCoreSh.toArray
      inputs := #[inVid]
      outputs := #[(outVid, { shape := outCoreSh.toArray, dtype := .fp16 })]
    }
    (nextVid + 1, outVid, [rNd])
  else if c % 32 == 0 && c <= 512 && h * w <= 32000 then
    emitFlattenHWCasW baseName inVid c h w outCoreSh nextVid
  else if h > 32 && h % 32 == 0 then
    let m := h / 32
    let (nv1, v4d, flNds) :=
      emitFlattenHWBlock32 (if outCoreSh.length == 4 then baseName else s!"{baseName}_b32")
        inVid c m w nextVid
    if outCoreSh.length == 4 then
      (nv1, v4d, flNds)
    else
      let outVid := nv1
      let rNd : IRNode CoreOp := {
        name := baseName
        op := .reshape outCoreSh.toArray
        inputs := #[v4d]
        outputs := #[(outVid, { shape := outCoreSh.toArray, dtype := .fp16 })]
      }
      (nv1 + 1, outVid, flNds ++ [rNd])
  else
    emitFlattenHW baseName inVid c h w outCoreSh nextVid

/-- Bridge a row-contiguous tensor of shape `[1, 1, n]` or `[1, 1, 1, n]` (physical `[1, 1, 1, n]`)
    into channel-contiguous shape `outSh` (`[1, n]` or `[1, n, 1, 1]`, physical `[1, n, 1, 1]`)
    via `.reshape #[1, 1, 1, n]` → `.transpose #[0, 3, 2, 1]` (`tc = 1 ≤ 128`) → `.reshape outSh`. -/
def emitRowToChannel (baseName : String) (inVid : ValueId) (n : Nat) (outSh : List Nat)
    (nextVid : Nat) : Nat × ValueId × List (IRNode CoreOp) :=
  let v4d := nextVid
  let vTr := nextVid + 1
  let outVid := nextVid + 2
  let r1 : IRNode CoreOp := {
    name := s!"{baseName}_r4d"
    op := .reshape #[1, 1, 1, n]
    inputs := #[inVid]
    outputs := #[(v4d, { shape := #[1, 1, 1, n], dtype := .fp16 })]
  }
  let tr : IRNode CoreOp := {
    name := s!"{baseName}_w2c"
    op := .transpose #[0, 3, 2, 1]
    inputs := #[v4d]
    outputs := #[(vTr, { shape := #[1, n, 1, 1], dtype := .fp16 })]
  }
  let r2 : IRNode CoreOp := {
    name := baseName
    op := .reshape outSh.toArray
    inputs := #[vTr]
    outputs := #[(outVid, { shape := outSh.toArray, dtype := .fp16 })]
  }
  (nextVid + 3, outVid, [r1, tr, r2])

/-- Build chunked `.slice` (axis 1) + `.transpose #[0, 3, 2, 1]` nodes covering `[off, n)` in
    chunks of size `≤ 128` for `[1, n, 1, 1] → [1, 1, 1, n]`. -/
def emitChannelToRowChunks (baseName : String) (v4d : ValueId) (n : Nat) :
    Nat → Nat → Nat → Nat × List ValueId × List (IRNode CoreOp)
  | 0, _, nextVid => (nextVid, [], [])
  | fuel + 1, off, nextVid =>
    if off >= n then (nextVid, [], [])
    else
      let chunk := min 128 (n - off)
      let slVid := nextVid
      let trVid := nextVid + 1
      let slNode : IRNode CoreOp := {
        name := s!"{baseName}_sl_{off}"
        op := .slice #[0, off, 0, 0] #[1, off + chunk, 1, 1] #[1, 1, 1, 1]
        inputs := #[v4d]
        outputs := #[(slVid, { shape := #[1, chunk, 1, 1], dtype := .fp16 })]
      }
      let trNode : IRNode CoreOp := {
        name := s!"{baseName}_tr_{off}"
        op := .transpose #[0, 3, 2, 1]
        inputs := #[slVid]
        outputs := #[(trVid, { shape := #[1, 1, 1, chunk], dtype := .fp16 })]
      }
      let (nv', vidsRest, ndsRest) :=
        emitChannelToRowChunks baseName v4d n fuel (off + chunk) (nextVid + 2)
      (nv', trVid :: vidsRest, slNode :: trNode :: ndsRest)

/-- Bridge a channel-contiguous tensor of shape `[1, n]` or `[1, n, 1, 1]` (physical `[1, n, 1, 1]`)
    into row-contiguous shape `outSh` (`[1, 1, n]` or `[1, 1, 1, n]`, physical `[1, 1, 1, n]`)
    via `.reshape #[1, n, 1, 1]` → (chunked when `n > 128`) `.transpose #[0, 3, 2, 1]` →
    `.reshape outSh`. -/
def emitChannelToRow (baseName : String) (inVid : ValueId) (n : Nat) (outSh : List Nat)
    (nextVid : Nat) : Nat × ValueId × List (IRNode CoreOp) :=
  let v4d := nextVid
  let r1 : IRNode CoreOp := {
    name := s!"{baseName}_r4d"
    op := .reshape #[1, n, 1, 1]
    inputs := #[inVid]
    outputs := #[(v4d, { shape := #[1, n, 1, 1], dtype := .fp16 })]
  }
  if n <= 128 then
    let vTr := nextVid + 1
    let outVid := nextVid + 2
    let tr : IRNode CoreOp := {
      name := s!"{baseName}_c2w"
      op := .transpose #[0, 3, 2, 1]
      inputs := #[v4d]
      outputs := #[(vTr, { shape := #[1, 1, 1, n], dtype := .fp16 })]
    }
    let r2 : IRNode CoreOp := {
      name := baseName
      op := .reshape outSh.toArray
      inputs := #[vTr]
      outputs := #[(outVid, { shape := outSh.toArray, dtype := .fp16 })]
    }
    (nextVid + 3, outVid, [r1, tr, r2])
  else
    let (nv1, chunkVids, chunkNds) :=
      emitChannelToRowChunks baseName v4d n n 0 (nextVid + 1)
    let vCat := nv1
    let outVid := nv1 + 1
    let catNode : IRNode CoreOp := {
      name := s!"{baseName}_cat"
      op := .concat 3
      inputs := chunkVids.toArray
      outputs := #[(vCat, { shape := #[1, 1, 1, n], dtype := .fp16 })]
    }
    let r2 : IRNode CoreOp := {
      name := baseName
      op := .reshape outSh.toArray
      inputs := #[vCat]
      outputs := #[(outVid, { shape := outSh.toArray, dtype := .fp16 })]
    }
    (nv1 + 2, outVid, [r1] ++ chunkNds ++ [catNode, r2])

/-- Emit a CoreIR reshape from `inCoreSh` to `outCoreSh`, inserting a transpose bridge when
    crossing between row-contiguous `[1, 1, n]`/`[1, 1, 1, n]` and channel-contiguous
    `[1, n]`/`[1, n, 1, 1]` (`n > 1`) where direct `planReshape` fails 64-byte row alignment. -/
def emitReshapeBridged (baseName : String) (inVid : ValueId) (inCoreSh outCoreSh : List Nat)
    (nextVid : Nat) : Nat × ValueId × List (IRNode CoreOp) :=
  match inCoreSh, outCoreSh with
  | [1, 1, n], [1, n'] | [1, 1, 1, n], [1, n']
  | [1, 1, n], [1, n', 1, 1] | [1, 1, 1, n], [1, n', 1, 1] =>
    if n == n' && n > 1 then
      emitRowToChannel baseName inVid n outCoreSh nextVid
    else
      let rNode : IRNode CoreOp := {
        name := baseName
        op := .reshape outCoreSh.toArray
        inputs := #[inVid]
        outputs := #[(nextVid, { shape := outCoreSh.toArray, dtype := .fp16 })]
      }
      (nextVid + 1, nextVid, [rNode])
  | [1, n], [1, 1, n'] | [1, n], [1, 1, 1, n']
  | [1, n, 1, 1], [1, 1, n'] | [1, n, 1, 1], [1, 1, 1, n'] =>
    if n == n' && n > 1 then
      emitChannelToRow baseName inVid n outCoreSh nextVid
    else
      let rNode : IRNode CoreOp := {
        name := baseName
        op := .reshape outCoreSh.toArray
        inputs := #[inVid]
        outputs := #[(nextVid, { shape := outCoreSh.toArray, dtype := .fp16 })]
      }
      (nextVid + 1, nextVid, [rNode])
  | [1, c, h, w], [1, c', hw] | [1, c, h, w], [1, c', 1, hw] =>
    if c == c' && h > 1 && w > 0 && w % 32 != 0 && hw == h * w then
      emitFlattenHW baseName inVid c h w outCoreSh nextVid
    else
      let rNode : IRNode CoreOp := {
        name := baseName
        op := .reshape outCoreSh.toArray
        inputs := #[inVid]
        outputs := #[(nextVid, { shape := outCoreSh.toArray, dtype := .fp16 })]
      }
      (nextVid + 1, nextVid, [rNode])
  | _, _ =>
    let rNode : IRNode CoreOp := {
      name := baseName
      op := .reshape outCoreSh.toArray
      inputs := #[inVid]
      outputs := #[(nextVid, { shape := outCoreSh.toArray, dtype := .fp16 })]
    }
    (nextVid + 1, nextVid, [rNode])

/-- Prepare one operand of a 2D `[M, K]` (`M ≥ 2`) PE binary fallback node by lifting any 2D
    `[r, c]` operand to CoreIR `[1, r, c]` (matching `liftOnnxTensorVal2DTo3D`) while leaving
    rank-0/rank-1 operands unchanged. -/
def liftBinaryOperand2D (opName baseName : String) (inits : List OnnxInitSpec) (nextVid : Nat)
    (inName : String) (vid : ValueId) (sh : List Nat) (isConst : Bool) :
    Except String (Nat × ValueId × List Nat × List (IRNode CoreOp)) :=
  match sh with
  | [r, c] =>
    if isConst then
      match lookupOnnxInitSpec inits inName with
      | some spec =>
        let cNode : IRNode CoreOp := {
          name := s!"{baseName}_c3d"
          op := .const (.fp16 spec.fp16Bytes)
          inputs := #[]
          outputs := #[(nextVid, { shape := #[1, r, c], dtype := .fp16 })]
        }
        pure (nextVid + 1, nextVid, [1, r, c], [cNode])
      | none => throw s!"lowerOnnxToCore: {opName} missing initializer spec '{inName}'"
    else if r >= 2 && c >= 1 then
      pure (nextVid, vid, [1, r, c], [])
    else
      let (nv1, outVid, nds) :=
        emitReshapeBridged s!"{baseName}_r3d" vid (onnxShapeToCoreShape [r, c]) [1, r, c] nextVid
      pure (nv1, outVid, [1, r, c], nds)
  | _ => pure (nextVid, vid, sh, [])

/-- Lower a single binary PE FP16 ONNX node (`Add`, `Sub`, `Mul`, or `Div`) into CoreIR
    `.elemBinary`, supporting activation × activation, activation × FP16 initializer,
    FP16 initializer × activation, and 2D `[M, K]` (`M ≥ 2`) lifting. -/
def lowerOnnxPeBinary (opName : String) (bop : ElemBinaryOp) (inits : List OnnxInitSpec)
    (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if nd.inputs.size != 2 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: {opName} expects 2 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"lowerOnnxToCore: {opName} expects 0 attributes, got {nd.attributes.size}"
  if bop == .div && (extractNeActOp? (.lut .inverse)).isNone then
    throw s!"lowerOnnxToCore: {opName} failed to build inverse LUT descriptor"
  let outName := nd.outputs[0]!
  checkOutFresh opName mp outName
  let (lhsVid, lhsShape, lhsIsConst) ← lookupAnyTensor opName mp nd.inputs[0]!
  let (rhsVid, rhsShape, rhsIsConst) ← lookupAnyTensor opName mp nd.inputs[1]!
  if lhsIsConst && rhsIsConst then
    throw s!"lowerOnnxToCore: {opName} on two constant initializers is unsupported"
  let some outShape := onnxBroadcastShape? lhsShape rhsShape
    | throw s!"lowerOnnxToCore: {opName} incompatible broadcast shapes {lhsShape} and {rhsShape}"
  let baseName := if nd.name.isEmpty then outName else nd.name
  match logicalToDims? outShape with
  | some outD =>
    let some lhsD := alignToLogical? lhsShape outShape
      | throw s!"lowerOnnxToCore: {opName} unsupported lhs broadcast shape {lhsShape} -> {outShape}"
    let some rhsD := alignToLogical? rhsShape outShape
      | throw s!"lowerOnnxToCore: {opName} unsupported rhs broadcast shape {rhsShape} -> {outShape}"
    if max lhsShape.length rhsShape.length != outShape.length || !bcastCompatible lhsD rhsD outD then
      throw s!"lowerOnnxToCore: {opName} unsupported broadcast geometry {lhsShape} and {rhsShape} -> {outShape}"
    let outVid := nextVid
    let outTy : TensorType := { shape := outShape.toArray, dtype := .fp16 }
    let coreNode : IRNode CoreOp := {
      name := baseName
      op := .elemBinary bop
      inputs := #[lhsVid, rhsVid]
      outputs := #[(outVid, outTy)]
    }
    pure (nextVid + 1, (outName, outVid, outShape, false) :: mp, [coreNode])
  | none =>
    match outShape with
    | [m, k] =>
      if !(m >= 2 && k >= 1) then
        throw s!"lowerOnnxToCore: {opName} unsupported output shape {outShape}"
      let coreOutSh := [1, m, k]
      let some outD := logicalToDims? coreOutSh
        | throw s!"lowerOnnxToCore: {opName} unsupported 2D lifted shape {coreOutSh}"
      let (nv1, lhs3Vid, lhs3Sh, lhsNds) ←
        liftBinaryOperand2D opName s!"{baseName}_l" inits nextVid nd.inputs[0]! lhsVid lhsShape lhsIsConst
      let (nv2, rhs3Vid, rhs3Sh, rhsNds) ←
        liftBinaryOperand2D opName s!"{baseName}_r" inits nv1 nd.inputs[1]! rhsVid rhsShape rhsIsConst
      let some lhsD := alignToLogical? lhs3Sh coreOutSh
        | throw s!"lowerOnnxToCore: {opName} unsupported 2D lhs broadcast {lhs3Sh} -> {coreOutSh}"
      let some rhsD := alignToLogical? rhs3Sh coreOutSh
        | throw s!"lowerOnnxToCore: {opName} unsupported 2D rhs broadcast {rhs3Sh} -> {coreOutSh}"
      if max lhs3Sh.length rhs3Sh.length != coreOutSh.length || !bcastCompatible lhsD rhsD outD then
        throw s!"lowerOnnxToCore: {opName} unsupported 2D broadcast geometry {lhs3Sh} and {rhs3Sh} -> {coreOutSh}"
      let outVid := nv2
      let coreNode : IRNode CoreOp := {
        name := baseName
        op := .elemBinary bop
        inputs := #[lhs3Vid, rhs3Vid]
        outputs := #[(outVid, { shape := coreOutSh.toArray, dtype := .fp16 })]
      }
      pure (nv2 + 1, (outName, outVid, outShape, false) :: mp, lhsNds ++ rhsNds ++ [coreNode])
    | _ =>
      throw s!"lowerOnnxToCore: {opName} unsupported output shape {outShape}"

/-- Lower an ONNX `Sub` node into a CoreIR `.elemBinary .sub` node. -/
def lowerSub (inits : List OnnxInitSpec) (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) :=
  lowerOnnxPeBinary "Sub" .sub inits nextVid mp nd

/-- Lower an ONNX `Add` node into a CoreIR `.elemBinary .add` node. -/
def lowerAdd (inits : List OnnxInitSpec) (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) :=
  lowerOnnxPeBinary "Add" .add inits nextVid mp nd

/-- Lower an ONNX `Mul` node into a CoreIR `.elemBinary .mul` node. -/
def lowerMul (inits : List OnnxInitSpec) (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) :=
  lowerOnnxPeBinary "Mul" .mul inits nextVid mp nd

/-- Lower an ONNX `Div` node into a CoreIR `.elemBinary .div` node. -/
def lowerDiv (inits : List OnnxInitSpec) (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) :=
  lowerOnnxPeBinary "Div" .div inits nextVid mp nd

/-- Emit two FP16 `.const` nodes splitting `bytes` at `mid` and concatenate them along `axis`. -/
def emitSplitConstConcat (baseName : String) (bytes : ByteArray) (mid : Nat)
    (sh0 sh1 outSh : Array Nat) (catName : String) (axis nextVid : Nat) :
    List (IRNode CoreOp) :=
  let c0 : IRNode CoreOp := {
    name := s!"{baseName}_c0"
    op := .const (.fp16 (bytes.extract 0 mid))
    inputs := #[]
    outputs := #[(nextVid, { shape := sh0, dtype := .fp16 })]
  }
  let c1 : IRNode CoreOp := {
    name := s!"{baseName}_c1"
    op := .const (.fp16 (bytes.extract mid bytes.size))
    inputs := #[]
    outputs := #[(nextVid + 1, { shape := sh1, dtype := .fp16 })]
  }
  let cat : IRNode CoreOp := {
    name := catName
    op := .concat axis
    inputs := #[nextVid, nextVid + 1]
    outputs := #[(nextVid + 2, { shape := outSh, dtype := .fp16 })]
  }
  [c0, c1, cat]

/-- Emit `.const` + self-`.concat 1` + `.slice` to materialize a single-row constant activation. -/
def emitDupSliceConst (baseName : String) (bytes : ByteArray)
    (sh dupSh slBeg slEnd slSt : Array Nat) (nextVid : Nat) :
    List (IRNode CoreOp) :=
  let c0 : IRNode CoreOp := {
    name := s!"{baseName}_c0"
    op := .const (.fp16 bytes)
    inputs := #[]
    outputs := #[(nextVid, { shape := sh, dtype := .fp16 })]
  }
  let cat : IRNode CoreOp := {
    name := s!"{baseName}_dup"
    op := .concat 1
    inputs := #[nextVid, nextVid]
    outputs := #[(nextVid + 1, { shape := dupSh, dtype := .fp16 })]
  }
  let sl : IRNode CoreOp := {
    name := s!"{baseName}_mat"
    op := .slice slBeg slEnd slSt
    inputs := #[nextVid + 1]
    outputs := #[(nextVid + 2, { shape := sh, dtype := .fp16 })]
  }
  [c0, cat, sl]

/-- Materialize a static FP16 initializer byte payload into a runtime CoreIR activation SSA value
    with logical shape `targetSh` (via `CoreOp.const` + `CoreOp.concat`, plus `.slice`/`.reshape`
    when needed so the payload is bundled into `constants.bin` with 0 `const_gen` tasks). -/
def materializeConstAsActivation (baseName : String) (bytes : ByteArray)
    (targetSh : List Nat) (nextVid : Nat) :
    Except String (Nat × ValueId × List (IRNode CoreOp)) :=
  match targetSh with
  | [1, r, c] =>
    if r == 0 || c == 0 || bytes.size != 2 * (r * c) then
      throw s!"lowerOnnxToCore: invalid constant materialization shape {targetSh}"
    else if r >= 2 then
      pure (nextVid + 3, nextVid + 2,
        emitSplitConstConcat baseName bytes (2 * c)
          #[1, 1, c] #[1, r - 1, c] #[1, r, c] s!"{baseName}_mat" 1 nextVid)
    else
      pure (nextVid + 3, nextVid + 2,
        emitDupSliceConst baseName bytes #[1, 1, c] #[1, 2, c]
          #[0, 0, 0] #[1, 1, c] #[1, 1, 1] nextVid)
  | [h, r, c] =>
    if h < 2 || r == 0 || c == 0 || bytes.size != 2 * (h * (r * c)) then
      throw s!"lowerOnnxToCore: invalid 3D constant materialization shape {targetSh}"
    else
      let splitNds := emitSplitConstConcat baseName bytes (2 * (r * c))
        #[1, 1, r, c] #[1, h - 1, r, c] #[1, h, r, c] s!"{baseName}_cat4" 1 nextVid
      let rsh : IRNode CoreOp := {
        name := s!"{baseName}_mat"
        op := .reshape #[h, r, c]
        inputs := #[nextVid + 2]
        outputs := #[(nextVid + 3, { shape := #[h, r, c], dtype := .fp16 })]
      }
      pure (nextVid + 4, nextVid + 3, splitNds ++ [rsh])
  | [1, h, r, c] =>
    if h == 0 || r == 0 || c == 0 || bytes.size != 2 * (h * (r * c)) then
      throw s!"lowerOnnxToCore: invalid 4D constant materialization shape {targetSh}"
    else if h >= 2 then
      pure (nextVid + 3, nextVid + 2,
        emitSplitConstConcat baseName bytes (2 * (r * c))
          #[1, 1, r, c] #[1, h - 1, r, c] #[1, h, r, c] s!"{baseName}_mat" 1 nextVid)
    else if r >= 2 then
      pure (nextVid + 3, nextVid + 2,
        emitSplitConstConcat baseName bytes (2 * c)
          #[1, 1, 1, c] #[1, 1, r - 1, c] #[1, 1, r, c] s!"{baseName}_mat" 2 nextVid)
    else
      pure (nextVid + 3, nextVid + 2,
        emitDupSliceConst baseName bytes #[1, 1, 1, c] #[1, 2, 1, c]
          #[0, 0, 0, 0] #[1, 1, 1, c] #[1, 1, 1, 1] nextVid)
  | _ =>
    throw s!"lowerOnnxToCore: unsupported constant materialization shape {targetSh}"

/-- Validate general ONNX `Concat` input shapes along normalized axis `ax` and compute the
    output shape matching `Vane.IR.evalConcat`. -/
def resolveOnnxConcatGeneralShape (ax : Nat) (inShapes : List (List Nat)) : Except String (List Nat) :=
  match inShapes with
  | [] => .error "lowerOnnxToCore: Concat expects >= 1 input"
  | sh0 :: _ =>
    let r := sh0.length
    if ax >= r || !sh0.all (· > 0) then
      .error s!"lowerOnnxToCore: Concat invalid axis {ax} or non-positive shape {sh0}"
    else
      let compat := inShapes.all fun sh =>
        sh.length == r &&
        sh.all (· > 0) &&
        (List.range r).all fun i => i == ax || sh.getD i 0 == sh0.getD i 0
      if !compat then
        .error s!"lowerOnnxToCore: Concat incompatible input shapes {inShapes} for axis {ax}"
      else
        let sumAxis := inShapes.foldl (fun acc sh => acc + sh.getD ax 0) 0
        let outSh := (List.range r).map fun i => if i == ax then sumAxis else sh0.getD i 0
        .ok outSh

/-- Check whether every prefix width sum (except the last) of 4D shapes `[1, c, h, w]` is 32-aligned. -/
def concatWPrefixAligned (acc : Nat) : List (List Nat) → Bool
  | [] => true
  | [_] => true
  | [1, _, _, w] :: rest => (acc + w) % 32 == 0 && concatWPrefixAligned (acc + w) rest
  | _ => false

/-- Reshape each `[1, c, 1, wi]` operand (activation or FP16 initializer) to `[1, c, wi, 1]` so
    non-32-aligned 4D `H=1` W-axis `Concat` lowers cleanly via `CoreOp.concat 2` + reshape back. -/
def prepareConcatH1WInputs (baseName : String) (inits : List OnnxInitSpec) (cO : Nat)
    (nextVid : Nat) :
    List (String × ValueId × List Nat × Bool) →
    Except String (Nat × List ValueId × List (IRNode CoreOp))
  | [] => .ok (nextVid, [], [])
  | (nm, vid, sh, isConst) :: rest =>
    match sh with
    | [1, _, 1, wi] => do
      let (nv1, v1, nds1) ←
        if isConst then
          match lookupOnnxInitSpec inits nm with
          | some spec =>
            let cNd : IRNode CoreOp := {
              name := s!"{baseName}_cw_{nextVid}"
              op := .const (.fp16 spec.fp16Bytes)
              inputs := #[]
              outputs := #[(nextVid, { shape := #[1, cO, wi, 1], dtype := .fp16 })]
            }
            pure (nextVid + 1, nextVid, [cNd])
          | none => throw s!"lowerOnnxToCore: Concat missing initializer spec '{nm}'"
        else
          let rNd : IRNode CoreOp := {
            name := s!"{baseName}_rw_{nextVid}"
            op := .transpose #[0, 1, 3, 2]
            inputs := #[vid]
            outputs := #[(nextVid, { shape := #[1, cO, wi, 1], dtype := .fp16 })]
          }
          pure (nextVid + 1, nextVid, [rNd])
      let (nv2, vidsRest, ndsRest) ← prepareConcatH1WInputs baseName inits cO nv1 rest
      pure (nv2, v1 :: vidsRest, nds1 ++ ndsRest)
    | _ => throw s!"lowerOnnxToCore: Concat H=1 W-axis expected [1, {cO}, 1, W], got {sh}"

/-- Lift each 2D `[r, c]` operand (activation or FP16 initializer) to `[1, r, c]` for 2D `Concat`
    when the output shape `[m, k]` has `m ≥ 2`. -/
def prepareConcat2DInputs (baseName : String) (inits : List OnnxInitSpec) (nextVid : Nat) :
    List (String × ValueId × List Nat × Bool) →
    Except String (Nat × List ValueId × List (IRNode CoreOp))
  | [] => .ok (nextVid, [], [])
  | (nm, vid, sh, isConst) :: rest => do
    let (nv1, v1, _, nds1) ← liftBinaryOperand2D "Concat" s!"{baseName}_{nextVid}" inits nextVid nm vid sh isConst
    let (nv2, vidsRest, ndsRest) ← prepareConcat2DInputs baseName inits nv1 rest
    pure (nv2, v1 :: vidsRest, nds1 ++ ndsRest)

/-- Verify that every FP16 initializer input passed directly to `Concat` has no NaN words
    (so promoting initializer words into an activation preserves `AllNonNaN`). -/
def checkConcatConstsNonNaN (inits : List OnnxInitSpec) :
    List (String × ValueId × List Nat × Bool) → Except String Unit
  | [] => .ok ()
  | (nm, _, _, isConst) :: rest => do
    if isConst then
      match lookupOnnxInitSpec inits nm with
      | some spec =>
        if !(f16BytesToWords spec.fp16Bytes).all (fun w => !isF16NaN w) then
          throw s!"lowerOnnxToCore: Concat initializer '{nm}' contains NaN"
      | none => throw s!"lowerOnnxToCore: Concat missing initializer spec '{nm}'"
    checkConcatConstsNonNaN inits rest

/-- Classification of multi-input ONNX `Concat` lowering strategy. -/
inductive ConcatLoweringMode where
  | h1w (cO wO : Nat)
  | lift2D (m k : Nat)
  | direct

/-- Select the multi-input ONNX `Concat` lowering strategy for normalized axis `ax`. -/
def classifyConcatMode (ax : Nat) (inShapes : List (List Nat)) (outShape : List Nat) :
    ConcatLoweringMode :=
  match outShape with
  | [1, cO, 1, wO] =>
    if ax == 3 && !concatWPrefixAligned 0 inShapes then .h1w cO wO else .direct
  | [m, k] =>
    if m >= 2 && k >= 1 then .lift2D m k else .direct
  | _ => .direct

/-- Emit a single direct CoreIR `.concat ax` node with logical output shape `outShape`. -/
def emitDirectConcat (baseName outName : String) (ax nextVid : Nat) (mp : OnnxLowerMap)
    (inVids : List ValueId) (outShape : List Nat) :
    Nat × OnnxLowerMap × List (IRNode CoreOp) :=
  let coreNode : IRNode CoreOp := {
    name := baseName
    op := .concat ax
    inputs := inVids.toArray
    outputs := #[(nextVid, { shape := outShape.toArray, dtype := .fp16 })]
  }
  (nextVid + 1, (outName, nextVid, outShape, false) :: mp, [coreNode])

/-- Lower an ONNX `Concat` node (`≥ 1` activation and/or FP16 initializer inputs along any valid
    normalized `axis`) into CoreIR `.concat` (or `.reshape` for 1-input identity). -/
def lowerConcat (inits : List OnnxInitSpec) (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if nd.inputs.isEmpty || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: Concat expects >= 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let rawAxis ← parseOnnxConcatAxisAux none nd.attributes.toList
  let outName := nd.outputs[0]!
  checkOutFresh "Concat" mp outName
  let inNames := nd.inputs.toList
  let inInfos ← lookupAnyTensors "Concat" mp inNames
  let named := inNames.zip inInfos |>.map fun (nm, (vid, sh, isC)) => (nm, vid, sh, isC)
  checkConcatConstsNonNaN inits named
  let firstShape := match inInfos with | (_, sh, _) :: _ => sh | [] => []
  let rank := firstShape.length
  if rank == 0 then
    throw "lowerOnnxToCore: Concat does not support rank-0 inputs"
  let normAxis := if rawAxis < 0 then rawAxis + (rank : Int) else rawAxis
  if normAxis < 0 || normAxis >= (rank : Int) then
    throw s!"lowerOnnxToCore: Concat axis={rawAxis} out of range for rank {rank}"
  let ax := normAxis.toNat
  let inShapes := inInfos.map (·.2.1)
  let outShape ← resolveOnnxConcatGeneralShape ax inShapes
  if (onnxShapeToDims? outShape).isNone then
    throw s!"lowerOnnxToCore: Concat unsupported output shape {outShape}"
  let baseName := if nd.name.isEmpty then outName else nd.name
  match inInfos with
  | [(inVid, _, isConst)] =>
    let coreOutSh := onnxShapeToCoreShape outShape
    if isConst then
      match lookupOnnxInitSpec inits nd.inputs[0]! with
      | some spec =>
        let (nv1, outVid, nds) ← materializeConstAsActivation baseName spec.fp16Bytes coreOutSh nextVid
        pure (nv1, (outName, outVid, outShape, false) :: mp, nds)
      | none => throw s!"lowerOnnxToCore: Concat missing initializer spec '{nd.inputs[0]!}'"
    else
      let outVid := nextVid
      let coreNode : IRNode CoreOp := {
        name := baseName
        op := .reshape coreOutSh.toArray
        inputs := #[inVid]
        outputs := #[(outVid, { shape := coreOutSh.toArray, dtype := .fp16 })]
      }
      pure (nextVid + 1, (outName, outVid, outShape, false) :: mp, [coreNode])
  | _ =>
    match classifyConcatMode ax inShapes outShape with
    | .h1w cO wO =>
      let (nv1, prepVids, prepNds) ← prepareConcatH1WInputs baseName inits cO nextVid named
      let catVid := nv1
      let catNode : IRNode CoreOp := {
        name := s!"{baseName}_cat2"
        op := .concat 2
        inputs := prepVids.toArray
        outputs := #[(catVid, { shape := #[1, cO, wO, 1], dtype := .fp16 })]
      }
      let (nv2, outVid, trNds) := emitChunkedTransposeHW baseName catVid cO wO 1 (nv1 + 1)
      pure (nv2, (outName, outVid, outShape, false) :: mp, prepNds ++ [catNode] ++ trNds)
    | .lift2D m k =>
      let (nv1, prepVids, prepNds) ← prepareConcat2DInputs baseName inits nextVid named
      let outVid := nv1
      let catNode : IRNode CoreOp := {
        name := baseName
        op := .concat (ax + 1)
        inputs := prepVids.toArray
        outputs := #[(outVid, { shape := #[1, m, k], dtype := .fp16 })]
      }
      pure (nv1 + 1, (outName, outVid, outShape, false) :: mp, prepNds ++ [catNode])
    | .direct =>
      pure (emitDirectConcat baseName outName ax nextVid mp (inInfos.map Prod.fst) outShape)

/-- Lower an ONNX `Relu` node into a CoreIR `.lut .relu` node. -/
def lowerRelu (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: Relu expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"lowerOnnxToCore: Relu expects 0 attributes, got {nd.attributes.size}"
  let outName := nd.outputs[0]!
  checkOutFresh "Relu" mp outName
  let (inVid, inShape) ← lookupActivation "Relu" mp nd.inputs[0]!
  let outVid := nextVid
  let outTy : TensorType := { shape := (onnxShapeToCoreShape inShape).toArray, dtype := .fp16 }
  let coreNode : IRNode CoreOp := {
    name := if nd.name.isEmpty then outName else nd.name
    op := .lut .relu
    inputs := #[inVid]
    outputs := #[(outVid, outTy)]
  }
  pure (nextVid + 1, (outName, outVid, inShape, false) :: mp, [coreNode])

/-- Lower an ONNX `Clip` node into a CoreIR `.lut` activation node. -/
def lowerClip (inits : List OnnxInitSpec) (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if nd.inputs.size != 3 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: Clip expects 3 inputs (X, min, max) and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"lowerOnnxToCore: Clip expects 0 attributes, got {nd.attributes.size}"
  let outName := nd.outputs[0]!
  checkOutFresh "Clip" mp outName
  let (inVid, inShape) ← lookupActivation "Clip" mp nd.inputs[0]!
  let minName := nd.inputs[1]!
  let maxName := nd.inputs[2]!
  let some minSpec := lookupOnnxInitSpec inits minName
    | throw s!"lowerOnnxToCore: Clip min '{minName}' must be a static FP16 initializer"
  let some maxSpec := lookupOnnxInitSpec inits maxName
    | throw s!"lowerOnnxToCore: Clip max '{maxName}' must be a static FP16 initializer"
  if !minSpec.shape.isEmpty || !maxSpec.shape.isEmpty then
    throw s!"lowerOnnxToCore: Clip min/max must be rank-0 FP16 scalars, got {minSpec.shape} and {maxSpec.shape}"
  let loWord := (f16BytesToWords minSpec.fp16Bytes).getD 0 0x0000
  let hiWord := (f16BytesToWords maxSpec.fp16Bytes).getD 0 0x0000
  let (actSpec, _, _) ← resolveOnnxClip loWord hiWord
  let outVid := nextVid
  let outTy : TensorType := { shape := (onnxShapeToCoreShape inShape).toArray, dtype := .fp16 }
  let coreNode : IRNode CoreOp := {
    name := if nd.name.isEmpty then outName else nd.name
    op := .lut actSpec
    inputs := #[inVid]
    outputs := #[(outVid, outTy)]
  }
  pure (nextVid + 1, (outName, outVid, inShape, false) :: mp, [coreNode])

/-- Verify at lowering time that `lspec` builds an unshifted general ANE LUT descriptor
    (`.generalLut _ _ none`), keeping the proof kernel independent of opaque `Float` reduction. -/
def checkUnshiftedGeneralLut (opName : String) (lspec : Lut.LutSpec) : Except String Unit :=
  match extractNeActOp? (.lut lspec) with
  | some (.generalLut _ _ none) => pure ()
  | _ => throw s!"lowerOnnxToCore: {opName} failed to build unshifted ANE LUT descriptor"

/-- Lower an ONNX `HardSigmoid` node (`alpha > 0` finite with valid LUT, `beta = 0.5`,
    4D `[1, C, H, W]` or 2D `[1, C]`) into a CoreIR `.lut (.lut (.hardSigmoid alpha 0.5))` node. -/
def lowerHardSigmoid (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: HardSigmoid expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let hs ← parseOnnxHardSigmoidAttrs nd.attributes.toList
  let outName := nd.outputs[0]!
  checkOutFresh "HardSigmoid" mp outName
  let (inVid, inShape) ← lookupActivation "HardSigmoid" mp nd.inputs[0]!
  let _ ← validateOnnxActShape "HardSigmoid" inShape
  checkUnshiftedGeneralLut "HardSigmoid" (.hardSigmoid hs.alpha 0.5)
  let outVid := nextVid
  let outTy : TensorType := { shape := inShape.toArray, dtype := .fp16 }
  let coreNode : IRNode CoreOp := {
    name := if nd.name.isEmpty then outName else nd.name
    op := .lut (.lut (.hardSigmoid hs.alpha 0.5))
    inputs := #[inVid]
    outputs := #[(outVid, outTy)]
  }
  pure (nextVid + 1, (outName, outVid, inShape, false) :: mp, [coreNode])

/-- Lower an ONNX `HardSwish` node (4D `[1, C, H, W]` or 2D `[1, C]`) into the exact 2-node
    CoreIR composition `h := HardSigmoid(1/6, 0.5)(x)` (with fresh internal `ValueId` not
    registered in `mp`) followed by `y := Mul(x, h)`. -/
def lowerHardSwish (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: HardSwish expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"lowerOnnxToCore: HardSwish expects 0 attributes, got {nd.attributes.size}"
  let outName := nd.outputs[0]!
  checkOutFresh "HardSwish" mp outName
  let (inVid, inShape) ← lookupActivation "HardSwish" mp nd.inputs[0]!
  let _ ← validateOnnxActShape "HardSwish" inShape
  checkUnshiftedGeneralLut "HardSwish" (.hardSigmoid hardSwishAlpha 0.5)
  let baseName := if nd.name.isEmpty then outName else nd.name
  let hVid := nextVid
  let outVid := nextVid + 1
  let outTy : TensorType := { shape := inShape.toArray, dtype := .fp16 }
  let hNode : IRNode CoreOp := {
    name := s!"{baseName}_hsig"
    op := .lut (.lut (.hardSigmoid hardSwishAlpha 0.5))
    inputs := #[inVid]
    outputs := #[(hVid, outTy)]
  }
  let mulNode : IRNode CoreOp := {
    name := baseName
    op := .elemBinary .mul
    inputs := #[inVid, hVid]
    outputs := #[(outVid, outTy)]
  }
  pure (nextVid + 2, (outName, outVid, inShape, false) :: mp, [hNode, mulNode])

/-- Lower an ONNX `Conv` node into a CoreIR `.conv` node. -/
def lowerConv (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if (nd.inputs.size != 2 && nd.inputs.size != 3) || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: Conv expects 2 or 3 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let outName := nd.outputs[0]!
  checkOutFresh "Conv" mp outName
  let (xVid, xShape) ← lookupActivation "Conv" mp nd.inputs[0]!
  let (wVid, wShape) ← lookupConstTensor "Conv" mp nd.inputs[1]!
  let bInfo? ← lookupOptionalConstInit "Conv" mp (optionalInputName nd)
  let attrs ← parseOnnxConvAttrs nd.attributes.toList
  let rc ← resolveOnnxConv attrs xShape wShape (bInfo?.map (·.2))
  let outVid := nextVid
  let outTy : TensorType := { shape := rc.outShape.toArray, dtype := .fp16 }
  let coreNode : IRNode CoreOp := {
    name := if nd.name.isEmpty then outName else nd.name
    op := .conv rc.kh rc.kw rc.sy rc.sx rc.pads rc.groups bInfo?.isSome .none
    inputs := match bInfo? with
      | none => #[xVid, wVid]
      | some (bVid, _) => #[xVid, wVid, bVid]
    outputs := #[(outVid, outTy)]
  }
  pure (nextVid + 1, (outName, outVid, rc.outShape, false) :: mp, [coreNode])

/-- Lower an ONNX `GlobalAveragePool` node into a CoreIR `.reduce .mean` or split C-slice/reduce/concat sequence. -/
def lowerGlobalAveragePool (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: GlobalAveragePool expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"lowerOnnxToCore: GlobalAveragePool expects 0 attributes, got {nd.attributes.size}"
  let outName := nd.outputs[0]!
  checkOutFresh "GlobalAveragePool" mp outName
  let (inVid, inShape) ← lookupActivation "GlobalAveragePool" mp nd.inputs[0]!
  let (c, h, w) ← expectShape1CHW "GlobalAveragePool" inShape
  if c == 0 || c > 65535 || h == 0 || h > 65535 || w == 0 || w > 65535 then
    throw s!"lowerOnnxToCore: GlobalAveragePool dims out of range [1, {c}, {h}, {w}]"
  let outShape := [1, c, 1, 1]
  let outTy : TensorType := { shape := outShape.toArray, dtype := .fp16 }
  let baseName := if nd.name.isEmpty then outName else nd.name
  if c > maxMultiPassPeReduceChannels && (h > 1 || w > 512) then
    let (nvMid, chunkNodes, redVids) := buildGapSplitChunks baseName inVid c h w 0 nextVid
    let outVid := nvMid
    let concatNode : IRNode CoreOp := {
      name := baseName
      op := .concat 1
      inputs := redVids.toArray
      outputs := #[(outVid, outTy)]
    }
    pure (nvMid + 1, (outName, outVid, outShape, false) :: mp, chunkNodes ++ [concatNode])
  else
    let outVid := nextVid
    let coreNode : IRNode CoreOp := {
      name := baseName
      op := .reduce .mean #[2, 3] true 0
      inputs := #[inVid]
      outputs := #[(outVid, outTy)]
    }
    pure (nextVid + 1, (outName, outVid, outShape, false) :: mp, [coreNode])

/-- Lower an ONNX `Flatten` node into a CoreIR `.reshape #[1, c]` node. -/
def lowerFlatten (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: Flatten expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let axis ← parseOnnxFlattenAxis nd.attributes.toList
  let outName := nd.outputs[0]!
  checkOutFresh "Flatten" mp outName
  let (inVid, inShape) ← lookupActivation "Flatten" mp nd.inputs[0]!
  let c ← expectShape1C11 "Flatten" inShape
  if c == 0 || c > 65535 then
    throw s!"lowerOnnxToCore: Flatten channel dim out of range [1, {c}, 1, 1]"
  let normAxis := if axis < 0 then axis + 4 else axis
  if normAxis != 0 && normAxis != 1 then
    throw s!"lowerOnnxToCore: Flatten on [1, {c}, 1, 1] requires axis in [0, 1, -4, -3], got {axis}"
  let outShape := [1, c]
  let outVid := nextVid
  let outTy : TensorType := { shape := outShape.toArray, dtype := .fp16 }
  let coreNode : IRNode CoreOp := {
    name := if nd.name.isEmpty then outName else nd.name
    op := .reshape #[1, c]
    inputs := #[inVid]
    outputs := #[(outVid, outTy)]
  }
  pure (nextVid + 1, (outName, outVid, outShape, false) :: mp, [coreNode])

/-- Lower an ONNX `Gemm` node:
    - Static matvec (`transB=1, alpha=1, beta=1`, `A=[1,Cin]` activation, `B=[Cout,Cin]` initializer,
      optional `C=[Cout]` initializer) into a 4D constant weight node plus a 1x1 CoreIR `.conv` node.
    - Dynamic 2D matmul (`transA=0, transB=0, beta=1`, finite non-zero FP16-exact `alpha`, `C` omitted,
      both `A=[M,K]` and `B=[K,N]` activations with `2 ≤ M ≤ 2048, 2 ≤ K ≤ 32768, 1 ≤ N ≤ 65535`)
      into a CoreIR `.matmul false false scaleBits` node on CoreIR `[1, M, K] × [1, K, N] → [1, M, N]`. -/
def lowerGemm (inits : List OnnxInitSpec) (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if (nd.inputs.size != 2 && nd.inputs.size != 3) || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: Gemm expects 2 or 3 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  match parseOnnxGemmMode nd.attributes.toList with
  | .ok .staticMatVec =>
    let outName := nd.outputs[0]!
    checkOutFresh "Gemm" mp outName
    let (aVid, aShape) ← lookupActivation "Gemm" mp nd.inputs[0]!
    let bName := nd.inputs[1]!
    let some bSpec := lookupOnnxInitSpec inits bName
      | throw s!"lowerOnnxToCore: Gemm weight B '{bName}' must be a static FP16 initializer"
    let cInfo? ← lookupOptionalConstInit "Gemm" mp (optionalInputName nd)
    let cin ← expectShape1C "Gemm" aShape
    let (cout, cinB) ← expectShape2D "Gemm" bSpec.shape
    if cinB != cin then
      throw s!"lowerOnnxToCore: Gemm inner dim mismatch A=[1, {cin}] vs B=[{cout}, {cinB}]"
    if cin == 0 || cin > 65535 || cout == 0 || cout > 65535 then
      throw s!"lowerOnnxToCore: Gemm dims out of range cin={cin} cout={cout}"
    checkGemmBiasShape cInfo? cout
    let wVid4D := nextVid
    let outVid := nextVid + 1
    let w4DNode : IRNode CoreOp := {
      name := if nd.name.isEmpty then s!"{outName}_w4d" else s!"{nd.name}_w4d"
      op := .const (.fp16 bSpec.fp16Bytes)
      inputs := #[]
      outputs := #[(wVid4D, { shape := #[cout, cin, 1, 1], dtype := .fp16 })]
    }
    let convNode : IRNode CoreOp := {
      name := if nd.name.isEmpty then outName else nd.name
      op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 cInfo?.isSome .none
      inputs := match cInfo? with
        | none => #[aVid, wVid4D]
        | some (cVid, _) => #[aVid, wVid4D, cVid]
      outputs := #[(outVid, { shape := #[1, cout], dtype := .fp16 })]
    }
    pure (nextVid + 2, (outName, outVid, [1, cout], false) :: mp, [w4DNode, convNode])
  | .ok (.dynamicMatMul scaleBits) =>
    if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then
      throw "lowerOnnxToCore: dynamic 2D Gemm does not support bias input C"
    let outName := nd.outputs[0]!
    checkOutFresh "Gemm" mp outName
    let (aVid, aShape) ← lookupActivation "Gemm" mp nd.inputs[0]!
    let (bVid, bShape) ← lookupActivation "Gemm" mp nd.inputs[1]!
    match aShape, bShape with
    | [m, k], [kB, n] =>
      if !(k == kB && 2 ≤ m && m ≤ 2048 && 2 ≤ k && k ≤ 32768 && 1 ≤ n && n ≤ 65535) then
        throw s!"lowerOnnxToCore: dynamic 2D Gemm unsupported dims A=[{m}, {k}] B=[{kB}, {n}] (expected k=kB, 2<=M<=2048, 2<=K<=32768, 1<=N<=65535)"
      let outVid := nextVid
      let coreNode : IRNode CoreOp := {
        name := if nd.name.isEmpty then outName else nd.name
        op := .matmul false false scaleBits
        inputs := #[aVid, bVid]
        outputs := #[(outVid, { shape := #[1, m, n], dtype := .fp16 })]
      }
      pure (nextVid + 1, (outName, outVid, [m, n], false) :: mp, [coreNode])
    | _, _ =>
      throw s!"lowerOnnxToCore: dynamic 2D Gemm expects 2D inputs A=[M, K] and B=[K, N], got A={aShape} B={bShape}"
  | .error msg =>
    throw s!"lowerOnnxToCore: {msg}"

/-- Explicit backend-legality guard matching `evalCorePoolVal` and `extractCoreDagNode`
    so `lowerPool` carries the exact per-backend preconditions without unfolding `Vane.Pool`. -/
def poolBackendGuardOk (kind : PoolKind) (inD : TensorDims) (kh kw : Nat) (excl : Bool)
    (backend : PoolBackend) (gh gw : PoolAxisGeom) : Bool :=
  match backend with
  | .pePool =>
    1 <= kh && kh <= 5 && 1 <= kw && kw <= 5 &&
    (gh.sEff == 1 || gh.sEff == 2) && (gw.sEff == 1 || gw.sEff == 2) &&
    gh.padBefore < kh && gw.padBefore < kw
  | .nePool =>
    let avgPadOk : Bool := match kind with
      | .max => true
      | .avg => !excl || (gh.padBefore == 0 && gh.padAfter == 0 &&
                          gw.padBefore == 0 && gw.padAfter == 0)
    1 <= kh && kh <= 15 && 1 <= kw && kw <= 8 &&
    (gh.sEff == 1 || gh.sEff == 2) && (gw.sEff == 1 || gw.sEff == 2) &&
    gh.padBefore < kh && gw.padBefore < kw && avgPadOk
  | .peReduceGlobal =>
    inD.c <= 65535 && inD.h <= 65535 && inD.w <= 65535 &&
    gh.out == 1 && gw.out == 1

/-- Lower an ONNX `MaxPool` or `AveragePool` node into a single CoreIR `.pool` node. -/
def lowerPool (kind : PoolKind) (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  let opName := match kind with | .max => "MaxPool" | .avg => "AveragePool"
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: {opName} expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let outName := nd.outputs[0]!
  checkOutFresh opName mp outName
  let (inVid, inShape) ← lookupActivation opName mp nd.inputs[0]!
  let (c, h, w) ← expectShape1CHW opName inShape
  let attrs ← parseOnnxPoolAttrsWithCeil opName kind nd.attributes.toList
  let resolved ← resolveOnnxPool opName kind attrs inShape
  let inD : TensorDims := { c := c, h := h, w := w }
  let pspec : PoolSpec := {
    target := .h16, op := kind, dims := inD,
    kh := resolved.kh, kw := resolved.kw, sh := resolved.sh, sw := resolved.sw,
    pad := resolved.pad, excludePad := resolved.excludePad
  }
  let (backend, gh, gw) ← resolvePoolBackend pspec
  if resolved.outShape != [1, c, gh.out, gw.out] ||
     !poolBackendGuardOk kind inD resolved.kh resolved.kw resolved.excludePad backend gh gw then
    throw s!"lowerOnnxToCore: {opName} unsupported pool backend geometry for shape {inShape} -> {resolved.outShape}"
  let outVid := nextVid
  let outTy : TensorType := { shape := resolved.outShape.toArray, dtype := .fp16 }
  let coreNode : IRNode CoreOp := {
    name := if nd.name.isEmpty then outName else nd.name
    op := .pool kind resolved.kh resolved.kw resolved.sh resolved.sw resolved.pad resolved.excludePad
    inputs := #[inVid]
    outputs := #[(outVid, outTy)]
  }
  pure (nextVid + 1, (outName, outVid, resolved.outShape, false) :: mp, [coreNode])

/-- Lower an ONNX `Reshape` node (opset ≥ 5) with a 1D `INT64` `shape` initializer into a CoreIR
    `.reshape` node. -/
def lowerReshape (opset : Int) (int64Inits : OnnxInt64InitMap)
    (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if opset < 5 then
    throw s!"lowerOnnxToCore: Reshape requires opset >= 5, got {opset}"
  if nd.inputs.size != 2 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: Reshape expects 2 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let allowZero ← parseOnnxReshapeAllowZeroAux false 0 nd.attributes.toList
  let outName := nd.outputs[0]!
  checkOutFresh "Reshape" mp outName
  let (inVid, inShape) ← lookupActivation "Reshape" mp nd.inputs[0]!
  let shapeName := nd.inputs[1]!
  let some shapeSpec := onnxInt64EnvLookup int64Inits shapeName
    | throw s!"lowerOnnxToCore: Reshape shape input '{shapeName}' must be a static INT64 initializer"
  if shapeSpec.shape.length != 1 then
    throw s!"lowerOnnxToCore: Reshape shape initializer '{shapeName}' must be 1D, got shape {shapeSpec.shape}"
  let outShape ← resolveOnnxReshapeShape allowZero inShape shapeSpec.values
  if (onnxShapeToDims? outShape).isNone then
    throw s!"lowerOnnxToCore: Reshape unsupported output shape {outShape}"
  let baseName := if nd.name.isEmpty then outName else nd.name
  let coreInSh := onnxShapeToCoreShape inShape
  let coreOutSh := onnxShapeToCoreShape outShape
  let (nv1, outVid, nds) := emitReshapeBridged baseName inVid coreInSh coreOutSh nextVid
  pure (nv1, (outName, outVid, outShape, false) :: mp, nds)

/-- Emit the CoreIR node(s) for a 4D `[1, c, h, w]` transpose under effective permutation `effPerm`. -/
def emitTranspose4DCore (baseName : String) (inVid : ValueId) (c h w : Nat)
    (effPerm : Array Nat) (outShape : List Nat) (nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  if effPerm == #[0, 1, 3, 2] then
    emitChunkedTransposeHW baseName inVid c h w nextVid
  else if effPerm == #[0, 3, 2, 1] then
    emitChunkedTransposeC4D baseName inVid c h w w h #[0, 3, 2, 1] nextVid
  else if effPerm == #[0, 2, 3, 1] then
    emitChunkedTransposeC4D baseName inVid c h w h w #[0, 2, 3, 1] nextVid
  else if effPerm == #[0, 3, 1, 2] then
    emitChunkedTransposeH312 baseName inVid c h w nextVid
  else
    let coreNode : IRNode CoreOp := {
      name := baseName
      op := .transpose effPerm
      inputs := #[inVid]
      outputs := #[(nextVid, { shape := outShape.toArray, dtype := .fp16 })]
    }
    (nextVid + 1, nextVid, [coreNode])

/-- Emit a 3D `[1, m, k]` transpose bridged through 4D `[1, m, 1, k] -> trOutSh -> outSh3d`. -/
def emitTranspose3DVia4D (baseName : String) (inVid : ValueId) (m k : Nat)
    (perm4d trOutSh outSh3d : Array Nat) (nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  let v1 := nextVid
  let v2 := nextVid + 1
  let outVid := nextVid + 2
  let r1 : IRNode CoreOp := {
    name := s!"{baseName}_r4d"
    op := .reshape #[1, m, 1, k]
    inputs := #[inVid]
    outputs := #[(v1, { shape := #[1, m, 1, k], dtype := .fp16 })]
  }
  let trNode : IRNode CoreOp := {
    name := s!"{baseName}_tr"
    op := .transpose perm4d
    inputs := #[v1]
    outputs := #[(v2, { shape := trOutSh, dtype := .fp16 })]
  }
  let r2 : IRNode CoreOp := {
    name := baseName
    op := .reshape outSh3d
    inputs := #[v2]
    outputs := #[(outVid, { shape := outSh3d, dtype := .fp16 })]
  }
  (nextVid + 3, outVid, [r1, trNode, r2])

/-- Lower an ONNX `Transpose` node (with optional `perm`, defaulting to reverse `[rank - 1, ..., 0]`)
    into CoreIR `.transpose` / `.reshape` nodes. -/
def lowerTranspose (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: Transpose expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let perm? ← parseOnnxTransposePermAux none nd.attributes.toList
  let outName := nd.outputs[0]!
  checkOutFresh "Transpose" mp outName
  let (inVid, inShape) ← lookupActivation "Transpose" mp nd.inputs[0]!
  if !inShape.all (· > 0) then
    throw s!"lowerOnnxToCore: Transpose non-positive input shape {inShape}"
  let perm ← resolveOnnxTransposePerm inShape.length perm?
  let outShape := transposeShape inShape perm
  if (onnxShapeToDims? outShape).isNone then
    throw s!"lowerOnnxToCore: Transpose unsupported output shape {outShape}"
  let baseName := if nd.name.isEmpty then outName else nd.name
  match inShape with
  | [1, c, h, w] =>
    let p0 := perm.getD 0 0
    let effPerm ←
      if p0 == 0 then
        pure perm
      else if inShape.getD p0 0 == 1 then
        pure (perm.map fun a => if a == p0 then 0 else if a == 0 then p0 else a)
      else
        throw s!"lowerOnnxToCore: Transpose 4D perm {perm.toList} produces non-unit batch dim on {inShape}"
    let (nv1, outVid, nds) := emitTranspose4DCore baseName inVid c h w effPerm outShape nextVid
    pure (nv1, (outName, outVid, outShape, false) :: mp, nds)
  | [h, m, k] =>
    if perm == #[0, 1, 2] then
      let outVid := nextVid
      let coreNode : IRNode CoreOp := {
        name := baseName
        op := .transpose perm
        inputs := #[inVid]
        outputs := #[(outVid, { shape := outShape.toArray, dtype := .fp16 })]
      }
      pure (nextVid + 1, (outName, outVid, outShape, false) :: mp, [coreNode])
    else if perm == #[0, 2, 1] then
      if m <= 128 then
        let outVid := nextVid
        let coreNode : IRNode CoreOp := {
          name := baseName
          op := .transpose perm
          inputs := #[inVid]
          outputs := #[(outVid, { shape := outShape.toArray, dtype := .fp16 })]
        }
        pure (nextVid + 1, (outName, outVid, outShape, false) :: mp, [coreNode])
      else if h == 1 then
        let (nv1, outVid, nds) := emitChunkedTranspose3DCW baseName inVid m k nextVid
        pure (nv1, (outName, outVid, outShape, false) :: mp, nds)
      else
        let (nv1, outVid, nds) := emitChunkedTranspose3DBatched baseName inVid h m k nextVid
        pure (nv1, (outName, outVid, outShape, false) :: mp, nds)
    else if h == 1 && perm == #[2, 1, 0] then
      let (nv1, outVid, nds) :=
        emitTranspose3DVia4D baseName inVid m k #[0, 3, 1, 2] #[1, k, m, 1] #[k, m, 1] nextVid
      pure (nv1, (outName, outVid, outShape, false) :: mp, nds)
    else if h == 1 && perm == #[1, 2, 0] then
      let (nv1, outVid, nds) :=
        emitTranspose3DVia4D baseName inVid m k #[0, 1, 3, 2] #[1, m, k, 1] #[m, k, 1] nextVid
      pure (nv1, (outName, outVid, outShape, false) :: mp, nds)
    else if (h == 1 && perm == #[1, 0, 2]) || (k == 1 && perm == #[2, 0, 1]) then
      let outVid := nextVid
      let coreNode : IRNode CoreOp := {
        name := baseName
        op := .reshape outShape.toArray
        inputs := #[inVid]
        outputs := #[(outVid, { shape := outShape.toArray, dtype := .fp16 })]
      }
      pure (nextVid + 1, (outName, outVid, outShape, false) :: mp, [coreNode])
    else
      throw s!"lowerOnnxToCore: Transpose unsupported 3D perm {perm.toList} on shape {inShape}"
  | [m, k] =>
    let coreOutSh := onnxShapeToCoreShape outShape
    if perm == #[0, 1] || m == 1 || k == 1 then
      let outVid := nextVid
      let coreNode : IRNode CoreOp := {
        name := baseName
        op := .reshape coreOutSh.toArray
        inputs := #[inVid]
        outputs := #[(outVid, { shape := coreOutSh.toArray, dtype := .fp16 })]
      }
      pure (nextVid + 1, (outName, outVid, outShape, false) :: mp, [coreNode])
    else if m <= 128 then
      let outVid := nextVid
      let coreNode : IRNode CoreOp := {
        name := baseName
        op := .transpose #[0, 2, 1]
        inputs := #[inVid]
        outputs := #[(outVid, { shape := #[1, k, m], dtype := .fp16 })]
      }
      pure (nextVid + 1, (outName, outVid, outShape, false) :: mp, [coreNode])
    else
      let (nv1, outVid, nds) := emitChunkedTranspose3DCW baseName inVid m k nextVid
      pure (nv1, (outName, outVid, outShape, false) :: mp, nds)
  | _ =>
    throw s!"lowerOnnxToCore: Transpose unsupported input shape {inShape}"

/-- Lower an ONNX `Slice` node (opset ≥ 10; fails closed for opset < 10) with 1D `INT64`
    `starts`, `ends`, optional `axes`, and optional positive `steps` initializers into CoreIR
    `.slice` (+ optional `.reshape` for 2D `[M, K] -> [1, outK]` unlifting). -/
def lowerSlice (opset : Int) (int64Inits : OnnxInt64InitMap)
    (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if opset < 10 then
    throw s!"lowerOnnxToCore: Slice requires opset >= 10, got {opset}"
  if nd.inputs.size < 3 || nd.inputs.size > 5 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: Slice expects 3..5 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"lowerOnnxToCore: Slice (opset >= 10) expects 0 attributes, got {nd.attributes.size}"
  let outName := nd.outputs[0]!
  checkOutFresh "Slice" mp outName
  let (inVid, inShape) ← lookupActivation "Slice" mp nd.inputs[0]!
  if !inShape.all (· > 0) then
    throw s!"lowerOnnxToCore: Slice non-positive input shape {inShape}"
  let starts ← lookupOnnxSliceInt64Param "starts" int64Inits nd.inputs[1]!
  let ends ← lookupOnnxSliceInt64Param "ends" int64Inits nd.inputs[2]!
  if starts.size != ends.size then
    throw s!"lowerOnnxToCore: Slice starts length {starts.size} != ends length {ends.size}"
  let m := starts.size
  if m > inShape.length then
    throw s!"lowerOnnxToCore: Slice starts length {m} exceeds input rank {inShape.length}"
  let axes ←
    if nd.inputs.size >= 4 && !nd.inputs[3]!.isEmpty then
      let a ← lookupOnnxSliceInt64Param "axes" int64Inits nd.inputs[3]!
      if a.size != m then
        throw s!"lowerOnnxToCore: Slice axes length {a.size} != starts length {m}"
      pure a
    else
      pure ((List.range m).map Int.ofNat).toArray
  let steps ←
    if nd.inputs.size >= 5 && !nd.inputs[4]!.isEmpty then
      let s ← lookupOnnxSliceInt64Param "steps" int64Inits nd.inputs[4]!
      if s.size != m then
        throw s!"lowerOnnxToCore: Slice steps length {s.size} != starts length {m}"
      pure s
    else
      pure (Array.replicate m (1 : Int))
  let rank := inShape.length
  let (beg, en, st) ←
    applyOnnxSliceSpecs inShape (Array.replicate rank 0) inShape.toArray (Array.replicate rank 1) []
      axes.toList starts.toList ends.toList steps.toList
  if !validSliceParams inShape beg en st then
    throw s!"lowerOnnxToCore: Slice invalid resolved bounds for shape {inShape}"
  let outShape := sliceShape inShape beg en st
  if (onnxShapeToDims? outShape).isNone then
    throw s!"lowerOnnxToCore: Slice unsupported output shape {outShape}"
  let baseName := if nd.name.isEmpty then outName else nd.name
  if inShape.length == 2 && inShape.getD 0 0 >= 2 then
    let beg3 := #[0, beg.getD 0 0, beg.getD 1 0]
    let en3 := #[1, en.getD 0 0, en.getD 1 0]
    let st3 := #[1, st.getD 0 0, st.getD 1 0]
    let o0 := outShape.getD 0 0
    let o1 := outShape.getD 1 0
    let slVid := nextVid
    let slNode : IRNode CoreOp := {
      name := if o0 == 1 then s!"{baseName}_sl3" else baseName
      op := .slice beg3 en3 st3
      inputs := #[inVid]
      outputs := #[(slVid, { shape := #[1, o0, o1], dtype := .fp16 })]
    }
    if o0 == 1 then
      let (nv2, outVid, rshNds) := emitReshapeBridged baseName slVid [1, 1, o1] [1, o1] (nextVid + 1)
      pure (nv2, (outName, outVid, outShape, false) :: mp, slNode :: rshNds)
    else
      pure (nextVid + 1, (outName, slVid, outShape, false) :: mp, [slNode])
  else
    let outVid := nextVid
    let coreNode : IRNode CoreOp := {
      name := baseName
      op := .slice beg en st
      inputs := #[inVid]
      outputs := #[(outVid, { shape := outShape.toArray, dtype := .fp16 })]
    }
    pure (nextVid + 1, (outName, outVid, outShape, false) :: mp, [coreNode])

/-- Prepare one runtime CoreIR operand of exact logical shape `targetSh` (either `[1, m, k]`,
    `[h, m, k]`, or `[1, h, m, k]`) for `lowerMatMul`, materializing static FP16 initializers
    via `materializeConstAsActivation` or reshaping `[1, k]` activations when needed. -/
def prepareMatMulOperand (baseName : String) (inits : List OnnxInitSpec) (nextVid : Nat)
    (inName : String) (vid : ValueId) (sh : List Nat) (isConst : Bool) (targetSh : List Nat) :
    Except String (Nat × ValueId × List (IRNode CoreOp)) :=
  if isConst then
    match lookupOnnxInitSpec inits inName with
    | some spec => materializeConstAsActivation baseName spec.fp16Bytes targetSh nextVid
    | none => throw s!"lowerOnnxToCore: MatMul missing initializer spec '{inName}'"
  else if onnxShapeToCoreShape sh == targetSh then
    pure (nextVid, vid, [])
  else
    let (nv1, outVid, nds) :=
      emitReshapeBridged s!"{baseName}_rsh" vid (onnxShapeToCoreShape sh) targetSh nextVid
    pure (nv1, outVid, nds)

/-- Prepare a 2D `[k, n]` RHS operand broadcast along `heads ≥ 1` into `[heads, k, n]`
    (`is4D = false`) or `[1, heads, k, n]` (`is4D = true`) for batched `lowerMatMul`. -/
def prepareMatMulBroadcastRhs2D (baseName : String) (inits : List OnnxInitSpec) (is4D : Bool)
    (heads k n nextVid : Nat) (inName : String) (vid : ValueId) (isConst : Bool) :
    Except String (Nat × ValueId × List (IRNode CoreOp)) :=
  let targetSh := if is4D then [1, heads, k, n] else [heads, k, n]
  if heads == 1 then
    prepareMatMulOperand baseName inits nextVid inName vid [k, n] isConst targetSh
  else if isConst then
    match lookupOnnxInitSpec inits inName with
    | some spec =>
      let c0 : IRNode CoreOp := {
        name := s!"{baseName}_bc0"
        op := .const (.fp16 spec.fp16Bytes)
        inputs := #[]
        outputs := #[(nextVid, { shape := #[1, 1, k, n], dtype := .fp16 })]
      }
      let cat : IRNode CoreOp := {
        name := s!"{baseName}_bcat"
        op := .concat 1
        inputs := Array.replicate heads nextVid
        outputs := #[(nextVid + 1, { shape := #[1, heads, k, n], dtype := .fp16 })]
      }
      if is4D then
        pure (nextVid + 2, nextVid + 1, [c0, cat])
      else
        let rsh : IRNode CoreOp := {
          name := s!"{baseName}_brsh"
          op := .reshape #[heads, k, n]
          inputs := #[nextVid + 1]
          outputs := #[(nextVid + 2, { shape := #[heads, k, n], dtype := .fp16 })]
        }
        pure (nextVid + 3, nextVid + 2, [c0, cat, rsh])
    | none => throw s!"lowerOnnxToCore: MatMul missing initializer spec '{inName}'"
  else
    let r0 : IRNode CoreOp := {
      name := s!"{baseName}_b4d"
      op := .reshape #[1, 1, k, n]
      inputs := #[vid]
      outputs := #[(nextVid, { shape := #[1, 1, k, n], dtype := .fp16 })]
    }
    let cat : IRNode CoreOp := {
      name := s!"{baseName}_bcat"
      op := .concat 1
      inputs := Array.replicate heads nextVid
      outputs := #[(nextVid + 1, { shape := #[1, heads, k, n], dtype := .fp16 })]
    }
    if is4D then
      pure (nextVid + 2, nextVid + 1, [r0, cat])
    else
      let rsh : IRNode CoreOp := {
        name := s!"{baseName}_brsh"
        op := .reshape #[heads, k, n]
        inputs := #[nextVid + 1]
        outputs := #[(nextVid + 2, { shape := #[heads, k, n], dtype := .fp16 })]
      }
      pure (nextVid + 3, nextVid + 2, [r0, cat, rsh])

/-- Validate CoreIR matmul shapes and geometry via `logicalToDims?` and `parseCoreMatmulModeLogical?`. -/
def validateCoreMatMulShapes (aCoreSh bCoreSh outCoreSh aShape bShape : List Nat)
    (rankTag : String) (isBcast : Bool) (outErrSh : List Nat) : Except String Unit := do
  let some aD := logicalToDims? aCoreSh
    | throw s!"lowerOnnxToCore: MatMul invalid {rankTag} LHS shape {aShape}"
  let some bD := logicalToDims? bCoreSh
    | throw (if isBcast
      then s!"lowerOnnxToCore: MatMul invalid {rankTag} broadcast RHS shape {bCoreSh}"
      else s!"lowerOnnxToCore: MatMul invalid {rankTag} RHS shape {bShape}")
  let some outD := logicalToDims? outCoreSh
    | throw s!"lowerOnnxToCore: MatMul invalid {rankTag} output shape {outErrSh}"
  if (parseCoreMatmulModeLogical? false false 0x3c00 aCoreSh bCoreSh outCoreSh aD bD outD).isNone then
    throw (if isBcast
      then s!"lowerOnnxToCore: MatMul unsupported {rankTag} broadcast geometry A={aShape} B={bShape}"
      else s!"lowerOnnxToCore: MatMul unsupported {rankTag} geometry A={aShape} B={bShape}")
  pure ()

/-- Shared CoreIR lowering body for all `MatMul` rank configurations (2D, 3D, 3D×2D, 4D, 4D×2D). -/
def lowerMatMulCore (inits : List OnnxInitSpec) (nextVid : Nat) (mp : OnnxLowerMap)
    (baseName outName aName bName : String)
    (aVid bVid : ValueId) (aShape bShape aCoreSh bCoreSh outOnnxSh outCoreSh : List Nat)
    (aIsConst bIsConst : Bool) (bcast2D? : Option (Bool × Nat × Nat × Nat))
    (unlift2DRow1? : Option Nat) (rankTag : String) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  validateCoreMatMulShapes aCoreSh bCoreSh outCoreSh aShape bShape rankTag bcast2D?.isSome outOnnxSh
  let (nv1, aUse, aNds) ←
    prepareMatMulOperand s!"{baseName}_a" inits nextVid aName aVid aShape aIsConst aCoreSh
  let (nv2, bUse, bNds) ←
    match bcast2D? with
    | none =>
      prepareMatMulOperand s!"{baseName}_b" inits nv1 bName bVid bShape bIsConst bCoreSh
    | some (is4D, hA, k, n) =>
      prepareMatMulBroadcastRhs2D s!"{baseName}_b" inits is4D hA k n nv1 bName bVid bIsConst
  let mmVid := nv2
  let mmNode : IRNode CoreOp := {
    name := if unlift2DRow1?.isSome then s!"{baseName}_mm" else baseName
    op := .matmul false false 0x3c00
    inputs := #[aUse, bUse]
    outputs := #[(mmVid, { shape := outCoreSh.toArray, dtype := .fp16 })]
  }
  match unlift2DRow1? with
  | some n =>
    let (nv3, outVid, rshNds) := emitReshapeBridged baseName mmVid [1, 1, n] [1, n] (nv2 + 1)
    pure (nv3, (outName, outVid, outOnnxSh, false) :: mp, aNds ++ bNds ++ [mmNode] ++ rshNds)
  | none =>
    pure (nv2 + 1, (outName, mmVid, outOnnxSh, false) :: mp, aNds ++ bNds ++ [mmNode])

/-- Lower an ONNX `MatMul` node (2D `[M, K] × [K, N]`, 3D `[H, M, K] × [H, K, N]` / `[K, N]`,
    and 4D `[1, H, M, K] × [1, H, K, N]` / `[K, N]`, over activation and/or FP16 initializer
    operands) into CoreIR `.matmul false false 0x3c00`. -/
def lowerMatMul (inits : List OnnxInitSpec) (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if nd.inputs.size != 2 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: MatMul expects 2 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"lowerOnnxToCore: MatMul expects 0 attributes, got {nd.attributes.size}"
  let outName := nd.outputs[0]!
  checkOutFresh "MatMul" mp outName
  let aName := nd.inputs[0]!
  let bName := nd.inputs[1]!
  let (aVid, aShape, aIsConst) ← lookupAnyTensor "MatMul" mp aName
  let (bVid, bShape, bIsConst) ← lookupAnyTensor "MatMul" mp bName
  let baseName := if nd.name.isEmpty then outName else nd.name
  match aShape, bShape with
  | [m, k], [kB, n] =>
    if k != kB then
      throw s!"lowerOnnxToCore: MatMul inner dim mismatch A=[{m}, {k}] vs B=[{kB}, {n}]"
    lowerMatMulCore inits nextVid mp baseName outName aName bName aVid bVid aShape bShape
      [1, m, k] [1, k, n] [m, n] [1, m, n] aIsConst bIsConst none
      (if m == 1 then some n else none) "2D"
  | [hA, m, k], [hB, kB, n] =>
    if hA != hB || k != kB then
      throw s!"lowerOnnxToCore: MatMul shape mismatch A=[{hA}, {m}, {k}] vs B=[{hB}, {kB}, {n}]"
    let outSh := [hA, m, n]
    lowerMatMulCore inits nextVid mp baseName outName aName bName aVid bVid aShape bShape
      aShape bShape outSh outSh aIsConst bIsConst none none "3D"
  | [hA, m, k], [kB, n] =>
    if k != kB || k == 0 || n == 0 then
      throw s!"lowerOnnxToCore: MatMul inner dim mismatch A=[{hA}, {m}, {k}] vs B=[{kB}, {n}]"
    let outSh := [hA, m, n]
    lowerMatMulCore inits nextVid mp baseName outName aName bName aVid bVid aShape bShape
      aShape [hA, k, n] outSh outSh aIsConst bIsConst (some (false, hA, k, n)) none "3D"
  | [1, hA, m, k], [1, hB, kB, n] =>
    if hA != hB || k != kB then
      throw s!"lowerOnnxToCore: MatMul shape mismatch A=[1, {hA}, {m}, {k}] vs B=[1, {hB}, {kB}, {n}]"
    let outSh := [1, hA, m, n]
    lowerMatMulCore inits nextVid mp baseName outName aName bName aVid bVid aShape bShape
      aShape bShape outSh outSh aIsConst bIsConst none none "4D"
  | [1, hA, m, k], [kB, n] =>
    if k != kB || k == 0 || n == 0 then
      throw s!"lowerOnnxToCore: MatMul inner dim mismatch A=[1, {hA}, {m}, {k}] vs B=[{kB}, {n}]"
    let outSh := [1, hA, m, n]
    lowerMatMulCore inits nextVid mp baseName outName aName bName aVid bVid aShape bShape
      aShape [1, hA, k, n] outSh outSh aIsConst bIsConst (some (true, hA, k, n)) none "4D"
  | _, _ =>
    throw s!"lowerOnnxToCore: MatMul unsupported input shapes A={aShape} B={bShape}"

/-- Validate a single-input CoreIR LUT/unary tensor shape (`4D [1, C, H, W]`, `3D [H, M, K]`,
    `2D [1, C]`, or lifted `2D [M, K]` with `M ≥ 2`) matching `evalOnnxCoreLutTensor` /
    `evalOnnxCoreUnaryTensor` and return its CoreIR logical shape (`onnxShapeToCoreShape inShape`). -/
def validateCoreLutShape (opName : String) (inShape : List Nat) : Except String (List Nat) := do
  match logicalToDims? inShape with
  | some d =>
    validateTensorDims d opName
    pure inShape
  | none =>
    match inShape with
    | [m, k] =>
      if m >= 2 && k >= 1 then
        let coreSh := [1, m, k]
        let some d := logicalToDims? coreSh
          | throw s!"lowerOnnxToCore: {opName} unsupported 2D shape {inShape}"
        validateTensorDims d opName
        pure coreSh
      else
        throw s!"lowerOnnxToCore: {opName} unsupported input shape {inShape}"
    | _ =>
      throw s!"lowerOnnxToCore: {opName} unsupported input shape {inShape}"

/-- Check that CoreIR binary broadcast between `lhsCoreSh` and `rhsCoreSh` producing `outCoreSh`
    satisfies `evalCoreBinaryVal` legality (`logicalToDims?`, `alignToLogical?`, `bcastCompatible`). -/
def checkCoreBinaryBroadcast (opName : String) (lhsCoreSh rhsCoreSh outCoreSh : List Nat) :
    Except String Unit := do
  let some outD := logicalToDims? outCoreSh
    | throw s!"lowerOnnxToCore: {opName} unsupported binary output shape {outCoreSh}"
  let some lhsD := alignToLogical? lhsCoreSh outCoreSh
    | throw s!"lowerOnnxToCore: {opName} unsupported binary lhs shape {lhsCoreSh} -> {outCoreSh}"
  let some rhsD := alignToLogical? rhsCoreSh outCoreSh
    | throw s!"lowerOnnxToCore: {opName} unsupported binary rhs shape {rhsCoreSh} -> {outCoreSh}"
  if max lhsCoreSh.length rhsCoreSh.length != outCoreSh.length || !bcastCompatible lhsD rhsD outD then
    throw s!"lowerOnnxToCore: {opName} unsupported binary broadcast geometry {lhsCoreSh} and {rhsCoreSh} -> {outCoreSh}"
  pure ()

/-- Validate a `keepdims = true`, `eps = 0` CoreIR reduction (`op ∈ {.mean, .max, .invSum}`) on
    `inShape` along ONNX `axes`, returning `(redOnnxSh, redCoreSh, coreAxes)` matching
    `evalOnnxCoreReduceTensor` and `CoreFp16Sem.evalCoreReduceVal`. -/
def resolveCoreReduceStep (opName : String) (op : ReduceOp) (inShape : List Nat)
    (axes : Array Nat) : Except String (List Nat × List Nat × Array Nat) := do
  let redSh := onnxReduceKeepDimsShape inShape axes
  match logicalToDims? inShape with
  | some d =>
    validateTensorDims d opName
    let some outD := logicalToDims? redSh
      | throw s!"lowerOnnxToCore: {opName} unsupported reduction output shape {redSh}"
    let some (rc, rh, rw) := parseCoreReduceAxesLogical? inShape.length axes
      | throw s!"lowerOnnxToCore: {opName} unsupported reduction axes {axes.toList} for shape {inShape}"
    if expectedReduceLogicalShape? inShape rc rh rw != some redSh then
      throw s!"lowerOnnxToCore: {opName} reduction output shape mismatch {inShape} axes={axes.toList} -> {redSh}"
    let expOutC := if rc then 1 else d.c
    let expOutH := if rh then 1 else d.h
    let expOutW := if rw then 1 else d.w
    if outD.c != expOutC || outD.h != expOutH || outD.w != expOutW then
      throw s!"lowerOnnxToCore: {opName} reduction physical dims mismatch {redSh}"
    if rw || d.w == 1 then
      pure (redSh, redSh, axes)
    else if rc && !rh && !rw && d.w > 1 then
      match op with
      | .max => pure (redSh, redSh, axes)
      | .mean =>
        if d.c <= 16384 then pure (redSh, redSh, axes)
        else throw s!"lowerOnnxToCore: {opName} NE channel mean requires C <= 16384, got {d.c}"
      | .invSum =>
        checkUnshiftedGeneralLut opName .inverse
        pure (redSh, redSh, axes)
      | _ =>
        throw s!"lowerOnnxToCore: {opName} unsupported NE channel reduction op {op.name}"
    else
      throw s!"lowerOnnxToCore: {opName} unsupported reduction axes {axes.toList} for shape {inShape} with W={d.w} > 1"
  | none =>
    match inShape with
    | [m, k] =>
      if m >= 2 && k >= 1 && !axes.isEmpty && axes.all (· == 1) then
        let coreInSh := [1, m, k]
        let some d := logicalToDims? coreInSh
          | throw s!"lowerOnnxToCore: {opName} unsupported 2D reduction shape {inShape}"
        validateTensorDims d opName
        pure ([m, 1], [1, m, 1], #[2])
      else
        throw s!"lowerOnnxToCore: {opName} unsupported reduction shape {inShape} axes {axes.toList}"
    | _ =>
      throw s!"lowerOnnxToCore: {opName} unsupported reduction shape {inShape} axes {axes.toList}"

/-- Shared lowering body for single-input unshifted general-LUT ONNX ops (`Sigmoid`, `Tanh`, `Gelu`,
    `Reciprocal`, `Sqrt`). -/
def lowerUnshiftedLutOp (opName : String) (lspec : Lut.LutSpec) (nextVid : Nat)
    (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  let outName := nd.outputs[0]!
  checkOutFresh opName mp outName
  let (inVid, inShape) ← lookupActivation opName mp nd.inputs[0]!
  let coreSh ← validateCoreLutShape opName inShape
  checkUnshiftedGeneralLut opName lspec
  let outVid := nextVid
  let coreNode : IRNode CoreOp := {
    name := if nd.name.isEmpty then outName else nd.name
    op := .lut (.lut lspec)
    inputs := #[inVid]
    outputs := #[(outVid, { shape := coreSh.toArray, dtype := .fp16 })]
  }
  pure (nextVid + 1, (outName, outVid, inShape, false) :: mp, [coreNode])

/-- Lower an ONNX `Sigmoid` node (4D `[1, C, H, W]`, 3D `[H, M, K]`, or 2D `[M, K]`) into a
    single CoreIR `.lut (.lut .sigmoid)` node. -/
def lowerSigmoid (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: Sigmoid expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"lowerOnnxToCore: Sigmoid expects 0 attributes, got {nd.attributes.size}"
  lowerUnshiftedLutOp "Sigmoid" .sigmoid nextVid mp nd

/-- Lower an ONNX `Tanh` node (opset ≥ 6, 4D `[1, C, H, W]`, 3D `[H, M, K]`, or 2D `[M, K]`)
    into a single CoreIR `.lut (.lut .tanh)` node. -/
def lowerTanh (opset : Int) (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if opset < 6 then
    throw s!"lowerOnnxToCore: Tanh requires opset >= 6, got {opset}"
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: Tanh expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"lowerOnnxToCore: Tanh expects 0 attributes, got {nd.attributes.size}"
  lowerUnshiftedLutOp "Tanh" .tanh nextVid mp nd

/-- Lower an ONNX `Gelu` node (opset ≥ 20, optional `approximate = "none"`) into a single CoreIR
    `.lut (.lut .gelu)` node. -/
def lowerGelu (opset : Int) (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if opset < 20 then
    throw s!"lowerOnnxToCore: Gelu requires opset >= 20, got {opset}"
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: Gelu expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  parseOnnxGeluAttrsAux false nd.attributes.toList
  lowerUnshiftedLutOp "Gelu" .gelu nextVid mp nd

/-- Lower an ONNX `Reciprocal` node into a single CoreIR `.lut (.lut .inverse)` node. -/
def lowerReciprocal (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: Reciprocal expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"lowerOnnxToCore: Reciprocal expects 0 attributes, got {nd.attributes.size}"
  lowerUnshiftedLutOp "Reciprocal" .inverse nextVid mp nd

/-- Lower an ONNX `Sqrt` node into a single CoreIR `.lut (.lut .sqrt)` node. -/
def lowerSqrt (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: Sqrt expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"lowerOnnxToCore: Sqrt expects 0 attributes, got {nd.attributes.size}"
  lowerUnshiftedLutOp "Sqrt" .sqrt nextVid mp nd

/-- Lower `ReduceMean` once reduction axes have been normalized and sorted. -/
def lowerReduceMeanAfterSort (nextVid : Nat) (mp : OnnxLowerMap)
    (baseName outName : String) (inVid : ValueId) (inShape coreInSh : List Nat)
    (keepdims : Nat) (sortedAxes : List Nat) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if sortedAxes.isEmpty then
    throw s!"lowerOnnxToCore: ReduceMean resolved empty reduction axes for rank {inShape.length}"
  let coreAxes :=
    if inShape.getD 0 0 == 1 then
      sortedAxes.filter (· != 0)
    else
      sortedAxes
  if coreAxes.isEmpty then
    if keepdims == 1 then
      if !coreInSh.all (· > 0) then
        throw s!"lowerOnnxToCore: ReduceMean invalid input shape {inShape}"
      let outVid := nextVid
      let idNode : IRNode CoreOp := {
        name := baseName
        op := .reshape coreInSh.toArray
        inputs := #[inVid]
        outputs := #[(outVid, { shape := coreInSh.toArray, dtype := .fp16 })]
      }
      pure (nextVid + 1, (outName, outVid, inShape, false) :: mp, [idNode])
    else
      let squeezedSh := dropAxesFromShapeAux 0 sortedAxes inShape
      if (onnxShapeToDims? squeezedSh).isNone || !squeezedSh.all (· > 0) ||
         !coreInSh.all (· > 0) || shapeProd squeezedSh != shapeProd inShape then
        throw s!"lowerOnnxToCore: ReduceMean keepdims=0 unsupported output shape {squeezedSh} from {inShape}"
      let outCoreSh := onnxShapeToCoreShape squeezedSh
      let (nv1, outVid, rshNds) := emitReshapeBridged baseName inVid coreInSh outCoreSh nextVid
      pure (nv1, (outName, outVid, squeezedSh, false) :: mp, rshNds)
  else
    let (redOnnxSh, redCoreSh, emitAxes) ←
      resolveCoreReduceStep "ReduceMean" .mean inShape coreAxes.toArray
    let redVid := nextVid
    let redNode : IRNode CoreOp := {
      name := if keepdims == 1 then baseName else s!"{baseName}_red"
      op := .reduce .mean emitAxes true 0
      inputs := #[inVid]
      outputs := #[(redVid, { shape := redCoreSh.toArray, dtype := .fp16 })]
    }
    if keepdims == 1 then
      pure (nextVid + 1, (outName, redVid, redOnnxSh, false) :: mp, [redNode])
    else
      let squeezedSh := dropAxesFromShapeAux 0 sortedAxes inShape
      if (onnxShapeToDims? squeezedSh).isNone || !squeezedSh.all (· > 0) ||
         !redCoreSh.all (· > 0) || shapeProd squeezedSh != shapeProd redOnnxSh then
        throw s!"lowerOnnxToCore: ReduceMean keepdims=0 unsupported output shape {squeezedSh} from {redOnnxSh}"
      let outCoreSh := onnxShapeToCoreShape squeezedSh
      let (nv2, outVid, rshNds) := emitReshapeBridged baseName redVid redCoreSh outCoreSh (nextVid + 1)
      pure (nv2, (outName, outVid, squeezedSh, false) :: mp, redNode :: rshNds)

/-- Lower `ReduceMean` once opset/arity/attrs/rawAxes have been resolved. -/
def lowerReduceMeanBody (nextVid : Nat) (mp : OnnxLowerMap)
    (baseName outName : String) (inVid : ValueId) (inShape : List Nat)
    (attrs : OnnxReduceMeanAttrs) (rawAxes : Array Int) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  let coreInSh := onnxShapeToCoreShape inShape
  if rawAxes.isEmpty && attrs.noopWithEmptyAxes == 1 then
    if !coreInSh.all (· > 0) then
      throw s!"lowerOnnxToCore: ReduceMean invalid input shape {inShape}"
    let outVid := nextVid
    let idNode : IRNode CoreOp := {
      name := baseName
      op := .reshape coreInSh.toArray
      inputs := #[inVid]
      outputs := #[(outVid, { shape := coreInSh.toArray, dtype := .fp16 })]
    }
    pure (nextVid + 1, (outName, outVid, inShape, false) :: mp, [idNode])
  else
    let sortedAxes : List Nat ←
      if rawAxes.isEmpty then
        pure (List.range inShape.length)
      else
        normalizeSortUniqueAxesAux "ReduceMean" inShape.length [] rawAxes.toList
    lowerReduceMeanAfterSort nextVid mp baseName outName inVid inShape coreInSh attrs.keepdims sortedAxes

/-- Lower an ONNX `ReduceMean` node (opset `< 18` `axes` attribute and opset `≥ 18` optional 1D
    `INT64` `axes` input + `noop_with_empty_axes`, `keepdims ∈ {0, 1}`) into CoreIR
    `.reduce .mean` (with `emitReshapeBridged` when `keepdims = 0`). -/
def lowerReduceMean (opset : Int) (int64Inits : OnnxInt64InitMap) (nextVid : Nat)
    (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if opset < 7 then
    throw s!"lowerOnnxToCore: ReduceMean requires opset >= 7, got {opset}"
  if nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: ReduceMean expects 1 output, got {nd.outputs.size}"
  if opset < 18 then
    if nd.inputs.size != 1 then
      throw s!"lowerOnnxToCore: ReduceMean (opset {opset} < 18) expects 1 input, got {nd.inputs.size}"
  else
    if nd.inputs.size != 1 && nd.inputs.size != 2 then
      throw s!"lowerOnnxToCore: ReduceMean (opset {opset} >= 18) expects 1 or 2 inputs, got {nd.inputs.size}"
  let attrs ← parseOnnxReduceMeanAttrsAux opset {} nd.attributes.toList
  let outName := nd.outputs[0]!
  checkOutFresh "ReduceMean" mp outName
  let (inVid, inShape) ← lookupActivation "ReduceMean" mp nd.inputs[0]!
  let rawAxes : Array Int ←
    if opset < 18 then
      pure (attrs.axes?.getD #[])
    else if nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty then
      let axesName := nd.inputs[1]!
      let some axesSpec := onnxInt64EnvLookup int64Inits axesName
        | throw s!"lowerOnnxToCore: ReduceMean axes input '{axesName}' must be a static INT64 initializer"
      if axesSpec.shape.length != 1 then
        throw s!"lowerOnnxToCore: ReduceMean axes initializer '{axesName}' must be 1D, got shape {axesSpec.shape}"
      pure axesSpec.values
    else
      pure #[]
  let baseName := if nd.name.isEmpty then outName else nd.name
  lowerReduceMeanBody nextVid mp baseName outName inVid inShape attrs rawAxes

/-- Lower an ONNX `Softmax` node (opset ≥ 13, optional `axis` default `-1`) into the exact 5-op
    CoreIR macro matching `evalOnnxSoftmax`:
    `reduce .max → elemBinary .sub → lut (.lut .exp) → reduce .invSum → elemBinary .mul`. -/
def lowerSoftmax (opset : Int) (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if opset < 13 then
    throw s!"lowerOnnxToCore: Softmax requires opset >= 13, got {opset}"
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: Softmax expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let rawAxis ← parseOnnxSoftmaxAxisAux false (-1) nd.attributes.toList
  let outName := nd.outputs[0]!
  checkOutFresh "Softmax" mp outName
  let (inVid, inShape) ← lookupActivation "Softmax" mp nd.inputs[0]!
  let rank := inShape.length
  let aNorm := if rawAxis < 0 then rawAxis + (rank : Int) else rawAxis
  if aNorm < 0 || aNorm >= (rank : Int) then
    throw s!"lowerOnnxToCore: Softmax axis={rawAxis} out of range for rank {rank}"
  let ax := aNorm.toNat
  let coreSh ← validateCoreLutShape "Softmax" inShape
  let (_, redCoreSh, emitAxes) ← resolveCoreReduceStep "Softmax" .max inShape #[ax]
  let _ ← resolveCoreReduceStep "Softmax" .invSum inShape #[ax]
  checkUnshiftedGeneralLut "Softmax" .exp
  checkCoreBinaryBroadcast "Softmax" coreSh redCoreSh coreSh
  let baseName := if nd.name.isEmpty then outName else nd.name
  let coreTy : TensorType := { shape := coreSh.toArray, dtype := .fp16 }
  let redTy : TensorType := { shape := redCoreSh.toArray, dtype := .fp16 }
  let vMax := nextVid
  let vDiff := nextVid + 1
  let vExp := nextVid + 2
  let vInv := nextVid + 3
  let vOut := nextVid + 4
  let maxNd : IRNode CoreOp := {
    name := s!"{baseName}_max"
    op := .reduce .max emitAxes true 0
    inputs := #[inVid]
    outputs := #[(vMax, redTy)]
  }
  let subNd : IRNode CoreOp := {
    name := s!"{baseName}_sub"
    op := .elemBinary .sub
    inputs := #[inVid, vMax]
    outputs := #[(vDiff, coreTy)]
  }
  let expNd : IRNode CoreOp := {
    name := s!"{baseName}_exp"
    op := .lut (.lut .exp)
    inputs := #[vDiff]
    outputs := #[(vExp, coreTy)]
  }
  let invNd : IRNode CoreOp := {
    name := s!"{baseName}_invsum"
    op := .reduce .invSum emitAxes true 0
    inputs := #[vExp]
    outputs := #[(vInv, redTy)]
  }
  let mulNd : IRNode CoreOp := {
    name := baseName
    op := .elemBinary .mul
    inputs := #[vExp, vInv]
    outputs := #[(vOut, coreTy)]
  }
  pure (nextVid + 5, (outName, vOut, inShape, false) :: mp, [maxNd, subNd, expNd, invNd, mulNd])

/-- Bridge a runtime `[1, d]` normalization parameter (`LayerNormalization` / `RMSNormalization`)
    to `targetSh` (`[1, 1, d]` or `[1, 1, 1, d]`) when `d` matches the broadcast dimension
    `dimMatch` (or `1`). -/
def emitLayerNormParamBridge (opName baseName : String) (nextVid : Nat) (paramVid : ValueId)
    (d dimMatch : Nat) (xShape coreOutSh targetSh : List Nat) :
    Except String (Nat × ValueId × List Nat × List (IRNode CoreOp)) := do
  if d > 0 && (d == dimMatch || d == 1) then
    checkCoreBinaryBroadcast opName coreOutSh targetSh coreOutSh
    let (nv1, outVid, rshNds) :=
      emitReshapeBridged s!"{baseName}_rsh" paramVid [1, d] targetSh nextVid
    pure (nv1, outVid, targetSh, rshNds)
  else
    throw s!"lowerOnnxToCore: {opName} unsupported runtime parameter shape {[1, d]} for X={xShape}"

/-- Prepare a normalization `Scale` or `B` operand (`LayerNormalization` / `RMSNormalization`,
    FP16 initializer or runtime activation) for broadcasting against
    `coreOutSh = onnxShapeToCoreShape xShape`, failing closed on unsupported cross-rank runtime
    activations. -/
def prepareLayerNormParam (opName baseName : String) (inits : List OnnxInitSpec) (nextVid : Nat)
    (paramName : String) (paramVid : ValueId) (paramShape : List Nat) (paramIsConst : Bool)
    (xShape coreOutSh : List Nat) :
    Except String (Nat × ValueId × List Nat × List (IRNode CoreOp)) := do
  match logicalToDims? xShape with
  | some _ =>
    if paramIsConst then
      checkCoreBinaryBroadcast opName coreOutSh paramShape coreOutSh
      pure (nextVid, paramVid, paramShape, [])
    else
      let paramCoreSh := onnxShapeToCoreShape paramShape
      if paramCoreSh.length == coreOutSh.length then
        checkCoreBinaryBroadcast opName coreOutSh paramCoreSh coreOutSh
        pure (nextVid, paramVid, paramCoreSh, [])
      else
        match paramShape, coreOutSh with
        | [1, d], [_, _, k] =>
          emitLayerNormParamBridge opName baseName nextVid paramVid d k xShape coreOutSh [1, 1, d]
        | [1, d], [1, _, _, w] =>
          emitLayerNormParamBridge opName baseName nextVid paramVid d w xShape coreOutSh [1, 1, 1, d]
        | _, _ =>
          throw s!"lowerOnnxToCore: {opName} unsupported cross-rank runtime parameter shape {paramShape} for X={xShape}"
  | none =>
    let (nv1, p3Vid, p3Sh, pNds) ←
      liftBinaryOperand2D opName baseName inits nextVid paramName paramVid paramShape paramIsConst
    checkCoreBinaryBroadcast opName coreOutSh p3Sh coreOutSh
    pure (nv1, p3Vid, p3Sh, pNds)

/-- Emit the 8/9-node CoreIR macro body for `LayerNormalization` once inputs and parameter
    preparations have been resolved. -/
def emitLayerNormCoreNodes (baseName outName : String) (mp : OnnxLowerMap)
    (nv2 : Nat) (xVid scaleUseVid : ValueId) (biasUseVid? : Option ValueId)
    (xShape coreSh redCoreSh : List Nat) (emitAxes : Array Nat) (epsBits : UInt16)
    (scalePrepNds biasPrepNds : List (IRNode CoreOp)) :
    Nat × OnnxLowerMap × List (IRNode CoreOp) :=
  let coreTy : TensorType := { shape := coreSh.toArray, dtype := .fp16 }
  let redTy : TensorType := { shape := redCoreSh.toArray, dtype := .fp16 }
  let vMean := nv2
  let vDiff := nv2 + 1
  let vSq := nv2 + 2
  let vVar := nv2 + 3
  let vVarEps := nv2 + 4
  let vInvStd := nv2 + 5
  let vNorm := nv2 + 6
  let vScaled := nv2 + 7
  let meanNd : IRNode CoreOp := {
    name := s!"{baseName}_mean"
    op := .reduce .mean emitAxes true 0
    inputs := #[xVid]
    outputs := #[(vMean, redTy)]
  }
  let subNd : IRNode CoreOp := {
    name := s!"{baseName}_sub"
    op := .elemBinary .sub
    inputs := #[xVid, vMean]
    outputs := #[(vDiff, coreTy)]
  }
  let sqNd : IRNode CoreOp := {
    name := s!"{baseName}_sq"
    op := .elemUnary .square
    inputs := #[vDiff]
    outputs := #[(vSq, coreTy)]
  }
  let varNd : IRNode CoreOp := {
    name := s!"{baseName}_var"
    op := .reduce .mean emitAxes true 0
    inputs := #[vSq]
    outputs := #[(vVar, redTy)]
  }
  let epsNd : IRNode CoreOp := {
    name := s!"{baseName}_eps"
    op := .elemUnary (.scalarAdd epsBits)
    inputs := #[vVar]
    outputs := #[(vVarEps, redTy)]
  }
  let rsqrtNd : IRNode CoreOp := {
    name := s!"{baseName}_rsqrt"
    op := .lut (.lut (.rsqrt 0.0))
    inputs := #[vVarEps]
    outputs := #[(vInvStd, redTy)]
  }
  let normNd : IRNode CoreOp := {
    name := s!"{baseName}_norm"
    op := .elemBinary .mul
    inputs := #[vDiff, vInvStd]
    outputs := #[(vNorm, coreTy)]
  }
  let scaleNd : IRNode CoreOp := {
    name := if biasUseVid?.isNone then baseName else s!"{baseName}_scale"
    op := .elemBinary .mul
    inputs := #[vNorm, scaleUseVid]
    outputs := #[(vScaled, coreTy)]
  }
  let baseNds : List (IRNode CoreOp) :=
    scalePrepNds ++ biasPrepNds ++ [meanNd, subNd, sqNd, varNd, epsNd, rsqrtNd, normNd, scaleNd]
  match biasUseVid? with
  | none =>
    (nv2 + 8, (outName, vScaled, xShape, false) :: mp, baseNds)
  | some bUseVid =>
    let vOut := nv2 + 8
    let biasNd : IRNode CoreOp := {
      name := baseName
      op := .elemBinary .add
      inputs := #[vScaled, bUseVid]
      outputs := #[(vOut, coreTy)]
    }
    (nv2 + 9, (outName, vOut, xShape, false) :: mp, baseNds ++ [biasNd])

/-- Lower an ONNX `LayerNormalization` node (opset ≥ 17, 2 or 3 inputs `[X, Scale(, B)]`,
    1 output) into the exact 8/9-op CoreIR macro matching `evalOnnxLayerNorm`:
    `reduce .mean → sub → elemUnary .square → reduce .mean → elemUnary (.scalarAdd epsBits) →
     lut (.lut (.rsqrt 0.0)) → mul → mul scale → optional add bias`. -/
def lowerLayerNorm (opset : Int) (inits : List OnnxInitSpec) (nextVid : Nat) (mp : OnnxLowerMap)
    (nd : OnnxNode) : Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if opset < 17 then
    throw s!"lowerOnnxToCore: LayerNormalization requires opset >= 17, got {opset}"
  if (nd.inputs.size != 2 && nd.inputs.size != 3) || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: LayerNormalization expects 2 or 3 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let attrs ← parseOnnxLayerNormAttrsAux {} nd.attributes.toList
  if attrs.epsilon.isNaN || attrs.epsilon.isInf || attrs.epsilon < 0.0 then
    throw s!"lowerOnnxToCore: LayerNormalization invalid epsilon {attrs.epsilon}"
  let epsBits := Float16.floatToF16CanonicalZero attrs.epsilon
  if !Float16.f16IsFinite epsBits then
    throw s!"lowerOnnxToCore: LayerNormalization epsilon {attrs.epsilon} overflows finite FP16"
  let xName := nd.inputs[0]!
  let scaleName := nd.inputs[1]!
  let biasName? : Option String :=
    if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none
  let outName := nd.outputs[0]!
  checkOutFresh "LayerNormalization" mp outName
  let (xVid, xShape) ← lookupActivation "LayerNormalization" mp xName
  let (scaleVid, scaleShape, scaleIsConst) ← lookupAnyTensor "LayerNormalization" mp scaleName
  let biasInfo? : Option (String × ValueId × List Nat × Bool) ←
    match biasName? with
    | none => pure none
    | some bName =>
      let (bVid, bShape, bIsConst) ← lookupAnyTensor "LayerNormalization" mp bName
      pure (some (bName, bVid, bShape, bIsConst))
  let rank := xShape.length
  let aNorm := if attrs.axis < 0 then attrs.axis + (rank : Int) else attrs.axis
  if aNorm < 0 || aNorm >= (rank : Int) then
    throw s!"lowerOnnxToCore: LayerNormalization axis={attrs.axis} out of range for rank {rank}"
  let ax := aNorm.toNat
  if !validOnnxLayerNormParamShape xShape scaleShape ax then
    throw s!"lowerOnnxToCore: LayerNormalization Scale shape {scaleShape} incompatible with X={xShape} axis={ax}"
  if let some (_, _, bShape, _) := biasInfo? then
    if !validOnnxLayerNormParamShape xShape bShape ax then
      throw s!"lowerOnnxToCore: LayerNormalization B shape {bShape} incompatible with X={xShape} axis={ax}"
  let normAxes := (List.range (rank - ax)).map (· + ax)
  let coreAxes :=
    if xShape.getD 0 0 == 1 then
      normAxes.filter (· != 0)
    else
      normAxes
  if coreAxes.isEmpty then
    throw s!"lowerOnnxToCore: LayerNormalization resolved empty reduction axes for X={xShape} axis={ax}"
  let coreSh ← validateCoreLutShape "LayerNormalization" xShape
  let (redOnnxSh, redCoreSh, emitAxes) ←
    resolveCoreReduceStep "LayerNormalization" .mean xShape coreAxes.toArray
  let _ ← validateCoreLutShape "LayerNormalization" redOnnxSh
  checkUnshiftedGeneralLut "LayerNormalization" (.rsqrt 0.0)
  checkCoreBinaryBroadcast "LayerNormalization" coreSh redCoreSh coreSh
  let baseName := if nd.name.isEmpty then outName else nd.name
  let (nv1, scaleUseVid, _, scalePrepNds) ←
    prepareLayerNormParam "LayerNormalization" s!"{baseName}_scale" inits nextVid scaleName scaleVid scaleShape scaleIsConst xShape coreSh
  let (nv2, biasUseVid?, biasPrepNds) ←
    match biasInfo? with
    | none => pure (nv1, none, [])
    | some (bName, bVid, bShape, bIsConst) =>
      let (nvB, bUseVid, _, bPrepNds) ←
        prepareLayerNormParam "LayerNormalization" s!"{baseName}_bias" inits nv1 bName bVid bShape bIsConst xShape coreSh
      pure (nvB, some bUseVid, bPrepNds)
  pure (emitLayerNormCoreNodes baseName outName mp nv2 xVid scaleUseVid biasUseVid?
    xShape coreSh redCoreSh emitAxes epsBits scalePrepNds biasPrepNds)

/-- Lower an ONNX `Neg` node (opset ≥ 6, 1 input `[X]`, 1 output `[Y]`, 0 attributes) into a
    single CoreIR `.elemUnary .neg` node matching `evalOnnxNeg` bit-for-bit across 4D, 3D,
    2D `[1, C]`, and lifted 2D `[M, K]`. -/
def lowerNeg (opset : Int) (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if opset < 6 then
    throw s!"lowerOnnxToCore: Neg requires opset >= 6, got {opset}"
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: Neg expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"lowerOnnxToCore: Neg expects 0 attributes, got {nd.attributes.size}"
  let outName := nd.outputs[0]!
  checkOutFresh "Neg" mp outName
  let (inVid, inShape) ← lookupActivation "Neg" mp nd.inputs[0]!
  let coreSh ← validateCoreLutShape "Neg" inShape
  let outVid := nextVid
  let coreNode : IRNode CoreOp := {
    name := if nd.name.isEmpty then outName else nd.name
    op := .elemUnary .neg
    inputs := #[inVid]
    outputs := #[(outVid, { shape := coreSh.toArray, dtype := .fp16 })]
  }
  pure (nextVid + 1, (outName, outVid, inShape, false) :: mp, [coreNode])

/-- Emit the 6-node CoreIR macro body for `RMSNormalization` once inputs and scale preparation
    have been resolved. -/
def emitRmsNormCoreNodes (baseName outName : String) (mp : OnnxLowerMap)
    (nv1 : Nat) (xVid scaleUseVid : ValueId)
    (xShape coreSh redCoreSh : List Nat) (emitAxes : Array Nat) (epsBits : UInt16)
    (scalePrepNds : List (IRNode CoreOp)) :
    Nat × OnnxLowerMap × List (IRNode CoreOp) :=
  let coreTy : TensorType := { shape := coreSh.toArray, dtype := .fp16 }
  let redTy : TensorType := { shape := redCoreSh.toArray, dtype := .fp16 }
  let vSq := nv1
  let vMeanSq := nv1 + 1
  let vMeanSqEps := nv1 + 2
  let vInvRms := nv1 + 3
  let vNorm := nv1 + 4
  let vOut := nv1 + 5
  let sqNd : IRNode CoreOp := {
    name := s!"{baseName}_sq"
    op := .elemUnary .square
    inputs := #[xVid]
    outputs := #[(vSq, coreTy)]
  }
  let meanSqNd : IRNode CoreOp := {
    name := s!"{baseName}_mean_sq"
    op := .reduce .mean emitAxes true 0
    inputs := #[vSq]
    outputs := #[(vMeanSq, redTy)]
  }
  let epsNd : IRNode CoreOp := {
    name := s!"{baseName}_eps"
    op := .elemUnary (.scalarAdd epsBits)
    inputs := #[vMeanSq]
    outputs := #[(vMeanSqEps, redTy)]
  }
  let rsqrtNd : IRNode CoreOp := {
    name := s!"{baseName}_rsqrt"
    op := .lut (.lut (.rsqrt 0.0))
    inputs := #[vMeanSqEps]
    outputs := #[(vInvRms, redTy)]
  }
  let normNd : IRNode CoreOp := {
    name := s!"{baseName}_norm"
    op := .elemBinary .mul
    inputs := #[xVid, vInvRms]
    outputs := #[(vNorm, coreTy)]
  }
  let scaleNd : IRNode CoreOp := {
    name := baseName
    op := .elemBinary .mul
    inputs := #[vNorm, scaleUseVid]
    outputs := #[(vOut, coreTy)]
  }
  (nv1 + 6, (outName, vOut, xShape, false) :: mp,
    scalePrepNds ++ [sqNd, meanSqNd, epsNd, rsqrtNd, normNd, scaleNd])

/-- Lower an ONNX `RMSNormalization` node (opset ≥ 23, 2 inputs `[X, Scale]`, 1 output `[Y]`)
    into the exact 6-op CoreIR macro matching `evalOnnxRmsNorm`:
    `elemUnary .square → reduce .mean → elemUnary (.scalarAdd epsBits) →
     lut (.lut (.rsqrt 0.0)) → mul x → mul scale`. -/
def lowerRmsNorm (opset : Int) (inits : List OnnxInitSpec) (nextVid : Nat) (mp : OnnxLowerMap)
    (nd : OnnxNode) : Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if opset < 23 then
    throw s!"lowerOnnxToCore: RMSNormalization requires opset >= 23, got {opset}"
  if nd.inputs.size != 2 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: RMSNormalization expects 2 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let attrs ← parseOnnxRmsNormAttrsAux {} nd.attributes.toList
  if attrs.epsilon.isNaN || attrs.epsilon.isInf || attrs.epsilon < 0.0 then
    throw s!"lowerOnnxToCore: RMSNormalization invalid epsilon {attrs.epsilon}"
  let epsBits := Float16.floatToF16CanonicalZero attrs.epsilon
  if !Float16.f16IsFinite epsBits then
    throw s!"lowerOnnxToCore: RMSNormalization epsilon {attrs.epsilon} overflows finite FP16"
  let xName := nd.inputs[0]!
  let scaleName := nd.inputs[1]!
  let outName := nd.outputs[0]!
  checkOutFresh "RMSNormalization" mp outName
  let (xVid, xShape) ← lookupActivation "RMSNormalization" mp xName
  let (scaleVid, scaleShape, scaleIsConst) ← lookupAnyTensor "RMSNormalization" mp scaleName
  let rank := xShape.length
  let aNorm := if attrs.axis < 0 then attrs.axis + (rank : Int) else attrs.axis
  if aNorm < 0 || aNorm >= (rank : Int) then
    throw s!"lowerOnnxToCore: RMSNormalization axis={attrs.axis} out of range for rank {rank}"
  let ax := aNorm.toNat
  if !validOnnxLayerNormParamShape xShape scaleShape ax then
    throw s!"lowerOnnxToCore: RMSNormalization Scale shape {scaleShape} incompatible with X={xShape} axis={ax}"
  let normAxes := (List.range (rank - ax)).map (· + ax)
  let coreAxes :=
    if xShape.getD 0 0 == 1 then
      normAxes.filter (· != 0)
    else
      normAxes
  if coreAxes.isEmpty then
    throw s!"lowerOnnxToCore: RMSNormalization resolved empty reduction axes for X={xShape} axis={ax}"
  let coreSh ← validateCoreLutShape "RMSNormalization" xShape
  let (redOnnxSh, redCoreSh, emitAxes) ←
    resolveCoreReduceStep "RMSNormalization" .mean xShape coreAxes.toArray
  let _ ← validateCoreLutShape "RMSNormalization" redOnnxSh
  checkUnshiftedGeneralLut "RMSNormalization" (.rsqrt 0.0)
  checkCoreBinaryBroadcast "RMSNormalization" coreSh redCoreSh coreSh
  let baseName := if nd.name.isEmpty then outName else nd.name
  let (nv1, scaleUseVid, _, scalePrepNds) ←
    prepareLayerNormParam "RMSNormalization" s!"{baseName}_scale" inits nextVid scaleName scaleVid scaleShape scaleIsConst xShape coreSh
  pure (emitRmsNormCoreNodes baseName outName mp nv1 xVid scaleUseVid
    xShape coreSh redCoreSh emitAxes epsBits scalePrepNds)

/-- Emit the 7-node CoreIR normalization core for `GroupNormalization`:
    `reduce .mean → sub → elemUnary .square → reduce .mean → elemUnary (.scalarAdd epsBits) →
     lut (.lut (.rsqrt 0.0)) → mul`. -/
def emitGroupNormCore7 (baseName : String) (inVid : ValueId)
    (workSh redSh : List Nat) (axes : Array Nat) (epsBits : UInt16) (nv : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  let workTy : TensorType := { shape := workSh.toArray, dtype := .fp16 }
  let redTy : TensorType := { shape := redSh.toArray, dtype := .fp16 }
  let vMean := nv
  let vDiff := nv + 1
  let vSq := nv + 2
  let vVar := nv + 3
  let vVarEps := nv + 4
  let vInvStd := nv + 5
  let vNorm := nv + 6
  let meanNd : IRNode CoreOp := {
    name := s!"{baseName}_mean"
    op := .reduce .mean axes true 0
    inputs := #[inVid]
    outputs := #[(vMean, redTy)]
  }
  let subNd : IRNode CoreOp := {
    name := s!"{baseName}_sub"
    op := .elemBinary .sub
    inputs := #[inVid, vMean]
    outputs := #[(vDiff, workTy)]
  }
  let sqNd : IRNode CoreOp := {
    name := s!"{baseName}_sq"
    op := .elemUnary .square
    inputs := #[vDiff]
    outputs := #[(vSq, workTy)]
  }
  let varNd : IRNode CoreOp := {
    name := s!"{baseName}_var"
    op := .reduce .mean axes true 0
    inputs := #[vSq]
    outputs := #[(vVar, redTy)]
  }
  let epsNd : IRNode CoreOp := {
    name := s!"{baseName}_eps"
    op := .elemUnary (.scalarAdd epsBits)
    inputs := #[vVar]
    outputs := #[(vVarEps, redTy)]
  }
  let rsqrtNd : IRNode CoreOp := {
    name := s!"{baseName}_rsqrt"
    op := .lut (.lut (.rsqrt 0.0))
    inputs := #[vVarEps]
    outputs := #[(vInvStd, redTy)]
  }
  let normNd : IRNode CoreOp := {
    name := s!"{baseName}_norm"
    op := .elemBinary .mul
    inputs := #[vDiff, vInvStd]
    outputs := #[(vNorm, workTy)]
  }
  (nv + 7, vNorm, [meanNd, subNd, sqNd, varNd, epsNd, rsqrtNd, normNd])

/-- Validate a `GroupNormalization` input shape (`[1, C, H, W]` or `[1, C, T]` with dims in
    `1..65535`), returning `(is3D, c, h, w)`. -/
def resolveGroupNormInputShape (xShape : List Nat) : Except String (Bool × Nat × Nat × Nat) :=
  match xShape with
  | [1, c, h, w] =>
    if c == 0 || h == 0 || w == 0 || c > 65535 || h > 65535 || w > 65535 then
      throw s!"lowerOnnxToCore: GroupNormalization 4D input dims out of range [1, {c}, {h}, {w}]"
    else
      pure (false, c, h, w)
  | [1, c, t] =>
    if c == 0 || t == 0 || c > 65535 || t > 65535 then
      throw s!"lowerOnnxToCore: GroupNormalization 3D input dims out of range [1, {c}, {t}]"
    else
      pure (true, c, 1, t)
  | other =>
    throw s!"lowerOnnxToCore: GroupNormalization expects 4D [1, C, H, W] or 3D [1, C, T] input, got {other}"

/-- Emit the normalization subgraph for `GroupNormalization` (`g == 1` full-tensor reduction vs
    `g > 1` grouped `[1, G, (C/G)*H, W]` reduction), returning `(nvNorm, vNorm, normNds)`. -/
def emitGroupNormBranch (baseName : String) (xVid : ValueId) (xShape : List Nat)
    (is3D : Bool) (c h w g gSize : Nat) (epsBits : UInt16) (nextVid : Nat) :
    Except String (Nat × ValueId × List (IRNode CoreOp)) := do
  if g == 1 then
    let (nvWork, workVid, liftNds) :=
      if is3D then
        let x4Vid := nextVid
        let liftNd : IRNode CoreOp := {
          name := s!"{baseName}_x4d"
          op := .reshape #[1, c, 1, w]
          inputs := #[xVid]
          outputs := #[(x4Vid, { shape := #[1, c, 1, w], dtype := .fp16 })]
        }
        (nextVid + 1, x4Vid, [liftNd])
      else
        (nextVid, xVid, [])
    let (nvCore, vNorm4, core7Nds) :=
      emitGroupNormCore7 baseName workVid [1, c, h, w] [1, 1, 1, 1] #[1, 2, 3] epsBits nvWork
    if is3D then
      let unliftVid := nvCore
      let unliftNd : IRNode CoreOp := {
        name := s!"{baseName}_unlift"
        op := .reshape #[1, c, w]
        inputs := #[vNorm4]
        outputs := #[(unliftVid, { shape := #[1, c, w], dtype := .fp16 })]
      }
      pure (nvCore + 1, unliftVid, liftNds ++ core7Nds ++ [unliftNd])
    else
      pure (nvCore, vNorm4, liftNds ++ core7Nds)
  else
    let gH := gSize * h
    if gH > 65535 then
      throw s!"lowerOnnxToCore: GroupNormalization grouped spatial dim gSize*H={gH} exceeds 65535"
    if !(g <= 384 || (gH == 1 && w <= 512)) then
      throw s!"lowerOnnxToCore: GroupNormalization num_groups={g} > 384 requires gSize*H=1 and W<=512, got gSize*H={gH} W={w}"
    let xGVid := nextVid
    let grpNd : IRNode CoreOp := {
      name := s!"{baseName}_grp"
      op := .reshape #[1, g, gH, w]
      inputs := #[xVid]
      outputs := #[(xGVid, { shape := #[1, g, gH, w], dtype := .fp16 })]
    }
    let (nvCore, vNormG, core7Nds) :=
      emitGroupNormCore7 baseName xGVid [1, g, gH, w] [1, g, 1, 1] #[2, 3] epsBits (nextVid + 1)
    let unGrpVid := nvCore
    let unGrpNd : IRNode CoreOp := {
      name := s!"{baseName}_ungrp"
      op := .reshape xShape.toArray
      inputs := #[vNormG]
      outputs := #[(unGrpVid, { shape := xShape.toArray, dtype := .fp16 })]
    }
    pure (nvCore + 1, unGrpVid, [grpNd] ++ core7Nds ++ [unGrpNd])

/-- Lower an ONNX `GroupNormalization` node (opset ≥ 21, 3 inputs `[X, scale, bias]`, 1 output)
    over 4D `[1, C, H, W]` or 3D `[1, C, T]` inputs with static 1D `[C]` FP16 `scale`/`bias`
    initializers into the exact CoreIR 7-op normalization core followed by channel-affine
    `mul scale → add bias`. -/
def lowerGroupNorm (opset : Int) (inits : List OnnxInitSpec) (nextVid : Nat) (mp : OnnxLowerMap)
    (nd : OnnxNode) : Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if opset < 21 then
    throw s!"lowerOnnxToCore: GroupNormalization requires opset >= 21, got {opset}"
  if nd.inputs.size != 3 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: GroupNormalization expects 3 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let (attrs, epsBits) ← parseOnnxGroupNormAttrs nd.attributes.toList
  let xName := nd.inputs[0]!
  let scaleName := nd.inputs[1]!
  let biasName := nd.inputs[2]!
  let outName := nd.outputs[0]!
  checkOutFresh "GroupNormalization" mp outName
  let (xVid, xShape) ← lookupActivation "GroupNormalization" mp xName
  let some scaleSpec := lookupOnnxInitSpec inits scaleName
    | throw s!"lowerOnnxToCore: GroupNormalization scale '{scaleName}' must be a static FP16 initializer"
  let some biasSpec := lookupOnnxInitSpec inits biasName
    | throw s!"lowerOnnxToCore: GroupNormalization bias '{biasName}' must be a static FP16 initializer"
  let (is3D, c, h, w) ← resolveGroupNormInputShape xShape
  if scaleSpec.shape != [c] then
    throw s!"lowerOnnxToCore: GroupNormalization scale shape {scaleSpec.shape} != expected [{c}]"
  if biasSpec.shape != [c] then
    throw s!"lowerOnnxToCore: GroupNormalization bias shape {biasSpec.shape} != expected [{c}]"
  let g := attrs.numGroups
  if c % g != 0 then
    throw s!"lowerOnnxToCore: GroupNormalization channel count {c} not divisible by num_groups={g}"
  let gSize := c / g
  if gSize == 0 then
    throw s!"lowerOnnxToCore: GroupNormalization invalid group size 0 for C={c} num_groups={g}"
  checkUnshiftedGeneralLut "GroupNormalization" (.rsqrt 0.0)
  let baseName := if nd.name.isEmpty then outName else nd.name
  let (nvNorm, vNorm, normNds) ←
    emitGroupNormBranch baseName xVid xShape is3D c h w g gSize epsBits nextVid
  let paramShape : Array Nat := if is3D then #[1, c, 1] else #[1, c, 1, 1]
  let outTy : TensorType := { shape := xShape.toArray, dtype := .fp16 }
  let vScale := nvNorm
  let vBias := nvNorm + 1
  let vScaled := nvNorm + 2
  let vOut := nvNorm + 3
  let scaleConstNd : IRNode CoreOp := {
    name := s!"{baseName}_scale_c"
    op := .const (.fp16 scaleSpec.fp16Bytes)
    inputs := #[]
    outputs := #[(vScale, { shape := paramShape, dtype := .fp16 })]
  }
  let biasConstNd : IRNode CoreOp := {
    name := s!"{baseName}_bias_c"
    op := .const (.fp16 biasSpec.fp16Bytes)
    inputs := #[]
    outputs := #[(vBias, { shape := paramShape, dtype := .fp16 })]
  }
  let scaleNd : IRNode CoreOp := {
    name := s!"{baseName}_scale"
    op := .elemBinary .mul
    inputs := #[vNorm, vScale]
    outputs := #[(vScaled, outTy)]
  }
  let biasNd : IRNode CoreOp := {
    name := baseName
    op := .elemBinary .add
    inputs := #[vScaled, vBias]
    outputs := #[(vOut, outTy)]
  }
  pure (nvNorm + 4, (outName, vOut, xShape, false) :: mp,
    normNds ++ [scaleConstNd, biasConstNd, scaleNd, biasNd])

/-- Validate a `BatchNormalization` input shape (`[1, C, H, W]` or `[1, C, T]` with dims in
    `1..65535`), returning `(is3D, c, h, w)`. -/
def resolveBatchNormInputShape (xShape : List Nat) : Except String (Bool × Nat × Nat × Nat) :=
  match xShape with
  | [1, c, h, w] =>
    if c == 0 || h == 0 || w == 0 || c > 65535 || h > 65535 || w > 65535 then
      throw s!"lowerOnnxToCore: BatchNormalization 4D input dims out of range [1, {c}, {h}, {w}]"
    else
      pure (false, c, h, w)
  | [1, c, t] =>
    if c == 0 || t == 0 || c > 65535 || t > 65535 then
      throw s!"lowerOnnxToCore: BatchNormalization 3D input dims out of range [1, {c}, {t}]"
    else
      pure (true, c, 1, t)
  | other =>
    throw s!"lowerOnnxToCore: BatchNormalization expects 4D [1, C, H, W] or 3D [1, C, T] input, got {other}"

/-- Lower an ONNX `BatchNormalization` node (opset ≥ 9, inference mode, 5 inputs
    `[X, scale, B, input_mean, input_var]`, 1 output `[Y]`) over 4D `[1, C, H, W]` or 3D
    `[1, C, T]` inputs with static 1D `[C]` FP16 parameter initializers into exact
    compile-time `fusedScale = scale * rsqrt(var + eps)` plus 3 PE CoreIR ops:
    `(X - mean) * fusedScale + B`. -/
def lowerBatchNorm (opset : Int) (inits : List OnnxInitSpec) (nextVid : Nat) (mp : OnnxLowerMap)
    (nd : OnnxNode) : Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if opset < 9 then
    throw s!"lowerOnnxToCore: BatchNormalization requires opset >= 9, got {opset}"
  if nd.inputs.size != 5 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: BatchNormalization expects 5 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let (_, epsBits) ← parseOnnxBatchNormAttrs nd.attributes.toList
  let xName := nd.inputs[0]!
  let scaleName := nd.inputs[1]!
  let bName := nd.inputs[2]!
  let meanName := nd.inputs[3]!
  let varName := nd.inputs[4]!
  let outName := nd.outputs[0]!
  checkOutFresh "BatchNormalization" mp outName
  let (xVid, xShape) ← lookupActivation "BatchNormalization" mp xName
  let some scaleSpec := lookupOnnxInitSpec inits scaleName
    | throw s!"lowerOnnxToCore: BatchNormalization scale '{scaleName}' must be a static FP16 initializer"
  let some bSpec := lookupOnnxInitSpec inits bName
    | throw s!"lowerOnnxToCore: BatchNormalization B '{bName}' must be a static FP16 initializer"
  let some meanSpec := lookupOnnxInitSpec inits meanName
    | throw s!"lowerOnnxToCore: BatchNormalization input_mean '{meanName}' must be a static FP16 initializer"
  let some varSpec := lookupOnnxInitSpec inits varName
    | throw s!"lowerOnnxToCore: BatchNormalization input_var '{varName}' must be a static FP16 initializer"
  let (is3D, c, _, _) ← resolveBatchNormInputShape xShape
  if scaleSpec.shape != [c] then
    throw s!"lowerOnnxToCore: BatchNormalization scale shape {scaleSpec.shape} != expected [{c}]"
  if bSpec.shape != [c] then
    throw s!"lowerOnnxToCore: BatchNormalization B shape {bSpec.shape} != expected [{c}]"
  if meanSpec.shape != [c] then
    throw s!"lowerOnnxToCore: BatchNormalization input_mean shape {meanSpec.shape} != expected [{c}]"
  if varSpec.shape != [c] then
    throw s!"lowerOnnxToCore: BatchNormalization input_var shape {varSpec.shape} != expected [{c}]"
  let paramSh : List Nat := if is3D then [1, c, 1] else [1, c, 1, 1]
  let paramShape : Array Nat := paramSh.toArray
  let scaleWords := f16BytesToWords scaleSpec.fp16Bytes
  let varWords := f16BytesToWords varSpec.fp16Bytes
  let scaleT : TensorVal UInt16 := {
    shape := paramSh
    data := fun idx => scaleWords.getD idx.val 0x0000
  }
  let varT : TensorVal UInt16 := {
    shape := paramSh
    data := fun idx => varWords.getD idx.val 0x0000
  }
  let varEps ← evalOnnxCoreUnaryTensor "BatchNormalization" (.scalarAdd epsBits) varT
  let invStd ← evalOnnxCoreLutTensor "BatchNormalization" (.lut (.rsqrt 0.0)) varEps
  let fusedScale ← evalOnnxCoreBinaryTensor "BatchNormalization" .mul scaleT invStd
  if fusedScale.shape != paramSh then
    throw s!"lowerOnnxToCore: BatchNormalization fusedScale shape {fusedScale.shape} != expected {paramSh}"
  let fusedScaleWords : Array UInt16 :=
    Array.ofFn (n := shapeProd fusedScale.shape) fun i => fusedScale.data i
  let fusedScaleBytes : ByteArray := wordsToFp16Bytes fusedScaleWords
  let baseName := if nd.name.isEmpty then outName else nd.name
  let outTy : TensorType := { shape := xShape.toArray, dtype := .fp16 }
  let paramTy : TensorType := { shape := paramShape, dtype := .fp16 }
  let vMean := nextVid
  let vFusedScale := nextVid + 1
  let vBias := nextVid + 2
  let vDiff := nextVid + 3
  let vScaled := nextVid + 4
  let vOut := nextVid + 5
  let meanConstNd : IRNode CoreOp := {
    name := s!"{baseName}_mean_c"
    op := .const (.fp16 meanSpec.fp16Bytes)
    inputs := #[]
    outputs := #[(vMean, paramTy)]
  }
  let scaleConstNd : IRNode CoreOp := {
    name := s!"{baseName}_scale_c"
    op := .const (.fp16 fusedScaleBytes)
    inputs := #[]
    outputs := #[(vFusedScale, paramTy)]
  }
  let biasConstNd : IRNode CoreOp := {
    name := s!"{baseName}_bias_c"
    op := .const (.fp16 bSpec.fp16Bytes)
    inputs := #[]
    outputs := #[(vBias, paramTy)]
  }
  let subNd : IRNode CoreOp := {
    name := s!"{baseName}_sub"
    op := .elemBinary .sub
    inputs := #[xVid, vMean]
    outputs := #[(vDiff, outTy)]
  }
  let mulNd : IRNode CoreOp := {
    name := s!"{baseName}_mul"
    op := .elemBinary .mul
    inputs := #[vDiff, vFusedScale]
    outputs := #[(vScaled, outTy)]
  }
  let addNd : IRNode CoreOp := {
    name := baseName
    op := .elemBinary .add
    inputs := #[vScaled, vBias]
    outputs := #[(vOut, outTy)]
  }
  pure (nextVid + 6, (outName, vOut, xShape, false) :: mp,
    [meanConstNd, scaleConstNd, biasConstNd, subNd, mulNd, addNd])

/-- Validate a quantized/palettized weight shape (positive 4D `[Cout, Cin, Kh, Kw]` with `1×1`/`3×3`
    kernel, positive 3D `[Cout, Cin, 1]` for pointwise 1D-`Conv`, or positive 2D `[Cout, Cin]`
    for `Gemm`) and return its canonical 4D `(cout, cin, kh, kw)` dims. -/
def resolveQuantWeightShape (opName : String) (sh : List Nat) :
    Except String (Nat × Nat × Nat × Nat) :=
  match sh with
  | [cout, cin, kh, kw] =>
    if cout == 0 || cin == 0 then
      throw s!"lowerOnnxToCore: {opName} 4D weight shape {sh} must have positive dims"
    else if (kh == 1 && kw == 1) || (kh == 3 && kw == 3) then
      pure (cout, cin, kh, kw)
    else
      throw s!"lowerOnnxToCore: {opName} 4D weight kernel ({kh}x{kw}) unsupported (expected 1x1 or 3x3)"
  | [cout, cin, k] =>
    if cout == 0 || cin == 0 then
      throw s!"lowerOnnxToCore: {opName} 3D weight shape {sh} must have positive dims"
    else if k == 1 then
      pure (cout, cin, 1, 1)
    else
      throw s!"lowerOnnxToCore: {opName} 3D weight kernel size {k} unsupported (expected 1)"
  | [cout, cin] =>
    if cout == 0 || cin == 0 then
      throw s!"lowerOnnxToCore: {opName} 2D weight shape {sh} must have positive dims"
    else
      pure (cout, cin, 1, 1)
  | other =>
    throw s!"lowerOnnxToCore: {opName} expects 4D [Cout, Cin, Kh, Kw], 3D [Cout, Cin, 1], or 2D [Cout, Cin] weight, got {other}"

/-- Validate `DequantizeLinear` `x_scale` shape and normalized axis, returning `true` for
    per-tensor or `false` for per-channel (`axis = 0`). -/
def checkDeqScaleMode (xShape scaleShape : List Nat) (cout : Nat) (axNorm : Int) :
    Except String Bool :=
  if scaleShape == [] || scaleShape == [1] then
    pure true
  else if scaleShape == [cout] then
    if axNorm != 0 then
      throw s!"lowerOnnxToCore: DequantizeLinear per-channel x_scale requires normalized axis=0, got {axNorm}"
    else
      pure false
  else
    throw s!"lowerOnnxToCore: DequantizeLinear x_scale shape {scaleShape} incompatible with weight shape {xShape}"

/-- Decode an optional static quantized `x_zero_point` initializer for `DequantizeLinear`. -/
def resolveDeqZeroPoint (quantInits : OnnxQuantInitMap) (xFmt : QuantFormat) (cout : Nat)
    (isPerTensor : Bool) (zpName? : Option String) : Except String (Option (Array UInt8)) :=
  match zpName? with
  | none => pure none
  | some zpName =>
    match onnxQuantInitLookup quantInits zpName with
    | none =>
      throw s!"lowerOnnxToCore: DequantizeLinear x_zero_point '{zpName}' must be a static quantized initializer"
    | some zpSpec =>
      if zpSpec.format != xFmt then
        throw s!"lowerOnnxToCore: DequantizeLinear x_zero_point format '{zpSpec.format.name}' != x format '{xFmt.name}'"
      else do
        let zps : Array UInt8 ←
          if isPerTensor then
            if zpSpec.shape != [] && zpSpec.shape != [1] then
              throw s!"lowerOnnxToCore: DequantizeLinear per-tensor x_zero_point shape {zpSpec.shape} must be [] or [1]"
            let z := decodeOnnxQuantZpByte xFmt (zpSpec.codes.get! 0)
            pure (Array.replicate cout z)
          else
            if zpSpec.shape != [cout] then
              throw s!"lowerOnnxToCore: DequantizeLinear per-channel x_zero_point shape {zpSpec.shape} != [{cout}]"
            pure (Array.ofFn (n := cout) fun i =>
              decodeOnnxQuantZpByte xFmt (zpSpec.codes.get! i.val))
        if zps.all (· == 0) then pure none else pure (some zps)

/-- Resolve an optional static FP16 bias initializer for quantized `Conv` or `Gemm`. -/
def resolveQuantBias (opName : String) (inits : List OnnxInitSpec) (mp : OnnxLowerMap)
    (bName? : Option String) :
    Except String (Option (ValueId × List Nat) × Option (Array UInt16)) :=
  match bName? with
  | none => pure (none, none)
  | some bn =>
    match onnxFp16InitLookup inits bn with
    | none =>
      throw s!"lowerOnnxToCore: {opName} bias '{bn}' must be a static FP16 initializer"
    | some bSpec => do
      let (bVid, bShape) ← lookupConstTensor opName mp bn
      pure (some (bVid, bShape), some (f16BytesToWords bSpec.fp16Bytes))

/-- Emit the shared 2-node CoreIR sequence `const (.quant qSpec)` → `dequantize qSpec.format`
    with canonical 4D shape `#[cout, cin, kh, kw]` for both `DequantizeLinear` and palettized
    `Gather`. -/
def emitDeqWeightNodes (baseName : String) (nextVid cout cin kh kw : Nat)
    (qSpec : QuantWeightSpec) : List (IRNode CoreOp) :=
  let shape4D : Array Nat := #[cout, cin, kh, kw]
  let qNode : IRNode CoreOp := {
    name := s!"{baseName}_qconst"
    op := .const (.quant qSpec)
    inputs := #[]
    outputs := #[(nextVid, { shape := shape4D, dtype := DType.ofQuantFormat qSpec.format })]
  }
  let deqNode : IRNode CoreOp := {
    name := baseName
    op := .dequantize qSpec.format
    inputs := #[nextVid]
    outputs := #[(nextVid + 1, { shape := shape4D, dtype := .fp16 })]
  }
  [qNode, deqNode]

/-- Validate a palettized `Gather` 1D FP16 codebook shape (`[2^b]` for `b ∈ {1, 2, 4, 6, 8}`)
    and return `(numEntries, wBits)`. -/
def resolveGatherPalCodebook (sh : List Nat) : Except String (Nat × Nat) :=
  match sh with
  | [n] =>
    match palBitsOfCodebookLen? n with
    | some b => pure (n, b)
    | none =>
      throw s!"lowerOnnxToCore: Gather codebook length {n} unsupported (expected 2, 4, 16, 64, or 256)"
  | other =>
    throw s!"lowerOnnxToCore: Gather expects 1D FP16 codebook [2^b], got {other}"

/-- Lower a static ONNX `Cast` node promoting a compact unsigned quantized initializer
    (`UINT8` or `UINT4`, requiring `opset >= 21` for `UINT4`) to an `INT64` index tensor in
    `int64Inits` for palettized `Gather`, emitting 0 CoreIR nodes. -/
def lowerCastQuantToInt64 (opset : Int) (int64Inits : OnnxInt64InitMap)
    (quantInits : OnnxQuantInitMap) (nextVid : Nat) (mp : OnnxLowerMap)
    (deqMp : OnnxDeqLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × OnnxInt64InitMap × OnnxDeqLowerMap × List (IRNode CoreOp)) := do
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: Cast expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  parseOnnxCastAttrs opset nd.attributes.toList
  let inName := nd.inputs[0]!
  let outName := nd.outputs[0]!
  checkOutFresh "Cast" mp outName
  if (onnxInt64EnvLookup int64Inits outName).isSome ||
     (onnxQuantInitLookup quantInits outName).isSome ||
     (lookupDeqLowerMap deqMp outName).isSome then
    throw s!"lowerOnnxToCore: duplicate SSA tensor name '{outName}'"
  let some qInit := onnxQuantInitLookup quantInits inName
    | throw s!"lowerOnnxToCore: Cast input '{inName}' must be a static quantized UINT8/UINT4 initializer"
  if qInit.format != .uint8 && qInit.format != .uint4 then
    throw s!"lowerOnnxToCore: Cast to INT64 expects UINT8 or UINT4 input, got {qInit.format.name}"
  if qInit.format == .uint4 && opset < 21 then
    throw s!"lowerOnnxToCore: Cast from UINT4 requires opset >= 21, got {opset}"
  let vals : Array Int :=
    Array.ofFn (n := shapeProd qInit.shape) fun i =>
      ((if h : i.val < qInit.codes.size then qInit.codes[i.val] else 0).toNat : Int)
  let spec : OnnxInt64InitSpec := {
    name := outName
    shape := qInit.shape
    values := vals
    valuesSize := Array.size_ofFn
  }
  pure (nextVid, mp, (outName, spec) :: int64Inits, deqMp, [])

/-- Lower a static palettized ONNX `Gather(data = FP16[2^b], indices = INT64[...], axis ∈ {0, -1})`
    node (`pal1`/`pal2`/`pal4`/`pal6`/`pal8`) into the 2-node CoreIR `const (.quant qSpec)` →
    `dequantize (.pal wBits)` sequence, binding the output in `deqMp` for quantized `Conv`/`Gemm`. -/
def lowerGatherPal (inits : List OnnxInitSpec) (int64Inits : OnnxInt64InitMap)
    (quantInits : OnnxQuantInitMap) (nextVid : Nat) (mp : OnnxLowerMap)
    (deqMp : OnnxDeqLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × OnnxInt64InitMap × OnnxDeqLowerMap × List (IRNode CoreOp)) := do
  if nd.inputs.size != 2 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: Gather expects 2 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  parseOnnxGatherAxis nd.attributes.toList
  let dataName := nd.inputs[0]!
  let idxName := nd.inputs[1]!
  let outName := nd.outputs[0]!
  checkOutFresh "Gather" mp outName
  if (onnxInt64EnvLookup int64Inits outName).isSome ||
     (onnxQuantInitLookup quantInits outName).isSome ||
     (lookupDeqLowerMap deqMp outName).isSome then
    throw s!"lowerOnnxToCore: duplicate SSA tensor name '{outName}'"
  let some dataSpec := onnxFp16InitLookup inits dataName
    | throw s!"lowerOnnxToCore: Gather codebook '{dataName}' must be a static FP16 initializer"
  let (numEntries, wBits) ← resolveGatherPalCodebook dataSpec.shape
  let palWords := f16BytesToWords dataSpec.fp16Bytes
  if palWords.size != numEntries then
    throw s!"lowerOnnxToCore: Gather codebook word count {palWords.size} != {numEntries}"
  if !palWords.all Float16.f16IsFinite then
    throw s!"lowerOnnxToCore: Gather codebook '{dataName}' contains non-finite FP16 entry"
  let some idxSpec := onnxInt64EnvLookup int64Inits idxName
    | throw s!"lowerOnnxToCore: Gather indices '{idxName}' must be a static INT64 initializer or Cast output"
  let (cout, cin, kh, kw) ← resolveQuantWeightShape "Gather" idxSpec.shape
  if !idxSpec.values.all (fun v => decide (0 ≤ v) && decide (v < (numEntries : Int))) then
    throw s!"lowerOnnxToCore: Gather indices '{idxName}' contain value out of codebook range [0, {numEntries})"
  let codes : ByteArray := ByteArray.mk (idxSpec.values.map fun v => v.toNat.toUInt8)
  let qSpec : QuantWeightSpec := {
    format := .pal wBits
    codes := codes
    scales := #[]
    zeroPoints := none
    palette := palWords
    scalePexp := 0
    storedScales := #[]
    forcedBiasShift? := none
  }
  let some qWeights := extractQuantConvWeights? qSpec cout cin (kh * kw)
    | throw s!"lowerOnnxToCore: Gather palettized weight extraction failed for '{outName}'"
  let baseName := if nd.name.isEmpty then outName else nd.name
  let entry : OnnxDeqLowerEntry := {
    vid := nextVid + 1
    shape := idxSpec.shape
    qSpec := qSpec
    qWeights := qWeights
  }
  pure (nextVid + 2, mp, int64Inits, (outName, entry) :: deqMp,
    emitDeqWeightNodes baseName nextVid cout cin kh kw qSpec)

/-- Lower a static ONNX `DequantizeLinear` node (`opset ≥ 19` for FP16 scale/output, including
    per-channel `axis = 0`; `opset ≥ 21` for `INT4`/`UINT4` and `block_size = 0`) into a
    2-node CoreIR `const (.quant qSpec)` → `dequantize qSpec.format` sequence, binding the
    dequantized output in `deqMp` for consumption by quantized `Conv` or static `Gemm`. -/
def lowerDequantizeLinear (opset : Int) (inits : List OnnxInitSpec)
    (quantInits : OnnxQuantInitMap) (nextVid : Nat) (mp : OnnxLowerMap)
    (deqMp : OnnxDeqLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × OnnxDeqLowerMap × List (IRNode CoreOp)) := do
  if opset < 19 then
    throw s!"lowerOnnxToCore: DequantizeLinear (FP16) requires opset >= 19, got {opset}"
  if (nd.inputs.size != 2 && nd.inputs.size != 3) || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: DequantizeLinear expects 2 or 3 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let attrs ← parseOnnxDeqAttrsAux opset {} nd.attributes.toList
  let xName := nd.inputs[0]!
  let scaleName := nd.inputs[1]!
  let zpName? := optionalInputName nd
  let outName := nd.outputs[0]!
  checkOutFresh "DequantizeLinear" mp outName
  if (onnxQuantInitLookup quantInits outName).isSome ||
     (lookupDeqLowerMap deqMp outName).isSome then
    throw s!"lowerOnnxToCore: duplicate SSA tensor name '{outName}'"
  let some xSpec := onnxQuantInitLookup quantInits xName
    | throw s!"lowerOnnxToCore: DequantizeLinear input x '{xName}' must be a static quantized initializer"
  if (xSpec.format == .int4 || xSpec.format == .uint4) && opset < 21 then
    throw s!"lowerOnnxToCore: DequantizeLinear with {xSpec.format.name} weights requires opset >= 21, got {opset}"
  let (cout, cin, kh, kw) ← resolveQuantWeightShape "DequantizeLinear" xSpec.shape
  let rank := xSpec.shape.length
  let axNorm := if attrs.axis < 0 then attrs.axis + (rank : Int) else attrs.axis
  if axNorm < 0 || axNorm >= (rank : Int) then
    throw s!"lowerOnnxToCore: DequantizeLinear axis={attrs.axis} out of range for rank {rank}"
  let some scaleSpec := onnxFp16InitLookup inits scaleName
    | throw s!"lowerOnnxToCore: DequantizeLinear x_scale '{scaleName}' must be a static FP16 initializer"
  let isPerTensor ← checkDeqScaleMode xSpec.shape scaleSpec.shape cout axNorm
  let rawScales := f16BytesToWords scaleSpec.fp16Bytes
  let (storedScales, scalePexp) ← normalizeFp16QuantScales rawScales
  let zpOpt ← resolveDeqZeroPoint quantInits xSpec.format cout isPerTensor zpName?
  let qSpec : QuantWeightSpec := {
    format := xSpec.format
    codes := xSpec.codes
    scales := #[]
    zeroPoints := zpOpt
    palette := #[]
    scalePexp := scalePexp
    storedScales := storedScales
    forcedBiasShift? := none
  }
  let some qWeights := extractQuantConvWeights? qSpec cout cin (kh * kw)
    | throw s!"lowerOnnxToCore: DequantizeLinear weight extraction failed for '{outName}'"
  let baseName := if nd.name.isEmpty then outName else nd.name
  let entry : OnnxDeqLowerEntry := {
    vid := nextVid + 1
    shape := xSpec.shape
    qSpec := qSpec
    qWeights := qWeights
  }
  pure (nextVid + 2, mp, (outName, entry) :: deqMp,
    emitDeqWeightNodes baseName nextVid cout cin kh kw qSpec)

/-- Lower an extended FP16 3D ONNX 1D-`Conv` node (`9 ≤ K ≤ 16` or `S ≥ 3`) by lifting
    `[1, Cin, Win] → [1, Cin, 1, Win]`, transposing `[0, 1, 3, 2]` to `[1, Cin, Win, 1]`,
    emitting `.conv K 1 (if S ≤ 2 then S else 1) 1 #[pl, 0, pr, 0] groups hasBias .none`
    (plus strided H-axis `.slice` when `S ≥ 3`), transposing back via `emitChunkedTransposeHW`
    (handling `Hout > 128`), and reshaping to `[1, Cout, Hout]`. -/
def lowerConv1DExtended (attrs : OnnxConv1DAttrs) (cin win cout cinW : Nat)
    (wSpec : OnnxInitSpec) (bInfo? : Option (ValueId × List Nat))
    (nextVid : Nat) (mp : OnnxLowerMap) (baseName outName : String) (xVid : ValueId) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  let rc ← resolveOnnxConv1DExtended attrs [1, cin, win] wSpec.shape (bInfo?.map (·.2))
  let x4Vid := nextVid
  let xTVid := nextVid + 1
  let w4Vid := nextVid + 2
  let yConvVid := nextVid + 3
  let x4Node : IRNode CoreOp := {
    name := s!"{baseName}_x4d"
    op := .reshape #[1, cin, 1, win]
    inputs := #[xVid]
    outputs := #[(x4Vid, { shape := #[1, cin, 1, win], dtype := .fp16 })]
  }
  let xTNode : IRNode CoreOp := {
    name := s!"{baseName}_xt"
    op := .transpose #[0, 1, 3, 2]
    inputs := #[x4Vid]
    outputs := #[(xTVid, { shape := #[1, cin, win, 1], dtype := .fp16 })]
  }
  let w4Node : IRNode CoreOp := {
    name := s!"{baseName}_w4d"
    op := .const (.fp16 wSpec.fp16Bytes)
    inputs := #[]
    outputs := #[(w4Vid, { shape := #[cout, cinW, rc.k, 1], dtype := .fp16 })]
  }
  let convSy := if rc.stride == 1 || rc.stride == 2 then rc.stride else 1
  let convH := if rc.stride == 1 || rc.stride == 2 then rc.hout else rc.hfull
  let convNode : IRNode CoreOp := {
    name := s!"{baseName}_conv"
    op := .conv rc.k 1 convSy 1 #[rc.pl, 0, rc.pr, 0] rc.groups bInfo?.isSome .none
    inputs := match bInfo? with
      | none => #[xTVid, w4Vid]
      | some (bVid, _) => #[xTVid, w4Vid, bVid]
    outputs := #[(yConvVid, { shape := #[1, cout, convH, 1], dtype := .fp16 })]
  }
  let (nvAfterConv, yTVid, preTrNodes) :=
    if rc.stride == 1 || rc.stride == 2 then
      (nextVid + 4, yConvVid, [x4Node, xTNode, w4Node, convNode])
    else
      let slVid := nextVid + 4
      let slNode : IRNode CoreOp := {
        name := s!"{baseName}_sl"
        op := .slice #[0, 0, 0, 0] #[1, cout, (rc.hout - 1) * rc.stride + 1, 1] #[1, 1, rc.stride, 1]
        inputs := #[yConvVid]
        outputs := #[(slVid, { shape := #[1, cout, rc.hout, 1], dtype := .fp16 })]
      }
      (nextVid + 5, slVid, [x4Node, xTNode, w4Node, convNode, slNode])
  let (nvAfterTr, y4Vid, trNodes) :=
    emitChunkedTransposeHW s!"{baseName}_yt" yTVid cout rc.hout 1 nvAfterConv
  let outVid := nvAfterTr
  let outNode : IRNode CoreOp := {
    name := baseName
    op := .reshape #[1, cout, rc.hout]
    inputs := #[y4Vid]
    outputs := #[(outVid, { shape := #[1, cout, rc.hout], dtype := .fp16 })]
  }
  pure (nvAfterTr + 1, (outName, outVid, rc.outShape, false) :: mp,
    preTrNodes ++ trNodes ++ [outNode])

/-- Lower an ONNX FP16 3D 1D-`Conv` node (`[1, Cin, Win] * [Cout, CinW, K] -> [1, Cout, Wout]`):
    direct `[1, Cin, 1, Win]` / `[Cout, CinW, 1, K]` lifting for `1 ≤ K ≤ 8, S ∈ {1, 2}`, and
    H-axis transposed lowering (`lowerConv1DExtended`) when `9 ≤ K ≤ 16` or `S ≥ 3`. -/
def lowerConv1D (inits : List OnnxInitSpec) (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if (nd.inputs.size != 2 && nd.inputs.size != 3) || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: Conv1D expects 2 or 3 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let outName := nd.outputs[0]!
  checkOutFresh "Conv1D" mp outName
  let (xVid, xShape) ← lookupActivation "Conv1D" mp nd.inputs[0]!
  let wName := nd.inputs[1]!
  let some wSpec := onnxFp16InitLookup inits wName
    | throw s!"lowerOnnxToCore: Conv1D weight '{wName}' must be a static FP16 initializer"
  let bInfo? ← match optionalInputName nd with
    | none => pure none
    | some bn =>
      if (onnxFp16InitLookup inits bn).isNone then
        throw s!"lowerOnnxToCore: Conv1D bias '{bn}' must be a static FP16 initializer"
      let info ← lookupConstTensor "Conv1D" mp bn
      pure (some info)
  let attrs ← parseOnnxConv1DAttrs nd.attributes.toList
  match xShape, wSpec.shape with
  | [1, cin, win], [cout, cinW, k] =>
    let baseName := if nd.name.isEmpty then outName else nd.name
    match resolveOnnxConv1D attrs xShape wSpec.shape (bInfo?.map (·.2)) with
    | .ok rc =>
      let x4Vid := nextVid
      let w4Vid := nextVid + 1
      let y4Vid := nextVid + 2
      let outVid := nextVid + 3
      let x4Node : IRNode CoreOp := {
        name := s!"{baseName}_x4d"
        op := .reshape #[1, cin, 1, win]
        inputs := #[xVid]
        outputs := #[(x4Vid, { shape := #[1, cin, 1, win], dtype := .fp16 })]
      }
      let w4Node : IRNode CoreOp := {
        name := s!"{baseName}_w4d"
        op := .const (.fp16 wSpec.fp16Bytes)
        inputs := #[]
        outputs := #[(w4Vid, { shape := #[cout, cinW, 1, k], dtype := .fp16 })]
      }
      let convNode : IRNode CoreOp := {
        name := s!"{baseName}_conv"
        op := .conv 1 rc.k 1 rc.sx rc.pads rc.groups bInfo?.isSome .none
        inputs := match bInfo? with
          | none => #[x4Vid, w4Vid]
          | some (bVid, _) => #[x4Vid, w4Vid, bVid]
        outputs := #[(y4Vid, { shape := #[1, cout, 1, rc.wout], dtype := .fp16 })]
      }
      let outNode : IRNode CoreOp := {
        name := baseName
        op := .reshape #[1, cout, rc.wout]
        inputs := #[y4Vid]
        outputs := #[(outVid, { shape := #[1, cout, rc.wout], dtype := .fp16 })]
      }
      pure (nextVid + 4, (outName, outVid, rc.outShape, false) :: mp, [x4Node, w4Node, convNode, outNode])
    | .error fastErr =>
      let s := attrs.stride?.getD 1
      if (9 <= k && k <= 16) || s >= 3 then
        lowerConv1DExtended attrs cin win cout cinW wSpec bInfo? nextVid mp baseName outName xVid
      else
        throw fastErr
  | _, _ =>
    throw s!"lowerOnnxToCore: Conv1D expects 3D input [1,Cin,Win] and 3D weight [Cout,Cin/g,K], got x={xShape} w={wSpec.shape}"

/-- Lower an ONNX `Conv` node whose weight input `nd.inputs[1]!` is a statically dequantized
    quantized weight in `deqMp` into a native quantized CoreIR `.conv` node (supporting both
    4D `[Cout, Cin, Kh, Kw]` and pointwise 3D `[Cout, Cin, 1]` weights). -/
def lowerConvQuant (inits : List OnnxInitSpec) (nextVid : Nat) (mp : OnnxLowerMap)
    (deqMp : OnnxDeqLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if (nd.inputs.size != 2 && nd.inputs.size != 3) || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: quantized Conv expects 2 or 3 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let outName := nd.outputs[0]!
  checkOutFresh "quantized Conv" mp outName
  if (lookupDeqLowerMap deqMp outName).isSome then
    throw s!"lowerOnnxToCore: duplicate SSA tensor name '{outName}'"
  let (xVid, xShape) ← lookupActivation "quantized Conv" mp nd.inputs[0]!
  let wName := nd.inputs[1]!
  let some wEntry := lookupDeqLowerMap deqMp wName
    | throw s!"lowerOnnxToCore: unknown quantized Conv weight tensor '{wName}'"
  match wEntry.shape with
  | [cout, _cinW, kh, kw] =>
    if !((kh == 1 && kw == 1) || (kh == 3 && kw == 3)) then
      throw s!"lowerOnnxToCore: quantized Conv requires 1x1 or 3x3 kernel, got {kh}x{kw}"
    let (bInfo?, bWords?) ← resolveQuantBias "quantized Conv" inits mp (optionalInputName nd)
    let attrs ← parseOnnxConvAttrs nd.attributes.toList
    let rc ← resolveOnnxConv attrs xShape wEntry.shape (bInfo?.map (·.2))
    if rc.groups != 1 then
      throw s!"lowerOnnxToCore: quantized Conv requires group=1, got {rc.groups}"
    if rc.sy != 1 || rc.sx != 1 then
      throw s!"lowerOnnxToCore: quantized Conv requires strides=[1, 1], got [{rc.sy}, {rc.sx}]"
    if !neConvQuantBiasOk wEntry.qWeights cout bWords? then
      throw s!"lowerOnnxToCore: quantized Conv bias failed exact folding validation for '{outName}'"
    let outVid := nextVid
    let outTy : TensorType := { shape := rc.outShape.toArray, dtype := .fp16 }
    let coreNode : IRNode CoreOp := {
      name := if nd.name.isEmpty then outName else nd.name
      op := .conv rc.kh rc.kw 1 1 rc.pads 1 bInfo?.isSome .none
      inputs := match bInfo? with
        | none => #[xVid, wEntry.vid]
        | some (bVid, _) => #[xVid, wEntry.vid, bVid]
      outputs := #[(outVid, outTy)]
    }
    pure (nextVid + 1, (outName, outVid, rc.outShape, false) :: mp, [coreNode])
  | [cout, _cinW, k] =>
    match xShape with
    | [1, cin, win] =>
      if k != 1 then
        throw s!"lowerOnnxToCore: quantized Conv1D requires kernel size 1, got {k}"
      let (bInfo?, bWords?) ← resolveQuantBias "quantized Conv1D" inits mp (optionalInputName nd)
      let attrs ← parseOnnxConv1DAttrs nd.attributes.toList
      let rc ← resolveOnnxConv1D attrs xShape wEntry.shape (bInfo?.map (·.2))
      if rc.groups != 1 then
        throw s!"lowerOnnxToCore: quantized Conv1D requires group=1, got {rc.groups}"
      if rc.sx != 1 then
        throw s!"lowerOnnxToCore: quantized Conv1D requires strides=[1], got [{rc.sx}]"
      if rc.pads != #[0, 0, 0, 0] then
        throw s!"lowerOnnxToCore: quantized Conv1D requires pads=[0, 0], got {rc.pads.toList}"
      if !neConvQuantBiasOk wEntry.qWeights cout bWords? then
        throw s!"lowerOnnxToCore: quantized Conv1D bias failed exact folding validation for '{outName}'"
      let baseName := if nd.name.isEmpty then outName else nd.name
      let x4Vid := nextVid
      let y4Vid := nextVid + 1
      let outVid := nextVid + 2
      let x4Node : IRNode CoreOp := {
        name := s!"{baseName}_x4d"
        op := .reshape #[1, cin, 1, win]
        inputs := #[xVid]
        outputs := #[(x4Vid, { shape := #[1, cin, 1, win], dtype := .fp16 })]
      }
      let convNode : IRNode CoreOp := {
        name := s!"{baseName}_conv"
        op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 bInfo?.isSome .none
        inputs := match bInfo? with
          | none => #[x4Vid, wEntry.vid]
          | some (bVid, _) => #[x4Vid, wEntry.vid, bVid]
        outputs := #[(y4Vid, { shape := #[1, cout, 1, rc.wout], dtype := .fp16 })]
      }
      let outNode : IRNode CoreOp := {
        name := baseName
        op := .reshape #[1, cout, rc.wout]
        inputs := #[y4Vid]
        outputs := #[(outVid, { shape := #[1, cout, rc.wout], dtype := .fp16 })]
      }
      pure (nextVid + 3, (outName, outVid, rc.outShape, false) :: mp, [x4Node, convNode, outNode])
    | _ =>
      throw s!"lowerOnnxToCore: quantized Conv1D expects 3D input [1,Cin,Win], got x={xShape}"
  | _ =>
    throw s!"lowerOnnxToCore: quantized Conv expects 4D [Cout, Cin, Kh, Kw] or 3D [Cout, Cin, 1] weight, got {wEntry.shape}"

/-- Lower a static ONNX `Gemm` node (`transA = 0`, `transB = 1`, `alpha = 1.0`, `beta = 1.0`)
    whose weight input `nd.inputs[1]!` is a statically dequantized 2D `[Cout, Cin]` weight in
    `deqMp` into a native quantized `1×1` CoreIR `.conv` node. -/
def lowerGemmQuant (inits : List OnnxInitSpec) (nextVid : Nat) (mp : OnnxLowerMap)
    (deqMp : OnnxDeqLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if (nd.inputs.size != 2 && nd.inputs.size != 3) || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: quantized Gemm expects 2 or 3 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  parseOnnxGemmAttrs nd.attributes.toList
  let outName := nd.outputs[0]!
  checkOutFresh "quantized Gemm" mp outName
  if (lookupDeqLowerMap deqMp outName).isSome then
    throw s!"lowerOnnxToCore: duplicate SSA tensor name '{outName}'"
  let (aVid, aShape) ← lookupActivation "quantized Gemm" mp nd.inputs[0]!
  let bName := nd.inputs[1]!
  let some wEntry := lookupDeqLowerMap deqMp bName
    | throw s!"lowerOnnxToCore: unknown quantized Gemm weight B '{bName}'"
  let (cInfo?, cWords?) ← resolveQuantBias "quantized Gemm" inits mp (optionalInputName nd)
  let cin ← expectShape1C "quantized Gemm" aShape
  let (cout, cinB) ← expectShape2D "quantized Gemm" wEntry.shape
  if cinB != cin then
    throw s!"lowerOnnxToCore: quantized Gemm inner dim mismatch A=[1, {cin}] vs B=[{cout}, {cinB}]"
  if cin == 0 || cin > 65535 || cout == 0 || cout > 65535 then
    throw s!"lowerOnnxToCore: quantized Gemm dims out of range cin={cin} cout={cout}"
  checkGemmBiasShape cInfo? cout
  if !neConvQuantBiasOk wEntry.qWeights cout cWords? then
    throw s!"lowerOnnxToCore: quantized Gemm bias failed exact folding validation for '{outName}'"
  let outVid := nextVid
  let convNode : IRNode CoreOp := {
    name := if nd.name.isEmpty then outName else nd.name
    op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 cInfo?.isSome .none
    inputs := match cInfo? with
      | none => #[aVid, wEntry.vid]
      | some (cVid, _) => #[aVid, wEntry.vid, cVid]
    outputs := #[(outVid, { shape := #[1, cout], dtype := .fp16 })]
  }
  pure (nextVid + 1, (outName, outVid, [1, cout], false) :: mp, [convNode])

/-- Verify every `Split` output tensor name is non-empty, pairwise distinct, and disjoint from
    `mp`, `int64Inits`, `quantInits`, and `deqMp`. -/
def checkSplitOutputsFreshLower (int64Inits : OnnxInt64InitMap) (quantInits : OnnxQuantInitMap)
    (deqMp : OnnxDeqLowerMap) (mp : OnnxLowerMap) (seen : List String) :
    List String → Except String Unit
  | [] => .ok ()
  | name :: rest =>
    if name.isEmpty then
      .error "lowerOnnxToCore: Split output name is empty"
    else if seen.contains name || (lookupLowerMap mp name).isSome ||
            (onnxInt64EnvLookup int64Inits name).isSome ||
            (onnxQuantInitLookup quantInits name).isSome ||
            (lookupDeqLowerMap deqMp name).isSome then
      .error s!"lowerOnnxToCore: duplicate SSA tensor name '{name}'"
    else
      checkSplitOutputsFreshLower int64Inits quantInits deqMp mp (name :: seen) rest

/-- Sequentially emit CoreIR `.slice` (and optional `[1, 1, o1] -> [1, o1]` unlift) nodes for each
    `(outName, sz)` output of an ONNX `Split` node, binding all `K` outputs into `mp`. -/
def lowerSplitOutputsAux (baseName : String) (inVid : ValueId) (inShape : List Nat)
    (ax offset nextVid : Nat) (mp : OnnxLowerMap) :
    List String → List Nat → Except String (Nat × OnnxLowerMap × List (IRNode CoreOp))
  | [], [] => .ok (nextVid, mp, [])
  | outName :: restNames, sz :: restSizes => do
    let rank := inShape.length
    let beg := (Array.replicate rank 0).set! ax offset
    let en := inShape.toArray.set! ax (offset + sz)
    let st := Array.replicate rank 1
    if !validSliceParams inShape beg en st then
      throw s!"lowerOnnxToCore: Split invalid slice bounds for '{outName}' shape={inShape} axis={ax} [{offset}, {offset + sz})"
    let outShape := sliceShape inShape beg en st
    if (onnxShapeToDims? outShape).isNone then
      throw s!"lowerOnnxToCore: Split output '{outName}' has unsupported shape {outShape}"
    let outBase := s!"{baseName}_{outName}"
    let (nv1, outVid, nds1) :=
      if inShape.length == 2 && inShape.getD 0 0 >= 2 then
        let beg3 := #[0, beg.getD 0 0, beg.getD 1 0]
        let en3 := #[1, en.getD 0 0, en.getD 1 0]
        let st3 := #[1, st.getD 0 0, st.getD 1 0]
        let o0 := outShape.getD 0 0
        let o1 := outShape.getD 1 0
        let slVid := nextVid
        let slNode : IRNode CoreOp := {
          name := if o0 == 1 then s!"{outBase}_sl3" else outBase
          op := .slice beg3 en3 st3
          inputs := #[inVid]
          outputs := #[(slVid, { shape := #[1, o0, o1], dtype := .fp16 })]
        }
        if o0 == 1 then
          let (nv2, rVid, rshNds) := emitReshapeBridged outBase slVid [1, 1, o1] [1, o1] (nextVid + 1)
          (nv2, rVid, slNode :: rshNds)
        else
          (nextVid + 1, slVid, [slNode])
      else
        let slNode : IRNode CoreOp := {
          name := outBase
          op := .slice beg en st
          inputs := #[inVid]
          outputs := #[(nextVid, { shape := outShape.toArray, dtype := .fp16 })]
        }
        (nextVid + 1, nextVid, [slNode])
    let (nvRest, mpRest, ndsRest) ←
      lowerSplitOutputsAux baseName inVid inShape ax (offset + sz) nv1
        ((outName, outVid, outShape, false) :: mp) restNames restSizes
    pure (nvRest, mpRest, nds1 ++ ndsRest)
  | _, _ =>
    .error "lowerOnnxToCore: Split output count mismatch"

/-- Lower a multi-output ONNX `Split` node (opset ≥ 13 & ≥ 18) into `K` CoreIR `.slice` nodes
    (with 2D `[M, K]` lifting and `[1, 1, o1] -> [1, o1]` unlifting when needed), binding all
    `K` outputs into `OnnxLowerMap`. -/
def lowerSplit (opset : Int) (int64Inits : OnnxInt64InitMap) (quantInits : OnnxQuantInitMap)
    (nextVid : Nat) (mp : OnnxLowerMap) (deqMp : OnnxDeqLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if opset < 13 then
    throw s!"lowerOnnxToCore: Split requires opset >= 13, got {opset}"
  if nd.inputs.size != 1 && nd.inputs.size != 2 then
    throw s!"lowerOnnxToCore: Split expects 1 or 2 inputs, got {nd.inputs.size}"
  if nd.outputs.isEmpty then
    throw "lowerOnnxToCore: Split expects at least 1 output, got 0"
  let attrs ← parseOnnxSplitAttrs opset nd.attributes.toList
  checkSplitOutputsFreshLower int64Inits quantInits deqMp mp [] nd.outputs.toList
  let (inVid, inShape) ← lookupActivation "Split" mp nd.inputs[0]!
  if (onnxShapeToDims? inShape).isNone then
    throw s!"lowerOnnxToCore: Split unsupported input shape {inShape}"
  let rank := inShape.length
  let aNorm := if attrs.axis < 0 then attrs.axis + (rank : Int) else attrs.axis
  if aNorm < 0 || aNorm >= (rank : Int) then
    throw s!"lowerOnnxToCore: Split axis={attrs.axis} out of range for rank {rank}"
  let ax := aNorm.toNat
  let k := nd.outputs.size
  if rank == 4 && ax == 0 && k != 1 then
    throw s!"lowerOnnxToCore: Split cannot split 4D batch axis 0 into {k} outputs"
  let splitVals? : Option (Array Int) ←
    if nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty then
      let splitName := nd.inputs[1]!
      let some splitSpec := onnxInt64EnvLookup int64Inits splitName
        | throw s!"lowerOnnxToCore: Split split input '{splitName}' must be a static INT64 initializer"
      if splitSpec.shape.length != 1 then
        throw s!"lowerOnnxToCore: Split split initializer '{splitName}' must be 1D, got shape {splitSpec.shape}"
      pure (some splitSpec.values)
    else
      pure none
  let dim := inShape.getD ax 0
  let sizes ← resolveOnnxSplitSizes opset dim k attrs.numOutputs? splitVals?
  let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
  lowerSplitOutputsAux baseName inVid inShape ax 0 nextVid mp nd.outputs.toList sizes

/-- Lower an ONNX `Unsqueeze` node (opset ≥ 13, 2 inputs `[X, axes]`, 0 attributes, 1 output)
    into CoreIR via `emitReshapeBridged`. -/
def lowerUnsqueeze (opset : Int) (int64Inits : OnnxInt64InitMap)
    (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if opset < 13 then
    throw s!"lowerOnnxToCore: Unsqueeze requires opset >= 13, got {opset}"
  if nd.inputs.size != 2 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: Unsqueeze expects 2 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"lowerOnnxToCore: Unsqueeze (opset >= 13) expects 0 attributes, got {nd.attributes.size}"
  let outName := nd.outputs[0]!
  checkOutFresh "Unsqueeze" mp outName
  let (inVid, inShape) ← lookupActivation "Unsqueeze" mp nd.inputs[0]!
  let axesName := nd.inputs[1]!
  let some axesSpec := onnxInt64EnvLookup int64Inits axesName
    | throw s!"lowerOnnxToCore: Unsqueeze axes input '{axesName}' must be a static INT64 initializer"
  if axesSpec.shape.length != 1 then
    throw s!"lowerOnnxToCore: Unsqueeze axes initializer '{axesName}' must be 1D, got shape {axesSpec.shape}"
  let outShape ← resolveOnnxUnsqueezeShape inShape axesSpec.values
  if (onnxShapeToDims? outShape).isNone then
    throw s!"lowerOnnxToCore: Unsqueeze unsupported output shape {outShape}"
  let baseName := if nd.name.isEmpty then outName else nd.name
  let coreInSh := onnxShapeToCoreShape inShape
  let coreOutSh := onnxShapeToCoreShape outShape
  let (nv1, outVid, nds) := emitReshapeBridged baseName inVid coreInSh coreOutSh nextVid
  pure (nv1, (outName, outVid, outShape, false) :: mp, nds)

/-- Lower an ONNX `Squeeze` node (opset ≥ 13, 1 or 2 inputs `[X(, axes)]`, 0 attributes, 1 output)
    into CoreIR via `emitReshapeBridged`. -/
def lowerSqueeze (opset : Int) (int64Inits : OnnxInt64InitMap)
    (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if opset < 13 then
    throw s!"lowerOnnxToCore: Squeeze requires opset >= 13, got {opset}"
  if (nd.inputs.size != 1 && nd.inputs.size != 2) || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: Squeeze expects 1 or 2 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"lowerOnnxToCore: Squeeze (opset >= 13) expects 0 attributes, got {nd.attributes.size}"
  let outName := nd.outputs[0]!
  checkOutFresh "Squeeze" mp outName
  let (inVid, inShape) ← lookupActivation "Squeeze" mp nd.inputs[0]!
  let axesVals? : Option (Array Int) ←
    if nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty then
      let axesName := nd.inputs[1]!
      let some axesSpec := onnxInt64EnvLookup int64Inits axesName
        | throw s!"lowerOnnxToCore: Squeeze axes input '{axesName}' must be a static INT64 initializer"
      if axesSpec.shape.length != 1 then
        throw s!"lowerOnnxToCore: Squeeze axes initializer '{axesName}' must be 1D, got shape {axesSpec.shape}"
      pure (some axesSpec.values)
    else
      pure none
  let outShape ← resolveOnnxSqueezeShape inShape axesVals?
  if (onnxShapeToDims? outShape).isNone then
    throw s!"lowerOnnxToCore: Squeeze unsupported output shape {outShape}"
  let baseName := if nd.name.isEmpty then outName else nd.name
  let coreInSh := onnxShapeToCoreShape inShape
  let coreOutSh := onnxShapeToCoreShape outShape
  let (nv1, outVid, nds) := emitReshapeBridged baseName inVid coreInSh coreOutSh nextVid
  pure (nv1, (outName, outVid, outShape, false) :: mp, nds)

/-- Validate a `Pad` input shape (`[1, C, H, W]` or `[1, C, T]` with dims in `1..65535`),
    returning `(is3D, c, h, w)`. -/
def resolvePadInputShape (xShape : List Nat) : Except String (Bool × Nat × Nat × Nat) :=
  match xShape with
  | [1, c, h, w] =>
    if c == 0 || h == 0 || w == 0 || c > 65535 || h > 65535 || w > 65535 then
      throw s!"lowerOnnxToCore: Pad 4D input dims out of range [1, {c}, {h}, {w}]"
    else
      pure (false, c, h, w)
  | [1, c, t] =>
    if c == 0 || t == 0 || c > 65535 || t > 65535 then
      throw s!"lowerOnnxToCore: Pad 3D input dims out of range [1, {c}, {t}]"
    else
      pure (true, c, 1, t)
  | other =>
    throw s!"lowerOnnxToCore: Pad expects 4D [1, C, H, W] or 3D [1, C, T] input, got {other}"

/-- Emit constant fill tensor(s) and a single `.concat axis` CoreIR node to pad a 4D tensor
    along `axis ∈ {1, 2, 3}` when `p0 > 0 || p1 > 0` (otherwise a no-op).
    Returns `(nextVid', outVid, emittedNodes)`. -/
def emitPadAxis (baseName tag : String) (axis : Nat)
    (curVid : ValueId) (shPre shPost shOut : List Nat)
    (p0 p1 : Nat) (fillWord : UInt16) (nv : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  if p0 > 0 || p1 > 0 then
    let (nv1, preVids, preNds) :=
      if p0 > 0 then
        let preNd : IRNode CoreOp := {
          name := s!"{baseName}_{tag}_pre"
          op := .const (.fp16 (repeatFillBytes fillWord (shapeProd shPre)))
          inputs := #[]
          outputs := #[(nv, { shape := shPre.toArray, dtype := .fp16 })]
        }
        (nv + 1, [nv], [preNd])
      else
        (nv, [], [])
    let (nv2, postVids, postNds) :=
      if p1 > 0 then
        let postNd : IRNode CoreOp := {
          name := s!"{baseName}_{tag}_post"
          op := .const (.fp16 (repeatFillBytes fillWord (shapeProd shPost)))
          inputs := #[]
          outputs := #[(nv1, { shape := shPost.toArray, dtype := .fp16 })]
        }
        (nv1 + 1, [nv1], [postNd])
      else
        (nv1, [], [])
    let outVid := nv2
    let catNd : IRNode CoreOp := {
      name := s!"{baseName}_{tag}"
      op := .concat axis
      inputs := (preVids ++ [curVid] ++ postVids).toArray
      outputs := #[(outVid, { shape := shOut.toArray, dtype := .fp16 })]
    }
    (nv2 + 1, outVid, preNds ++ postNds ++ [catNd])
  else
    (nv, curVid, [])

/-- Unpack a validated non-negative `pads` list (`length 6` for 3D `[1, C, T]` or `length 8` for
    4D `[1, C, H, W]`, rejecting non-zero batch pads) into `(pC0, pH0, pW0, pC1, pH1, pW1)`. -/
def unpackPadTuple (is3D : Bool) (padsName : String) (padsNat : List Nat) :
    Except String (Nat × Nat × Nat × Nat × Nat × Nat) :=
  if is3D then
    match padsNat with
    | [pN0, pC0, pT0, pN1, pC1, pT1] =>
      if pN0 != 0 || pN1 != 0 then
        .error s!"lowerOnnxToCore: Pad batch pads must be 0, got [{pN0}, {pN1}]"
      else
        .ok (pC0, 0, pT0, pC1, 0, pT1)
    | _ =>
      .error s!"lowerOnnxToCore: Pad 3D pads initializer '{padsName}' must have length 6, got {padsNat.length}"
  else
    match padsNat with
    | [pN0, pC0, pH0, pW0, pN1, pC1, pH1, pW1] =>
      if pN0 != 0 || pN1 != 0 then
        .error s!"lowerOnnxToCore: Pad batch pads must be 0, got [{pN0}, {pN1}]"
      else
        .ok (pC0, pH0, pW0, pC1, pH1, pW1)
    | _ =>
      .error s!"lowerOnnxToCore: Pad 4D pads initializer '{padsName}' must have length 8, got {padsNat.length}"

/-- Resolve the optional scalar non-NaN static FP16 `constant_value` initializer for `Pad`,
    canonicalizing `-0.0 → +0.0` (defaulting to `+0.0 = 0x0000` when omitted). -/
def resolvePadFillWord (inits : List OnnxInitSpec) (constValName? : Option String) :
    Except String UInt16 :=
  match constValName? with
  | none => .ok 0x0000
  | some cvName =>
    match lookupOnnxInitSpec inits cvName with
    | none =>
      .error s!"lowerOnnxToCore: Pad constant_value '{cvName}' must be a static FP16 initializer"
    | some cvSpec =>
      if cvSpec.shape != [] && cvSpec.shape != [1] then
        .error s!"lowerOnnxToCore: Pad constant_value must be scalar ([] or [1]), got shape {cvSpec.shape}"
      else
        let raw := (f16BytesToWords cvSpec.fp16Bytes).getD 0 0x0000
        if isF16NaN raw then
          .error s!"lowerOnnxToCore: Pad constant_value '{cvName}' must not be NaN"
        else
          .ok (canonicalZeroF16 raw)

/-- Lower an ONNX constant `Pad` node (opset ≥ 11, 2 or 3 inputs `[data, pads, constant_value?]`,
    1 output) over 4D `[1, C, H, W]` or 3D `[1, C, T]` inputs into zero-task aliasing (when all
    pads are zero) or sequential `.const` + `.concat` along C/H/W (with zero-copy 3D↔4D
    `CoreOp.reshape` lift/unlift). -/
def lowerPad (opset : Int) (inits : List OnnxInitSpec) (int64Inits : OnnxInt64InitMap)
    (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if opset < 11 then
    throw s!"lowerOnnxToCore: Pad requires opset >= 11, got {opset}"
  if (nd.inputs.size != 2 && nd.inputs.size != 3) || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: Pad expects 2 or 3 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let _ ← parseOnnxPadAttrs nd.attributes.toList
  let dataName := nd.inputs[0]!
  let padsName := nd.inputs[1]!
  let constValName? : Option String :=
    if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none
  let outName := nd.outputs[0]!
  checkOutFresh "Pad" mp outName
  let (xVid, xShape) ← lookupActivation "Pad" mp dataName
  let some padsSpec := onnxInt64EnvLookup int64Inits padsName
    | throw s!"lowerOnnxToCore: Pad pads input '{padsName}' must be a static INT64 initializer"
  if padsSpec.shape.length != 1 then
    throw s!"lowerOnnxToCore: Pad pads initializer '{padsName}' must be 1D, got shape {padsSpec.shape}"
  let (is3D, c, h, w) ← resolvePadInputShape xShape
  let padsNat ← parseNonNegPadList padsSpec.values.toList
  let (pC0, pH0, pW0, pC1, pH1, pW1) ← unpackPadTuple is3D padsName padsNat
  let fillWord ← resolvePadFillWord inits constValName?
  let cOut := c + pC0 + pC1
  let hOut := h + pH0 + pH1
  let wOut := w + pW0 + pW1
  if cOut == 0 || hOut == 0 || wOut == 0 || cOut > 65535 || hOut > 65535 || wOut > 65535 then
    throw s!"lowerOnnxToCore: Pad output dims out of range [1, {cOut}, {hOut}, {wOut}]"
  if pW0 > 0 && pW0 % 32 != 0 then
    throw s!"lowerOnnxToCore: Pad W-axis left pad {pW0} must be a multiple of 32 (64-byte DMA alignment)"
  if pW1 > 0 && (pW0 + w) % 32 != 0 then
    throw s!"lowerOnnxToCore: Pad W-axis right pad start offset {pW0 + w} must be a multiple of 32 (64-byte DMA alignment)"
  if pC0 == 0 && pH0 == 0 && pW0 == 0 && pC1 == 0 && pH1 == 0 && pW1 == 0 then
    pure (nextVid, (outName, xVid, xShape, false) :: mp, [])
  else
    let baseName := if nd.name.isEmpty then outName else nd.name
    let (nv0, x4Vid, liftNds) :=
      if is3D then
        let liftNd : IRNode CoreOp := {
          name := s!"{baseName}_x4d"
          op := .reshape #[1, c, 1, w]
          inputs := #[xVid]
          outputs := #[(nextVid, { shape := #[1, c, 1, w], dtype := .fp16 })]
        }
        (nextVid + 1, nextVid, [liftNd])
      else
        (nextVid, xVid, [])
    let (nvC, cVid, cNds) :=
      emitPadAxis baseName "pad_c" 1 x4Vid [1, pC0, h, w] [1, pC1, h, w] [1, cOut, h, w]
        pC0 pC1 fillWord nv0
    let (nvH, hVid, hNds) :=
      emitPadAxis baseName "pad_h" 2 cVid [1, cOut, pH0, w] [1, cOut, pH1, w] [1, cOut, hOut, w]
        pH0 pH1 fillWord nvC
    let (nvW, wVid, wNds) :=
      emitPadAxis baseName "pad_w" 3 hVid [1, cOut, hOut, pW0] [1, cOut, hOut, pW1] [1, cOut, hOut, wOut]
        pW0 pW1 fillWord nvH
    if is3D then
      let outVid := nvW
      let unliftNd : IRNode CoreOp := {
        name := baseName
        op := .reshape #[1, cOut, wOut]
        inputs := #[wVid]
        outputs := #[(outVid, { shape := #[1, cOut, wOut], dtype := .fp16 })]
      }
      pure (nvW + 1, (outName, outVid, [1, cOut, wOut], false) :: mp,
        liftNds ++ cNds ++ hNds ++ wNds ++ [unliftNd])
    else
      pure (nvW, (outName, wVid, [1, cOut, hOut, wOut], false) :: mp,
        liftNds ++ cNds ++ hNds ++ wNds)

/-- Lower a single ONNX node into one or more CoreIR nodes, updating the symbol maps and next `ValueId`. -/
def lowerOnnxNode (opset : Int) (inits : List OnnxInitSpec) (int64Inits : OnnxInt64InitMap)
    (quantInits : OnnxQuantInitMap) (nextVid : Nat) (mp : OnnxLowerMap)
    (deqMp : OnnxDeqLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × OnnxInt64InitMap × OnnxDeqLowerMap × List (IRNode CoreOp)) := do
  if !nd.domain.isEmpty && nd.domain != "ai.onnx" then
    throw s!"lowerOnnxToCore: unsupported ONNX domain '{nd.domain}'"
  checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList
  checkOutputsDisjointFromQuant quantInits nd.outputs.toList
  checkOutputsDisjointFromDeqLower deqMp nd.outputs.toList
  match nd.opType with
  | "Cast" =>
    lowerCastQuantToInt64 opset int64Inits quantInits nextVid mp deqMp nd
  | "Gather" =>
    lowerGatherPal inits int64Inits quantInits nextVid mp deqMp nd
  | "DequantizeLinear" =>
    let (nv', mp', deqMp', coreNds) ←
      lowerDequantizeLinear opset inits quantInits nextVid mp deqMp nd
    pure (nv', mp', int64Inits, deqMp', coreNds)
  | "Conv" =>
    if nd.inputs.size >= 2 && (lookupDeqLowerMap deqMp nd.inputs[1]!).isSome then do
      let (nv', mp', coreNds) ← lowerConvQuant inits nextVid mp deqMp nd
      pure (nv', mp', int64Inits, deqMp, coreNds)
    else if nd.inputs.size >= 1 &&
        (match lookupLowerMap mp nd.inputs[0]! with | some (_, sh, false) => sh.length == 3 | _ => false) then do
      let (nv', mp', coreNds) ← lowerConv1D inits nextVid mp nd
      pure (nv', mp', int64Inits, deqMp, coreNds)
    else do
      let (nv', mp', coreNds) ← lowerConv nextVid mp nd
      pure (nv', mp', int64Inits, deqMp, coreNds)
  | "Gemm" =>
    if nd.inputs.size >= 2 && (lookupDeqLowerMap deqMp nd.inputs[1]!).isSome then do
      let (nv', mp', coreNds) ← lowerGemmQuant inits nextVid mp deqMp nd
      pure (nv', mp', int64Inits, deqMp, coreNds)
    else do
      let (nv', mp', coreNds) ← lowerGemm inits nextVid mp nd
      pure (nv', mp', int64Inits, deqMp, coreNds)
  | "Split" =>
    let (nv', mp', coreNds) ← lowerSplit opset int64Inits quantInits nextVid mp deqMp nd
    pure (nv', mp', int64Inits, deqMp, coreNds)
  | _ => do
    let (nv', mp', coreNds) ←
      match nd.opType with
      | "Relu" => lowerRelu nextVid mp nd
      | "Clip" => lowerClip inits nextVid mp nd
      | "Sigmoid" => lowerSigmoid nextVid mp nd
      | "Tanh" => lowerTanh opset nextVid mp nd
      | "HardSigmoid" => lowerHardSigmoid nextVid mp nd
      | "HardSwish" => lowerHardSwish nextVid mp nd
      | "Gelu" => lowerGelu opset nextVid mp nd
      | "Reciprocal" => lowerReciprocal nextVid mp nd
      | "Sqrt" => lowerSqrt nextVid mp nd
      | "Neg" => lowerNeg opset nextVid mp nd
      | "Sub" => lowerSub inits nextVid mp nd
      | "Add" => lowerAdd inits nextVid mp nd
      | "Mul" => lowerMul inits nextVid mp nd
      | "Div" => lowerDiv inits nextVid mp nd
      | "GlobalAveragePool" => lowerGlobalAveragePool nextVid mp nd
      | "ReduceMean" => lowerReduceMean opset int64Inits nextVid mp nd
      | "Softmax" => lowerSoftmax opset nextVid mp nd
      | "LayerNormalization" => lowerLayerNorm opset inits nextVid mp nd
      | "RMSNormalization" => lowerRmsNorm opset inits nextVid mp nd
      | "GroupNormalization" => lowerGroupNorm opset inits nextVid mp nd
      | "BatchNormalization" => lowerBatchNorm opset inits nextVid mp nd
      | "MaxPool" => lowerPool .max nextVid mp nd
      | "AveragePool" => lowerPool .avg nextVid mp nd
      | "Flatten" => lowerFlatten nextVid mp nd
      | "Concat" => lowerConcat inits nextVid mp nd
      | "Reshape" => lowerReshape opset int64Inits nextVid mp nd
      | "Transpose" => lowerTranspose nextVid mp nd
      | "Slice" => lowerSlice opset int64Inits nextVid mp nd
      | "Unsqueeze" => lowerUnsqueeze opset int64Inits nextVid mp nd
      | "Squeeze" => lowerSqueeze opset int64Inits nextVid mp nd
      | "Pad" => lowerPad opset inits int64Inits nextVid mp nd
      | "MatMul" => lowerMatMul inits nextVid mp nd
      | other => throw s!"lowerOnnxToCore: unsupported ONNX op '{other}'"
    pure (nv', mp', int64Inits, deqMp, coreNds)

/-- Lower a topological list of ONNX nodes into CoreIR nodes. -/
def lowerOnnxNodes (opset : Int) (inits : List OnnxInitSpec) (int64Inits : OnnxInt64InitMap)
    (quantInits : OnnxQuantInitMap) (nextVid : Nat) (mp : OnnxLowerMap)
    (deqMp : OnnxDeqLowerMap) (nodes : List OnnxNode) (acc : List (IRNode CoreOp)) :
    Except String (Nat × OnnxLowerMap × OnnxInt64InitMap × OnnxDeqLowerMap × List (IRNode CoreOp)) :=
  match nodes with
  | [] => .ok (nextVid, mp, int64Inits, deqMp, acc.reverse)
  | nd :: rest => do
    let (nextVid', mp', int64Inits', deqMp', coreNds) ←
      lowerOnnxNode opset inits int64Inits quantInits nextVid mp deqMp nd
    lowerOnnxNodes opset inits int64Inits' quantInits nextVid' mp' deqMp' rest (coreNds.reverse ++ acc)

-- ============================================================================
-- Extended ONNX Lowering: Static/Shape Ops, Constant Folding, New Runtime Ops,
-- and Rank-5 Symbolic View Chain Collapsing
-- ============================================================================

/-- Compile-time static FP16 constant tensor stored as raw IEEE-754 binary16 words
    (zero `Float`, arbitrary rank, zero emitted CoreIR nodes until lazily materialized). -/
structure OnnxStaticFp16Entry where
  name : String
  shape : List Nat
  words : Array UInt16
  wordsSize : words.size = shapeProd shape
  deriving Repr, BEq

/-- Association-list map from ONNX tensor name to compile-time static FP16 constant entry. -/
abbrev OnnxStaticFp16Map := List (String × OnnxStaticFp16Entry)

/-- Look up a compile-time static FP16 constant by name. -/
def lookupStaticFp16 : OnnxStaticFp16Map → String → Option OnnxStaticFp16Entry
  | [], _ => none
  | (k, v) :: rest, name => if k == name then some v else lookupStaticFp16 rest name

/-- Convert a compile-time static FP16 constant entry into a `TensorVal UInt16`. -/
def OnnxStaticFp16Entry.toTensorVal (e : OnnxStaticFp16Entry) : TensorVal UInt16 :=
  { shape := e.shape, data := fun idx => e.words.getD idx.val 0x0000 }

/-- Deferred rank-5 symbolic pure-view intermediate referencing a rank `≤ 4` CoreIR SSA value,
    collapsed back to 4D CoreIR ops on `Gather` / `Split+Squeeze` / `Slice+Squeeze` / `Reshape`
    with zero extra copies when 32-aligned. -/
inductive OnnxSymView where
  /-- 5D packed reshape `[1, s, k, h, dh]` of a `[1, s, k*h*dh]` or `[1, 1, s, k*h*dh]` tensor. -/
  | packedReshape (baseVid : ValueId) (baseShape : List Nat) (s k h dh : Nat)
  /-- Permuted 5D packed view:
      - `batchFirst = false, swapSH = true`  → `[k, 1, h, s, dh]` (perm `[2, 0, 3, 1, 4]`)
      - `batchFirst = false, swapSH = false` → `[k, 1, s, h, dh]` (perm `[2, 0, 1, 3, 4]`)
      - `batchFirst = true,  swapSH = true`  → `[1, k, h, s, dh]` (perm `[0, 2, 3, 1, 4]`)
      - `batchFirst = true,  swapSH = false` → `[1, k, s, h, dh]` (perm `[0, 2, 1, 3, 4]`) -/
  | packedPermuted (baseVid : ValueId) (baseShape : List Nat) (s k h dh : Nat)
      (batchFirst : Bool) (swapSH : Bool)
  /-- Single selected slice `idx < k` of `packedPermuted` with shape `[1, 1, h, s, dh]`
      (`swapSH = true`) or `[1, 1, s, h, dh]` (`swapSH = false`). -/
  | packedSliced (baseVid : ValueId) (baseShape : List Nat) (s k h dh idx : Nat)
      (swapSH : Bool)
  /-- Pure flat-order reshape/unsqueeze view of `baseVid` (`baseShape`) into `symShape`. -/
  | flatView (baseVid : ValueId) (baseShape : List Nat) (symShape : List Nat)
  deriving Repr, BEq

/-- Association-list map from ONNX tensor name to deferred symbolic view. -/
abbrev OnnxSymViewMap := List (String × OnnxSymView)

/-- Look up a deferred symbolic view by name. -/
def lookupSymView : OnnxSymViewMap → String → Option OnnxSymView
  | [], _ => none
  | (k, v) :: rest, name => if k == name then some v else lookupSymView rest name

/-- Logical shape of a deferred symbolic view. -/
def OnnxSymView.shape : OnnxSymView → List Nat
  | .packedReshape _ _ s k h dh => [1, s, k, h, dh]
  | .packedPermuted _ _ s k h dh false true => [k, 1, h, s, dh]
  | .packedPermuted _ _ s k h dh false false => [k, 1, s, h, dh]
  | .packedPermuted _ _ s k h dh true true => [1, k, h, s, dh]
  | .packedPermuted _ _ s k h dh true false => [1, k, s, h, dh]
  | .packedSliced _ _ s _ h dh _ true => [1, 1, h, s, dh]
  | .packedSliced _ _ s _ h dh _ false => [1, 1, s, h, dh]
  | .flatView _ _ symSh => symSh

/-- Unified state threaded through extended ONNX → CoreIR lowering, mirroring `OnnxEvalState`
    step-for-step with pure compile-time static FP16 constants and deferred rank-5 symbolic views. -/
structure LowerState where
  fp16Inits : List OnnxInitSpec
  constSpecs : List OnnxInitSpec
  quantInits : OnnxQuantInitMap
  int64Inits : OnnxInt64InitMap
  f32Inits : OnnxF32InitMap
  deqMp : OnnxDeqLowerMap
  nextVid : Nat
  mp : OnnxLowerMap
  staticFp16 : OnnxStaticFp16Map
  symViews : OnnxSymViewMap

/-- Return `true` iff `name` is already bound in any namespace of `st`. -/
def isNameBoundInLowerState (st : LowerState) (name : String) : Bool :=
  (lookupLowerMap st.mp name).isSome ||
  (lookupStaticFp16 st.staticFp16 name).isSome ||
  (lookupSymView st.symViews name).isSome ||
  (onnxInt64EnvLookup st.int64Inits name).isSome ||
  (onnxQuantInitLookup st.quantInits name).isSome ||
  (onnxF32EnvLookup st.f32Inits name).isSome ||
  (lookupDeqLowerMap st.deqMp name).isSome

/-- Verify every output name in `outs` is non-empty, pairwise distinct, and fresh in `st`. -/
def checkOutputsFreshInLowerState (st : LowerState) (seen : List String) :
    List String → Except String Unit
  | [] => .ok ()
  | name :: rest =>
    if name.isEmpty then
      .error "lowerOnnxToCore: output name is empty"
    else if seen.contains name || isNameBoundInLowerState st name then
      .error s!"lowerOnnxToCore: duplicate SSA tensor name '{name}'"
    else
      checkOutputsFreshInLowerState st (name :: seen) rest

/-- Look up the static logical shape of `name` in whichever namespace of `st` holds it. -/
def lookupShapeInLowerState (st : LowerState) (name : String) : Option (List Nat) :=
  match lookupLowerMap st.mp name with
  | some (_, sh, _) => some sh
  | none =>
    match lookupStaticFp16 st.staticFp16 name with
    | some e => some e.shape
    | none =>
      match lookupSymView st.symViews name with
      | some sv => some sv.shape
      | none =>
        match onnxInt64EnvLookup st.int64Inits name with
        | some s => some s.shape
        | none =>
          match onnxQuantInitLookup st.quantInits name with
          | some q => some q.shape
          | none =>
            match onnxF32EnvLookup st.f32Inits name with
            | some f => some f.shape
            | none =>
              match lookupDeqLowerMap st.deqMp name with
              | some d => some d.shape
              | none => none

/-- Look up `name` as a static FP16 `TensorVal UInt16` (from `staticFp16` or a const entry in `mp`). -/
def lookupStaticFp16TensorVal? (st : LowerState) (name : String) : Option (TensorVal UInt16) :=
  match lookupStaticFp16 st.staticFp16 name with
  | some e => some e.toTensorVal
  | none =>
    match lookupLowerMap st.mp name with
    | some (_, _, true) =>
      match lookupOnnxInitSpec (st.constSpecs ++ st.fp16Inits) name with
      | some spec =>
        let words := f16BytesToWords spec.fp16Bytes
        some { shape := spec.shape, data := fun idx => words.getD idx.val 0x0000 }
      | none => none
    | _ => none

/-- Lazily materialize a pure compile-time `staticFp16` entry (rank `≤ 4`, positive dims) into
    a single `CoreOp.const (.fp16 bytes)` node in `st.mp` and `st.constSpecs`. No-op if `name`
    is already in `st.mp` or not a rank `≤ 4` static FP16 constant. -/
def materializeStaticToMp (st : LowerState) (name : String) :
    LowerState × List (IRNode CoreOp) :=
  match lookupLowerMap st.mp name with
  | some _ => (st, [])
  | none =>
    match lookupStaticFp16 st.staticFp16 name with
    | some e =>
      if e.shape.length <= 4 then
        if hPos : e.shape.all (· > 0) = true then
          let bytes := f16WordsToBytes e.words
          if hSz : bytes.size = 2 * shapeProd e.shape then
            let vid := st.nextVid
            let constNd : IRNode CoreOp := {
              name := s!"init_{name}"
              op := .const (.fp16 bytes)
              inputs := #[]
              outputs := #[(vid, { shape := e.shape.toArray, dtype := .fp16 })]
            }
            let spec : OnnxInitSpec := {
              name := name
              shape := e.shape
              fp16Bytes := bytes
              posDims := hPos
              bytesSize := hSz
            }
            let st' : LowerState := {
              st with
              constSpecs := spec :: st.constSpecs
              nextVid := vid + 1
              mp := (name, vid, e.shape, true) :: st.mp
            }
            (st', [constNd])
          else (st, [])
        else (st, [])
      else (st, [])
    | none => (st, [])

/-- Lazily materialize every static FP16 constant in `names` into `st.mp`. -/
def materializeStaticListToMp (st : LowerState) :
    List String → LowerState × List (IRNode CoreOp)
  | [] => (st, [])
  | nm :: rest =>
    let (st1, nds1) := materializeStaticToMp st nm
    let (st2, nds2) := materializeStaticListToMp st1 rest
    (st2, nds1 ++ nds2)

/-- Build a minimal `OnnxEvalState` sharing the static metadata tables of `st` (with custom `env`). -/
def LowerState.toEvalState (st : LowerState) (env : OnnxValEnv := []) : OnnxEvalState :=
  {
    fp16Inits := st.fp16Inits
    quantInits := st.quantInits
    int64Inits := st.int64Inits
    f32Inits := st.f32Inits
    deqEnv := []
    env := env
  }

/-- Lower ONNX `Constant` (zero emitted CoreIR nodes). -/
def lowerConstant (opset : Int) (st : LowerState) (nd : OnnxNode) : Except String LowerState := do
  if !nd.inputs.isEmpty || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: Constant expects 0 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if nd.attributes.size != 1 then
    throw s!"lowerOnnxToCore: Constant expects exactly 1 attribute, got {nd.attributes.size}"
  let outName := nd.outputs[0]!
  let a := nd.attributes[0]!
  match a.name with
  | "value" =>
    if opset < 9 then
      throw s!"lowerOnnxToCore: Constant 'value' requires opset >= 9, got {opset}"
    if a.attrType != 0 && a.attrType != 4 then
      throw "lowerOnnxToCore: Constant 'value' must have TENSOR type"
    let some t := a.t
      | throw "lowerOnnxToCore: Constant 'value' attribute is missing tensor payload"
    let tNamed : OnnxTensor := { t with name := outName }
    if t.dataType == onnxFloat16 then
      let spec ← parseOnnxInitSpec tNamed
      let words := f16BytesToWords spec.fp16Bytes
      if hSz : words.size = shapeProd spec.shape then
        let entry : OnnxStaticFp16Entry := {
          name := outName, shape := spec.shape, words := words, wordsSize := hSz
        }
        pure { st with
          fp16Inits := spec :: st.fp16Inits
          staticFp16 := (outName, entry) :: st.staticFp16 }
      else
        throw s!"lowerOnnxToCore: Constant FP16 word count mismatch for '{outName}'"
    else if t.dataType == onnxInt64 then
      let spec ← parseOnnxInt64InitSpec tNamed
      pure { st with int64Inits := (outName, spec) :: st.int64Inits }
    else if t.dataType == onnxFloat32 then
      let spec ← parseOnnxF32InitSpec tNamed
      pure { st with f32Inits := (outName, spec) :: st.f32Inits }
    else if isOnnxQuantDataType t.dataType then
      let spec ← parseOnnxQuantInitSpec tNamed
      pure { st with quantInits := (outName, spec) :: st.quantInits }
    else
      throw s!"lowerOnnxToCore: Constant 'value' has unsupported data_type {t.dataType}"
  | "value_int" | "value_ints" | "value_float" | "value_floats" =>
    let stE ← evalOnnxConstant opset (st.toEvalState []) nd
    pure { st with int64Inits := stE.int64Inits, f32Inits := stE.f32Inits }
  | other =>
    throw s!"lowerOnnxToCore: Constant unsupported attribute '{other}'"

/-- Lower ONNX `Shape` (opset ≥ 1, opset ≥ 15 `start`/`end`, zero emitted CoreIR nodes). -/
def lowerShape (opset : Int) (st : LowerState) (nd : OnnxNode) : Except String LowerState := do
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: Shape expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let attrs ← parseOnnxShapeAttrsAux opset {} nd.attributes.toList
  let inName := nd.inputs[0]!
  let outName := nd.outputs[0]!
  let some inShape := lookupShapeInLowerState st inName
    | throw s!"lowerOnnxToCore: unknown Shape input tensor '{inName}'"
  let r : Int := (inShape.length : Int)
  let sRaw := attrs.start?.getD 0
  let sNorm := if sRaw < 0 then sRaw + r else sRaw
  let startIdx := (clampSliceBound sNorm r).toNat
  let eRaw := attrs.end?.getD r
  let eNorm := if eRaw < 0 then eRaw + r else eRaw
  let endIdx := (clampSliceBound eNorm r).toNat
  let sliced : List Nat :=
    if endIdx <= startIdx then []
    else (inShape.drop startIdx).take (endIdx - startIdx)
  let vals : Array Int := (sliced.map Int.ofNat).toArray
  let spec : OnnxInt64InitSpec := {
    name := outName
    shape := [vals.size]
    values := vals
    valuesSize := by simp [shapeProd]
  }
  pure { st with int64Inits := (outName, spec) :: st.int64Inits }

/-- Helper to copy FP16 init/const metadata when aliasing `inName` to `outName`. -/
def aliasFp16Metadata (st : LowerState) (inName outName : String) :
    List OnnxInitSpec × List OnnxInitSpec × OnnxStaticFp16Map :=
  let fp16Inits' :=
    match onnxFp16InitLookup st.fp16Inits inName with
    | some sp => { sp with name := outName } :: st.fp16Inits
    | none => st.fp16Inits
  let constSpecs' :=
    match lookupOnnxInitSpec st.constSpecs inName with
    | some sp => { sp with name := outName } :: st.constSpecs
    | none => st.constSpecs
  let staticFp16' :=
    match lookupStaticFp16 st.staticFp16 inName with
    | some e => (outName, { e with name := outName }) :: st.staticFp16
    | none => st.staticFp16
  (fp16Inits', constSpecs', staticFp16')

/-- Lower ONNX `Identity` across all namespaces (zero emitted CoreIR nodes). -/
def lowerIdentity (st : LowerState) (nd : OnnxNode) : Except String LowerState := do
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: Identity expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"lowerOnnxToCore: Identity expects 0 attributes, got {nd.attributes.size}"
  let inName := nd.inputs[0]!
  let outName := nd.outputs[0]!
  if let some (vid, sh, isC) := lookupLowerMap st.mp inName then
    let (fp16Inits', constSpecs', staticFp16') := aliasFp16Metadata st inName outName
    pure { st with
      fp16Inits := fp16Inits'
      constSpecs := constSpecs'
      staticFp16 := staticFp16'
      mp := (outName, vid, sh, isC) :: st.mp }
  else if let some e := lookupStaticFp16 st.staticFp16 inName then
    let (fp16Inits', constSpecs', _) := aliasFp16Metadata st inName outName
    pure { st with
      fp16Inits := fp16Inits'
      constSpecs := constSpecs'
      staticFp16 := (outName, { e with name := outName }) :: st.staticFp16 }
  else if let some sv := lookupSymView st.symViews inName then
    pure { st with symViews := (outName, sv) :: st.symViews }
  else if let some s := onnxInt64EnvLookup st.int64Inits inName then
    pure { st with int64Inits := (outName, { s with name := outName }) :: st.int64Inits }
  else if let some q := onnxQuantInitLookup st.quantInits inName then
    pure { st with quantInits := (outName, { q with name := outName }) :: st.quantInits }
  else if let some f := onnxF32EnvLookup st.f32Inits inName then
    pure { st with f32Inits := (outName, { f with name := outName }) :: st.f32Inits }
  else if let some d := lookupDeqLowerMap st.deqMp inName then
    pure { st with deqMp := (outName, d) :: st.deqMp }
  else
    throw s!"lowerOnnxToCore: unknown Identity input tensor '{inName}'"

/-- Lower extended ONNX `Cast` (`UINT8`/`UINT4 → INT64`, `INT64 → INT64`, `FP16 → FP16`,
    and zero-`Float` `FLOAT32 → FP16` via `f32BitsToF16`, zero emitted CoreIR nodes). -/
def lowerCastExtended (opset : Int) (st : LowerState) (nd : OnnxNode) : Except String LowerState := do
  if opset < 6 then
    throw s!"lowerOnnxToCore: Cast requires opset >= 6, got {opset}"
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: Cast expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let toType ← parseOnnxCastTargetAttrAux opset none false nd.attributes.toList
  let inName := nd.inputs[0]!
  let outName := nd.outputs[0]!
  if toType == (onnxInt64 : Int) then
    if (onnxQuantInitLookup st.quantInits inName).isSome then
      let (_, _, int64Inits', _, _) ←
        lowerCastQuantToInt64 opset st.int64Inits st.quantInits st.nextVid st.mp st.deqMp nd
      pure { st with int64Inits := int64Inits' }
    else if let some s := onnxInt64EnvLookup st.int64Inits inName then
      pure { st with int64Inits := (outName, { s with name := outName }) :: st.int64Inits }
    else
      throw s!"lowerOnnxToCore: Cast to INT64 expects UINT8, UINT4, or INT64 input '{inName}'"
  else if toType == (onnxFloat16 : Int) then
    if let some (vid, sh, isC) := lookupLowerMap st.mp inName then
      let (fp16Inits', constSpecs', staticFp16') := aliasFp16Metadata st inName outName
      pure { st with
        fp16Inits := fp16Inits'
        constSpecs := constSpecs'
        staticFp16 := staticFp16'
        mp := (outName, vid, sh, isC) :: st.mp }
    else if let some e := lookupStaticFp16 st.staticFp16 inName then
      let (fp16Inits', constSpecs', _) := aliasFp16Metadata st inName outName
      pure { st with
        fp16Inits := fp16Inits'
        constSpecs := constSpecs'
        staticFp16 := (outName, { e with name := outName }) :: st.staticFp16 }
    else if let some sv := lookupSymView st.symViews inName then
      pure { st with symViews := (outName, sv) :: st.symViews }
    else if let some fSpec := onnxF32EnvLookup st.f32Inits inName then
      if !fSpec.shape.all (· > 0) then
        throw s!"lowerOnnxToCore: Cast FLOAT32->FLOAT16 requires positive dims, got {fSpec.shape}"
      let words := fSpec.bits.map f32BitsToF16
      let fp16Inits' := maybeRegisterFp16Init outName fSpec.shape words st.fp16Inits
      let entry : OnnxStaticFp16Entry := {
        name := outName
        shape := fSpec.shape
        words := words
        wordsSize := by simp [words, fSpec.bitsSize]
      }
      pure { st with
        fp16Inits := fp16Inits'
        staticFp16 := (outName, entry) :: st.staticFp16 }
    else
      throw s!"lowerOnnxToCore: Cast to FLOAT16 expects FLOAT32 or FLOAT16 input '{inName}'"
  else
    throw s!"lowerOnnxToCore: Cast unsupported target dtype to={toType}"

/-- Lower ONNX `ConstantOfShape` (`INT64`, `FLOAT32`, and `FLOAT16` fills, zero emitted CoreIR nodes). -/
def lowerConstantOfShape (opset : Int) (st : LowerState) (nd : OnnxNode) : Except String LowerState := do
  if opset < 9 then
    throw s!"lowerOnnxToCore: ConstantOfShape requires opset >= 9, got {opset}"
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: ConstantOfShape expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let valAttr? ← parseOnnxConstOfShapeAttrAux none nd.attributes.toList
  let shapeName := nd.inputs[0]!
  let outName := nd.outputs[0]!
  let some shapeSpec := onnxInt64EnvLookup st.int64Inits shapeName
    | throw s!"lowerOnnxToCore: ConstantOfShape input '{shapeName}' must be a static INT64 tensor"
  if shapeSpec.shape.length != 1 then
    throw s!"lowerOnnxToCore: ConstantOfShape input '{shapeName}' must be 1D, got shape {shapeSpec.shape}"
  let outShape ←
    match parseNonNegInitDims shapeSpec.values.toList with
    | .ok s => pure s
    | .error e => throw s!"lowerOnnxToCore: ConstantOfShape invalid target shape: {e}"
  let nOut := shapeProd outShape
  match valAttr? with
  | some t =>
    if t.dataType == onnxFloat16 then
      if !outShape.all (· > 0) then
        throw s!"lowerOnnxToCore: ConstantOfShape FP16 fill requires positive dims, got {outShape}"
      if nOut > maxStaticMaterializedElems then
        throw s!"lowerOnnxToCore: ConstantOfShape FP16 output size {nOut} exceeds maxStaticMaterializedElems ({maxStaticMaterializedElems})"
      let vSpec ← parseOnnxInitSpec { t with name := outName }
      if shapeProd vSpec.shape != 1 then
        throw s!"lowerOnnxToCore: ConstantOfShape FP16 'value' must have 1 element, got shape {vSpec.shape}"
      let fillWord := (f16BytesToWords vSpec.fp16Bytes).getD 0 0x0000
      let words := Array.replicate nOut fillWord
      let fp16Inits' :=
        if outShape.length <= 4 then
          maybeRegisterFp16Init outName outShape words st.fp16Inits
        else
          st.fp16Inits
      let entry : OnnxStaticFp16Entry := {
        name := outName
        shape := outShape
        words := words
        wordsSize := by simp [words, nOut]
      }
      pure { st with
        fp16Inits := fp16Inits'
        staticFp16 := (outName, entry) :: st.staticFp16 }
    else
      let stE ← evalOnnxConstantOfShape opset (st.toEvalState []) nd
      pure { st with int64Inits := stE.int64Inits, f32Inits := stE.f32Inits }
  | none =>
    let stE ← evalOnnxConstantOfShape opset (st.toEvalState []) nd
    pure { st with int64Inits := stE.int64Inits, f32Inits := stE.f32Inits }

/-- Return the list of FP16-value input names for a compile-time FP16-foldable op, or `none` if
    `nd` is not eligible for compile-time FP16 constant folding. -/
def foldableFp16InputNames? (st : LowerState) (nd : OnnxNode) : Option (List String) :=
  if nd.outputs.size != 1 then none
  else
    match nd.opType with
    | "Transpose" | "Sqrt" | "Reciprocal" | "Neg" | "Relu" | "Sigmoid" | "Tanh" | "Gelu" | "Erf" =>
      if nd.inputs.size == 1 then some [nd.inputs[0]!] else none
    | "Reshape" | "Expand" | "Unsqueeze" | "Squeeze" =>
      if nd.inputs.size >= 1 then some [nd.inputs[0]!] else none
    | "Slice" =>
      if nd.inputs.size >= 3 then some [nd.inputs[0]!] else none
    | "Gather" =>
      if nd.inputs.size == 2 then
        match onnxInt64EnvLookup st.int64Inits nd.inputs[1]! with
        | some idxSpec => if idxSpec.shape.length <= 1 then some [nd.inputs[0]!] else none
        | none => none
      else none
    | "Add" | "Sub" | "Mul" | "Div" | "Pow" =>
      if nd.inputs.size == 2 then some [nd.inputs[0]!, nd.inputs[1]!] else none
    | "Clip" =>
      if nd.inputs.size == 3 then some [nd.inputs[0]!, nd.inputs[1]!, nd.inputs[2]!] else none
    | "Concat" =>
      if !nd.inputs.isEmpty then some nd.inputs.toList else none
    | _ => none

/-- Collect static FP16 `TensorVal UInt16` bindings for every name in `names`, returning `none` if
    any input is not a compile-time static FP16 constant. -/
def collectStaticFp16Env (st : LowerState) : List String → Option OnnxValEnv
  | [] => some []
  | nm :: rest =>
    match lookupStaticFp16TensorVal? st nm, collectStaticFp16Env st rest with
    | some tv, some tail => some ((nm, tv) :: tail)
    | _, _ => none

/-- Attempt zero-`Float` compile-time FP16 constant folding for a node whose FP16 inputs are ALL
    static constants, using the exact `evalOnnxNodeExtended` spec evaluator bounded by
    `maxStaticMaterializedElems`. Emits zero CoreIR nodes on success. -/
def tryFoldFp16Const (opset : Int) (st : LowerState) (nd : OnnxNode) : Option LowerState :=
  match foldableFp16InputNames? st nd with
  | none => none
  | some fp16Inputs =>
    match collectStaticFp16Env st fp16Inputs with
    | none => none
    | some localEnv =>
      let stLocal := st.toEvalState localEnv
      match evalOnnxNodeExtended opset stLocal nd with
      | .ok stLocal' =>
        let outName := nd.outputs[0]!
        match onnxValEnvLookup stLocal'.env outName with
        | some y =>
          let nOut := shapeProd y.shape
          if nOut <= maxStaticMaterializedElems then
            let words : Array UInt16 := Array.ofFn (n := nOut) fun idx => y.data idx
            let entry : OnnxStaticFp16Entry := {
              name := outName
              shape := y.shape
              words := words
              wordsSize := Array.size_ofFn
            }
            some { st with staticFp16 := (outName, entry) :: st.staticFp16 }
          else
            none
        | none => none
      | .error _ => none

/-- Lower ONNX `Erf` (opset ≥ 9) into a single CoreIR `.lut (.lut .erf)` node. -/
def lowerErf (opset : Int) (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if opset < 9 then
    throw s!"lowerOnnxToCore: Erf requires opset >= 9, got {opset}"
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: Erf expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"lowerOnnxToCore: Erf expects 0 attributes, got {nd.attributes.size}"
  lowerUnshiftedLutOp "Erf" .erf nextVid mp nd

/-- Lower ONNX `Pow` (opset ≥ 7) for static scalar/1-element FP16 exponents
    `Y ∈ {2.0, 1.0, 0.5, -0.5, -1.0, 3.0}`. -/
def lowerPow (opset : Int) (st : LowerState) (nd : OnnxNode) :
    Except String (LowerState × List (IRNode CoreOp)) := do
  if opset < 7 then
    throw s!"lowerOnnxToCore: Pow requires opset >= 7, got {opset}"
  if nd.inputs.size != 2 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: Pow expects 2 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"lowerOnnxToCore: Pow expects 0 attributes, got {nd.attributes.size}"
  let xName := nd.inputs[0]!
  let yName := nd.inputs[1]!
  let outName := nd.outputs[0]!
  let (xVid, xShape) ← lookupActivation "Pow" st.mp xName
  let some expTv := lookupStaticFp16TensorVal? st yName
    | throw s!"lowerOnnxToCore: Pow exponent '{yName}' must be a static FP16 constant"
  if hProd : shapeProd expTv.shape = 1 then
    if onnxBroadcastShape? xShape expTv.shape != some xShape then
      throw s!"lowerOnnxToCore: Pow exponent shape {expTv.shape} does not broadcast onto {xShape}"
    let expWord := expTv.data ⟨0, by rw [hProd]; exact Nat.zero_lt_one⟩
    let baseName := if nd.name.isEmpty then outName else nd.name
    if expWord == 0x3c00 then
      pure ({ st with mp := (outName, xVid, xShape, false) :: st.mp }, [])
    else
      let coreSh ← validateCoreLutShape "Pow" xShape
      if expWord == 0x4000 then
        let outVid := st.nextVid
        let sqNd : IRNode CoreOp := {
          name := baseName
          op := .elemUnary .square
          inputs := #[xVid]
          outputs := #[(outVid, { shape := coreSh.toArray, dtype := .fp16 })]
        }
        pure ({ st with nextVid := outVid + 1, mp := (outName, outVid, xShape, false) :: st.mp }, [sqNd])
      else if expWord == 0x3800 then
        checkUnshiftedGeneralLut "Pow" .sqrt
        let outVid := st.nextVid
        let lutNd : IRNode CoreOp := {
          name := baseName
          op := .lut (.lut .sqrt)
          inputs := #[xVid]
          outputs := #[(outVid, { shape := coreSh.toArray, dtype := .fp16 })]
        }
        pure ({ st with nextVid := outVid + 1, mp := (outName, outVid, xShape, false) :: st.mp }, [lutNd])
      else if expWord == 0xb800 then
        checkUnshiftedGeneralLut "Pow" (.rsqrt 0.0)
        let outVid := st.nextVid
        let lutNd : IRNode CoreOp := {
          name := baseName
          op := .lut (.lut (.rsqrt 0.0))
          inputs := #[xVid]
          outputs := #[(outVid, { shape := coreSh.toArray, dtype := .fp16 })]
        }
        pure ({ st with nextVid := outVid + 1, mp := (outName, outVid, xShape, false) :: st.mp }, [lutNd])
      else if expWord == 0xbc00 then
        checkUnshiftedGeneralLut "Pow" .inverse
        let outVid := st.nextVid
        let lutNd : IRNode CoreOp := {
          name := baseName
          op := .lut (.lut .inverse)
          inputs := #[xVid]
          outputs := #[(outVid, { shape := coreSh.toArray, dtype := .fp16 })]
        }
        pure ({ st with nextVid := outVid + 1, mp := (outName, outVid, xShape, false) :: st.mp }, [lutNd])
      else if expWord == 0x4200 then
        let sqVid := st.nextVid
        let outVid := st.nextVid + 1
        let sqNd : IRNode CoreOp := {
          name := s!"{baseName}_sq"
          op := .elemUnary .square
          inputs := #[xVid]
          outputs := #[(sqVid, { shape := coreSh.toArray, dtype := .fp16 })]
        }
        let mulNd : IRNode CoreOp := {
          name := baseName
          op := .elemBinary .mul
          inputs := #[sqVid, xVid]
          outputs := #[(outVid, { shape := coreSh.toArray, dtype := .fp16 })]
        }
        pure ({ st with nextVid := outVid + 1, mp := (outName, outVid, xShape, false) :: st.mp }, [sqNd, mulNd])
      else
        throw s!"lowerOnnxToCore: Pow unsupported FP16 exponent word {expWord}"
  else
    throw s!"lowerOnnxToCore: Pow exponent '{yName}' must be scalar or 1-element, got {expTv.shape}"

/-- Expand a 4D `[1, c0, h0, w0]` CoreIR tensor into `[1, c1, h1, w1]` (where each `d0 == d1` or
    `d0 == 1 && d1 > 1`) via legal CoreIR `.concat` / `emitChunkedTransposeHW` stages. -/
def emitExpand4D (baseName : String) (inVid : ValueId) (c0 h0 w0 c1 h1 w1 nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  -- Step 1: expand W (`w0 = 1 -> w1 > 1`) via H-axis concat + chunked transpose
  let (nv1, v1, nds1) :=
    if w0 == w1 then
      (nextVid, inVid, [])
    else if h0 == 1 then
      let catVid := nextVid
      let catNd : IRNode CoreOp := {
        name := s!"{baseName}_ewcat"
        op := .concat 2
        inputs := Array.replicate w1 inVid
        outputs := #[(catVid, { shape := #[1, c0, w1, 1], dtype := .fp16 })]
      }
      let (nvT, vT, trNds) := emitChunkedTransposeHW s!"{baseName}_ewtr" catVid c0 w1 1 (nextVid + 1)
      (nvT, vT, catNd :: trNds)
    else
      let (nvT1, vT1, tr1Nds) := emitChunkedTransposeHW s!"{baseName}_ewt1" inVid c0 h0 1 nextVid
      let catVid := nvT1
      let catNd : IRNode CoreOp := {
        name := s!"{baseName}_ewcat"
        op := .concat 2
        inputs := Array.replicate w1 vT1
        outputs := #[(catVid, { shape := #[1, c0, w1, h0], dtype := .fp16 })]
      }
      let (nvT2, vT2, tr2Nds) := emitChunkedTransposeHW s!"{baseName}_ewt2" catVid c0 w1 h0 (nvT1 + 1)
      (nvT2, vT2, tr1Nds ++ [catNd] ++ tr2Nds)
  -- Step 2: expand H (`h0 = 1 -> h1 > 1`) via `.concat 2`
  let (nv2, v2, nds2) :=
    if h0 == h1 then
      (nv1, v1, [])
    else
      let catVid := nv1
      let catNd : IRNode CoreOp := {
        name := s!"{baseName}_ehcat"
        op := .concat 2
        inputs := Array.replicate h1 v1
        outputs := #[(catVid, { shape := #[1, c0, h1, w1], dtype := .fp16 })]
      }
      (nv1 + 1, catVid, [catNd])
  -- Step 3: expand C (`c0 = 1 -> c1 > 1`) via `.concat 1`
  let (nv3, v3, nds3) :=
    if c0 == c1 then
      (nv2, v2, [])
    else
      let catVid := nv2
      let catNd : IRNode CoreOp := {
        name := s!"{baseName}_eccat"
        op := .concat 1
        inputs := Array.replicate c1 v2
        outputs := #[(catVid, { shape := #[1, c1, h1, w1], dtype := .fp16 })]
      }
      (nv2 + 1, catVid, [catNd])
  (nv3, v3, nds1 ++ nds2 ++ nds3)

/-- Lower runtime FP16 ONNX `Expand` (opset ≥ 8) over 4D/3D/2D tensors. -/
def lowerExpandFp16 (opset : Int) (st : LowerState) (nd : OnnxNode) :
    Except String (LowerState × List (IRNode CoreOp)) := do
  if opset < 8 then
    throw s!"lowerOnnxToCore: Expand requires opset >= 8, got {opset}"
  if nd.inputs.size != 2 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: Expand expects 2 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"lowerOnnxToCore: Expand expects 0 attributes, got {nd.attributes.size}"
  let dataName := nd.inputs[0]!
  let shapeName := nd.inputs[1]!
  let outName := nd.outputs[0]!
  let (inVid, inShape) ← lookupActivation "Expand" st.mp dataName
  let some shapeSpec := onnxInt64EnvLookup st.int64Inits shapeName
    | throw s!"lowerOnnxToCore: Expand shape input '{shapeName}' must be a static INT64 tensor"
  if shapeSpec.shape.length != 1 then
    throw s!"lowerOnnxToCore: Expand shape tensor '{shapeName}' must be 1D, got shape {shapeSpec.shape}"
  let targetShape ←
    match parseStaticInitDims shapeSpec.values.toList with
    | .ok s => pure s
    | .error e => throw s!"lowerOnnxToCore: Expand invalid target shape: {e}"
  let some outShape := onnxBroadcastShape? inShape targetShape
    | throw s!"lowerOnnxToCore: Expand incompatible shapes {inShape} and {targetShape}"
  if (onnxShapeToDims? outShape).isNone then
    throw s!"lowerOnnxToCore: Expand unsupported output shape {outShape}"
  if outShape == inShape then
    pure ({ st with mp := (outName, inVid, outShape, false) :: st.mp }, [])
  else
    let baseName := if nd.name.isEmpty then outName else nd.name
    let inCoreSh := onnxShapeToCoreShape inShape
    let outCoreSh := onnxShapeToCoreShape outShape
    let paddedIn := List.replicate (outShape.length - inShape.length) 1 ++ inShape
    -- Canonicalize both padded input and output into 4D `[1, c, h, w]` for uniform expansion
    let (in4, out4) ←
      match paddedIn, outShape with
      | [1, c0, h0, w0], [1, c1, h1, w1] => pure ((c0, h0, w0), (c1, h1, w1))
      | [h0, m0, k0], [h1, m1, k1] => pure ((h0, m0, k0), (h1, m1, k1))
      | [1, c0], [1, c1] => pure ((c0, 1, 1), (c1, 1, 1))
      | [m0, k0], [m1, k1] => pure ((1, m0, k0), (1, m1, k1))
      | _, _ => throw s!"lowerOnnxToCore: Expand unsupported shape transition {inShape} -> {outShape}"
    let (c0, h0, w0) := in4
    let (c1, h1, w1) := out4
    -- Fast path for 3D `[1, 1, k] -> [1, m, k]` (single `.concat 1` without 4D reshapes)
    if inCoreSh == [1, 1, w0] && outCoreSh == [1, h1, w1] && w0 == w1 && h1 > 1 then
      let outVid := st.nextVid
      let catNd : IRNode CoreOp := {
        name := baseName
        op := .concat 1
        inputs := Array.replicate h1 inVid
        outputs := #[(outVid, { shape := #[1, h1, w1], dtype := .fp16 })]
      }
      pure ({ st with nextVid := outVid + 1, mp := (outName, outVid, outShape, false) :: st.mp }, [catNd])
    else
      let in4Sh := [1, c0, h0, w0]
      let out4Sh := [1, c1, h1, w1]
      let (nv1, vIn4, preNds) :=
        if inCoreSh == in4Sh then (st.nextVid, inVid, [])
        else emitReshapeBridged s!"{baseName}_epre" inVid inCoreSh in4Sh st.nextVid
      let (nv2, vExp4, expNds) := emitExpand4D baseName vIn4 c0 h0 w0 c1 h1 w1 nv1
      let (nv3, outVid, postNds) :=
        if outCoreSh == out4Sh then (nv2, vExp4, [])
        else emitReshapeBridged baseName vExp4 out4Sh outCoreSh nv2
      pure ({ st with nextVid := nv3, mp := (outName, outVid, outShape, false) :: st.mp },
        preNds ++ expNds ++ postNds)

/-- Check if a non-empty list of normalized indices forms a contiguous increasing run `[s, s+1, ...]`. -/
def isContiguousRunAux : Nat → List Nat → Bool
  | _, [] => true
  | expected, x :: rest => x == expected && isContiguousRunAux (expected + 1) rest

/-- Return `some (start, len)` iff `xs` is a non-empty contiguous run `[start, start+1, ..., start+len-1]`. -/
def contiguousRun? : List Nat → Option (Nat × Nat)
  | [] => none
  | x :: rest =>
    if isContiguousRunAux (x + 1) rest then some (x, rest.length + 1) else none

/-- Emit one 4D `.slice` per index in `idxs` along axis `ax4 ∈ {1, 2}` of `[1, c, h, w]`. -/
def emitGatherSlices4D (baseName : String) (inVid : ValueId) (inSh4 : List Nat) (ax4 : Nat) :
    List Nat → Nat → Nat × List ValueId × List (IRNode CoreOp)
  | [], nextVid => (nextVid, [], [])
  | sel :: rest, nextVid =>
    let beg := (Array.replicate 4 0).set! ax4 sel
    let en := inSh4.toArray.set! ax4 (sel + 1)
    let outSh := inSh4.set ax4 1
    let slVid := nextVid
    let slNd : IRNode CoreOp := {
      name := s!"{baseName}_gsl_{nextVid}"
      op := .slice beg en #[1, 1, 1, 1]
      inputs := #[inVid]
      outputs := #[(slVid, { shape := outSh.toArray, dtype := .fp16 })]
    }
    let (nv', vidsRest, ndsRest) := emitGatherSlices4D baseName inVid inSh4 ax4 rest (nextVid + 1)
    (nv', slVid :: vidsRest, slNd :: ndsRest)

/-- Emit a 4D activation gather on `[1, c, h, w]` along axis `ax4 ∈ {0, 1, 2, 3}` for non-empty
    normalized indices `idxs`, producing 4D shape `inSh4.set ax4 idxs.length`. -/
def emitGatherAxis4D (baseName : String) (inVid : ValueId) (c h w ax4 : Nat)
    (idxs : List Nat) (nextVid : Nat) : Nat × ValueId × List (IRNode CoreOp) :=
  let inSh4 := [1, c, h, w]
  let kLen := idxs.length
  if ax4 == 0 then
    -- Axis 0 has dim 1, so every index in `idxs` is 0; output has dim `kLen` (must be 1 in 4D).
    (nextVid, inVid, [])
  else if ax4 == 3 then
    -- Check direct aligned contiguous slice along W first
    match contiguousRun? idxs with
    | some (s, len) =>
      if s % 32 == 0 then
        let outVid := nextVid
        let slNd : IRNode CoreOp := {
          name := s!"{baseName}_gwsl"
          op := .slice #[0, 0, 0, s] #[1, c, h, s + len] #[1, 1, 1, 1]
          inputs := #[inVid]
          outputs := #[(outVid, { shape := #[1, c, h, len], dtype := .fp16 })]
        }
        (nextVid + 1, outVid, [slNd])
      else
        let (nv1, vTr, tr1Nds) := emitChunkedTransposeHW s!"{baseName}_gwt1" inVid c h w nextVid
        let slVid := nv1
        let slNd : IRNode CoreOp := {
          name := s!"{baseName}_gwsl"
          op := .slice #[0, 0, s, 0] #[1, c, s + len, h] #[1, 1, 1, 1]
          inputs := #[vTr]
          outputs := #[(slVid, { shape := #[1, c, len, h], dtype := .fp16 })]
        }
        let (nv2, outVid, tr2Nds) := emitChunkedTransposeHW s!"{baseName}_gwt2" slVid c len h (nv1 + 1)
        (nv2, outVid, tr1Nds ++ [slNd] ++ tr2Nds)
    | none =>
      let (nv1, vTr, tr1Nds) := emitChunkedTransposeHW s!"{baseName}_gwt1" inVid c h w nextVid
      let (nv2, slVids, slNds) := emitGatherSlices4D baseName vTr [1, c, w, h] 2 idxs nv1
      let (nv3, vSel, catNds) :=
        match slVids with
        | [singleVid] => (nv2, singleVid, [])
        | _ =>
          let catNd : IRNode CoreOp := {
            name := s!"{baseName}_gwcat"
            op := .concat 2
            inputs := slVids.toArray
            outputs := #[(nv2, { shape := #[1, c, kLen, h], dtype := .fp16 })]
          }
          (nv2 + 1, nv2, [catNd])
      let (nv4, outVid, tr2Nds) := emitChunkedTransposeHW s!"{baseName}_gwt2" vSel c kLen h nv3
      (nv4, outVid, tr1Nds ++ slNds ++ catNds ++ tr2Nds)
  else
    -- Axis 1 (C) or Axis 2 (H): direct `.slice` (contiguous) or per-index `.slice` + `.concat ax4`
    match contiguousRun? idxs with
    | some (s, len) =>
      let beg := (Array.replicate 4 0).set! ax4 s
      let en := inSh4.toArray.set! ax4 (s + len)
      let outSh4 := inSh4.set ax4 len
      let outVid := nextVid
      let slNd : IRNode CoreOp := {
        name := s!"{baseName}_gsl"
        op := .slice beg en #[1, 1, 1, 1]
        inputs := #[inVid]
        outputs := #[(outVid, { shape := outSh4.toArray, dtype := .fp16 })]
      }
      (nextVid + 1, outVid, [slNd])
    | none =>
      let (nv1, slVids, slNds) := emitGatherSlices4D baseName inVid inSh4 ax4 idxs nextVid
      match slVids with
      | [singleVid] => (nv1, singleVid, slNds)
      | _ =>
        let outSh4 := inSh4.set ax4 kLen
        let catVid := nv1
        let catNd : IRNode CoreOp := {
          name := s!"{baseName}_gcat"
          op := .concat ax4
          inputs := slVids.toArray
          outputs := #[(catVid, { shape := outSh4.toArray, dtype := .fp16 })]
        }
        (nv1 + 1, catVid, slNds ++ [catNd])

/-- Emit 4D CoreIR lowering for collapsing a rank-5 packed QKV/multi-head view
    (`base [1, s, k*h*dh]` or `[1, 1, s, k*h*dh]`) at selected index `idx < k` into
    `[1, h, s, dh]` (`swapSH = true`) or `[1, s, h, dh]` (`swapSH = false`).
    Checks 32-element (64-byte) row alignment for zero-copy strided reshapes. -/
def emitPackedRank5Collapse4D (baseName : String) (baseVid : ValueId)
    (s k h dh idx : Nat) (swapSH : Bool) (nextVid : Nat) :
    Except String (Nat × ValueId × List (IRNode CoreOp)) := do
  if k > 1 && (h * dh) % 32 != 0 then
    throw s!"lowerOnnxToCore: rank-5 view collapse requires (H*d_h) % 32 == 0 when K={k} > 1, got H={h} d_h={dh}"
  if h > 1 && dh % 32 != 0 then
    throw s!"lowerOnnxToCore: rank-5 view collapse requires d_h % 32 == 0 when H={h} > 1, got d_h={dh}"
  let vR1 := nextVid
  let vSl := nextVid + 1
  let vR2 := nextVid + 2
  let r1Nd : IRNode CoreOp := {
    name := s!"{baseName}_r5_1"
    op := .reshape #[1, s, k, h * dh]
    inputs := #[baseVid]
    outputs := #[(vR1, { shape := #[1, s, k, h * dh], dtype := .fp16 })]
  }
  let slNd : IRNode CoreOp := {
    name := s!"{baseName}_r5_sl"
    op := .slice #[0, 0, idx, 0] #[1, s, idx + 1, h * dh] #[1, 1, 1, 1]
    inputs := #[vR1]
    outputs := #[(vSl, { shape := #[1, s, 1, h * dh], dtype := .fp16 })]
  }
  let r2Nd : IRNode CoreOp := {
    name := if swapSH then s!"{baseName}_r5_2" else baseName
    op := .reshape #[1, s, h, dh]
    inputs := #[vSl]
    outputs := #[(vR2, { shape := #[1, s, h, dh], dtype := .fp16 })]
  }
  if swapSH then
    let outVid := nextVid + 3
    let trNd : IRNode CoreOp := {
      name := baseName
      op := .transpose #[0, 2, 1, 3]
      inputs := #[vR2]
      outputs := #[(outVid, { shape := #[1, h, s, dh], dtype := .fp16 })]
    }
    pure (nextVid + 4, outVid, [r1Nd, slNd, r2Nd, trNd])
  else
    pure (nextVid + 3, vR2, [r1Nd, slNd, r2Nd])

/-- Lower runtime FP16 activation `Gather` (opset ≥ 1, scalar or 1D static `INT64` indices)
    on both standard rank `≤ 4` activations in `st.mp` and rank-5 symbolic views in `st.symViews`. -/
def lowerGatherAct (st : LowerState) (nd : OnnxNode) :
    Except String (LowerState × List (IRNode CoreOp)) := do
  if nd.inputs.size != 2 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: Gather expects 2 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let rawAxis ← parseOnnxGatherAxisAux false 0 nd.attributes.toList
  let dataName := nd.inputs[0]!
  let idxName := nd.inputs[1]!
  let outName := nd.outputs[0]!
  let some idxSpec := onnxInt64EnvLookup st.int64Inits idxName
    | throw s!"lowerOnnxToCore: Gather indices '{idxName}' must be a static INT64 tensor"
  if idxSpec.shape.length > 1 then
    throw s!"lowerOnnxToCore: activation Gather expects scalar or 1D indices, got shape {idxSpec.shape}"
  let baseName := if nd.name.isEmpty then outName else nd.name
  -- Check rank-5 symbolic view collapse first
  if let some sv := lookupSymView st.symViews dataName then
    match sv with
    | .packedPermuted baseVid _ s k h dh batchFirst swapSH =>
      let rank := 5
      let aNorm := if rawAxis < 0 then rawAxis + (rank : Int) else rawAxis
      if aNorm < 0 || aNorm >= (rank : Int) then
        throw s!"lowerOnnxToCore: Gather axis={rawAxis} out of range for rank 5"
      let ax := aNorm.toNat
      let expAx := if batchFirst then 1 else 0
      if ax != expAx || !idxSpec.shape.isEmpty then
        throw s!"lowerOnnxToCore: rank-5 symbolic Gather expects scalar index on axis {expAx}, got axis={ax} idxShape={idxSpec.shape}"
      let normIdx ← normalizeGatherIndicesAux k idxSpec.values.toList
      match normIdx with
      | [sel] =>
        let outShape := if swapSH then [1, h, s, dh] else [1, s, h, dh]
        if (onnxShapeToDims? outShape).isNone then
          throw s!"lowerOnnxToCore: rank-5 Gather unsupported output shape {outShape}"
        let (nv1, outVid, nds) ← emitPackedRank5Collapse4D baseName baseVid s k h dh sel swapSH st.nextVid
        pure ({ st with nextVid := nv1, mp := (outName, outVid, outShape, false) :: st.mp }, nds)
      | _ => throw "lowerOnnxToCore: rank-5 Gather scalar index count mismatch"
    | _ =>
      throw s!"lowerOnnxToCore: unsupported Gather on symbolic rank-5 view '{dataName}'"
  else
    let (inVid, inShape) ← lookupActivation "Gather" st.mp dataName
    let rank := inShape.length
    if rank == 0 then
      throw "lowerOnnxToCore: Gather does not support rank-0 data tensor"
    let aNorm := if rawAxis < 0 then rawAxis + (rank : Int) else rawAxis
    if aNorm < 0 || aNorm >= (rank : Int) then
      throw s!"lowerOnnxToCore: Gather axis={rawAxis} out of range for rank {rank}"
    let ax := aNorm.toNat
    let axDim := inShape.getD ax 0
    let normIdx ← normalizeGatherIndicesAux axDim idxSpec.values.toList
    let preShape := inShape.take ax
    let postShape := inShape.drop (ax + 1)
    let outShape := preShape ++ idxSpec.shape ++ postShape
    if !outShape.all (· > 0) then
      throw s!"lowerOnnxToCore: activation Gather produced non-positive output shape {outShape}"
    if (onnxShapeToDims? outShape).isNone then
      throw s!"lowerOnnxToCore: activation Gather unsupported output shape {outShape}"
    if normIdx.isEmpty then
      throw "lowerOnnxToCore: activation Gather empty indices"
    let inCoreSh := onnxShapeToCoreShape inShape
    let outCoreSh := onnxShapeToCoreShape outShape
    -- Fast path for 3D `[1, M, K]` scalar gather along axis 1 (e.g., token 0 `[1, 197, 192] -> [1, 192]`):
    -- direct 3D `.slice` + `emitReshapeBridged` (zero-copy C-subview alias + RowToChannel!).
    match inShape, ax, idxSpec.shape, normIdx with
    | [1, _, k], 1, [], [sel] =>
      let slVid := st.nextVid
      let slNd : IRNode CoreOp := {
        name := s!"{baseName}_gsl3"
        op := .slice #[0, sel, 0] #[1, sel + 1, k] #[1, 1, 1]
        inputs := #[inVid]
        outputs := #[(slVid, { shape := #[1, 1, k], dtype := .fp16 })]
      }
      let (nv2, outVid, rshNds) := emitReshapeBridged baseName slVid [1, 1, k] outCoreSh (st.nextVid + 1)
      pure ({ st with nextVid := nv2, mp := (outName, outVid, outShape, false) :: st.mp }, slNd :: rshNds)
    | _, _, _, _ =>
      -- General 4D canonical path: lift `inCoreSh` to 4D `[1, c, h, w]` with matching axis `ax4`
      let (c, h, w, ax4) ←
        match inShape with
        | [1, c, h, w] => pure (c, h, w, ax)
        | [d0, d1, d2] => pure (d0, d1, d2, ax + 1)
        | [1, c] =>
          if ax == 0 then pure (1, 1, c, 2)
          else pure (c, 1, 1, 1)
        | [m, k] => pure (1, m, k, ax + 2)
        | _ => throw s!"lowerOnnxToCore: activation Gather unsupported input shape {inShape}"
      let in4Sh := [1, c, h, w]
      let gathered4Sh := in4Sh.set ax4 normIdx.length
      let (nv1, vIn4, preNds) :=
        if inCoreSh == in4Sh then (st.nextVid, inVid, [])
        else emitReshapeBridged s!"{baseName}_gpre" inVid inCoreSh in4Sh st.nextVid
      let (nv2, vGath4, gathNds) := emitGatherAxis4D baseName vIn4 c h w ax4 normIdx nv1
      let (nv3, outVid, postNds) :=
        if outCoreSh == gathered4Sh then (nv2, vGath4, [])
        else emitReshapeBridged baseName vGath4 gathered4Sh outCoreSh nv2
      pure ({ st with nextVid := nv3, mp := (outName, outVid, outShape, false) :: st.mp },
        preNds ++ gathNds ++ postNds)

/-- Emit `remStages` sequential one-hot `2×2` stride-2 `CoreOp.conv` packing stages matching
    `runPatchifyPackStages`. -/
def emitPatchifyPackStages (baseName : String) :
    Nat → ValueId → Nat → Nat → Nat → Nat →
      Except String (Nat × ValueId × Nat × Nat × Nat × List (IRNode CoreOp))
  | 0, curVid, c, h, w, nextVid => .ok (nextVid, curVid, c, h, w, [])
  | s + 1, curVid, c, h, w, nextVid => do
    if c == 0 || h < 2 || w < 2 || h % 2 != 0 || w % 2 != 0 then
      throw s!"lowerOnnxToCore: Conv patchify pack stage invalid shape [1, {c}, {h}, {w}]"
    let cNext := 4 * c
    let hNext := h / 2
    let wNext := w / 2
    if cNext > 65535 then
      throw s!"lowerOnnxToCore: Conv patchify packed channels {cNext} exceed 65535"
    let pW := mkPatchifyPackWeight c
    let pWords := Array.ofFn (n := shapeProd pW.shape) fun idx => pW.data idx
    let pBytes := f16WordsToBytes pWords
    let wVid := nextVid
    let outVid := nextVid + 1
    let wNd : IRNode CoreOp := {
      name := s!"{baseName}_pw_{s}"
      op := .const (.fp16 pBytes)
      inputs := #[]
      outputs := #[(wVid, { shape := #[cNext, c, 2, 2], dtype := .fp16 })]
    }
    let cNd : IRNode CoreOp := {
      name := s!"{baseName}_pack_{s}"
      op := .conv 2 2 2 2 #[0, 0, 0, 0] 1 false .none
      inputs := #[curVid, wVid]
      outputs := #[(outVid, { shape := #[1, cNext, hNext, wNext], dtype := .fp16 })]
    }
    let (nvRest, vidEnd, cEnd, hEnd, wEnd, ndsRest) ←
      emitPatchifyPackStages baseName s outVid cNext hNext wNext (nextVid + 2)
    pure (nvRest, vidEnd, cEnd, hEnd, wEnd, wNd :: cNd :: ndsRest)

/-- Lower a power-of-two patchify 2D `Conv` (`kh = kw = sy = sx = 2^m`, `m ∈ {2, 3, 4}`,
    `pads = 0`, `group = 1`, optional 1D bias) into `m` exact `2×2` stride-2 `CoreOp.conv`
    stages matching `evalOnnxConv2DPatchify` bit-for-bit. -/
def lowerConv2DPatchify (st : LowerState) (nd : OnnxNode) :
    Except String (LowerState × List (IRNode CoreOp)) := do
  if (nd.inputs.size != 2 && nd.inputs.size != 3) || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: Conv patchify expects 2 or 3 inputs and 1 output"
  let xName := nd.inputs[0]!
  let wName := nd.inputs[1]!
  let bName? : Option String := optionalInputName nd
  let outName := nd.outputs[0]!
  let (xVid, xShape) ← lookupActivation "Conv" st.mp xName
  let some wTv := lookupStaticFp16TensorVal? st wName
    | throw s!"lowerOnnxToCore: Conv patchify weight '{wName}' must be a static FP16 constant"
  let bInfo? ←
    match bName? with
    | none => pure none
    | some bn =>
      let (bVid, bShape) ← lookupConstTensor "Conv" st.mp bn
      pure (some (bVid, bShape))
  let attrs ← parseOnnxConvAttrs nd.attributes.toList
  match xShape, wTv.shape with
  | [1, cin, hin, win], [cout, cinW, kh, kw] =>
    if cin == 0 || hin == 0 || win == 0 || cout == 0 || cinW == 0 then
      throw s!"lowerOnnxToCore: Conv patchify non-positive dims x={xShape} w={wTv.shape}"
    if let some (khA, kwA) := attrs.kernelShape? then
      if khA != kh || kwA != kw then
        throw s!"lowerOnnxToCore: Conv kernel_shape [{khA}, {kwA}] != weight spatial dims [{kh}, {kw}]"
    let groups := attrs.group?.getD 1
    if groups != 1 || cinW != cin then
      throw s!"lowerOnnxToCore: Conv patchify requires group=1 and cinW=cin"
    if let some (_, bSh) := bInfo? then
      if bSh != [cout] then
        throw s!"lowerOnnxToCore: Conv patchify bias shape {bSh} != [{cout}]"
    let (sy, sx) := attrs.strides?.getD (1, 1)
    if kh != kw || sy != kh || sx != kh then
      throw s!"lowerOnnxToCore: Conv patchify requires kh=kw=sy=sx=2^m"
    let some m := patchifyStagesOfKernel? kh
      | throw s!"lowerOnnxToCore: Conv patchify unsupported kernel size {kh}"
    if hin % kh != 0 || win % kw != 0 then
      throw s!"lowerOnnxToCore: Conv patchify requires H,W divisible by {kh}"
    let (pt, pl, pb, pr) ←
      if attrs.autoPad == "NOTSET" then
        pure (attrs.pads?.getD (0, 0, 0, 0))
      else if attrs.pads?.isSome then
        throw s!"lowerOnnxToCore: Conv cannot specify both auto_pad and explicit pads"
      else
        pure (0, 0, 0, 0)
    if pt != 0 || pl != 0 || pb != 0 || pr != 0 then
      throw s!"lowerOnnxToCore: Conv patchify requires zero pads"
    let packStages := m - 1
    let cinPacked := cin * (4 ^ packStages)
    if cinPacked > 65535 || cout > 65535 then
      throw s!"lowerOnnxToCore: Conv patchify channel count out of range"
    if hPos : 0 < shapeProd wTv.shape then
      let baseName := if nd.name.isEmpty then outName else nd.name
      let (nv1, packedVid, _, _, _, packNds) ←
        emitPatchifyPackStages baseName packStages xVid cin hin win st.nextVid
      let wFinal := mkPatchifyFinalWeight packStages cout cin kh wTv hPos
      let wfWords := Array.ofFn (n := shapeProd wFinal.shape) fun idx => wFinal.data idx
      let wfBytes := f16WordsToBytes wfWords
      let wfVid := nv1
      let outVid := nv1 + 1
      let hout := hin / kh
      let wout := win / kw
      let wfNd : IRNode CoreOp := {
        name := s!"{baseName}_wfinal"
        op := .const (.fp16 wfBytes)
        inputs := #[]
        outputs := #[(wfVid, { shape := #[cout, cinPacked, 2, 2], dtype := .fp16 })]
      }
      let (inArr, hasBias) :=
        match bInfo? with
        | some (bVid, _) => (#[packedVid, wfVid, bVid], true)
        | none => (#[packedVid, wfVid], false)
      let finalNd : IRNode CoreOp := {
        name := baseName
        op := .conv 2 2 2 2 #[0, 0, 0, 0] 1 hasBias .none
        inputs := inArr
        outputs := #[(outVid, { shape := #[1, cout, hout, wout], dtype := .fp16 })]
      }
      let outShape := [1, cout, hout, wout]
      pure ({ st with nextVid := outVid + 1, mp := (outName, outVid, outShape, false) :: st.mp },
        packNds ++ [wfNd, finalNd])
    else
      throw "lowerOnnxToCore: Conv patchify empty weight shape"
  | _, _ =>
    throw s!"lowerOnnxToCore: Conv patchify expects 4D input and weight"

/-- Helper: build a deferred rank-5 symbolic view when reshaping a rank `≤ 4` activation into rank 5. -/
def mkRank5ReshapeSymView (inVid : ValueId) (inShape outShape : List Nat) : OnnxSymView :=
  match inShape, outShape with
  | [1, s0, d], [1, s, k, h, dh] =>
    if s0 == s && s > 0 && k > 0 && h > 0 && dh > 0 && d == k * h * dh then
      .packedReshape inVid inShape s k h dh
    else
      .flatView inVid inShape outShape
  | [1, 1, s0, d], [1, s, k, h, dh] =>
    if s0 == s && s > 0 && k > 0 && h > 0 && dh > 0 && d == k * h * dh then
      .packedReshape inVid inShape s k h dh
    else
      .flatView inVid inShape outShape
  | _, _ => .flatView inVid inShape outShape

/-- Lower extended FP16 `Reshape` supporting deferred rank-5 symbolic views and rank-5 collapse. -/
def lowerReshapeExtended (opset : Int) (st : LowerState) (nd : OnnxNode) :
    Except String (LowerState × List (IRNode CoreOp)) := do
  if opset < 5 then
    throw s!"lowerOnnxToCore: Reshape requires opset >= 5, got {opset}"
  if nd.inputs.size != 2 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: Reshape expects 2 inputs and 1 output"
  let allowZero ← parseOnnxReshapeAllowZeroAux false 0 nd.attributes.toList
  let dataName := nd.inputs[0]!
  let shapeName := nd.inputs[1]!
  let outName := nd.outputs[0]!
  let some shapeSpec := onnxInt64EnvLookup st.int64Inits shapeName
    | throw s!"lowerOnnxToCore: Reshape shape input '{shapeName}' must be a static INT64 tensor"
  if shapeSpec.shape.length != 1 then
    throw s!"lowerOnnxToCore: Reshape shape tensor '{shapeName}' must be 1D, got {shapeSpec.shape}"
  let baseName := if nd.name.isEmpty then outName else nd.name
  if let some sv := lookupSymView st.symViews dataName then
    let outShape ← resolveOnnxReshapeShape allowZero sv.shape shapeSpec.values
    match sv with
    | .packedSliced baseVid _ s k h dh idx swapSH =>
      let expOut := if swapSH then [1, h, s, dh] else [1, s, h, dh]
      if outShape != expOut || (onnxShapeToDims? outShape).isNone then
        throw s!"lowerOnnxToCore: rank-5 sliced Reshape expected {expOut}, got {outShape}"
      let (nv1, outVid, nds) ← emitPackedRank5Collapse4D baseName baseVid s k h dh idx swapSH st.nextVid
      pure ({ st with nextVid := nv1, mp := (outName, outVid, outShape, false) :: st.mp }, nds)
    | .flatView baseVid baseSh _ | .packedReshape baseVid baseSh _ _ _ _ =>
      if outShape.length == 5 then
        pure ({ st with symViews := (outName, mkRank5ReshapeSymView baseVid baseSh outShape) :: st.symViews }, [])
      else
        if (onnxShapeToDims? outShape).isNone then
          throw s!"lowerOnnxToCore: Reshape unsupported output shape {outShape}"
        let (nv1, outVid, nds) :=
          emitReshapeBridged baseName baseVid (onnxShapeToCoreShape baseSh) (onnxShapeToCoreShape outShape) st.nextVid
        pure ({ st with nextVid := nv1, mp := (outName, outVid, outShape, false) :: st.mp }, nds)
    | .packedPermuted _ _ _ _ _ _ _ _ =>
      throw s!"lowerOnnxToCore: unsupported Reshape directly on permuted rank-5 view '{dataName}'"
  else
    let (inVid, inShape) ← lookupActivation "Reshape" st.mp dataName
    let outShape ← resolveOnnxReshapeShape allowZero inShape shapeSpec.values
    if outShape.length == 5 then
      pure ({ st with symViews := (outName, mkRank5ReshapeSymView inVid inShape outShape) :: st.symViews }, [])
    else
      if (onnxShapeToDims? outShape).isNone then
        throw s!"lowerOnnxToCore: Reshape unsupported output shape {outShape}"
      let (nv1, outVid, nds) :=
        emitReshapeBridged baseName inVid (onnxShapeToCoreShape inShape) (onnxShapeToCoreShape outShape) st.nextVid
      pure ({ st with nextVid := nv1, mp := (outName, outVid, outShape, false) :: st.mp }, nds)

/-- Lower extended FP16 `Transpose` supporting rank-5 symbolic view permutation (`[2,0,3,1,4]`,
    `[2,0,1,3,4]`, `[0,2,3,1,4]`, `[0,2,1,3,4]`). -/
def lowerTransposeExtended (st : LowerState) (nd : OnnxNode) :
    Except String (LowerState × List (IRNode CoreOp)) := do
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: Transpose expects 1 input and 1 output"
  let dataName := nd.inputs[0]!
  let outName := nd.outputs[0]!
  if let some sv := lookupSymView st.symViews dataName then
    let perm? ← parseOnnxTransposePermAux none nd.attributes.toList
    let perm ← resolveOnnxTransposePerm sv.shape.length perm?
    match sv with
    | .packedReshape baseVid baseSh s k h dh =>
      if perm == #[2, 0, 3, 1, 4] then
        pure ({ st with symViews := (outName, .packedPermuted baseVid baseSh s k h dh false true) :: st.symViews }, [])
      else if perm == #[2, 0, 1, 3, 4] then
        pure ({ st with symViews := (outName, .packedPermuted baseVid baseSh s k h dh false false) :: st.symViews }, [])
      else if perm == #[0, 2, 3, 1, 4] then
        pure ({ st with symViews := (outName, .packedPermuted baseVid baseSh s k h dh true true) :: st.symViews }, [])
      else if perm == #[0, 2, 1, 3, 4] then
        pure ({ st with symViews := (outName, .packedPermuted baseVid baseSh s k h dh true false) :: st.symViews }, [])
      else
        throw s!"lowerOnnxToCore: unsupported rank-5 Transpose perm {perm.toList} on '{dataName}'"
    | _ =>
      throw s!"lowerOnnxToCore: unsupported rank-5 Transpose on symbolic view '{dataName}'"
  else
    let (nv1, mp1, nds) ← lowerTranspose st.nextVid st.mp nd
    pure ({ st with nextVid := nv1, mp := mp1 }, nds)

/-- Lower extended FP16 `Unsqueeze` (opset `≥ 13` or `< 13`, supporting rank-5 symbolic views). -/
def lowerUnsqueezeExtended (opset : Int) (st : LowerState) (nd : OnnxNode) :
    Except String (LowerState × List (IRNode CoreOp)) := do
  let axesVals ← extractOnnxUnsqueezeAxes opset st.int64Inits nd
  if axesVals.isEmpty then
    throw "lowerOnnxToCore: Unsqueeze axes must be non-empty"
  let dataName := nd.inputs[0]!
  let outName := nd.outputs[0]!
  let (inVid, inShape) ← lookupActivation "Unsqueeze" st.mp dataName
  let outRank := inShape.length + axesVals.size
  let sortedAxes ← normalizeSortUniqueAxesAux "Unsqueeze" outRank [] axesVals.toList
  let outShape := insertUnitAxesAux 0 sortedAxes outRank inShape
  if outShape.length == 5 then
    pure ({ st with symViews := (outName, mkRank5ReshapeSymView inVid inShape outShape) :: st.symViews }, [])
  else
    if (onnxShapeToDims? outShape).isNone then
      throw s!"lowerOnnxToCore: Unsqueeze unsupported output shape {outShape}"
    let baseName := if nd.name.isEmpty then outName else nd.name
    let (nv1, outVid, nds) :=
      emitReshapeBridged baseName inVid (onnxShapeToCoreShape inShape) (onnxShapeToCoreShape outShape) st.nextVid
    pure ({ st with nextVid := nv1, mp := (outName, outVid, outShape, false) :: st.mp }, nds)

/-- Lower extended FP16 `Squeeze` (opset `≥ 13` or `< 13`, supporting rank-5 symbolic collapse). -/
def lowerSqueezeExtended (opset : Int) (st : LowerState) (nd : OnnxNode) :
    Except String (LowerState × List (IRNode CoreOp)) := do
  let axesVals? ← extractOnnxSqueezeAxes opset st.int64Inits nd
  let dataName := nd.inputs[0]!
  let outName := nd.outputs[0]!
  let baseName := if nd.name.isEmpty then outName else nd.name
  let computeSqueezeShape (inShape : List Nat) : Except String (List Nat) :=
    match axesVals? with
    | some axesVals => do
      if axesVals.isEmpty then
        throw "lowerOnnxToCore: Squeeze axes must be non-empty"
      let sortedAxes ← normalizeSortUniqueAxesAux "Squeeze" inShape.length [] axesVals.toList
      if !sortedAxes.all (fun a => inShape.getD a 0 == 1) then
        throw s!"lowerOnnxToCore: Squeeze cannot squeeze non-unit axis in {inShape}"
      pure (dropAxesFromShapeAux 0 sortedAxes inShape)
    | none => pure (inShape.filter (· != 1))
  if let some sv := lookupSymView st.symViews dataName then
    let outShape ← computeSqueezeShape sv.shape
    match sv with
    | .packedSliced baseVid _ s k h dh idx swapSH =>
      let expOut := if swapSH then [1, h, s, dh] else [1, s, h, dh]
      if outShape != expOut || (onnxShapeToDims? outShape).isNone then
        throw s!"lowerOnnxToCore: rank-5 sliced Squeeze expected {expOut}, got {outShape}"
      let (nv1, outVid, nds) ← emitPackedRank5Collapse4D baseName baseVid s k h dh idx swapSH st.nextVid
      pure ({ st with nextVid := nv1, mp := (outName, outVid, outShape, false) :: st.mp }, nds)
    | .flatView baseVid baseSh _ | .packedReshape baseVid baseSh _ _ _ _ =>
      if (onnxShapeToDims? outShape).isNone then
        throw s!"lowerOnnxToCore: Squeeze unsupported output shape {outShape}"
      let (nv1, outVid, nds) :=
        emitReshapeBridged baseName baseVid (onnxShapeToCoreShape baseSh) (onnxShapeToCoreShape outShape) st.nextVid
      pure ({ st with nextVid := nv1, mp := (outName, outVid, outShape, false) :: st.mp }, nds)
    | .packedPermuted _ _ _ _ _ _ _ _ =>
      throw s!"lowerOnnxToCore: unsupported Squeeze on permuted rank-5 view '{dataName}'"
  else
    let (inVid, inShape) ← lookupActivation "Squeeze" st.mp dataName
    let outShape ← computeSqueezeShape inShape
    if (onnxShapeToDims? outShape).isNone then
      throw s!"lowerOnnxToCore: Squeeze unsupported output shape {outShape}"
    let (nv1, outVid, nds) :=
      emitReshapeBridged baseName inVid (onnxShapeToCoreShape inShape) (onnxShapeToCoreShape outShape) st.nextVid
    pure ({ st with nextVid := nv1, mp := (outName, outVid, outShape, false) :: st.mp }, nds)

/-- Bind `k` unit-width `packedSliced` symbolic views for `Split` on a `packedPermuted` rank-5 view. -/
def bindPackedSplitSymViews (baseVid : ValueId) (baseSh : List Nat) (s k h dh : Nat)
    (swapSH : Bool) (idx : Nat) (symViews : OnnxSymViewMap) :
    List String → List Nat → Except String OnnxSymViewMap
  | [], [] => .ok symViews
  | outName :: restNames, sz :: restSizes =>
    if sz != 1 then
      .error s!"lowerOnnxToCore: rank-5 Split requires unit split sizes, got {sz}"
    else
      bindPackedSplitSymViews baseVid baseSh s k h dh swapSH (idx + 1)
        ((outName, .packedSliced baseVid baseSh s k h dh idx swapSH) :: symViews)
        restNames restSizes
  | _, _ => .error "lowerOnnxToCore: rank-5 Split output count mismatch"

/-- Lower extended FP16 `Split` supporting rank-5 symbolic `packedPermuted` views. -/
def lowerSplitExtended (opset : Int) (st : LowerState) (nd : OnnxNode) :
    Except String (LowerState × List (IRNode CoreOp)) := do
  if nd.inputs.size >= 1 then
    if let some sv := lookupSymView st.symViews nd.inputs[0]! then
      if opset < 13 then
        throw s!"lowerOnnxToCore: Split requires opset >= 13, got {opset}"
      if nd.inputs.size != 1 && nd.inputs.size != 2 then
        throw s!"lowerOnnxToCore: Split expects 1 or 2 inputs"
      if nd.outputs.isEmpty then
        throw "lowerOnnxToCore: Split expects >= 1 output"
      let attrs ← parseOnnxSplitAttrs opset nd.attributes.toList
      match sv with
      | .packedPermuted baseVid baseSh s k h dh batchFirst swapSH =>
        let aNorm := if attrs.axis < 0 then attrs.axis + 5 else attrs.axis
        let expAx := if batchFirst then 1 else 0
        if aNorm != (expAx : Int) then
          throw s!"lowerOnnxToCore: rank-5 Split expects axis={expAx}, got {attrs.axis}"
        let splitVals? : Option (Array Int) ←
          if nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty then
            let splitName := nd.inputs[1]!
            let some splitSpec := onnxInt64EnvLookup st.int64Inits splitName
              | throw s!"lowerOnnxToCore: Split split input '{splitName}' must be a static INT64 tensor"
            if splitSpec.shape.length != 1 then
              throw s!"lowerOnnxToCore: Split split tensor '{splitName}' must be 1D"
            pure (some splitSpec.values)
          else
            pure none
        let sizes ← resolveOnnxSplitSizes opset k nd.outputs.size attrs.numOutputs? splitVals?
        let symViews' ← bindPackedSplitSymViews baseVid baseSh s k h dh swapSH 0 st.symViews
          nd.outputs.toList sizes
        pure ({ st with symViews := symViews' }, [])
      | _ =>
        throw s!"lowerOnnxToCore: unsupported rank-5 Split on symbolic view '{nd.inputs[0]!}'"
    else
      let (nv1, mp1, nds) ← lowerSplit opset st.int64Inits st.quantInits st.nextVid st.mp st.deqMp nd
      pure ({ st with nextVid := nv1, mp := mp1 }, nds)
  else
    throw "lowerOnnxToCore: Split expects 1 or 2 inputs, got 0"

/-- Lower extended FP16 `Slice` supporting rank-5 symbolic `packedPermuted` views. -/
def lowerSliceExtended (opset : Int) (st : LowerState) (nd : OnnxNode) :
    Except String (LowerState × List (IRNode CoreOp)) := do
  if nd.inputs.size >= 1 then
    if let some sv := lookupSymView st.symViews nd.inputs[0]! then
      if opset < 10 then
        throw s!"lowerOnnxToCore: Slice requires opset >= 10, got {opset}"
      if nd.inputs.size < 3 || nd.inputs.size > 5 || nd.outputs.size != 1 then
        throw "lowerOnnxToCore: Slice expects 3..5 inputs and 1 output"
      if !nd.attributes.isEmpty then
        throw "lowerOnnxToCore: Slice expects 0 attributes"
      let starts ← lookupOnnxSliceInt64Param "starts" st.int64Inits nd.inputs[1]!
      let ends ← lookupOnnxSliceInt64Param "ends" st.int64Inits nd.inputs[2]!
      if starts.size != ends.size || starts.size > 5 then
        throw "lowerOnnxToCore: rank-5 Slice invalid starts/ends"
      let m := starts.size
      let axes ←
        if nd.inputs.size >= 4 && !nd.inputs[3]!.isEmpty then
          let a ← lookupOnnxSliceInt64Param "axes" st.int64Inits nd.inputs[3]!
          if a.size != m then throw "lowerOnnxToCore: Slice axes length mismatch"
          pure a
        else
          pure ((List.range m).map Int.ofNat).toArray
      let steps ←
        if nd.inputs.size >= 5 && !nd.inputs[4]!.isEmpty then
          let s ← lookupOnnxSliceInt64Param "steps" st.int64Inits nd.inputs[4]!
          if s.size != m then throw "lowerOnnxToCore: Slice steps length mismatch"
          pure s
        else
          pure (Array.replicate m (1 : Int))
      let inShape := sv.shape
      let (beg, en, stp) ←
        applyOnnxSliceSpecs inShape (Array.replicate 5 0) inShape.toArray (Array.replicate 5 1) []
          axes.toList starts.toList ends.toList steps.toList
      if !validSliceParams inShape beg en stp then
        throw s!"lowerOnnxToCore: rank-5 Slice invalid bounds for {inShape}"
      match sv with
      | .packedPermuted baseVid baseSh s k h dh batchFirst swapSH =>
        let kAx := if batchFirst then 1 else 0
        let sel := beg.getD kAx 0
        let expectedBeg := (Array.replicate 5 0).set! kAx sel
        let expectedEn := inShape.toArray.set! kAx (sel + 1)
        if beg == expectedBeg && en == expectedEn && stp == Array.replicate 5 1 then
          let outName := nd.outputs[0]!
          pure ({ st with symViews := (outName, .packedSliced baseVid baseSh s k h dh sel swapSH) :: st.symViews }, [])
        else
          throw s!"lowerOnnxToCore: rank-5 Slice must select a single slice along axis {kAx}"
      | _ =>
        throw s!"lowerOnnxToCore: unsupported rank-5 Slice on symbolic view '{nd.inputs[0]!}'"
    else
      let (nv1, mp1, nds) ← lowerSlice opset st.int64Inits st.nextVid st.mp nd
      pure ({ st with nextVid := nv1, mp := mp1 }, nds)
  else
    throw "lowerOnnxToCore: Slice expects 3..5 inputs, got 0"

/-- Serialize an FP16 `TensorVal UInt16` to little-endian IEEE-754 binary16 bytes. -/
def tensorValToFp16Bytes (tv : TensorVal UInt16) : ByteArray :=
  wordsToFp16Bytes (Array.ofFn (n := shapeProd tv.shape) fun i => tv.data i)

/-- Lower ONNX `LeakyRelu` (opset ≥ 6, optional FLOAT `alpha` default `0.01f`) into a single
    CoreIR `.lut (.lut (.leakyRelu (Float16.f16ToFloat alphaH)))` node. -/
def lowerLeakyRelu (opset : Int) (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if opset < 6 then
    throw s!"lowerOnnxToCore: LeakyRelu requires opset >= 6, got {opset}"
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: LeakyRelu expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let alphaBits ← parseOnnxSingleF32AttrAux "LeakyRelu" "alpha" false 0x3c23d70a nd.attributes.toList
  if !isF32BitsFinite alphaBits then
    throw s!"lowerOnnxToCore: LeakyRelu alpha bits {alphaBits} must be finite"
  let alphaH := canonicalZeroF16 (f32BitsToF16 alphaBits)
  if !Float16.f16IsFinite alphaH then
    throw s!"lowerOnnxToCore: LeakyRelu alpha bits {alphaBits} overflows finite FP16"
  lowerUnshiftedLutOp "LeakyRelu" (.leakyRelu (Float16.f16ToFloat alphaH)) nextVid mp nd

/-- Lower ONNX `Elu` (opset ≥ 6, optional FLOAT `alpha` default `1.0f`, finite `> 0`) into a
    single CoreIR `.lut (.lut (.elu (Float16.f16ToFloat alphaH)))` node. -/
def lowerElu (opset : Int) (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if opset < 6 then
    throw s!"lowerOnnxToCore: Elu requires opset >= 6, got {opset}"
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: Elu expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let alphaBits ← parseOnnxSingleF32AttrAux "Elu" "alpha" false 0x3f800000 nd.attributes.toList
  if !isF32BitsFinitePos alphaBits then
    throw s!"lowerOnnxToCore: Elu alpha bits {alphaBits} must be finite and > 0"
  let alphaH := canonicalZeroF16 (f32BitsToF16 alphaBits)
  if !isFinitePosF16 alphaH then
    throw s!"lowerOnnxToCore: Elu alpha bits {alphaBits} is not finite strictly positive in FP16"
  lowerUnshiftedLutOp "Elu" (.elu (Float16.f16ToFloat alphaH)) nextVid mp nd

/-- Lower ONNX `Swish` (opset ≥ 24, optional FLOAT `alpha = 1.0f`) into a single CoreIR
    `.lut (.lut .silu)` node. -/
def lowerSwish (opset : Int) (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if opset < 24 then
    throw s!"lowerOnnxToCore: Swish requires opset >= 24, got {opset}"
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: Swish expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let alphaBits ← parseOnnxSingleF32AttrAux "Swish" "alpha" false 0x3f800000 nd.attributes.toList
  if alphaBits != 0x3f800000 then
    throw s!"lowerOnnxToCore: Swish unsupported alpha bits {alphaBits} (only 1.0f supported)"
  lowerUnshiftedLutOp "Swish" .silu nextVid mp nd

/-- Lower ONNX `Abs` (opset ≥ 6, 0 attributes) into a single CoreIR `.elemUnary .abs` node. -/
def lowerAbs (opset : Int) (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if opset < 6 then
    throw s!"lowerOnnxToCore: Abs requires opset >= 6, got {opset}"
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: Abs expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"lowerOnnxToCore: Abs expects 0 attributes, got {nd.attributes.size}"
  let outName := nd.outputs[0]!
  checkOutFresh "Abs" mp outName
  let (inVid, inShape) ← lookupActivation "Abs" mp nd.inputs[0]!
  let coreSh ← validateCoreLutShape "Abs" inShape
  let outVid := nextVid
  let coreNode : IRNode CoreOp := {
    name := if nd.name.isEmpty then outName else nd.name
    op := .elemUnary .abs
    inputs := #[inVid]
    outputs := #[(outVid, { shape := coreSh.toArray, dtype := .fp16 })]
  }
  pure (nextVid + 1, (outName, outVid, inShape, false) :: mp, [coreNode])

/-- Lower ONNX `Exp` (opset ≥ 6, 0 attributes) into a single CoreIR `.lut (.lut .exp)` node. -/
def lowerExp (opset : Int) (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if opset < 6 then
    throw s!"lowerOnnxToCore: Exp requires opset >= 6, got {opset}"
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: Exp expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"lowerOnnxToCore: Exp expects 0 attributes, got {nd.attributes.size}"
  lowerUnshiftedLutOp "Exp" .exp nextVid mp nd

/-- Emit the 9-node CoreIR 4-fold tent reduction + `LutSpec.sinHalfPi` chain for `Cos`
    (`|x| -> -4π -> |·| -> -2π -> |·| -> -π -> |·| -> -π/2 -> sinHalfPi`), matching
    `evalOnnxCosTensor` bit-for-bit. -/
def emitCosChain (baseName : String) (inVid : ValueId) (coreSh : List Nat) (nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  let ty : TensorType := { shape := coreSh.toArray, dtype := .fp16 }
  let v0 := nextVid
  let v1 := nextVid + 1
  let v2 := nextVid + 2
  let v3 := nextVid + 3
  let v4 := nextVid + 4
  let v5 := nextVid + 5
  let v6 := nextVid + 6
  let v7 := nextVid + 7
  let v8 := nextVid + 8
  let mkU (nm : String) (uop : ElemUnaryOp) (src dst : ValueId) : IRNode CoreOp :=
    { name := nm, op := .elemUnary uop, inputs := #[src], outputs := #[(dst, ty)] }
  let nds : List (IRNode CoreOp) := [
    mkU s!"{baseName}_abs0" .abs inVid v0,
    mkU s!"{baseName}_sub4" (.scalarSub f16FourPiBits) v0 v1,
    mkU s!"{baseName}_abs1" .abs v1 v2,
    mkU s!"{baseName}_sub2" (.scalarSub f16TwoPiBits) v2 v3,
    mkU s!"{baseName}_abs2" .abs v3 v4,
    mkU s!"{baseName}_sub1" (.scalarSub f16PiBits) v4 v5,
    mkU s!"{baseName}_abs3" .abs v5 v6,
    mkU s!"{baseName}_subh" (.scalarSub f16HalfPiBits) v6 v7,
    { name := baseName, op := .lut (.lut .sinHalfPi), inputs := #[v7], outputs := #[(v8, ty)] }
  ]
  (nextVid + 9, v8, nds)

/-- Lower ONNX `Cos` (opset ≥ 7, 0 attributes) into the exact 9-node 4-fold tent reduction +
    `LutSpec.sinHalfPi` chain matching `evalOnnxCos` bit-for-bit. -/
def lowerCos (opset : Int) (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if opset < 7 then
    throw s!"lowerOnnxToCore: Cos requires opset >= 7, got {opset}"
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: Cos expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"lowerOnnxToCore: Cos expects 0 attributes, got {nd.attributes.size}"
  let outName := nd.outputs[0]!
  checkOutFresh "Cos" mp outName
  let (inVid, inShape) ← lookupActivation "Cos" mp nd.inputs[0]!
  let coreSh ← validateCoreLutShape "Cos" inShape
  checkUnshiftedGeneralLut "Cos" .sinHalfPi
  let baseName := if nd.name.isEmpty then outName else nd.name
  let (nv1, outVid, nds) := emitCosChain baseName inVid coreSh nextVid
  pure (nv1, (outName, outVid, inShape, false) :: mp, nds)

/-- Lower ONNX `Sin` (opset ≥ 7, 0 attributes) into a phase shift `x - π/2` followed by the exact
    9-node 4-fold tent reduction + `LutSpec.sinHalfPi` chain matching `evalOnnxSin` bit-for-bit. -/
def lowerSin (opset : Int) (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if opset < 7 then
    throw s!"lowerOnnxToCore: Sin requires opset >= 7, got {opset}"
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: Sin expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"lowerOnnxToCore: Sin expects 0 attributes, got {nd.attributes.size}"
  let outName := nd.outputs[0]!
  checkOutFresh "Sin" mp outName
  let (inVid, inShape) ← lookupActivation "Sin" mp nd.inputs[0]!
  let coreSh ← validateCoreLutShape "Sin" inShape
  checkUnshiftedGeneralLut "Sin" .sinHalfPi
  let baseName := if nd.name.isEmpty then outName else nd.name
  let vShift := nextVid
  let shiftNd : IRNode CoreOp := {
    name := s!"{baseName}_shift"
    op := .elemUnary (.scalarSub f16HalfPiBits)
    inputs := #[inVid]
    outputs := #[(vShift, { shape := coreSh.toArray, dtype := .fp16 })]
  }
  let (nv1, outVid, cosNds) := emitCosChain baseName vShift coreSh (nextVid + 1)
  pure (nv1, (outName, outVid, inShape, false) :: mp, shiftNd :: cosNds)

/-- Lower ONNX `PRelu` (opset ≥ 9, 2 inputs `[X, slope]`, unidirectional NumPy broadcast) into
    the exact 5-node CoreIR sequence `const 0.0`, `Relu(X)`, `Min(X, 0.0)`, `Mul(slope, Min)`,
    `Add(Relu, Mul)` matching `evalOnnxPReLU` bit-for-bit. -/
def lowerPReLU (opset : Int) (st : LowerState) (nd : OnnxNode) :
    Except String (LowerState × List (IRNode CoreOp)) := do
  if opset < 9 then
    throw s!"lowerOnnxToCore: PReLU requires opset >= 9, got {opset}"
  if nd.inputs.size != 2 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: PReLU expects 2 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"lowerOnnxToCore: PReLU expects 0 attributes, got {nd.attributes.size}"
  let xName := nd.inputs[0]!
  let sName := nd.inputs[1]!
  let outName := nd.outputs[0]!
  let (stM, matNds) := materializeStaticToMp st sName
  let (xVid, xShape) ← lookupActivation "PReLU" stM.mp xName
  let (sVid, sShape, sIsConst) ← lookupAnyTensor "PReLU" stM.mp sName
  if sShape.length > xShape.length || onnxBroadcastShape? xShape sShape != some xShape then
    throw s!"lowerOnnxToCore: PReLU slope shape {sShape} is not unidirectionally broadcastable to {xShape}"
  let coreSh ← validateCoreLutShape "PReLU" xShape
  let baseName := if nd.name.isEmpty then outName else nd.name
  let (nv1, sUseVid, slopePrepNds) ←
    match logicalToDims? xShape with
    | some _ =>
      checkCoreBinaryBroadcast "PReLU" sShape coreSh coreSh
      pure (stM.nextVid, sVid, [])
    | none =>
      let allSpecs := stM.constSpecs ++ stM.fp16Inits
      let (nvS, s3Vid, s3Sh, sPrep) ←
        liftBinaryOperand2D "PReLU" s!"{baseName}_slope" allSpecs stM.nextVid sName sVid sShape sIsConst
      checkCoreBinaryBroadcast "PReLU" s3Sh coreSh coreSh
      pure (nvS, s3Vid, sPrep)
  let outTy : TensorType := { shape := coreSh.toArray, dtype := .fp16 }
  let vZero := nv1
  let vPos := nv1 + 1
  let vNeg := nv1 + 2
  let vScaled := nv1 + 3
  let vOut := nv1 + 4
  let zeroNd : IRNode CoreOp := {
    name := s!"{baseName}_zero"
    op := .const (.fp16 (wordsToFp16Bytes #[0x0000]))
    inputs := #[]
    outputs := #[(vZero, { shape := #[], dtype := .fp16 })]
  }
  let posNd : IRNode CoreOp := {
    name := s!"{baseName}_relu"
    op := .elemBinary .max
    inputs := #[xVid, vZero]
    outputs := #[(vPos, outTy)]
  }
  let negNd : IRNode CoreOp := {
    name := s!"{baseName}_min"
    op := .elemBinary .min
    inputs := #[xVid, vZero]
    outputs := #[(vNeg, outTy)]
  }
  let scaledNd : IRNode CoreOp := {
    name := s!"{baseName}_mul"
    op := .elemBinary .mul
    inputs := #[sUseVid, vNeg]
    outputs := #[(vScaled, outTy)]
  }
  let addNd : IRNode CoreOp := {
    name := baseName
    op := .elemBinary .add
    inputs := #[vPos, vScaled]
    outputs := #[(vOut, outTy)]
  }
  pure ({ stM with nextVid := nv1 + 5, mp := (outName, vOut, xShape, false) :: stM.mp },
    matNds ++ slopePrepNds ++ [zeroNd, posNd, negNd, scaledNd, addNd])

/-- Check whether `f ⟨0, _⟩ .. f ⟨k - 1, _⟩` all equal `target`. -/
def finAllEqAux (n : Nat) (f : Fin n → UInt16) (target : UInt16) : Nat → Bool
  | 0 => true
  | k + 1 =>
    if h : k < n then
      (f ⟨k, h⟩ == target) && finAllEqAux n f target k
    else
      finAllEqAux n f target k

/-- Return `true` iff every FP16 element of `tv` has exact raw bit pattern `target`. -/
def tensorValAllEq (tv : TensorVal UInt16) (target : UInt16) : Bool :=
  finAllEqAux (shapeProd tv.shape) tv.data target (shapeProd tv.shape)

/-- Lower ONNX `InstanceNormalization` (opset ≥ 6, 3 inputs `[X, scale, B]`, 4D `[1, C, H, W]`
    or 3D `[1, C, W]`) into the exact 7-op spatial normalization core followed by channel-affine
    `mul scale → add B`, matching `evalOnnxInstanceNorm` bit-for-bit.
    Elides the identity `mul 1.0` task when every `scale` element is `0x3c00` and/or the
    identity `add +0.0` task when every `B` element is `0x0000` (proved 0-ULP bit-exact since
    every output of the preceding PE multiply is `neNorm`-invariant). -/
def lowerInstanceNorm (opset : Int) (st : LowerState) (nd : OnnxNode) :
    Except String (LowerState × List (IRNode CoreOp)) := do
  if opset < 6 then
    throw s!"lowerOnnxToCore: InstanceNormalization requires opset >= 6, got {opset}"
  if nd.inputs.size != 3 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: InstanceNormalization expects 3 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let epsBits32 ← parseOnnxSingleF32AttrAux "InstanceNormalization" "epsilon" false 0x3727c5ac nd.attributes.toList
  if !isF32BitsFinitePos epsBits32 then
    throw s!"lowerOnnxToCore: InstanceNormalization epsilon bits {epsBits32} must be finite and > 0"
  let epsBits := canonicalZeroF16 (f32BitsToF16 epsBits32)
  if !Float16.f16IsFinite epsBits then
    throw s!"lowerOnnxToCore: InstanceNormalization epsilon bits {epsBits32} overflows finite FP16"
  let xName := nd.inputs[0]!
  let scaleName := nd.inputs[1]!
  let biasName := nd.inputs[2]!
  let outName := nd.outputs[0]!
  let (xVid, xShape) ← lookupActivation "InstanceNormalization" st.mp xName
  let some scaleTv := lookupStaticFp16TensorVal? st scaleName
    | throw s!"lowerOnnxToCore: InstanceNormalization scale '{scaleName}' must be a static FP16 tensor"
  let some biasTv := lookupStaticFp16TensorVal? st biasName
    | throw s!"lowerOnnxToCore: InstanceNormalization B '{biasName}' must be a static FP16 tensor"
  let (is3D, c, h, w) ←
    match xShape with
    | [1, c, h, w] =>
      if c == 0 || h == 0 || w == 0 || c > 65535 || h > 65535 || w > 65535 then
        throw s!"lowerOnnxToCore: InstanceNormalization 4D input dims out of range [1, {c}, {h}, {w}]"
      pure (false, c, h, w)
    | [1, c, w] =>
      if c == 0 || w == 0 || c > 65535 || w > 65535 then
        throw s!"lowerOnnxToCore: InstanceNormalization 3D input dims out of range [1, {c}, {w}]"
      pure (true, c, 1, w)
    | other =>
      throw s!"lowerOnnxToCore: InstanceNormalization expects 4D [1, C, H, W] or 3D [1, C, W] input, got {other}"
  if scaleTv.shape != [c] then
    throw s!"lowerOnnxToCore: InstanceNormalization scale shape {scaleTv.shape} != expected [{c}]"
  if biasTv.shape != [c] then
    throw s!"lowerOnnxToCore: InstanceNormalization B shape {biasTv.shape} != expected [{c}]"
  checkUnshiftedGeneralLut "InstanceNormalization" (.rsqrt 0.0)
  let baseName := if nd.name.isEmpty then outName else nd.name
  let (nvWork, workVid, liftNds) :=
    if is3D then
      let x4Vid := st.nextVid
      let liftNd : IRNode CoreOp := {
        name := s!"{baseName}_x4d"
        op := .reshape #[1, c, 1, w]
        inputs := #[xVid]
        outputs := #[(x4Vid, { shape := #[1, c, 1, w], dtype := .fp16 })]
      }
      (st.nextVid + 1, x4Vid, [liftNd])
    else
      (st.nextVid, xVid, [])
  let (nvCore, vNorm4, core7Nds) :=
    emitGroupNormCore7 baseName workVid [1, c, h, w] [1, c, 1, 1] #[2, 3] epsBits nvWork
  let (nvNorm, vNorm, normNds) :=
    if is3D then
      let unliftVid := nvCore
      let unliftNd : IRNode CoreOp := {
        name := s!"{baseName}_unlift"
        op := .reshape #[1, c, w]
        inputs := #[vNorm4]
        outputs := #[(unliftVid, { shape := #[1, c, w], dtype := .fp16 })]
      }
      (nvCore + 1, unliftVid, liftNds ++ core7Nds ++ [unliftNd])
    else
      (nvCore, vNorm4, liftNds ++ core7Nds)
  let paramShape : Array Nat := if is3D then #[1, c, 1] else #[1, c, 1, 1]
  let outTy : TensorType := { shape := xShape.toArray, dtype := .fp16 }
  let scaleIsOne := tensorValAllEq scaleTv 0x3c00
  let biasIsZero := tensorValAllEq biasTv 0x0000
  let (nvScaled, vScaled, scaleNds) :=
    if scaleIsOne then
      (nvNorm, vNorm, [])
    else
      let vScale := nvNorm
      let vScOut := nvNorm + 1
      let scaleConstNd : IRNode CoreOp := {
        name := s!"{baseName}_scale_c"
        op := .const (.fp16 (tensorValToFp16Bytes scaleTv))
        inputs := #[]
        outputs := #[(vScale, { shape := paramShape, dtype := .fp16 })]
      }
      let scaleNd : IRNode CoreOp := {
        name := if biasIsZero then baseName else s!"{baseName}_scale"
        op := .elemBinary .mul
        inputs := #[vNorm, vScale]
        outputs := #[(vScOut, outTy)]
      }
      (nvNorm + 2, vScOut, [scaleConstNd, scaleNd])
  let (nvOut, vOut, biasNds) :=
    if biasIsZero then
      (nvScaled, vScaled, [])
    else
      let vBias := nvScaled
      let vBiOut := nvScaled + 1
      let biasConstNd : IRNode CoreOp := {
        name := s!"{baseName}_bias_c"
        op := .const (.fp16 (tensorValToFp16Bytes biasTv))
        inputs := #[]
        outputs := #[(vBias, { shape := paramShape, dtype := .fp16 })]
      }
      let biasNd : IRNode CoreOp := {
        name := baseName
        op := .elemBinary .add
        inputs := #[vScaled, vBias]
        outputs := #[(vBiOut, outTy)]
      }
      (nvScaled + 2, vBiOut, [biasConstNd, biasNd])
  pure ({ st with nextVid := nvOut, mp := (outName, vOut, xShape, false) :: st.mp },
    normNds ++ scaleNds ++ biasNds)

/-- Fast-path H-axis nearest-neighbor replication (`c * h ≤ 1024`, `factor ≥ 2`):
    `[1, c, h, w] → reshape [1, c * h, 1, w] → concat(axis=2, factor copies) [1, c * h, factor, w]
    → reshape [1, c, h * factor, w]`. Zero-copy reshapes keep `w` unchanged regardless of `w % 32`
    and match `SpatialTile.upsampleH`. -/
def emitRepeatHFast (baseName : String) (inVid : ValueId) (c h w factor nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  let v0 := nextVid
  let v1 := nextVid + 1
  let v2 := nextVid + 2
  let r0Nd : IRNode CoreOp := {
    name := s!"{baseName}_r0"
    op := .reshape #[1, c * h, 1, w]
    inputs := #[inVid]
    outputs := #[(v0, { shape := #[1, c * h, 1, w], dtype := .fp16 })]
  }
  let catNd : IRNode CoreOp := {
    name := s!"{baseName}_cat"
    op := .concat 2
    inputs := Array.replicate factor v0
    outputs := #[(v1, { shape := #[1, c * h, factor, w], dtype := .fp16 })]
  }
  let r1Nd : IRNode CoreOp := {
    name := baseName
    op := .reshape #[1, c, h * factor, w]
    inputs := #[v1]
    outputs := #[(v2, { shape := #[1, c, h * factor, w], dtype := .fp16 })]
  }
  (nextVid + 3, v2, [r0Nd, catNd, r1Nd])

/-- Slice axis 1 (`C`) into chunks of size `≤ chunkC` (with `chunkC * h ≤ 1024`), replicate each
    chunk along H via `emitRepeatHFast`, and return `(nextVid', chunkVids, chunkNodes)`. -/
def emitRepeatHChunkC (baseName : String) (inVid : ValueId) (c h w factor chunkC : Nat) :
    Nat → Nat → Nat → Nat × List ValueId × List (IRNode CoreOp)
  | 0, _, nextVid => (nextVid, [], [])
  | fuel + 1, off, nextVid =>
    if off >= c then (nextVid, [], [])
    else
      let chunk := min chunkC (c - off)
      let slVid := nextVid
      let slNode : IRNode CoreOp := {
        name := s!"{baseName}_csl_{off}"
        op := .slice #[0, off, 0, 0] #[1, off + chunk, h, w] #[1, 1, 1, 1]
        inputs := #[inVid]
        outputs := #[(slVid, { shape := #[1, chunk, h, w], dtype := .fp16 })]
      }
      let (nv1, repVid, repNds) :=
        emitRepeatHFast s!"{baseName}_cf_{off}" slVid chunk h w factor (nextVid + 1)
      let (nv2, vidsRest, ndsRest) :=
        emitRepeatHChunkC baseName inVid c h w factor chunkC fuel (off + chunk) nv1
      (nv2, repVid :: vidsRest, slNode :: repNds ++ ndsRest)

/-- Exact bit-preserving H-axis replication `[1, c, h, w] → [1, c, h * factor, w]` for `h ≤ 1024`
    (fast path when `c * h ≤ 1024`, else C-axis chunked with `chunkC = max 1 (1024 / h)`). -/
def emitRepeatHSmallH (baseName : String) (inVid : ValueId) (c h w factor nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  if c * h <= 1024 then
    emitRepeatHFast baseName inVid c h w factor nextVid
  else
    let chunkC := max 1 (1024 / h)
    let (nv1, chunkVids, chunkNds) :=
      emitRepeatHChunkC baseName inVid c h w factor chunkC c 0 nextVid
    let outVid := nv1
    let catNode : IRNode CoreOp := {
      name := baseName
      op := .concat 1
      inputs := chunkVids.toArray
      outputs := #[(outVid, { shape := #[1, c, h * factor, w], dtype := .fp16 })]
    }
    (nv1 + 1, outVid, chunkNds ++ [catNode])

/-- Slice axis 2 (`H`) into chunks of size `≤ 1024`, replicate each chunk along H via
    `emitRepeatHSmallH`, and return `(nextVid', chunkVids, chunkNodes)`. -/
def emitRepeatHChunkH (baseName : String) (inVid : ValueId) (c h w factor : Nat) :
    Nat → Nat → Nat → Nat × List ValueId × List (IRNode CoreOp)
  | 0, _, nextVid => (nextVid, [], [])
  | fuel + 1, off, nextVid =>
    if off >= h then (nextVid, [], [])
    else
      let chunk := min 1024 (h - off)
      let slVid := nextVid
      let slNode : IRNode CoreOp := {
        name := s!"{baseName}_hsl_{off}"
        op := .slice #[0, 0, off, 0] #[1, c, off + chunk, w] #[1, 1, 1, 1]
        inputs := #[inVid]
        outputs := #[(slVid, { shape := #[1, c, chunk, w], dtype := .fp16 })]
      }
      let (nv1, repVid, repNds) :=
        emitRepeatHSmallH s!"{baseName}_hf_{off}" slVid c chunk w factor (nextVid + 1)
      let (nv2, vidsRest, ndsRest) :=
        emitRepeatHChunkH baseName inVid c h w factor fuel (off + chunk) nv1
      (nv2, repVid :: vidsRest, slNode :: repNds ++ ndsRest)

/-- Exact bit-preserving H-axis replication `[1, c, h, w] → [1, c, h * factor, w]` (`factor ≥ 2`)
    built strictly from `.reshape`, `.concat`, and `.slice` keeping every `.concat 2` source
    channel count `≤ 1024`. -/
def emitRepeatH (baseName : String) (inVid : ValueId) (c h w factor nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  if h <= 1024 then
    emitRepeatHSmallH baseName inVid c h w factor nextVid
  else
    let (nv1, chunkVids, chunkNds) :=
      emitRepeatHChunkH baseName inVid c h w factor h 0 nextVid
    let outVid := nv1
    let catNode : IRNode CoreOp := {
      name := baseName
      op := .concat 2
      inputs := chunkVids.toArray
      outputs := #[(outVid, { shape := #[1, c, h * factor, w], dtype := .fp16 })]
    }
    (nv1 + 1, outVid, chunkNds ++ [catNode])

/-- Exact bit-preserving W-axis replication `[1, c, h, w] → [1, c, h, w * factor]` (`factor ≥ 2`)
    via `emitChunkedTransposeHW → emitRepeatH → emitChunkedTransposeHW`. -/
def emitRepeatW (baseName : String) (inVid : ValueId) (c h w factor nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  let (nv1, vTr1, tr1Nds) := emitChunkedTransposeHW s!"{baseName}_tr1" inVid c h w nextVid
  let (nv2, vRep, repNds) := emitRepeatH s!"{baseName}_rh" vTr1 c w h factor nv1
  let (nv3, vOut, tr2Nds) := emitChunkedTransposeHW baseName vRep c (w * factor) h nv2
  (nv3, vOut, tr1Nds ++ repNds ++ tr2Nds)

/-- Emit exact bit-preserving nearest-neighbor spatial replication for 4D `[1, c, h, w]` or 3D
    `[1, c, w]` (`h = 1, sy = 1`) matching `evalResizeNearestTensor` bit-for-bit using only
    CoreIR view ops (`.reshape`, `.concat`, `.slice`, `emitChunkedTransposeHW`). -/
def emitResizeNearest (baseName : String) (is3D : Bool) (c h w sy sx : Nat)
    (xVid nextVid : Nat) : Nat × ValueId × List Nat × List (IRNode CoreOp) :=
  if is3D then
    if sx <= 1 then
      (nextVid, xVid, [1, c, w], [])
    else
      let v4In := nextVid
      let rInNd : IRNode CoreOp := {
        name := s!"{baseName}_in4d"
        op := .reshape #[1, c, 1, w]
        inputs := #[xVid]
        outputs := #[(v4In, { shape := #[1, c, 1, w], dtype := .fp16 })]
      }
      let (nv1, v4Out, repNds) := emitRepeatW s!"{baseName}_rw" v4In c 1 w sx (nextVid + 1)
      let vOut := nv1
      let rOutNd : IRNode CoreOp := {
        name := baseName
        op := .reshape #[1, c, w * sx]
        inputs := #[v4Out]
        outputs := #[(vOut, { shape := #[1, c, w * sx], dtype := .fp16 })]
      }
      (nv1 + 1, vOut, [1, c, w * sx], rInNd :: repNds ++ [rOutNd])
  else
    let (nv1, vW, wNds) :=
      if sx <= 1 then (nextVid, xVid, [])
      else emitRepeatW (if sy <= 1 then baseName else s!"{baseName}_rw") xVid c h w sx nextVid
    let (nv2, vOut, hNds) :=
      if sy <= 1 then (nv1, vW, [])
      else emitRepeatH baseName vW c h (w * sx) sy nv1
    (nv2, vOut, [1, c, h * sy, w * sx], wNds ++ hNds)

/-- Lower ONNX `Resize` (opset ≥ 11, 4D `[1, C, H, W]` or 3D `[1, C, W]`, `mode ∈ {"nearest",
    "linear"}`, static `FLOAT32`/`FP16` `scales` or static `INT64` `sizes`) into zero-copy
    identity, exact bit-preserving view replication (`"nearest"`), or exact `CoreOp.phaseConv`
    (`"linear"`) matching `evalOnnxResize` bit-for-bit. -/
def lowerResize (opset : Int) (st : LowerState) (nd : OnnxNode) :
    Except String (LowerState × List (IRNode CoreOp)) := do
  if opset < 11 then
    throw s!"lowerOnnxToCore: Resize requires opset >= 11, got {opset}"
  if (nd.inputs.size != 3 && nd.inputs.size != 4) || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: Resize expects 3 or 4 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let attrs ← parseOnnxResizeAttrsAux {} nd.attributes.toList
  let xName := nd.inputs[0]!
  let roiName := nd.inputs[1]!
  let scalesName := nd.inputs[2]!
  let sizesName := if nd.inputs.size == 4 then nd.inputs[3]! else ""
  let outName := nd.outputs[0]!
  if !isEmptyResizeRoi st.f32Inits roiName then
    throw s!"lowerOnnxToCore: Resize non-empty roi '{roiName}' is unsupported"
  let scalesName? : Option String := if scalesName.isEmpty then none else some scalesName
  let sizesName? : Option String := if sizesName.isEmpty then none else some sizesName
  if scalesName?.isSome == sizesName?.isSome then
    throw "lowerOnnxToCore: Resize requires exactly one of 'scales' or 'sizes'"
  let (xVid, xShape) ← lookupActivation "Resize" st.mp xName
  let (is3D, c, h, w) ←
    match xShape with
    | [1, c, h, w] =>
      if c == 0 || h == 0 || w == 0 || c > 65535 || h > 65535 || w > 65535 then
        throw s!"lowerOnnxToCore: Resize 4D input dims out of range [1, {c}, {h}, {w}]"
      pure (false, c, h, w)
    | [1, c, w] =>
      if c == 0 || w == 0 || c > 65535 || w > 65535 then
        throw s!"lowerOnnxToCore: Resize 3D input dims out of range [1, {c}, {w}]"
      pure (true, c, 1, w)
    | other =>
      throw s!"lowerOnnxToCore: Resize expects 4D [1, C, H, W] or 3D [1, C, W] input, got {other}"
  let localEnv : OnnxValEnv :=
    match scalesName? with
    | some sName =>
      match lookupStaticFp16TensorVal? st sName with
      | some tv => [(sName, tv)]
      | none => []
    | none => []
  let (ky, kx) ← resolveOnnxResizeScaleExps (st.toEvalState localEnv) is3D c h w scalesName? sizesName?
  let sy := 1 <<< ky
  let sx := 1 <<< kx
  if h * sy > 65535 || w * sx > 65535 then
    throw s!"lowerOnnxToCore: Resize output spatial dims ({h * sy}, {w * sx}) exceed 65535"
  let baseName := if nd.name.isEmpty then outName else nd.name
  if ky == 0 && kx == 0 then
    pure ({ st with mp := (outName, xVid, xShape, false) :: st.mp }, [])
  else if attrs.mode == "nearest" then
    let coordNearestOk : Bool :=
      ((attrs.coordMode == "half_pixel" || attrs.coordMode == "pytorch_half_pixel") &&
       (attrs.nearestMode == "round_prefer_floor" || attrs.nearestMode == "round_prefer_ceil")) ||
      (attrs.coordMode == "asymmetric" && attrs.nearestMode == "floor") ||
      (attrs.coordMode == "asymmetric" && attrs.nearestMode == "round_prefer_floor" && ky <= 1 && kx <= 1)
    if !coordNearestOk then
      throw s!"lowerOnnxToCore: Resize nearest unsupported combination coord='{attrs.coordMode}' nearest='{attrs.nearestMode}' scales=({sy}, {sx})"
    let (nv1, finVid, finSh, stageNds) :=
      emitResizeNearest baseName is3D c h w sy sx xVid st.nextVid
    pure ({ st with nextVid := nv1, mp := (outName, finVid, finSh, false) :: st.mp }, stageNds)
  else
    if ky > 1 || kx > 1 then
      throw s!"lowerOnnxToCore: Resize linear requires spatial scales in [1, 2], got ({sy}, {sx})"
    let isAsym := attrs.coordMode == "asymmetric"
    let kh := if sy == 2 then 3 else 1
    let pt := if sy == 2 then 1 else 0
    let kw := if sx == 2 then 3 else 1
    let pl := if sx == 2 then 1 else 0
    let wPhase := mkResizeLinearWeight c sx sy isAsym
    let outSh : List Nat := if is3D then [1, c, w * sx] else [1, c, h * sy, w * sx]
    let wVid := st.nextVid
    let outVid := st.nextVid + 1
    let wNd : IRNode CoreOp := {
      name := s!"{baseName}_lin_w"
      op := .const (.fp16 (tensorValToFp16Bytes wPhase))
      inputs := #[]
      outputs := #[(wVid, { shape := wPhase.shape.toArray, dtype := .fp16 })]
    }
    let pcNd : IRNode CoreOp := {
      name := baseName
      op := .phaseConv kh kw 1 1 #[pt, pl, pt, pl] c sx sy true false .none
      inputs := #[xVid, wVid]
      outputs := #[(outVid, { shape := outSh.toArray, dtype := .fp16 })]
    }
    pure ({ st with nextVid := st.nextVid + 2, mp := (outName, outVid, outSh, false) :: st.mp },
      [wNd, pcNd])

/-- Validate 2D `ConvTranspose` attributes and extract `(sy, sx, opY, opX, padY?, padX?,
    outShapeY?, outShapeX?)`. -/
def validateConvTranspose2DAttrs (attrs : OnnxConvTransposeAttrs)
    (cin cout kH kW groups : Nat) (bTv? : Option (TensorVal UInt16)) :
    Except String (Nat × Nat × Nat × Nat × Option (Nat × Nat) × Option (Nat × Nat) ×
      Option Nat × Option Nat) :=
  (match attrs.kernelShape? with
   | none => Except.ok ()
   | some ks =>
     match ks.toList with
     | [khA, kwA] =>
       if khA != (kH : Int) || kwA != (kW : Int) then
         Except.error s!"lowerOnnxToCore: ConvTranspose 2D kernel_shape [{khA}, {kwA}] != [{kH}, {kW}]"
       else Except.ok ()
     | _ => Except.error s!"lowerOnnxToCore: ConvTranspose 2D kernel_shape expected 2 ints, got {ks.size}") >>= fun () =>
  (match attrs.dilations? with
   | none => Except.ok ()
   | some ds =>
     match ds.toList with
     | [1, 1] => Except.ok ()
     | _ => Except.error s!"lowerOnnxToCore: ConvTranspose 2D unsupported dilations {ds.toList} (only [1, 1] supported)") >>= fun () =>
  (if cout == 0 || cout > 65535 then
     Except.error s!"lowerOnnxToCore: ConvTranspose 2D output channels {cout} out of range 1..65535"
   else Except.ok ()) >>= fun () =>
  (if !(groups == 1 || (groups == cin && cout == cin)) then
     Except.error s!"lowerOnnxToCore: ConvTranspose 2D unsupported group={groups} for cin={cin} cout={cout}"
   else Except.ok ()) >>= fun () =>
  (match bTv? with
   | none => Except.ok ()
   | some b =>
     if b.shape != [cout] then
       Except.error s!"lowerOnnxToCore: ConvTranspose 2D bias shape {b.shape} != [{cout}]"
     else Except.ok ()) >>= fun () =>
  (match attrs.strides? with
   | none => Except.ok (1, 1)
   | some st =>
     match st.toList with
     | [s0, s1] =>
       if (s0 != 1 && s0 != 2) || (s1 != 1 && s1 != 2) then
         Except.error s!"lowerOnnxToCore: ConvTranspose 2D unsupported strides [{s0}, {s1}] (only 1 or 2 supported)"
       else Except.ok (s0.toNat, s1.toNat)
     | _ => Except.error s!"lowerOnnxToCore: ConvTranspose 2D strides expected 2 ints, got {st.size}") >>= fun (sy, sx) =>
  (match attrs.outputPadding? with
   | none => Except.ok (0, 0)
   | some op =>
     match op.toList with
     | [o0, o1] =>
       if o0 < 0 || o1 < 0 then
         Except.error s!"lowerOnnxToCore: ConvTranspose 2D negative output_padding [{o0}, {o1}]"
       else Except.ok (o0.toNat, o1.toNat)
     | _ => Except.error s!"lowerOnnxToCore: ConvTranspose 2D output_padding expected 2 ints, got {op.size}") >>= fun (opY, opX) =>
  (match attrs.pads? with
   | none => Except.ok (none, none)
   | some ps =>
     match ps.toList with
     | [pt, pl, pb, pr] =>
       if pt < 0 || pl < 0 || pb < 0 || pr < 0 then
         Except.error s!"lowerOnnxToCore: ConvTranspose 2D negative pads [{pt}, {pl}, {pb}, {pr}]"
       else Except.ok (some (pt.toNat, pb.toNat), some (pl.toNat, pr.toNat))
     | _ => Except.error s!"lowerOnnxToCore: ConvTranspose 2D pads expected 4 ints, got {ps.size}") >>= fun (padY?, padX?) =>
  (match attrs.outputShape? with
   | none => Except.ok (none, none)
   | some os =>
     match os.toList with
     | [oh, ow] =>
       if oh <= 0 || ow <= 0 then
         Except.error s!"lowerOnnxToCore: ConvTranspose 2D non-positive output_shape [{oh}, {ow}]"
       else Except.ok (some oh.toNat, some ow.toNat)
     | _ => Except.error s!"lowerOnnxToCore: ConvTranspose 2D output_shape expected 2 ints, got {os.size}") >>= fun (outShapeY?, outShapeX?) =>
  Except.ok (sy, sx, opY, opX, padY?, padX?, outShapeY?, outShapeX?)

/-- Lower ONNX 2D `ConvTranspose` (`[1, Cin, Hin, Win]`, weight `[Cin, Cout/g, kH, kW]`, optional
    bias `[Cout]`) into exact polyphase `CoreOp.phaseConv` (+ optional trailing `.slice`),
    matching `evalOnnxConvTranspose2D` bit-for-bit. -/
def lowerConvTranspose2D (baseName : String) (attrs : OnnxConvTransposeAttrs)
    (xVid : ValueId) (xShape : List Nat) (wTv : TensorVal UInt16) (bTv? : Option (TensorVal UInt16))
    (nextVid : Nat) : Except String (Nat × ValueId × List Nat × List (IRNode CoreOp)) := do
  match xShape, wTv.shape with
  | [1, cin, hin, win], [cinW, coutPerG, kH, kW] =>
    if cin == 0 || hin == 0 || win == 0 || cinW == 0 || coutPerG == 0 || kH == 0 || kW == 0 then
      throw s!"lowerOnnxToCore: ConvTranspose 2D non-positive dims x={xShape} w={wTv.shape}"
    if cin > 65535 || hin > 65535 || win > 65535 then
      throw s!"lowerOnnxToCore: ConvTranspose 2D input dims exceed 65535 x={xShape}"
    if cinW != cin then
      throw s!"lowerOnnxToCore: ConvTranspose 2D weight dim 0 ({cinW}) != input channels ({cin})"
    let groups := attrs.group?.getD 1
    let cout := coutPerG * groups
    let (sy, sx, opY, opX, padY?, padX?, outShapeY?, outShapeX?) ←
      validateConvTranspose2DAttrs attrs cin cout kH kW groups bTv?
    let (outH, pT_orig, _) ← resolveOnnxConvTransposeAxisGeom "H" attrs.autoPad hin kH sy opY padY? outShapeY?
    let (outW, pL_orig, _) ← resolveOnnxConvTransposeAxisGeom "W" attrs.autoPad win kW sx opX padX? outShapeX?
    if outH > 65535 || outW > 65535 then
      throw s!"lowerOnnxToCore: ConvTranspose 2D output dims ({outH}, {outW}) exceed 65535"
    let (kFy, pTF, pBF, qConvY) ← resolveConvTransposePolyphaseAxis "H" hin kH sy pT_orig outH 16
    let (kFx0, pLF0, pRF0, qConvX) ← resolveConvTransposePolyphaseAxis "W" win kW sx pL_orig outW 8
    let isDw := groups == cin && cout == cin && cin > 1
    let (kFx, pLF, pRF) :=
      if isDw && kFy == 1 && kFx0 == 1 then (3, 1, 1) else (kFx0, pLF0, pRF0)
    let cinWPhase := if isDw then 1 else cin
    let wPhase := mkConvTranspose2DPhaseWeight cout cinWPhase kH kW sy sx pT_orig pL_orig kFy kFx pTF pLF isDw wTv
    let bPhase? := bTv?.map (expandConvTransposeBias cout (sy * sx))
    let phaseH := qConvY * sy
    let phaseW := qConvX * sx
    let wVid := nextVid
    let wNd : IRNode CoreOp := {
      name := s!"{baseName}_w"
      op := .const (.fp16 (tensorValToFp16Bytes wPhase))
      inputs := #[]
      outputs := #[(wVid, { shape := wPhase.shape.toArray, dtype := .fp16 })]
    }
    let (nv1, pcIns, wbNds) :=
      match bPhase? with
      | none => (nextVid + 1, #[xVid, wVid], [wNd])
      | some bPhase =>
        let bVid := nextVid + 1
        let bNd : IRNode CoreOp := {
          name := s!"{baseName}_b"
          op := .const (.fp16 (tensorValToFp16Bytes bPhase))
          inputs := #[]
          outputs := #[(bVid, { shape := bPhase.shape.toArray, dtype := .fp16 })]
        }
        (nextVid + 2, #[xVid, wVid, bVid], [wNd, bNd])
    let fullVid := nv1
    let pcNd : IRNode CoreOp := {
      name := if phaseH == outH && phaseW == outW then baseName else s!"{baseName}_pc"
      op := .phaseConv kFy kFx 1 1 #[pTF, pLF, pBF, pRF] groups sx sy false bPhase?.isSome .none
      inputs := pcIns
      outputs := #[(fullVid, { shape := #[1, cout, phaseH, phaseW], dtype := .fp16 })]
    }
    if phaseH == outH && phaseW == outW then
      pure (nv1 + 1, fullVid, [1, cout, outH, outW], wbNds ++ [pcNd])
    else
      let outVid := nv1 + 1
      let slNd : IRNode CoreOp := {
        name := baseName
        op := .slice #[0, 0, 0, 0] #[1, cout, outH, outW] #[1, 1, 1, 1]
        inputs := #[fullVid]
        outputs := #[(outVid, { shape := #[1, cout, outH, outW], dtype := .fp16 })]
      }
      pure (nv1 + 2, outVid, [1, cout, outH, outW], wbNds ++ [pcNd, slNd])
  | _, _ =>
    throw s!"lowerOnnxToCore: ConvTranspose 2D expects 4D input and weight, got x={xShape} w={wTv.shape}"

/-- Validate 1D `ConvTranspose` attributes and extract `(sx, opX, padX?, outShapeX?)`. -/
def validateConvTranspose1DAttrs (attrs : OnnxConvTransposeAttrs)
    (cin cout kW groups : Nat) (bTv? : Option (TensorVal UInt16)) :
    Except String (Nat × Nat × Option (Nat × Nat) × Option Nat) :=
  (match attrs.kernelShape? with
   | none => Except.ok ()
   | some ks =>
     match ks.toList with
     | [kwA] =>
       if kwA != (kW : Int) then
         Except.error s!"lowerOnnxToCore: ConvTranspose 1D kernel_shape [{kwA}] != [{kW}]"
       else Except.ok ()
     | _ => Except.error s!"lowerOnnxToCore: ConvTranspose 1D kernel_shape expected 1 int, got {ks.size}") >>= fun () =>
  (match attrs.dilations? with
   | none => Except.ok ()
   | some ds =>
     match ds.toList with
     | [1] => Except.ok ()
     | _ => Except.error s!"lowerOnnxToCore: ConvTranspose 1D unsupported dilations {ds.toList} (only [1] supported)") >>= fun () =>
  (if cout == 0 || cout > 65535 then
     Except.error s!"lowerOnnxToCore: ConvTranspose 1D output channels {cout} out of range 1..65535"
   else Except.ok ()) >>= fun () =>
  (if !(groups == 1 || (groups == cin && cout == cin)) then
     Except.error s!"lowerOnnxToCore: ConvTranspose 1D unsupported group={groups} for cin={cin} cout={cout}"
   else Except.ok ()) >>= fun () =>
  (match bTv? with
   | none => Except.ok ()
   | some b =>
     if b.shape != [cout] then
       Except.error s!"lowerOnnxToCore: ConvTranspose 1D bias shape {b.shape} != [{cout}]"
     else Except.ok ()) >>= fun () =>
  (match attrs.strides? with
   | none => Except.ok 1
   | some st =>
     match st.toList with
     | [s0] =>
       if s0 <= 0 || s0 > 128 then
         Except.error s!"lowerOnnxToCore: ConvTranspose 1D unsupported stride [{s0}] (expected 1..128)"
       else Except.ok s0.toNat
     | _ => Except.error s!"lowerOnnxToCore: ConvTranspose 1D strides expected 1 int, got {st.size}") >>= fun sx =>
  (match attrs.outputPadding? with
   | none => Except.ok 0
   | some op =>
     match op.toList with
     | [o0] =>
       if o0 < 0 then
         Except.error s!"lowerOnnxToCore: ConvTranspose 1D negative output_padding [{o0}]"
       else Except.ok o0.toNat
     | _ => Except.error s!"lowerOnnxToCore: ConvTranspose 1D output_padding expected 1 int, got {op.size}") >>= fun opX =>
  (match attrs.pads? with
   | none => Except.ok none
   | some ps =>
     match ps.toList with
     | [pl, pr] =>
       if pl < 0 || pr < 0 then
         Except.error s!"lowerOnnxToCore: ConvTranspose 1D negative pads [{pl}, {pr}]"
       else Except.ok (some (pl.toNat, pr.toNat))
     | _ => Except.error s!"lowerOnnxToCore: ConvTranspose 1D pads expected 2 ints, got {ps.size}") >>= fun padX? =>
  (match attrs.outputShape? with
   | none => Except.ok none
   | some os =>
     match os.toList with
     | [ow] =>
       if ow <= 0 then
         Except.error s!"lowerOnnxToCore: ConvTranspose 1D non-positive output_shape [{ow}]"
       else Except.ok (some ow.toNat)
     | _ => Except.error s!"lowerOnnxToCore: ConvTranspose 1D output_shape expected 1 int, got {os.size}") >>= fun outShapeX? =>
  Except.ok (sx, opX, padX?, outShapeX?)

/-- C-as-W contiguous phase interleave `[1, cout, sx, qConvX] → [1, cout, outW]` (`outW ≤ qConvX * sx`)
    when `cout % 32 == 0`, `cout ≤ 512`, and `qConvX * sx ≤ 32000`:
    `emitChunkedTransposeC4D #[0, 3, 2, 1]` (`[1, qConvX, sx, cout]`, exact `rowStride = 2 * cout`)
    → single-task `.reshape #[1, qConvX * sx, 1, cout]`
    → optional aliasable C-slice `[0, outW)`
    → `emitChunkedTransposeC4D #[0, 3, 2, 1]` (`[1, cout, 1, outW]`)
    → zero-copy `.reshape #[1, cout, outW]`. -/
def emitPhaseInterleaveCasW (baseName : String) (inVid : ValueId)
    (cout sx qConvX outW nextVid : Nat) : Nat × ValueId × List (IRNode CoreOp) :=
  let phaseW := qConvX * sx
  let (nv1, vTr1, tr1Nds) :=
    emitChunkedTransposeC4D s!"{baseName}_cw1" inVid cout sx qConvX qConvX sx #[0, 3, 2, 1] nextVid
  let vFlat := nv1
  let rFlatNd : IRNode CoreOp := {
    name := s!"{baseName}_cwf"
    op := .reshape #[1, phaseW, 1, cout]
    inputs := #[vTr1]
    outputs := #[(vFlat, { shape := #[1, phaseW, 1, cout], dtype := .fp16 })]
  }
  let (nv2, vTrim, trimNds) :=
    if phaseW == outW then
      (nv1 + 1, vFlat, [])
    else
      let slVid := nv1 + 1
      let slNd : IRNode CoreOp := {
        name := s!"{baseName}_cwsl"
        op := .slice #[0, 0, 0, 0] #[1, outW, 1, cout] #[1, 1, 1, 1]
        inputs := #[vFlat]
        outputs := #[(slVid, { shape := #[1, outW, 1, cout], dtype := .fp16 })]
      }
      (nv1 + 2, slVid, [slNd])
  let (nv3, v4d, tr2Nds) :=
    emitChunkedTransposeC4D s!"{baseName}_cw2" vTrim outW 1 cout cout 1 #[0, 3, 2, 1] nv2
  let outVid := nv3
  let rOutNd : IRNode CoreOp := {
    name := baseName
    op := .reshape #[1, cout, outW]
    inputs := #[v4d]
    outputs := #[(outVid, { shape := #[1, cout, outW], dtype := .fp16 })]
  }
  (nv3 + 1, outVid, tr1Nds ++ [rFlatNd] ++ trimNds ++ tr2Nds ++ [rOutNd])

/-- Lower ONNX 1D `ConvTranspose` (`[1, Cin, Win]`, weight `[Cin, Cout/g, kW]`, optional bias
    `[Cout]`) across all 3 polyphase branches (`sx ∈ {1, 2}` with `kFx ≤ 8`, `sx ∈ {1, 2}` with
    `9 ≤ kFx ≤ 16`, and dense `3 ≤ sx ≤ 128`), matching `evalOnnxConvTranspose1D` bit-for-bit. -/
def lowerConvTranspose1D (baseName : String) (attrs : OnnxConvTransposeAttrs)
    (xVid : ValueId) (xShape : List Nat) (wTv : TensorVal UInt16) (bTv? : Option (TensorVal UInt16))
    (nextVid : Nat) : Except String (Nat × ValueId × List Nat × List (IRNode CoreOp)) := do
  match xShape, wTv.shape with
  | [1, cin, win], [cinW, coutPerG, kW] =>
    if cin == 0 || win == 0 || cinW == 0 || coutPerG == 0 || kW == 0 then
      throw s!"lowerOnnxToCore: ConvTranspose 1D non-positive dims x={xShape} w={wTv.shape}"
    if cin > 65535 || win > 65535 then
      throw s!"lowerOnnxToCore: ConvTranspose 1D input dims exceed 65535 x={xShape}"
    if cinW != cin then
      throw s!"lowerOnnxToCore: ConvTranspose 1D weight dim 0 ({cinW}) != input channels ({cin})"
    let groups := attrs.group?.getD 1
    let cout := coutPerG * groups
    let (sx, opX, padX?, outShapeX?) ←
      validateConvTranspose1DAttrs attrs cin cout kW groups bTv?
    let (outW, pL_orig, _) ← resolveOnnxConvTransposeAxisGeom "W" attrs.autoPad win kW sx opX padX? outShapeX?
    if outW > 65535 then
      throw s!"lowerOnnxToCore: ConvTranspose 1D output width {outW} exceeds 65535"
    let (kFx0, pLF0, pRF0, qConvX) ← resolveConvTransposePolyphaseAxis "W" win kW sx pL_orig outW 16
    let isDw := groups == cin && cout == cin && cin > 1
    if sx == 1 || sx == 2 then
      let (kFx, pLF, pRF) := if isDw && kFx0 == 1 then (3, 1, 1) else (kFx0, pLF0, pRF0)
      let cinWPhase := if isDw then 1 else cin
      let bPhase? := bTv?.map (expandConvTransposeBias cout sx)
      let phaseW := qConvX * sx
      if kFx <= 8 then
        let wPhase := mkConvTranspose1DPhaseWeight cout cinWPhase kW sx pL_orig kFx pLF isDw false wTv
        let wVid := nextVid
        let wNd : IRNode CoreOp := {
          name := s!"{baseName}_w"
          op := .const (.fp16 (tensorValToFp16Bytes wPhase))
          inputs := #[]
          outputs := #[(wVid, { shape := wPhase.shape.toArray, dtype := .fp16 })]
        }
        let (nv1, pcIns, wbNds) :=
          match bPhase? with
          | none => (nextVid + 1, #[xVid, wVid], [wNd])
          | some bPhase =>
            let bVid := nextVid + 1
            let bNd : IRNode CoreOp := {
              name := s!"{baseName}_b"
              op := .const (.fp16 (tensorValToFp16Bytes bPhase))
              inputs := #[]
              outputs := #[(bVid, { shape := bPhase.shape.toArray, dtype := .fp16 })]
            }
            (nextVid + 2, #[xVid, wVid, bVid], [wNd, bNd])
        let fullVid := nv1
        let pcNd : IRNode CoreOp := {
          name := if phaseW == outW then baseName else s!"{baseName}_pc"
          op := .phaseConv 1 kFx 1 1 #[0, pLF, 0, pRF] groups sx 1 false bPhase?.isSome .none
          inputs := pcIns
          outputs := #[(fullVid, { shape := #[1, cout, phaseW], dtype := .fp16 })]
        }
        if phaseW == outW then
          pure (nv1 + 1, fullVid, [1, cout, outW], wbNds ++ [pcNd])
        else
          let outVid := nv1 + 1
          let slNd : IRNode CoreOp := {
            name := baseName
            op := .slice #[0, 0, 0] #[1, cout, outW] #[1, 1, 1]
            inputs := #[fullVid]
            outputs := #[(outVid, { shape := #[1, cout, outW], dtype := .fp16 })]
          }
          pure (nv1 + 2, outVid, [1, cout, outW], wbNds ++ [pcNd, slNd])
      else
        let x4Vid := nextVid
        let xTVid := nextVid + 1
        let x4Nd : IRNode CoreOp := {
          name := s!"{baseName}_x4"
          op := .reshape #[1, cin, 1, win]
          inputs := #[xVid]
          outputs := #[(x4Vid, { shape := #[1, cin, 1, win], dtype := .fp16 })]
        }
        let xTNd : IRNode CoreOp := {
          name := s!"{baseName}_xt"
          op := .transpose #[0, 1, 3, 2]
          inputs := #[x4Vid]
          outputs := #[(xTVid, { shape := #[1, cin, win, 1], dtype := .fp16 })]
        }
        let wPhase := mkConvTranspose1DPhaseWeight cout cinWPhase kW sx pL_orig kFx pLF isDw true wTv
        let wVid := nextVid + 2
        let wNd : IRNode CoreOp := {
          name := s!"{baseName}_w"
          op := .const (.fp16 (tensorValToFp16Bytes wPhase))
          inputs := #[]
          outputs := #[(wVid, { shape := wPhase.shape.toArray, dtype := .fp16 })]
        }
        let (nv1, pcIns, wbNds) :=
          match bPhase? with
          | none => (nextVid + 3, #[xTVid, wVid], [x4Nd, xTNd, wNd])
          | some bPhase =>
            let bVid := nextVid + 3
            let bNd : IRNode CoreOp := {
              name := s!"{baseName}_b"
              op := .const (.fp16 (tensorValToFp16Bytes bPhase))
              inputs := #[]
              outputs := #[(bVid, { shape := bPhase.shape.toArray, dtype := .fp16 })]
            }
            (nextVid + 4, #[xTVid, wVid, bVid], [x4Nd, xTNd, wNd, bNd])
        let yTFullVid := nv1
        let pcNd : IRNode CoreOp := {
          name := s!"{baseName}_pc"
          op := .phaseConv kFx 1 1 1 #[pLF, 0, pRF, 0] groups 1 sx false bPhase?.isSome .none
          inputs := pcIns
          outputs := #[(yTFullVid, { shape := #[1, cout, phaseW, 1], dtype := .fp16 })]
        }
        let (nv2, yTSlVid, slNds) :=
          if phaseW == outW then
            (nv1 + 1, yTFullVid, [])
          else
            let sVid := nv1 + 1
            let sNd : IRNode CoreOp := {
              name := s!"{baseName}_hsl"
              op := .slice #[0, 0, 0, 0] #[1, cout, outW, 1] #[1, 1, 1, 1]
              inputs := #[yTFullVid]
              outputs := #[(sVid, { shape := #[1, cout, outW, 1], dtype := .fp16 })]
            }
            (nv1 + 2, sVid, [sNd])
        let (nv3, y4Vid, y4Nds) :=
          emitChunkedTransposeHW s!"{baseName}_yt" yTSlVid cout outW 1 nv2
        let y3Vid := nv3
        let y3Nd : IRNode CoreOp := {
          name := baseName
          op := .reshape #[1, cout, outW]
          inputs := #[y4Vid]
          outputs := #[(y3Vid, { shape := #[1, cout, outW], dtype := .fp16 })]
        }
        pure (nv3 + 1, y3Vid, [1, cout, outW], wbNds ++ [pcNd] ++ slNds ++ y4Nds ++ [y3Nd])
    else
      if groups != 1 then
        throw s!"lowerOnnxToCore: ConvTranspose 1D stride={sx} > 2 requires group=1, got {groups}"
      let coutExp := cout * sx
      if coutExp > 65535 then
        throw s!"lowerOnnxToCore: ConvTranspose 1D expanded channels {coutExp} exceed 65535"
      let x4Vid := nextVid
      let x4Nd : IRNode CoreOp := {
        name := s!"{baseName}_x4"
        op := .reshape #[1, cin, 1, win]
        inputs := #[xVid]
        outputs := #[(x4Vid, { shape := #[1, cin, 1, win], dtype := .fp16 })]
      }
      let bExp? := bTv?.map (expandConvTransposeBias cout sx)
      let (nvConv, yConv4Vid, convNds) :=
        if kFx0 <= 8 then
          let wExp := mkConvTranspose1DPhaseWeight cout cin kW sx pL_orig kFx0 pLF0 false false wTv
          let wVid := nextVid + 1
          let wNd : IRNode CoreOp := {
            name := s!"{baseName}_w"
            op := .const (.fp16 (tensorValToFp16Bytes wExp))
            inputs := #[]
            outputs := #[(wVid, { shape := wExp.shape.toArray, dtype := .fp16 })]
          }
          let (nvW, cIns, wbNds) :=
            match bExp? with
            | none => (nextVid + 2, #[x4Vid, wVid], [x4Nd, wNd])
            | some bExp =>
              let bVid := nextVid + 2
              let bNd : IRNode CoreOp := {
                name := s!"{baseName}_b"
                op := .const (.fp16 (tensorValToFp16Bytes bExp))
                inputs := #[]
                outputs := #[(bVid, { shape := bExp.shape.toArray, dtype := .fp16 })]
              }
              (nextVid + 3, #[x4Vid, wVid, bVid], [x4Nd, wNd, bNd])
          let cVid := nvW
          let cNd : IRNode CoreOp := {
            name := s!"{baseName}_conv"
            op := .conv 1 kFx0 1 1 #[0, pLF0, 0, pRF0] 1 bExp?.isSome .none
            inputs := cIns
            outputs := #[(cVid, { shape := #[1, coutExp, 1, qConvX], dtype := .fp16 })]
          }
          (nvW + 1, cVid, wbNds ++ [cNd])
        else
          let xTVid := nextVid + 1
          let xTNd : IRNode CoreOp := {
            name := s!"{baseName}_xt"
            op := .transpose #[0, 1, 3, 2]
            inputs := #[x4Vid]
            outputs := #[(xTVid, { shape := #[1, cin, win, 1], dtype := .fp16 })]
          }
          let wExp := mkConvTranspose1DPhaseWeight cout cin kW sx pL_orig kFx0 pLF0 false true wTv
          let wVid := nextVid + 2
          let wNd : IRNode CoreOp := {
            name := s!"{baseName}_w"
            op := .const (.fp16 (tensorValToFp16Bytes wExp))
            inputs := #[]
            outputs := #[(wVid, { shape := wExp.shape.toArray, dtype := .fp16 })]
          }
          let (nvW, cIns, wbNds) :=
            match bExp? with
            | none => (nextVid + 3, #[xTVid, wVid], [x4Nd, xTNd, wNd])
            | some bExp =>
              let bVid := nextVid + 3
              let bNd : IRNode CoreOp := {
                name := s!"{baseName}_b"
                op := .const (.fp16 (tensorValToFp16Bytes bExp))
                inputs := #[]
                outputs := #[(bVid, { shape := bExp.shape.toArray, dtype := .fp16 })]
              }
              (nextVid + 4, #[xTVid, wVid, bVid], [x4Nd, xTNd, wNd, bNd])
          let yTVid := nvW
          let cNd : IRNode CoreOp := {
            name := s!"{baseName}_conv"
            op := .conv kFx0 1 1 1 #[pLF0, 0, pRF0, 0] 1 bExp?.isSome .none
            inputs := cIns
            outputs := #[(yTVid, { shape := #[1, coutExp, qConvX, 1], dtype := .fp16 })]
          }
          let (nvTr, ycVid, trBackNds) :=
            emitChunkedTransposeHW s!"{baseName}_ct" yTVid coutExp qConvX 1 (nvW + 1)
          (nvTr, ycVid, wbNds ++ [cNd] ++ trBackNds)
      let phaseW := qConvX * sx
      let y4PhVid := nvConv
      let y4PhNd : IRNode CoreOp := {
        name := s!"{baseName}_ph_r"
        op := .reshape #[1, cout, sx, qConvX]
        inputs := #[yConv4Vid]
        outputs := #[(y4PhVid, { shape := #[1, cout, sx, qConvX], dtype := .fp16 })]
      }
      if cout % 32 == 0 && cout <= 512 && phaseW <= 32000 then
        let (nvOut, outVid, interNds) :=
          emitPhaseInterleaveCasW baseName y4PhVid cout sx qConvX outW (nvConv + 1)
        pure (nvOut, outVid, [1, cout, outW], convNds ++ [y4PhNd] ++ interNds)
      else
        let y4TrVid := nvConv + 1
        let y4TrNd : IRNode CoreOp := {
          name := s!"{baseName}_ph_t"
          op := .transpose #[0, 1, 3, 2]
          inputs := #[y4PhVid]
          outputs := #[(y4TrVid, { shape := #[1, cout, qConvX, sx], dtype := .fp16 })]
        }
        let flatName := if phaseW == outW then baseName else s!"{baseName}_ph_u"
        let (nvFlat, y3FullVid, flatNds) :=
          emitFlattenHWScalable flatName y4TrVid cout qConvX sx [1, cout, phaseW] (nvConv + 2)
        if phaseW == outW then
          pure (nvFlat, y3FullVid, [1, cout, outW], convNds ++ [y4PhNd, y4TrNd] ++ flatNds)
        else
          let outVid := nvFlat
          let slNd : IRNode CoreOp := {
            name := baseName
            op := .slice #[0, 0, 0] #[1, cout, outW] #[1, 1, 1]
            inputs := #[y3FullVid]
            outputs := #[(outVid, { shape := #[1, cout, outW], dtype := .fp16 })]
          }
          pure (nvFlat + 1, outVid, [1, cout, outW], convNds ++ [y4PhNd, y4TrNd] ++ flatNds ++ [slNd])
  | _, _ =>
    throw s!"lowerOnnxToCore: ConvTranspose 1D expects 3D input and weight, got x={xShape} w={wTv.shape}"

/-- Look up optional static FP16 bias tensor for `ConvTranspose`. -/
def lookupConvTransposeBias (st : LowerState) (bName? : Option String) :
    Except String (Option (TensorVal UInt16)) :=
  match bName? with
  | none => pure none
  | some bn =>
    match lookupStaticFp16TensorVal? st bn with
    | some b => pure (some b)
    | none => throw s!"lowerOnnxToCore: ConvTranspose bias '{bn}' must be a static FP16 tensor"

/-- Dispatch `ConvTranspose` lowering to 2D or 1D based on input rank. -/
def dispatchConvTranspose (baseName : String) (attrs : OnnxConvTransposeAttrs)
    (xVid : ValueId) (xShape : List Nat) (wTv : TensorVal UInt16) (bTv? : Option (TensorVal UInt16))
    (nextVid : Nat) : Except String (Nat × ValueId × List Nat × List (IRNode CoreOp)) :=
  if xShape.length == 4 then
    lowerConvTranspose2D baseName attrs xVid xShape wTv bTv? nextVid
  else if xShape.length == 3 then
    lowerConvTranspose1D baseName attrs xVid xShape wTv bTv? nextVid
  else
    throw s!"lowerOnnxToCore: ConvTranspose expects 4D [1, C, H, W] or 3D [1, C, W] input, got {xShape}"

/-- Lower ONNX `ConvTranspose` (opset ≥ 1, 2D `[1, C, H, W]` or 1D `[1, C, W]` FP16) with static
    FP16 weight and optional static FP16 bias. -/
def lowerConvTranspose (st : LowerState) (nd : OnnxNode) :
    Except String (LowerState × List (IRNode CoreOp)) := do
  if (nd.inputs.size != 2 && nd.inputs.size != 3) || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: ConvTranspose expects 2 or 3 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let attrs ← parseOnnxConvTransposeAttrsAux {} nd.attributes.toList
  let xName := nd.inputs[0]!
  let wName := nd.inputs[1]!
  let bName? : Option String :=
    if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none
  let outName := nd.outputs[0]!
  let (xVid, xShape) ← lookupActivation "ConvTranspose" st.mp xName
  let some wTv := lookupStaticFp16TensorVal? st wName
    | throw s!"lowerOnnxToCore: ConvTranspose weight '{wName}' must be a static FP16 tensor"
  let bTv? ← lookupConvTransposeBias st bName?
  let baseName := if nd.name.isEmpty then outName else nd.name
  let (nv1, outVid, outSh, nds) ← dispatchConvTranspose baseName attrs xVid xShape wTv bTv? st.nextVid
  pure ({ st with nextVid := nv1, mp := (outName, outVid, outSh, false) :: st.mp }, nds)

-- ============================================================================
-- Reflect-Mode Spatial/1D Pad Lowering (Pure Bit-Exact CoreIR Views)
-- ============================================================================

/-- Emit single-row H-axis slices `[1, c, 1, w]` for each row index in `rows`, returning
    `(nextVid', sliceVids, sliceNodes)`. -/
def emitReflectRowSlices (baseName : String) (inVid : ValueId) (c w : Nat) :
    List Nat → Nat → Nat × List ValueId × List (IRNode CoreOp)
  | [], nextVid => (nextVid, [], [])
  | r :: rest, nextVid =>
    let slVid := nextVid
    let slNd : IRNode CoreOp := {
      name := s!"{baseName}_r_{r}_{nextVid}"
      op := .slice #[0, 0, r, 0] #[1, c, r + 1, w] #[1, 1, 1, 1]
      inputs := #[inVid]
      outputs := #[(slVid, { shape := #[1, c, 1, w], dtype := .fp16 })]
    }
    let (nv', vidsRest, ndsRest) := emitReflectRowSlices baseName inVid c w rest (nextVid + 1)
    (nv', slVid :: vidsRest, slNd :: ndsRest)

/-- Emit exact bit-preserving H-axis reflect padding `[1, c, h, w] → [1, c, h + pT + pB, w]`
    (`pT < h`, `pB < h`, `pT > 0 || pB > 0`) using single-row H-slices + `.concat 2`. -/
def emitReflectH (baseName : String) (inVid : ValueId) (c h w pT pB nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  let topRows := (List.range pT).map (fun k => pT - k)
  let botRows := (List.range pB).map (fun k => h - 2 - k)
  let (nv1, topVids, topNds) := emitReflectRowSlices s!"{baseName}_t" inVid c w topRows nextVid
  let (nv2, botVids, botNds) := emitReflectRowSlices s!"{baseName}_b" inVid c w botRows nv1
  let outVid := nv2
  let catNd : IRNode CoreOp := {
    name := baseName
    op := .concat 2
    inputs := (topVids ++ [inVid] ++ botVids).toArray
    outputs := #[(outVid, { shape := #[1, c, h + pT + pB, w], dtype := .fp16 })]
  }
  (nv2 + 1, outVid, topNds ++ botNds ++ [catNd])

/-- Emit single-channel C-axis slices `[1, 1, 1, w]` for each channel index in `chs`, returning
    `(nextVid', sliceVids, sliceNodes)`. -/
def emitReflectChanSlices (baseName : String) (inVid : ValueId) (w : Nat) :
    List Nat → Nat → Nat × List ValueId × List (IRNode CoreOp)
  | [], nextVid => (nextVid, [], [])
  | ch :: rest, nextVid =>
    let slVid := nextVid
    let slNd : IRNode CoreOp := {
      name := s!"{baseName}_c_{ch}_{nextVid}"
      op := .slice #[0, ch, 0, 0] #[1, ch + 1, 1, w] #[1, 1, 1, 1]
      inputs := #[inVid]
      outputs := #[(slVid, { shape := #[1, 1, 1, w], dtype := .fp16 })]
    }
    let (nv', vidsRest, ndsRest) := emitReflectChanSlices baseName inVid w rest (nextVid + 1)
    (nv', slVid :: vidsRest, slNd :: ndsRest)

/-- Emit exact bit-preserving C-axis reflect padding `[1, c, 1, w] → [1, c + pL + pR, 1, w]`
    (`pL < c`, `pR < c`, `pL > 0 || pR > 0`) using aliasable single-channel C-slices + `.concat 1`. -/
def emitReflectC (baseName : String) (inVid : ValueId) (c w pL pR nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  let leftChs := (List.range pL).map (fun k => pL - k)
  let rightChs := (List.range pR).map (fun k => c - 2 - k)
  let (nv1, leftVids, leftNds) := emitReflectChanSlices s!"{baseName}_l" inVid w leftChs nextVid
  let (nv2, rightVids, rightNds) := emitReflectChanSlices s!"{baseName}_r" inVid w rightChs nv1
  let outVid := nv2
  let catNd : IRNode CoreOp := {
    name := baseName
    op := .concat 1
    inputs := (leftVids ++ [inVid] ++ rightVids).toArray
    outputs := #[(outVid, { shape := #[1, c + pL + pR, 1, w], dtype := .fp16 })]
  }
  (nv2 + 1, outVid, leftNds ++ rightNds ++ [catNd])

/-- Emit exact bit-preserving C-as-W 1D reflect padding `[1, c, 1, w] → [1, c, 1, w + pL + pR]`
    when `c % 32 == 0`, `c ≤ 512`, and `w + pL + pR ≤ 32000` (eliminating W=1 row-stride bloat):
    `emitChunkedTransposeC4D #[0, 3, 2, 1]` (`[1, w, 1, c]`)
    → `emitReflectC` (`[1, w + pL + pR, 1, c]`)
    → `emitChunkedTransposeC4D #[0, 3, 2, 1]` (`[1, c, 1, w + pL + pR]`). -/
def emitReflectWCasW (baseName : String) (inVid : ValueId) (c w pL pR nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  let (nv1, vTr1, tr1Nds) :=
    emitChunkedTransposeC4D s!"{baseName}_cw1" inVid c 1 w w 1 #[0, 3, 2, 1] nextVid
  let (nv2, vRef, refNds) := emitReflectC s!"{baseName}_wc" vTr1 w c pL pR nv1
  let (nv3, vOut, tr2Nds) :=
    emitChunkedTransposeC4D baseName vRef (w + pL + pR) 1 c c 1 #[0, 3, 2, 1] nv2
  (nv3, vOut, tr1Nds ++ refNds ++ tr2Nds)

/-- Emit exact bit-preserving W-axis reflect padding `[1, c, h, w] → [1, c, h, w + pL + pR]`
    (`pL < w`, `pR < w`, `pL > 0 || pR > 0`), using C-as-W contiguous lowering when
    `h == 1 && c % 32 == 0 && c ≤ 512 && w + pL + pR ≤ 32000` and
    `emitChunkedTransposeHW → emitReflectH → emitChunkedTransposeHW` otherwise. -/
def emitReflectW (baseName : String) (inVid : ValueId) (c h w pL pR nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  if h == 1 && c % 32 == 0 && c <= 512 && w + pL + pR <= 32000 then
    emitReflectWCasW baseName inVid c w pL pR nextVid
  else
    let (nv1, vTr1, tr1Nds) := emitChunkedTransposeHW s!"{baseName}_wt1" inVid c h w nextVid
    let (nv2, vRef, refNds) := emitReflectH s!"{baseName}_wh" vTr1 c w h pL pR nv1
    let (nv3, vOut, tr2Nds) := emitChunkedTransposeHW baseName vRef c (w + pL + pR) h nv2
    (nv3, vOut, tr1Nds ++ refNds ++ tr2Nds)

/-- Lower ONNX `Pad` with `mode = "reflect"` (opset ≥ 11, 3D `[1, C, W]` with `pL, pR < W` or
    4D `[1, C, H, W]` with `pT, pB < H`, `pL, pR < W`, zero non-spatial pads, no `constant_value`)
    using pure bit-exact CoreIR view ops matching `evalOnnxPadReflect` across all 65,536 bit patterns. -/
def lowerPadReflect (opset : Int) (st : LowerState) (nd : OnnxNode) :
    Except String (LowerState × List (IRNode CoreOp)) := do
  if opset < 11 then
    throw s!"lowerOnnxToCore: Pad(reflect) requires opset >= 11, got {opset}"
  if (nd.inputs.size != 2 && nd.inputs.size != 3) || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: Pad(reflect) expects 2 or 3 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then
    throw s!"lowerOnnxToCore: Pad(reflect) does not support non-empty constant_value '{nd.inputs[2]!}'"
  let _ ← parseOnnxPadReflectAttrs nd.attributes.toList
  let dataName := nd.inputs[0]!
  let padsName := nd.inputs[1]!
  let outName := nd.outputs[0]!
  let (xVid, xShape) ← lookupActivation "Pad(reflect)" st.mp dataName
  let some padsSpec := onnxInt64EnvLookup st.int64Inits padsName
    | throw s!"lowerOnnxToCore: Pad(reflect) pads input '{padsName}' must be a static INT64 initializer"
  if padsSpec.shape.length != 1 then
    throw s!"lowerOnnxToCore: Pad(reflect) pads initializer '{padsName}' must be 1D, got shape {padsSpec.shape}"
  let padsNat ← parseNonNegPadList padsSpec.values.toList
  let baseName := if nd.name.isEmpty then outName else nd.name
  match xShape with
  | [1, c, w] =>
    if c == 0 || w == 0 || c > 65535 || w > 65535 then
      throw s!"lowerOnnxToCore: Pad(reflect) 3D input dims out of range [1, {c}, {w}]"
    match padsNat with
    | [pN0, pC0, pL, pN1, pC1, pR] =>
      if pN0 != 0 || pN1 != 0 || pC0 != 0 || pC1 != 0 then
        throw s!"lowerOnnxToCore: Pad(reflect) 3D non-spatial pads must be 0, got [{pN0}, {pC0}, {pN1}, {pC1}]"
      if pL >= w || pR >= w then
        throw s!"lowerOnnxToCore: Pad(reflect) 3D spatial pads [{pL}, {pR}] must be < W={w}"
      let wOut := w + pL + pR
      if wOut == 0 || wOut > 65535 then
        throw s!"lowerOnnxToCore: Pad(reflect) 3D output width {wOut} out of range [1, 65535]"
      if pL == 0 && pR == 0 then
        pure ({ st with mp := (outName, xVid, [1, c, w], false) :: st.mp }, [])
      else
        let v4In := st.nextVid
        let rInNd : IRNode CoreOp := {
          name := s!"{baseName}_in4d"
          op := .reshape #[1, c, 1, w]
          inputs := #[xVid]
          outputs := #[(v4In, { shape := #[1, c, 1, w], dtype := .fp16 })]
        }
        let (nv1, v4Out, refNds) := emitReflectW s!"{baseName}_rw" v4In c 1 w pL pR (st.nextVid + 1)
        let vOut := nv1
        let rOutNd : IRNode CoreOp := {
          name := baseName
          op := .reshape #[1, c, wOut]
          inputs := #[v4Out]
          outputs := #[(vOut, { shape := #[1, c, wOut], dtype := .fp16 })]
        }
        pure ({ st with nextVid := nv1 + 1, mp := (outName, vOut, [1, c, wOut], false) :: st.mp },
          rInNd :: refNds ++ [rOutNd])
    | _ =>
      throw s!"lowerOnnxToCore: Pad(reflect) 3D pads initializer '{padsName}' must have length 6, got {padsNat.length}"
  | [1, c, h, w] =>
    if c == 0 || h == 0 || w == 0 || c > 65535 || h > 65535 || w > 65535 then
      throw s!"lowerOnnxToCore: Pad(reflect) 4D input dims out of range [1, {c}, {h}, {w}]"
    match padsNat with
    | [pN0, pC0, pT, pL, pN1, pC1, pB, pR] =>
      if pN0 != 0 || pN1 != 0 || pC0 != 0 || pC1 != 0 then
        throw s!"lowerOnnxToCore: Pad(reflect) 4D non-spatial pads must be 0, got [{pN0}, {pC0}, {pN1}, {pC1}]"
      if pT >= h || pB >= h || pL >= w || pR >= w then
        throw s!"lowerOnnxToCore: Pad(reflect) 4D spatial pads [{pT}, {pL}, {pB}, {pR}] must be < (H={h}, W={w})"
      let hOut := h + pT + pB
      let wOut := w + pL + pR
      if hOut == 0 || wOut == 0 || hOut > 65535 || wOut > 65535 then
        throw s!"lowerOnnxToCore: Pad(reflect) 4D output dims out of range [1, {c}, {hOut}, {wOut}]"
      if pT == 0 && pB == 0 && pL == 0 && pR == 0 then
        pure ({ st with mp := (outName, xVid, [1, c, h, w], false) :: st.mp }, [])
      else
        let (nv1, vH, hNds) :=
          if pT == 0 && pB == 0 then
            (st.nextVid, xVid, [])
          else
            emitReflectH (if pL == 0 && pR == 0 then baseName else s!"{baseName}_rh")
              xVid c h w pT pB st.nextVid
        let (nv2, vOut, wNds) :=
          if pL == 0 && pR == 0 then
            (nv1, vH, [])
          else
            emitReflectW baseName vH c hOut w pL pR nv1
        pure ({ st with nextVid := nv2, mp := (outName, vOut, [1, c, hOut, wOut], false) :: st.mp },
          hNds ++ wNds)
    | _ =>
      throw s!"lowerOnnxToCore: Pad(reflect) 4D pads initializer '{padsName}' must have length 8, got {padsNat.length}"
  | other =>
    throw s!"lowerOnnxToCore: Pad(reflect) expects 3D [1, C, W] or 4D [1, C, H, W] input, got {other}"

-- ============================================================================
-- Dilated 1D Conv Lowering (Pure-View Space-to-Batch + Native Conv + Re-Interleave)
-- ============================================================================

/-- Emit `d` strided H-slices (step `d`, starting at `r = 0..d-1`) + `emitChunkedTransposeHW`
    from `[1, cin, q * d, 1]` to `d` tensors `[1, cin, 1, q]`. -/
def emitDeinterleaveGeneralResidues (baseName : String) (tr0Vid : ValueId) (cin q d : Nat) :
    Nat → Nat → Nat → Nat × List ValueId × List (IRNode CoreOp)
  | 0, _, nextVid => (nextVid, [], [])
  | fuel + 1, r, nextVid =>
    if r >= d then (nextVid, [], [])
    else
      let slVid := nextVid
      let slNd : IRNode CoreOp := {
        name := s!"{baseName}_rsl_{r}"
        op := .slice #[0, 0, r, 0] #[1, cin, q * d, 1] #[1, 1, d, 1]
        inputs := #[tr0Vid]
        outputs := #[(slVid, { shape := #[1, cin, q, 1], dtype := .fp16 })]
      }
      let (nv1, trVid, trNds) := emitChunkedTransposeHW s!"{baseName}_rtr_{r}" slVid cin q 1 (nextVid + 1)
      let (nv2, vidsRest, ndsRest) :=
        emitDeinterleaveGeneralResidues baseName tr0Vid cin q d fuel (r + 1) nv1
      (nv2, trVid :: vidsRest, slNd :: trNds ++ ndsRest)

/-- General pure-view 1D space-to-batch de-interleave `[1, cin, 1, q * d] → [1, cin, d, q]`
    (`out[0, ci, r, j] = in[0, ci, 0, j * d + r]`). -/
def emitDeinterleaveGeneral (baseName : String) (inVid : ValueId) (cin q d nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  let tr0Vid := nextVid
  let tr0Nd : IRNode CoreOp := {
    name := s!"{baseName}_t0"
    op := .transpose #[0, 1, 3, 2]
    inputs := #[inVid]
    outputs := #[(tr0Vid, { shape := #[1, cin, q * d, 1], dtype := .fp16 })]
  }
  let (nv1, resVids, resNds) :=
    emitDeinterleaveGeneralResidues baseName tr0Vid cin q d d 0 (nextVid + 1)
  let outVid := nv1
  let catNd : IRNode CoreOp := {
    name := baseName
    op := .concat 2
    inputs := resVids.toArray
    outputs := #[(outVid, { shape := #[1, cin, d, q], dtype := .fp16 })]
  }
  (nv1 + 1, outVid, tr0Nd :: resNds ++ [catNd])

/-- Emit `d` strided H-slices (step `d`, `H = 32`) + `.transpose #[0, 1, 3, 2]` + `.reshape`
    from `[1, cin * m, 32 * d, 1]` to `d` tensors `[1, cin, 1, 32 * m]`. -/
def emitDeinterleaveBlock32Residues (baseName : String) (tr0Vid : ValueId) (cin m d : Nat) :
    Nat → Nat → Nat → Nat × List ValueId × List (IRNode CoreOp)
  | 0, _, nextVid => (nextVid, [], [])
  | fuel + 1, r, nextVid =>
    if r >= d then (nextVid, [], [])
    else
      let cm := cin * m
      let slVid := nextVid
      let trVid := nextVid + 1
      let r1Vid := nextVid + 2
      let slNd : IRNode CoreOp := {
        name := s!"{baseName}_bsl_{r}"
        op := .slice #[0, 0, r, 0] #[1, cm, 32 * d, 1] #[1, 1, d, 1]
        inputs := #[tr0Vid]
        outputs := #[(slVid, { shape := #[1, cm, 32, 1], dtype := .fp16 })]
      }
      let trNd : IRNode CoreOp := {
        name := s!"{baseName}_btr_{r}"
        op := .transpose #[0, 1, 3, 2]
        inputs := #[slVid]
        outputs := #[(trVid, { shape := #[1, cm, 1, 32], dtype := .fp16 })]
      }
      let r1Nd : IRNode CoreOp := {
        name := s!"{baseName}_br1_{r}"
        op := .reshape #[1, cin, 1, 32 * m]
        inputs := #[trVid]
        outputs := #[(r1Vid, { shape := #[1, cin, 1, 32 * m], dtype := .fp16 })]
      }
      let (nv', vidsRest, ndsRest) :=
        emitDeinterleaveBlock32Residues baseName tr0Vid cin m d fuel (r + 1) (nextVid + 3)
      (nv', r1Vid :: vidsRest, slNd :: trNd :: r1Nd :: ndsRest)

/-- Fast constant-32 blocked de-interleave `[1, cin, 1, 32 * m * d] → [1, cin, d, 32 * m]`
    when `cin * m ≤ 512` (emits only `3 * d + 3` pure-view nodes regardless of `m`). -/
def emitDeinterleaveBlock32Fast (baseName : String) (inVid : ValueId) (cin m d nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  let cm := cin * m
  let vR0 := nextVid
  let vTr0 := nextVid + 1
  let r0Nd : IRNode CoreOp := {
    name := s!"{baseName}_r0"
    op := .reshape #[1, cm, 1, 32 * d]
    inputs := #[inVid]
    outputs := #[(vR0, { shape := #[1, cm, 1, 32 * d], dtype := .fp16 })]
  }
  let tr0Nd : IRNode CoreOp := {
    name := s!"{baseName}_t0"
    op := .transpose #[0, 1, 3, 2]
    inputs := #[vR0]
    outputs := #[(vTr0, { shape := #[1, cm, 32 * d, 1], dtype := .fp16 })]
  }
  let (nv1, resVids, resNds) :=
    emitDeinterleaveBlock32Residues baseName vTr0 cin m d d 0 (nextVid + 2)
  let outVid := nv1
  let catNd : IRNode CoreOp := {
    name := baseName
    op := .concat 2
    inputs := resVids.toArray
    outputs := #[(outVid, { shape := #[1, cin, d, 32 * m], dtype := .fp16 })]
  }
  (nv1 + 1, outVid, r0Nd :: tr0Nd :: resNds ++ [catNd])

/-- Slice axis 3 (`W = 32 * m * d`) into 64-byte-aligned chunks of `32 * chunk * d`
    (`chunk ≤ chunkM`), de-interleave each chunk via `emitDeinterleaveBlock32Fast`, and return
    `(nextVid', chunkVids, chunkNodes)`. -/
def emitDeinterleaveBlock32ChunkM (baseName : String) (inVid : ValueId) (cin m d chunkM : Nat) :
    Nat → Nat → Nat → Nat × List ValueId × List (IRNode CoreOp)
  | 0, _, nextVid => (nextVid, [], [])
  | fuel + 1, offM, nextVid =>
    if offM >= m then (nextVid, [], [])
    else
      let chunk := min chunkM (m - offM)
      let slVid := nextVid
      let slNd : IRNode CoreOp := {
        name := s!"{baseName}_msl_{offM}"
        op := .slice #[0, 0, 0, 32 * offM * d] #[1, cin, 1, 32 * (offM + chunk) * d] #[1, 1, 1, 1]
        inputs := #[inVid]
        outputs := #[(slVid, { shape := #[1, cin, 1, 32 * chunk * d], dtype := .fp16 })]
      }
      let (nv1, dVid, dNds) :=
        emitDeinterleaveBlock32Fast s!"{baseName}_mf_{offM}" slVid cin chunk d (nextVid + 1)
      let (nv2, vidsRest, ndsRest) :=
        emitDeinterleaveBlock32ChunkM baseName inVid cin m d chunkM fuel (offM + chunk) nv1
      (nv2, dVid :: vidsRest, slNd :: dNds ++ ndsRest)

/-- Blocked-32 de-interleave `[1, cin, 1, 32 * m * d] → [1, cin, d, 32 * m]` for `cin ≤ 512`,
    chunking `m` by `chunkM = max 1 (512 / cin)` joined via 64-byte-aligned `.concat 3`. -/
def emitDeinterleaveBlock32SmallC (baseName : String) (inVid : ValueId) (cin m d nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  if cin * m <= 512 then
    emitDeinterleaveBlock32Fast baseName inVid cin m d nextVid
  else
    let chunkM := max 1 (512 / cin)
    let (nv1, chunkVids, chunkNds) :=
      emitDeinterleaveBlock32ChunkM baseName inVid cin m d chunkM m 0 nextVid
    let outVid := nv1
    let catNd : IRNode CoreOp := {
      name := baseName
      op := .concat 3
      inputs := chunkVids.toArray
      outputs := #[(outVid, { shape := #[1, cin, d, 32 * m], dtype := .fp16 })]
    }
    (nv1 + 1, outVid, chunkNds ++ [catNd])

/-- Slice axis 1 (`C`) into chunks of size `≤ 512`, de-interleave each chunk via
    `emitDeinterleaveBlock32SmallC`, and return `(nextVid', chunkVids, chunkNodes)`. -/
def emitDeinterleaveBlock32ChunkC (baseName : String) (inVid : ValueId) (cin m d : Nat) :
    Nat → Nat → Nat → Nat × List ValueId × List (IRNode CoreOp)
  | 0, _, nextVid => (nextVid, [], [])
  | fuel + 1, offC, nextVid =>
    if offC >= cin then (nextVid, [], [])
    else
      let chunk := min 512 (cin - offC)
      let slVid := nextVid
      let slNd : IRNode CoreOp := {
        name := s!"{baseName}_csl_{offC}"
        op := .slice #[0, offC, 0, 0] #[1, offC + chunk, 1, 32 * m * d] #[1, 1, 1, 1]
        inputs := #[inVid]
        outputs := #[(slVid, { shape := #[1, chunk, 1, 32 * m * d], dtype := .fp16 })]
      }
      let (nv1, dVid, dNds) :=
        emitDeinterleaveBlock32SmallC s!"{baseName}_cf_{offC}" slVid chunk m d (nextVid + 1)
      let (nv2, vidsRest, ndsRest) :=
        emitDeinterleaveBlock32ChunkC baseName inVid cin m d fuel (offC + chunk) nv1
      (nv2, dVid :: vidsRest, slNd :: dNds ++ ndsRest)

/-- Blocked-32 de-interleave `[1, cin, 1, 32 * m * d] → [1, cin, d, 32 * m]` keeping every
    intermediate channel count `≤ 512`. -/
def emitDeinterleaveBlock32 (baseName : String) (inVid : ValueId) (cin m d nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  if cin <= 512 then
    emitDeinterleaveBlock32SmallC baseName inVid cin m d nextVid
  else
    let (nv1, chunkVids, chunkNds) :=
      emitDeinterleaveBlock32ChunkC baseName inVid cin m d cin 0 nextVid
    let outVid := nv1
    let catNd : IRNode CoreOp := {
      name := baseName
      op := .concat 1
      inputs := chunkVids.toArray
      outputs := #[(outVid, { shape := #[1, cin, d, 32 * m], dtype := .fp16 })]
    }
    (nv1 + 1, outVid, chunkNds ++ [catNd])

/-- Pure-view 1D space-to-batch de-interleave `[1, cin, 1, q * d] → [1, cin, d, q]` using the
    constant-32 blocked fast path when `q > 32 && q % 32 == 0` and general strided slicing otherwise. -/
def emitDeinterleave1D (baseName : String) (inVid : ValueId) (cin q d nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  if q > 32 && q % 32 == 0 then
    emitDeinterleaveBlock32 baseName inVid cin (q / 32) d nextVid
  else
    emitDeinterleaveGeneral baseName inVid cin q d nextVid

/-- Lookup optional static FP16 bias initializer for dilated 1D Conv. -/
def lookupDilatedConv1DBias (fp16Inits : List OnnxInitSpec) (bName? : Option String) :
    Except String (Option OnnxInitSpec) :=
  match bName? with
  | none => pure none
  | some bn =>
    match onnxFp16InitLookup fp16Inits bn with
    | some bs => pure (some bs)
    | none => throw s!"lowerOnnxToCore: dilated Conv1D bias '{bn}' must be a static FP16 initializer"

/-- Resolve `(padL, padR)` for dilated 1D Conv (stride = 1) from `auto_pad` and `pads`. -/
def computeDilatedConv1DPads (attrs : OnnxConv1DAttrs) (win effK : Nat) :
    Except String (Nat × Nat) :=
  if attrs.autoPad == "NOTSET" then
    pure (attrs.pads?.getD (0, 0))
  else if attrs.pads?.isSome then
    throw s!"lowerOnnxToCore: dilated Conv1D cannot specify both auto_pad='{attrs.autoPad}' and explicit pads"
  else if attrs.autoPad == "VALID" then
    pure (0, 0)
  else
    let s := attrs.stride?.getD 1
    let ow := (win + s - 1) / s
    let needed := (ow - 1) * s + effK
    let padW := if needed > win then needed - win else 0
    if attrs.autoPad == "SAME_UPPER" then
      let pl := padW / 2
      pure (pl, padW - pl)
    else
      let pr := padW / 2
      pure (padW - pr, pr)

/-- C-as-W contiguous space-to-batch de-interleave for dilated 1D Conv (with optional native
    right-zero-padding by `r = q * d - win` on the C axis when `win % d ≠ 0`):
    `[1, cin, 1, win]` → `emitChunkedTransposeC4D #[0, 3, 2, 1]` (`[1, win, 1, cin]`)
    → optional `emitPadAxis 1` (`[1, q * d, 1, cin]`)
    → single-task `.reshape #[1, q, d, cin]`
    → if `kLe8`: `.transpose #[0, 2, 1, 3]` (`[1, d, q, cin]`) + `emitChunkedTransposeH312` (`[1, cin, d, q]`)
    → else: `emitChunkedTransposeH312` (`[1, cin, q, d]`). -/
def emitDilatedConv1DCasWDeint (baseName : String) (x4Vid : ValueId)
    (cin win q d : Nat) (kLe8 : Bool) (nextVid : Nat) : Nat × ValueId × List (IRNode CoreOp) :=
  let r := q * d - win
  let (nv1, xCwVid, cwInNds) :=
    emitChunkedTransposeC4D s!"{baseName}_cw_in" x4Vid cin 1 win win 1 #[0, 3, 2, 1] nextVid
  let (nv2, xPadVid, padNds) :=
    if r == 0 then
      (nv1, xCwVid, [])
    else
      emitPadAxis baseName "cw_pad" 1 xCwVid [1, 0, 1, cin] [1, r, 1, cin] [1, q * d, 1, cin]
        0 r 0x0000 nv1
  let xQdVid := nv2
  let rInNd : IRNode CoreOp := {
    name := s!"{baseName}_cw_rqd"
    op := .reshape #[1, q, d, cin]
    inputs := #[xPadVid]
    outputs := #[(xQdVid, { shape := #[1, q, d, cin], dtype := .fp16 })]
  }
  if kLe8 then
    let xDqVid := nv2 + 1
    let trPhaseNd : IRNode CoreOp := {
      name := s!"{baseName}_cw_trp"
      op := .transpose #[0, 2, 1, 3]
      inputs := #[xQdVid]
      outputs := #[(xDqVid, { shape := #[1, d, q, cin], dtype := .fp16 })]
    }
    let (nv3, xDeintVid, deintNds) :=
      emitChunkedTransposeH312 s!"{baseName}_cw_deint" xDqVid d q cin (nv2 + 2)
    (nv3, xDeintVid, cwInNds ++ padNds ++ [rInNd, trPhaseNd] ++ deintNds)
  else
    let (nv3, xDeintVid, deintNds) :=
      emitChunkedTransposeH312 s!"{baseName}_cw_deint" xQdVid q d cin (nv2 + 1)
    (nv3, xDeintVid, cwInNds ++ padNds ++ [rInNd] ++ deintNds)

/-- C-as-W contiguous re-interleave for dilated 1D Conv (with optional aliasable C-slice back to
    `wout` when `wout < qOut * d`):
    - `kLe8`: `[1, cout, d, qOut]` → `emitChunkedTransposeC4D #[0, 3, 2, 1]` (`[1, qOut, d, cout]`)
    - `!kLe8`: `[1, cout, qOut, d]` → `emitChunkedTransposeC4D #[0, 2, 3, 1]` (`[1, qOut, d, cout]`)
    → single-task `.reshape #[1, qOut * d, 1, cout]`
    → optional aliasable C-slice `[0, wout)`
    → `emitChunkedTransposeC4D #[0, 3, 2, 1]` (`[1, cout, 1, wout]`)
    → zero-copy `.reshape #[1, cout, wout]`. -/
def emitDilatedConv1DCasWReint (baseName : String) (cVid : ValueId)
    (cout qOut d wout : Nat) (kLe8 : Bool) (nextVid : Nat) : Nat × ValueId × List (IRNode CoreOp) :=
  let fullW := qOut * d
  let (nv1, yQdVid, yTrNds) :=
    if kLe8 then
      emitChunkedTransposeC4D s!"{baseName}_cw_y" cVid cout d qOut qOut d #[0, 3, 2, 1] nextVid
    else
      emitChunkedTransposeC4D s!"{baseName}_cw_y" cVid cout qOut d qOut d #[0, 2, 3, 1] nextVid
  let yFlatVid := nv1
  let rOutNd : IRNode CoreOp := {
    name := s!"{baseName}_cw_rf"
    op := .reshape #[1, fullW, 1, cout]
    inputs := #[yQdVid]
    outputs := #[(yFlatVid, { shape := #[1, fullW, 1, cout], dtype := .fp16 })]
  }
  let (nv2, yTrimVid, trimNds) :=
    if fullW == wout then
      (nv1 + 1, yFlatVid, [])
    else
      let slVid := nv1 + 1
      let slNd : IRNode CoreOp := {
        name := s!"{baseName}_cw_sl"
        op := .slice #[0, 0, 0, 0] #[1, wout, 1, cout] #[1, 1, 1, 1]
        inputs := #[yFlatVid]
        outputs := #[(slVid, { shape := #[1, wout, 1, cout], dtype := .fp16 })]
      }
      (nv1 + 2, slVid, [slNd])
  let (nv3, y4OutVid, cwOutNds) :=
    emitChunkedTransposeC4D s!"{baseName}_cw_out" yTrimVid wout 1 cout cout 1 #[0, 3, 2, 1] nv2
  let outVid := nv3
  let r3Nd : IRNode CoreOp := {
    name := baseName
    op := .reshape #[1, cout, wout]
    inputs := #[y4OutVid]
    outputs := #[(outVid, { shape := #[1, cout, wout], dtype := .fp16 })]
  }
  (nv3 + 1, outVid, yTrNds ++ [rOutNd] ++ trimNds ++ cwOutNds ++ [r3Nd])

/-- Lower a dilated 3D ONNX 1D `Conv` (`dilations = [d]`, `d ≥ 2`, `stride = 1`, `1 ≤ K ≤ 16`,
    `group ∈ {1, Cin}`, `pl % d == 0`, `pr % d == 0`, and either `win % d == 0` or C-as-W eligible
    with `cin % 32 == 0 && cout % 32 == 0`) via bit-exact pure-view space-to-batch de-interleave
    + single native `d = 1` `CoreOp.conv` (`1×K` when `K ≤ 8`, `K×1` when `9 ≤ K ≤ 16`) +
    bit-exact re-interleave, matching `evalOnnxConv1DDilated` bit-for-bit. -/
def lowerConv1DDilated (st : LowerState) (nd : OnnxNode) :
    Except String (LowerState × List (IRNode CoreOp)) := do
  if (nd.inputs.size != 2 && nd.inputs.size != 3) || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: dilated Conv1D expects 2 or 3 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let xName := nd.inputs[0]!
  let wName := nd.inputs[1]!
  let bName? : Option String :=
    if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none
  let outName := nd.outputs[0]!
  let (xVid, xShape) ← lookupActivation "Conv1D(dilated)" st.mp xName
  let some wSpec := onnxFp16InitLookup st.fp16Inits wName
    | throw s!"lowerOnnxToCore: dilated Conv1D weight '{wName}' must be a static FP16 initializer"
  let bSpec? ← lookupDilatedConv1DBias st.fp16Inits bName?
  let attrs ← parseOnnxConv1DDilatedAttrs nd.attributes.toList
  let d := attrs.dilation?.getD 1
  if d < 2 then
    throw s!"lowerOnnxToCore: dilated Conv1D requires dilation >= 2, got {d}"
  match xShape, wSpec.shape with
  | [1, cin, win], [cout, cinW, k] =>
    if cin == 0 || win == 0 || cout == 0 || cinW == 0 || k == 0 || k > 16 then
      throw s!"lowerOnnxToCore: dilated Conv1D invalid dims x={xShape} w={wSpec.shape} (require 1 <= K <= 16)"
    if cin > 65535 || win > 65535 || cout > 65535 then
      throw s!"lowerOnnxToCore: dilated Conv1D dims exceed 65535 x={xShape} w={wSpec.shape}"
    if (match attrs.kernelShape? with | some kA => kA != k | none => false) then
      throw s!"lowerOnnxToCore: dilated Conv1D kernel_shape != [{k}]"
    let groups := attrs.group?.getD 1
    if !(groups == 1 || (groups == cin && cout == cin && cin > 1)) ||
       cin % groups != 0 || cout % groups != 0 || cinW != cin / groups then
      throw s!"lowerOnnxToCore: dilated Conv1D invalid channel/group geometry cin={cin} cout={cout} cinW={cinW} group={groups}"
    if (match bSpec? with | some bs => bs.shape != [cout] | none => false) then
      throw s!"lowerOnnxToCore: dilated Conv1D bias shape != [{cout}]"
    let s := attrs.stride?.getD 1
    if s != 1 then
      throw s!"lowerOnnxToCore: dilated Conv1D requires stride=1, got {s}"
    let effK := (k - 1) * d + 1
    let (pl, pr) ← computeDilatedConv1DPads attrs win effK
    if win + pl + pr < effK then
      throw s!"lowerOnnxToCore: dilated Conv1D padded input ({win}+{pl}+{pr}) smaller than effective kernel ({effK})"
    let wout := (win + pl + pr - effK) / s + 1
    if wout == 0 || wout > 65535 then
      throw s!"lowerOnnxToCore: dilated Conv1D output width {wout} out of range [1, 65535]"
    if pl % d != 0 || pr % d != 0 then
      throw s!"lowerOnnxToCore: dilated Conv1D requires pl={pl}, pr={pr} divisible by dilation={d}"
    let r := (d - win % d) % d
    let winPad := win + r
    let q := winPad / d
    let pLSub := pl / d
    let pRSub := pr / d
    let qOut := q + pLSub + pRSub - k + 1
    let useCasW := cin % 32 == 0 && cout % 32 == 0 && cin <= 512 && cout <= 512 &&
      q * d <= 32000 && qOut * d <= 32000
    if win % d != 0 && !useCasW then
      throw s!"lowerOnnxToCore: dilated Conv1D requires win={win} divisible by dilation={d} (or Cin/Cout multiples of 32)"
    if pLSub >= k || pRSub >= k then
      throw s!"lowerOnnxToCore: dilated Conv1D sub-pads ({pLSub}, {pRSub}) must be < K={k}"
    if k == 1 && groups != 1 then
      throw s!"lowerOnnxToCore: dilated Conv1D K=1 requires group=1, got {groups}"
    if k == 2 && pLSub == 0 && (qOut - 1) + 2 > q then
      throw s!"lowerOnnxToCore: dilated Conv1D K=2 pL=0 right-edge overflow unsupported"
    let baseName := if nd.name.isEmpty then outName else nd.name
    let x4Vid := st.nextVid
    let x4Nd : IRNode CoreOp := {
      name := s!"{baseName}_x4"
      op := .reshape #[1, cin, 1, win]
      inputs := #[xVid]
      outputs := #[(x4Vid, { shape := #[1, cin, 1, win], dtype := .fp16 })]
    }
    if useCasW then
      let kLe8 := decide (k <= 8)
      let (nv1, xConvInVid, deintNds) :=
        emitDilatedConv1DCasWDeint baseName x4Vid cin win q d kLe8 (st.nextVid + 1)
      let wVid := nv1
      let wShape4 := if kLe8 then #[cout, cinW, 1, k] else #[cout, cinW, k, 1]
      let wNd : IRNode CoreOp := {
        name := s!"{baseName}_w"
        op := .const (.fp16 wSpec.fp16Bytes)
        inputs := #[]
        outputs := #[(wVid, { shape := wShape4, dtype := .fp16 })]
      }
      let (nvW, cIns, wbNds) :=
        match bSpec? with
        | none => (nv1 + 1, #[xConvInVid, wVid], [wNd])
        | some bs =>
          let bVid := nv1 + 1
          let bNd : IRNode CoreOp := {
            name := s!"{baseName}_b"
            op := .const (.fp16 bs.fp16Bytes)
            inputs := #[]
            outputs := #[(bVid, { shape := #[cout], dtype := .fp16 })]
          }
          (nv1 + 2, #[xConvInVid, wVid, bVid], [wNd, bNd])
      let cVid := nvW
      let cOp : CoreOp :=
        if kLe8 then .conv 1 k 1 1 #[0, pLSub, 0, pRSub] groups bSpec?.isSome .none
        else .conv k 1 1 1 #[pLSub, 0, pRSub, 0] groups bSpec?.isSome .none
      let cOutSh := if kLe8 then #[1, cout, d, qOut] else #[1, cout, qOut, d]
      let cNd : IRNode CoreOp := {
        name := s!"{baseName}_conv"
        op := cOp
        inputs := cIns
        outputs := #[(cVid, { shape := cOutSh, dtype := .fp16 })]
      }
      let (nv3, outVid, reintNds) :=
        emitDilatedConv1DCasWReint baseName cVid cout qOut d wout kLe8 (nvW + 1)
      pure ({ st with nextVid := nv3, mp := (outName, outVid, [1, cout, wout], false) :: st.mp },
        x4Nd :: deintNds ++ wbNds ++ [cNd] ++ reintNds)
    else
      let (nv1, xDeintVid, deintNds) :=
        emitDeinterleave1D s!"{baseName}_deint" x4Vid cin q d (st.nextVid + 1)
      let (nv2, y4TrVid, convStageNds) :=
        if k <= 8 then
          let wVid := nv1
          let wNd : IRNode CoreOp := {
            name := s!"{baseName}_w"
            op := .const (.fp16 wSpec.fp16Bytes)
            inputs := #[]
            outputs := #[(wVid, { shape := #[cout, cinW, 1, k], dtype := .fp16 })]
          }
          let (nvW, cIns, wbNds) :=
            match bSpec? with
            | none => (nv1 + 1, #[xDeintVid, wVid], [wNd])
            | some bs =>
              let bVid := nv1 + 1
              let bNd : IRNode CoreOp := {
                name := s!"{baseName}_b"
                op := .const (.fp16 bs.fp16Bytes)
                inputs := #[]
                outputs := #[(bVid, { shape := #[cout], dtype := .fp16 })]
              }
              (nv1 + 2, #[xDeintVid, wVid, bVid], [wNd, bNd])
          let cVid := nvW
          let cNd : IRNode CoreOp := {
            name := s!"{baseName}_conv"
            op := .conv 1 k 1 1 #[0, pLSub, 0, pRSub] groups bSpec?.isSome .none
            inputs := cIns
            outputs := #[(cVid, { shape := #[1, cout, d, qOut], dtype := .fp16 })]
          }
          let (nvTr, yTrVid, trNds) :=
            emitChunkedTransposeHW s!"{baseName}_yt" cVid cout d qOut (nvW + 1)
          (nvTr, yTrVid, wbNds ++ [cNd] ++ trNds)
        else
          let (nvX, xTVid, xTNds) :=
            emitChunkedTransposeHW s!"{baseName}_xt" xDeintVid cin d q nv1
          let wVid := nvX
          let wNd : IRNode CoreOp := {
            name := s!"{baseName}_w"
            op := .const (.fp16 wSpec.fp16Bytes)
            inputs := #[]
            outputs := #[(wVid, { shape := #[cout, cinW, k, 1], dtype := .fp16 })]
          }
          let (nvW, cIns, wbNds) :=
            match bSpec? with
            | none => (nvX + 1, #[xTVid, wVid], xTNds ++ [wNd])
            | some bs =>
              let bVid := nvX + 1
              let bNd : IRNode CoreOp := {
                name := s!"{baseName}_b"
                op := .const (.fp16 bs.fp16Bytes)
                inputs := #[]
                outputs := #[(bVid, { shape := #[cout], dtype := .fp16 })]
              }
              (nvX + 2, #[xTVid, wVid, bVid], xTNds ++ [wNd, bNd])
          let cVid := nvW
          let cNd : IRNode CoreOp := {
            name := s!"{baseName}_conv"
            op := .conv k 1 1 1 #[pLSub, 0, pRSub, 0] groups bSpec?.isSome .none
            inputs := cIns
            outputs := #[(cVid, { shape := #[1, cout, qOut, d], dtype := .fp16 })]
          }
          (nvW + 1, cVid, wbNds ++ [cNd])
      let (nv3, outVid, flatNds) :=
        emitFlattenHWScalable baseName y4TrVid cout qOut d [1, cout, qOut * d] nv2
      pure ({ st with nextVid := nv3, mp := (outName, outVid, [1, cout, wout], false) :: st.mp },
        x4Nd :: deintNds ++ convStageNds ++ flatNds)
  | _, _ =>
    throw s!"lowerOnnxToCore: dilated Conv1D expects 3D input [1,Cin,Win] and 3D weight [Cout,Cin/g,K], got x={xShape} w={wSpec.shape}"

/-- Restrict an `OnnxInitSpec` list to entries already present in `mp` so `lowerOnnxNode`
    only receives materialized specs matching the active CoreIR map. -/
def filterInitSpecsInMp (mp : OnnxLowerMap) (inits : List OnnxInitSpec) : List OnnxInitSpec :=
  inits.filter fun s => (lookupLowerMap mp s.name).isSome

/-- Lower one ONNX node under the full extended lowering semantics, mirroring
    `evalOnnxNodeExtended` step-for-step. -/
def lowerOnnxNodeExtended (opset : Int) (st : LowerState) (nd : OnnxNode) :
    Except String (LowerState × List (IRNode CoreOp)) := do
  if !nd.domain.isEmpty && nd.domain != "ai.onnx" then
    throw s!"lowerOnnxToCore: unsupported ONNX domain '{nd.domain}'"
  checkOutputsFreshInLowerState st [] nd.outputs.toList
  -- 1. Pure compile-time metadata / shape / constant / identity / cast ops (0 CoreIR nodes)
  match nd.opType with
  | "Constant" =>
    let st' ← lowerConstant opset st nd
    pure (st', [])
  | "Shape" =>
    let st' ← lowerShape opset st nd
    pure (st', [])
  | "Identity" =>
    let st' ← lowerIdentity st nd
    pure (st', [])
  | "Cast" =>
    let st' ← lowerCastExtended opset st nd
    pure (st', [])
  | "ConstantOfShape" =>
    let st' ← lowerConstantOfShape opset st nd
    pure (st', [])
  | _ =>
    -- 2. Static INT64 shape-graph ops (0 CoreIR nodes, exact spec evaluation)
    let isInt64Data := nd.inputs.size >= 1 && (onnxInt64EnvLookup st.int64Inits nd.inputs[0]!).isSome
    if isInt64Data then
      match nd.opType with
      | "Gather" =>
        let stE ← evalOnnxInt64Gather (st.toEvalState []) nd
        pure ({ st with int64Inits := stE.int64Inits }, [])
      | "Slice" =>
        let stE ← evalOnnxInt64Slice opset (st.toEvalState []) nd
        pure ({ st with int64Inits := stE.int64Inits }, [])
      | "Unsqueeze" =>
        let stE ← evalOnnxInt64Unsqueeze opset (st.toEvalState []) nd
        pure ({ st with int64Inits := stE.int64Inits }, [])
      | "Squeeze" =>
        let stE ← evalOnnxInt64Squeeze opset (st.toEvalState []) nd
        pure ({ st with int64Inits := stE.int64Inits }, [])
      | "Reshape" =>
        let stE ← evalOnnxInt64Reshape opset (st.toEvalState []) nd
        pure ({ st with int64Inits := stE.int64Inits }, [])
      | "Concat" =>
        let stE ← evalOnnxInt64Concat (st.toEvalState []) nd
        pure ({ st with int64Inits := stE.int64Inits }, [])
      | "Add" =>
        let stE ← evalOnnxInt64Binary "Add" .add (st.toEvalState []) nd
        pure ({ st with int64Inits := stE.int64Inits }, [])
      | "Sub" =>
        let stE ← evalOnnxInt64Binary "Sub" .sub (st.toEvalState []) nd
        pure ({ st with int64Inits := stE.int64Inits }, [])
      | "Mul" =>
        let stE ← evalOnnxInt64Binary "Mul" .mul (st.toEvalState []) nd
        pure ({ st with int64Inits := stE.int64Inits }, [])
      | "Div" =>
        let stE ← evalOnnxInt64Binary "Div" .div (st.toEvalState []) nd
        pure ({ st with int64Inits := stE.int64Inits }, [])
      | "Expand" =>
        let stE ← evalOnnxExpand opset (st.toEvalState []) nd
        pure ({ st with int64Inits := stE.int64Inits }, [])
      | other =>
        throw s!"lowerOnnxToCore: unsupported INT64 op '{other}'"
    else
      -- 3. Zero-Float compile-time FP16 constant folding (0 CoreIR nodes)
      match tryFoldFp16Const opset st nd with
      | some stFolded => pure (stFolded, [])
      | none =>
        -- 4. Runtime ops (new extended ops + rank-5 symbolic views + existing 38 ops)
        match nd.opType with
        | "Erf" =>
          let (nv1, mp1, nds) ← lowerErf opset st.nextVid st.mp nd
          pure ({ st with nextVid := nv1, mp := mp1 }, nds)
        | "Pow" =>
          lowerPow opset st nd
        | "Expand" =>
          lowerExpandFp16 opset st nd
        | "Gather" =>
          if nd.inputs.size == 2 then
            match onnxInt64EnvLookup st.int64Inits nd.inputs[1]! with
            | some idxSpec =>
              if idxSpec.shape.length <= 1 then
                lowerGatherAct st nd
              else
                let (stM, matNds) := materializeStaticListToMp st nd.inputs.toList
                let initsM := filterInitSpecsInMp stM.mp stM.fp16Inits
                let (nv1, mp1, i64', deq1, nds) ←
                  lowerOnnxNode opset initsM stM.int64Inits stM.quantInits stM.nextVid stM.mp stM.deqMp nd
                pure ({ stM with nextVid := nv1, mp := mp1, int64Inits := i64', deqMp := deq1 }, matNds ++ nds)
            | none =>
              let (stM, matNds) := materializeStaticListToMp st nd.inputs.toList
              let initsM := filterInitSpecsInMp stM.mp stM.fp16Inits
              let (nv1, mp1, i64', deq1, nds) ←
                lowerOnnxNode opset initsM stM.int64Inits stM.quantInits stM.nextVid stM.mp stM.deqMp nd
              pure ({ stM with nextVid := nv1, mp := mp1, int64Inits := i64', deqMp := deq1 }, matNds ++ nds)
          else
            throw s!"lowerOnnxToCore: Gather expects 2 inputs and 1 output"
        | "Reshape" =>
          lowerReshapeExtended opset st nd
        | "Transpose" =>
          lowerTransposeExtended st nd
        | "Unsqueeze" =>
          lowerUnsqueezeExtended opset st nd
        | "Squeeze" =>
          lowerSqueezeExtended opset st nd
        | "Split" =>
          lowerSplitExtended opset st nd
        | "Slice" =>
          lowerSliceExtended opset st nd
        | "Conv" =>
          let (stM, matNds) := materializeStaticListToMp st nd.inputs.toList
          let initsM := filterInitSpecsInMp stM.mp stM.fp16Inits
          let isQuantW := nd.inputs.size >= 2 && (lookupDeqLowerMap stM.deqMp nd.inputs[1]!).isSome
          let is3D := nd.inputs.size >= 1 &&
            (match lookupLowerMap stM.mp nd.inputs[0]! with | some (_, sh, false) => sh.length == 3 | _ => false)
          if is3D || isQuantW then
            match lowerOnnxNode opset initsM stM.int64Inits stM.quantInits stM.nextVid stM.mp stM.deqMp nd with
            | .ok (nv1, mp1, i64', deq1, nds) =>
              pure ({ stM with nextVid := nv1, mp := mp1, int64Inits := i64', deqMp := deq1 }, matNds ++ nds)
            | .error baseErr =>
              if is3D && !isQuantW then
                match lowerConv1DDilated stM nd with
                | .ok (stD, dNds) => pure (stD, matNds ++ dNds)
                | .error _ => throw baseErr
              else
                throw baseErr
          else
            match lowerOnnxNode opset initsM stM.int64Inits stM.quantInits stM.nextVid stM.mp stM.deqMp nd with
            | .ok (nv1, mp1, i64', deq1, nds) =>
              pure ({ stM with nextVid := nv1, mp := mp1, int64Inits := i64', deqMp := deq1 }, matNds ++ nds)
            | .error baseErr =>
              match lowerConv2DPatchify stM nd with
              | .ok (stP, pNds) => pure (stP, matNds ++ pNds)
              | .error _ => throw baseErr
        | "LeakyRelu" =>
          let (nv1, mp1, nds) ← lowerLeakyRelu opset st.nextVid st.mp nd
          pure ({ st with nextVid := nv1, mp := mp1 }, nds)
        | "Elu" =>
          let (nv1, mp1, nds) ← lowerElu opset st.nextVid st.mp nd
          pure ({ st with nextVid := nv1, mp := mp1 }, nds)
        | "Swish" =>
          let (nv1, mp1, nds) ← lowerSwish opset st.nextVid st.mp nd
          pure ({ st with nextVid := nv1, mp := mp1 }, nds)
        | "Abs" =>
          let (nv1, mp1, nds) ← lowerAbs opset st.nextVid st.mp nd
          pure ({ st with nextVid := nv1, mp := mp1 }, nds)
        | "Exp" =>
          let (nv1, mp1, nds) ← lowerExp opset st.nextVid st.mp nd
          pure ({ st with nextVid := nv1, mp := mp1 }, nds)
        | "Sin" =>
          let (nv1, mp1, nds) ← lowerSin opset st.nextVid st.mp nd
          pure ({ st with nextVid := nv1, mp := mp1 }, nds)
        | "Cos" =>
          let (nv1, mp1, nds) ← lowerCos opset st.nextVid st.mp nd
          pure ({ st with nextVid := nv1, mp := mp1 }, nds)
        | "PRelu" =>
          lowerPReLU opset st nd
        | "InstanceNormalization" =>
          lowerInstanceNorm opset st nd
        | "Resize" =>
          lowerResize opset st nd
        | "ConvTranspose" =>
          lowerConvTranspose st nd
        | "Pad" =>
          let (stM, matNds) := materializeStaticListToMp st nd.inputs.toList
          let initsM := filterInitSpecsInMp stM.mp stM.fp16Inits
          match lowerOnnxNode opset initsM stM.int64Inits stM.quantInits stM.nextVid stM.mp stM.deqMp nd with
          | .ok (nv1, mp1, i64', deq1, nds) =>
            pure ({ stM with nextVid := nv1, mp := mp1, int64Inits := i64', deqMp := deq1 }, matNds ++ nds)
          | .error baseErr =>
            match lowerPadReflect opset stM nd with
            | .ok (stP, pNds) => pure (stP, matNds ++ pNds)
            | .error _ => throw baseErr
        | "DequantizeLinear" | "GroupNormalization" | "BatchNormalization" =>
          let (stM, matNds) := materializeStaticListToMp st nd.inputs.toList
          let initsM := filterInitSpecsInMp stM.mp stM.fp16Inits
          let (nv1, mp1, i64', deq1, nds) ←
            lowerOnnxNode opset initsM stM.int64Inits stM.quantInits stM.nextVid stM.mp stM.deqMp nd
          pure ({ stM with nextVid := nv1, mp := mp1, int64Inits := i64', deqMp := deq1 }, matNds ++ nds)
        | "Gemm" =>
          let (stM, matNds) := materializeStaticListToMp st nd.inputs.toList
          let initsForOp :=
            filterInitSpecsInMp stM.mp
              (if nd.inputs.size >= 2 && (lookupDeqLowerMap stM.deqMp nd.inputs[1]!).isSome then
                stM.fp16Inits
              else
                stM.constSpecs ++ stM.fp16Inits)
          let (nv1, mp1, i64', deq1, nds) ←
            lowerOnnxNode opset initsForOp stM.int64Inits stM.quantInits stM.nextVid stM.mp stM.deqMp nd
          pure ({ stM with nextVid := nv1, mp := mp1, int64Inits := i64', deqMp := deq1 }, matNds ++ nds)
        | _ =>
          let (stM, matNds) := materializeStaticListToMp st nd.inputs.toList
          let allSpecs := filterInitSpecsInMp stM.mp (stM.constSpecs ++ stM.fp16Inits)
          let (nv1, mp1, i64', deq1, nds) ←
            lowerOnnxNode opset allSpecs stM.int64Inits stM.quantInits stM.nextVid stM.mp stM.deqMp nd
          pure ({ stM with nextVid := nv1, mp := mp1, int64Inits := i64', deqMp := deq1 }, matNds ++ nds)

/-- Lower a topological list of ONNX nodes sequentially under `lowerOnnxNodeExtended`. -/
def lowerOnnxNodesExtended (opset : Int) (st : LowerState)
    (nodes : List OnnxNode) (acc : List (IRNode CoreOp)) :
    Except String (LowerState × List (IRNode CoreOp)) :=
  match nodes with
  | [] => .ok (st, acc.reverse)
  | nd :: rest => do
    let (st', coreNds) ← lowerOnnxNodeExtended opset st nd
    lowerOnnxNodesExtended opset st' rest (coreNds.reverse ++ acc)

/-- Resolve ONNX graph outputs into CoreIR output `ValueId`s while validating declared output metadata. -/
def resolveOnnxOutputs (mp : OnnxLowerMap) : List OnnxValueInfo → Except String (List ValueId)
  | [] => .ok []
  | vi :: rest => do
    let some (outVid, outShape, outIsConst) := lookupLowerMap mp vi.name
      | throw s!"lowerOnnxToCore: missing output tensor '{vi.name}'"
    if outIsConst then
      throw s!"lowerOnnxToCore: output tensor '{vi.name}' cannot be a constant initializer"
    checkOnnxOutputInfo vi outShape
    let tail ← resolveOnnxOutputs mp rest
    pure (outVid :: tail)

/-- Lower a decoded static-shape FP16 `OnnxModel` into a validated `SSAGraph CoreOp`. -/
def lowerOnnxToCore (model : OnnxModel) (target : Target) : Except String (SSAGraph CoreOp) := do
  let opset ← extractDefaultOnnxOpset model.opsetImports.toList
  let g := model.graph
  let (initSpecs, int64Inits, quantInits, f32Inits) ← extractOnnxAllInitSpecsWithF32 g
  let inSpecs ← extractOnnxInputSpecs g
  if g.outputs.isEmpty then
    throw "lowerOnnxToCore: ONNX graph has 0 outputs"
  let (nextVid0, mp0, coreInputs) := registerOnnxInputs inSpecs.toList 0 [] []
  let (nextVid1, mp1, initAcc) := registerOnnxInitializers initSpecs.toList nextVid0 mp0 []
  let st0 : LowerState := {
    fp16Inits := initSpecs.toList
    constSpecs := []
    quantInits := quantInits
    int64Inits := int64Inits
    f32Inits := f32Inits
    deqMp := []
    nextVid := nextVid1
    mp := mp1
    staticFp16 := []
    symViews := []
  }
  let (stFinal, coreNodes) ←
    lowerOnnxNodesExtended opset st0 g.nodes.toList initAcc
  let coreOutputs ← resolveOnnxOutputs stFinal.mp g.outputs.toList
  let coreGraph : SSAGraph CoreOp := {
    target := target
    inputs := coreInputs.toArray
    nodes := coreNodes.toArray
    outputs := coreOutputs.toArray
  }
  validateGraph coreGraph
  pure coreGraph

/-- Bit-exact `Conv + Act` fusion rule: identical to `ruleFuseConvAct`, additionally gating on
    `isBitExactConvAct neAct` so only activations whose fused NE Conv+LUT execution is guaranteed
    0-ULP bit-exact (`Relu`, `Clip`, `Sigmoid`, `Tanh`, and `HardSigmoid` with `|preScale| ≥ 1.0`,
    i.e., `alpha ≥ 0.2`) fuse, while `Conv + HardSigmoid(1/6, 0.5)` (`preScale = f16(5/6) = 0x3aab < 1.0`)
    and tiny `alpha < 7.63e-6` remain unfused and 0-ULP bit-exact. -/
def ruleFuseConvActBitExact : RewriteRule CoreOp where
  name := "core.fuse_conv_act_bit_exact"
  apply g :=
    findFirstNodeMatch (fun idx nd =>
      match nd.op, nd.inputs.toList, nd.outputs.toList with
      | .lut neAct, [inId], [(_, actOutTy)] =>
        if isBitExactConvAct neAct then
          match neActToConvAct neAct with
          | some convAct =>
            if g.consumerCount inId == 1 then
              match findSoleProducerBefore g.nodes.toList idx inId with
              | some convNd =>
                match convNd.op, convNd.outputs.toList with
                | .conv kh kw sh sw pads groups hasBias .none, [(_, convOutTy)] =>
                  if convOutTy == actOutTy && isConvActQuantLegalCore g convNd convAct then
                    some (rewriteNodeInPlace g idx
                      (.conv kh kw sh sw pads groups hasBias convAct)
                      convNd.inputs (some convNd.name))
                  else none
                | _, _ => none
              | none => none
            else none
          | none => none
        else none
      | _, _, _ => none) 0 g.nodes.toList

/-- Fuse single-consumer bit-exact `Conv + Act` pairs (`isBitExactConvAct`), followed by `dce`. -/
def fuseConvActBitExactCore (g : SSAGraph CoreOp) : SSAGraph CoreOp × Nat :=
  let (g', fused) := applyRewritesCounted (g.nodes.size + 1) [ruleFuseConvActBitExact] g
  (dce g', fused)

/-- Maximum view-simplification fuel constant (and default for direct callers). -/
def compileOnnxViewFuel : Nat := 256

/-- Bounded view-simplification fuel for `compileOnnxBytes` as a function of graph size,
    large enough to cancel multi-block double transposes while staying tightly bounded. -/
def compileOnnxViewFuelFor (g : SSAGraph CoreOp) : Nat :=
  Nat.max 4 (Nat.min compileOnnxViewFuel (2 * g.nodes.size))

/-- Compile a resident ONNX model with an optional untrusted packing hint.
    Always lower the current graph and its initializers. Partitioned and
    spatially tiled models use the ordinary compiler. -/
def compileOnnxModel (model : OnnxModel) (opts : CompileOnnxOpts := {})
    (hint : Option Vane.WeightTemplate.Template := none) :
    Except String VerifiedUnifiedChain := do
  checkSpatialTilePartitionConflict opts.spatialTileMode (opts.partitionMode != .off)
  let g0 ← lowerOnnxToCore model opts.target
  let gLift := layoutLiftCore g0
  let g1 := (fuseConvActBitExactCore gLift).1
  let gDce := dce g1
  let g2 := viewSimplify gDce (compileOnnxViewFuelFor gDce)
  let g3 := (fuseMatmulTransposeBitExactLoop (g2.nodes.size + 1) g2 0).1
  let aneProg ← lowerCoreToAne g3 {
    placement := opts.placement
    allowViewOps := true
    outputNames := model.graph.outputs.map (·.name)
  }
  if opts.spatialTileMode != .off then
    let tiled ← compileSpatialTiledAneProgram aneProg opts.spatialTileMode opts.stripMode opts.allowWStrip
    sealUnifiedSpatialTiled aneProg tiled
  else if opts.partitionMode == .off then
    Vane.WeightTemplate.compileSingle aneProg opts.stripMode opts.allowWStrip hint
  else
    let part ← compilePartitionedAneProgram aneProg opts.partitionMode opts.stripMode opts.allowWStrip
    sealUnifiedPartitioned aneProg part

/-- Parse the serialized graph and use the same verified model compiler. -/
def compileOnnxBytes (rawOnnx : ByteArray) (opts : CompileOnnxOpts := {}) :
    Except String VerifiedUnifiedChain := do
  let model ← parseOnnx rawOnnx
  compileOnnxModel model opts

end Vane.Frontend.Lower
