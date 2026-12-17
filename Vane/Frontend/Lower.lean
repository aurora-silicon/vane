module

public import Vane.Spec.OnnxGraphSem
public import Vane.UnifiedChain
public import Vane.IR.Rewrite
import Vane.Spec.FrozenFusion

public section

/-!
# Verified ONNX Frontend Lowering (`Vane.Frontend.Lower`)

Verified ONNX → CoreIR → `fuseConvActBitExactCore` → `dce` → `viewSimplify` →
`fuseMatmulTransposeBitExactLoop` → `lowerCoreToAne` → `VerifiedUnifiedChain` compiler pipeline
(`compileOnnxBytes`), supporting static FP16, `INT64`, and quantized (`UINT8`/`INT8`/`UINT4`/`INT4`)
initializers and 38 ONNX operators:
`DequantizeLinear` (opset ≥ 19 for FP16 scale/output, opset ≥ 21 for `INT4`/`UINT4` and
`block_size = 0`, 4D/3D/2D weights), static `Cast` (`UINT8`/`UINT4` → `INT64`, `to = 7`, optional
`saturate ∈ {0, 1}` for opset ≥ 19, opset ≥ 21 for `UINT4`), palettized `Gather` (`pal1`–`pal8`,
1D finite FP16 codebook, `INT64` or `Cast` indices, `axis ∈ {0, -1}`, 4D/3D/2D weights consumed by
native quantized `Conv`, 1D-`Conv`, and static `Gemm`),
`Relu`, `Clip`, `Sigmoid`, `Tanh` (opset ≥ 6), `HardSigmoid`, `HardSwish`, `Gelu` (opset ≥ 20),
`Reciprocal`, `Sqrt`, `Neg` (opset ≥ 6), `Sub`, `Add`, `Mul`, `Div`, `Conv` (2D 4D and 1D 3D FP16
+ quantized/palettized), `GlobalAveragePool`, `ReduceMean` (opset `< 18` & `≥ 18`), `Softmax`
(opset ≥ 13), `LayerNormalization` (opset ≥ 17), `RMSNormalization` (opset ≥ 23),
`GroupNormalization` (opset ≥ 21), `BatchNormalization` (opset ≥ 9), `MaxPool`, `AveragePool`
(`ceil_mode ∈ {0, 1}`), `Flatten`, `Gemm`, `Concat` (4D channel-axis and general normalized `axis`
with activation and/or FP16 initializer operands), `Reshape` (opset ≥ 5), `Transpose`, `Slice`
(opset ≥ 10), `Split` (opset ≥ 13 & ≥ 18, multi-output), `Unsqueeze` (opset ≥ 13), `Squeeze`
(opset ≥ 13), constant `Pad` (opset ≥ 11), and dynamic batched `MatMul` (2D/3D/4D with activation
and/or FP16 initializer operands).

No unproved IR pass runs inside `compileOnnxBytes`: `fuseConvActBitExactCore` gates `Conv + Act`
fusion on `isBitExactConvAct`, `fuseMatmulTransposeBitExactLoop` gates 4D `MatMul + Transpose`
fusion per-node on exact `GraphBitExactMatmul4D` tile bounds (`m > 1 ∧ k ≤ 128` for LHS,
`k > 1 ∧ n ≤ 128` for RHS, `perm = #[0, 1, 3, 2]`), and `dce`/`viewSimplify` are composed into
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
    if perm == #[0, 1, 2] || perm == #[0, 2, 1] then
      let outVid := nextVid
      let coreNode : IRNode CoreOp := {
        name := baseName
        op := .transpose perm
        inputs := #[inVid]
        outputs := #[(outVid, { shape := outShape.toArray, dtype := .fp16 })]
      }
      pure (nextVid + 1, (outName, outVid, outShape, false) :: mp, [coreNode])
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
    else
      let outVid := nextVid
      let coreNode : IRNode CoreOp := {
        name := baseName
        op := .transpose #[0, 2, 1]
        inputs := #[inVid]
        outputs := #[(outVid, { shape := #[1, k, m], dtype := .fp16 })]
      }
      pure (nextVid + 1, (outName, outVid, outShape, false) :: mp, [coreNode])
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
  let (initSpecs, int64Inits, quantInits) ← extractOnnxAllInitSpecsWithQuant g
  let inSpecs ← extractOnnxInputSpecs g
  if g.outputs.isEmpty then
    throw "lowerOnnxToCore: ONNX graph has 0 outputs"
  let (nextVid0, mp0, coreInputs) := registerOnnxInputs inSpecs.toList 0 [] []
  let (nextVid1, mp1, initAcc) := registerOnnxInitializers initSpecs.toList nextVid0 mp0 []
  let (_, mpFinal, _, _, coreNodes) ←
    lowerOnnxNodes opset initSpecs.toList int64Inits quantInits nextVid1 mp1 [] g.nodes.toList initAcc
  let coreOutputs ← resolveOnnxOutputs mpFinal g.outputs.toList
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

/-- View-simplification fuel fixed for `compileOnnxBytes`. -/
def compileOnnxViewFuel : Nat := 4

/-- Compile raw self-contained static-shape FP16 `.onnx` bytes into a semantically sealed
    `VerifiedUnifiedChain` certificate.

    Pipeline (zero unproved passes):
    `parseOnnx` → `lowerOnnxToCore` → `fuseConvActBitExactCore` → `dce` → `viewSimplify` →
    `fuseMatmulTransposeBitExactLoop` → `lowerCoreToAne` →
    (`sealUnifiedSingle` | `sealUnifiedPartitioned` | `sealUnifiedSpatialTiled`). -/
def compileOnnxBytes (rawOnnx : ByteArray) (opts : CompileOnnxOpts := {}) :
    Except String VerifiedUnifiedChain := do
  checkSpatialTilePartitionConflict opts.spatialTileMode (opts.partitionMode != .off)
  let model ← parseOnnx rawOnnx
  let g0 ← lowerOnnxToCore model opts.target
  let g1 := (fuseConvActBitExactCore g0).1
  let g2 := viewSimplify (dce g1) compileOnnxViewFuel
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
    let (finalAne, cm) ← compileAneProgram aneProg opts.stripMode opts.allowWStrip
    sealUnifiedSingle aneProg cm finalAne
  else
    let part ← compilePartitionedAneProgram aneProg opts.partitionMode opts.stripMode opts.allowWStrip
    sealUnifiedPartitioned aneProg part

end Vane.Frontend.Lower
