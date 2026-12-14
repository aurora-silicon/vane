module

public import Vane.Spec.OnnxGraphSem
public import Vane.UnifiedChain
public import Vane.IR.Rewrite
import Vane.Spec.FrozenFusion

public section

/-!
# Verified ONNX Frontend Lowering (`Vane.Frontend.Lower`)

Minimal, clean verified ONNX → CoreIR → `fuseConvActBitExactCore` → `dce` → `viewSimplify` →
`lowerCoreToAne` → `VerifiedUnifiedChain` compiler pipeline (`compileOnnxBytes`), supporting
static FP16 initializers and 15 ONNX operators:
`Relu`, `Clip`, `Sigmoid`, `HardSigmoid`, `HardSwish`, `Sub`, `Add`, `Mul`, `Conv`,
`GlobalAveragePool`, `MaxPool`, `AveragePool` (`ceil_mode ∈ {0, 1}`), `Flatten`, `Gemm`, and
`Concat` (`axis ∈ {1, -3}`).

No unproved IR pass runs inside `compileOnnxBytes`: `fuseConvActBitExactCore` gates `Conv + Act`
fusion on `isBitExactConvAct` (so `Conv + Relu`/`Clip`/`Sigmoid`/`HardSigmoid(alpha ≥ 0.2, 0.5)`
fuse bit-exactly at `0 ULP` while `Conv + HardSigmoid(1/6, 0.5)` stays unfused and `0 ULP`,
proved in `Vane/Proofs/Fusion.lean` and `Vane/Proofs/E2E.lean`), and `dce`/`viewSimplify` are
composed into `e2e_core_to_chain_concurrent_sound` and
`e2e_core_to_tiledWithViews_concurrent_sound`.
Soundness of `compileOnnxBytes` against `Vane.Spec.evalOnnxBytes` is proved end-to-end in
`Vane/Proofs/E2E.lean`.
-/

namespace Vane.Frontend.Lower

open Vane.TaskStream
open Vane.Pe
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

/-- Look up a list of non-constant activation tensors in `mp`. -/
def lookupActivations (opName : String) (mp : OnnxLowerMap) :
    List String → Except String (List (ValueId × List Nat))
  | [] => .ok []
  | name :: rest => do
    let info ← lookupActivation opName mp name
    let tail ← lookupActivations opName mp rest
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

/-- Lower a single binary PE FP16 ONNX node (`Add`, `Sub`, or `Mul`) into a CoreIR `.elemBinary` node. -/
def lowerOnnxPeBinary (opName : String) (bop : ElemBinaryOp)
    (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if nd.inputs.size != 2 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: {opName} expects 2 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"lowerOnnxToCore: {opName} expects 0 attributes, got {nd.attributes.size}"
  let outName := nd.outputs[0]!
  checkOutFresh opName mp outName
  let (lhsVid, lhsShape) ← lookupActivation opName mp nd.inputs[0]!
  let (rhsVid, rhsShape) ← lookupActivation opName mp nd.inputs[1]!
  let some outShape := onnxBroadcastShape? lhsShape rhsShape
    | throw s!"lowerOnnxToCore: {opName} incompatible broadcast shapes {lhsShape} and {rhsShape}"
  let some outD := logicalToDims? outShape
    | throw s!"lowerOnnxToCore: {opName} unsupported output shape {outShape}"
  let some lhsD := alignToLogical? lhsShape outShape
    | throw s!"lowerOnnxToCore: {opName} unsupported lhs broadcast shape {lhsShape} -> {outShape}"
  let some rhsD := alignToLogical? rhsShape outShape
    | throw s!"lowerOnnxToCore: {opName} unsupported rhs broadcast shape {rhsShape} -> {outShape}"
  if max lhsShape.length rhsShape.length != outShape.length || !bcastCompatible lhsD rhsD outD then
    throw s!"lowerOnnxToCore: {opName} unsupported broadcast geometry {lhsShape} and {rhsShape} -> {outShape}"
  let outVid := nextVid
  let outTy : TensorType := { shape := outShape.toArray, dtype := .fp16 }
  let coreNode : IRNode CoreOp := {
    name := if nd.name.isEmpty then outName else nd.name
    op := .elemBinary bop
    inputs := #[lhsVid, rhsVid]
    outputs := #[(outVid, outTy)]
  }
  pure (nextVid + 1, (outName, outVid, outShape, false) :: mp, [coreNode])

/-- Lower an ONNX `Sub` node into a CoreIR `.elemBinary .sub` node. -/
def lowerSub (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) :=
  lowerOnnxPeBinary "Sub" .sub nextVid mp nd

/-- Lower an ONNX `Add` node into a CoreIR `.elemBinary .add` node. -/
def lowerAdd (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) :=
  lowerOnnxPeBinary "Add" .add nextVid mp nd

/-- Lower an ONNX `Mul` node into a CoreIR `.elemBinary .mul` node. -/
def lowerMul (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) :=
  lowerOnnxPeBinary "Mul" .mul nextVid mp nd

/-- Lower a 4D channel-axis ONNX `Concat` node (`axis ∈ {1, -3}`, `≥ 2` inputs) into a single
    CoreIR `.concat 1` node. -/
def lowerConcat (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if nd.inputs.size < 2 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: Concat expects >= 2 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  let _ ← parseOnnxConcatAxis nd.attributes.toList
  let outName := nd.outputs[0]!
  checkOutFresh "Concat" mp outName
  let inInfos ← lookupActivations "Concat" mp nd.inputs.toList
  let outShape ← resolveOnnxConcat (inInfos.map Prod.snd)
  let outVid := nextVid
  let outTy : TensorType := { shape := outShape.toArray, dtype := .fp16 }
  let coreNode : IRNode CoreOp := {
    name := if nd.name.isEmpty then outName else nd.name
    op := .concat 1
    inputs := (inInfos.map Prod.fst).toArray
    outputs := #[(outVid, outTy)]
  }
  pure (nextVid + 1, (outName, outVid, outShape, false) :: mp, [coreNode])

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

/-- Lower an ONNX `Sigmoid` node (4D `[1, C, H, W]` or 2D `[1, C]`) into a CoreIR
    `.lut (.lut .sigmoid)` node. -/
def lowerSigmoid (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: Sigmoid expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"lowerOnnxToCore: Sigmoid expects 0 attributes, got {nd.attributes.size}"
  let outName := nd.outputs[0]!
  checkOutFresh "Sigmoid" mp outName
  let (inVid, inShape) ← lookupActivation "Sigmoid" mp nd.inputs[0]!
  let _ ← validateOnnxActShape "Sigmoid" inShape
  checkUnshiftedGeneralLut "Sigmoid" .sigmoid
  let outVid := nextVid
  let outTy : TensorType := { shape := inShape.toArray, dtype := .fp16 }
  let coreNode : IRNode CoreOp := {
    name := if nd.name.isEmpty then outName else nd.name
    op := .lut (.lut .sigmoid)
    inputs := #[inVid]
    outputs := #[(outVid, outTy)]
  }
  pure (nextVid + 1, (outName, outVid, inShape, false) :: mp, [coreNode])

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
  match parseOnnxGemmAttrs nd.attributes.toList with
  | .ok () =>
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
  | .error _ =>
    match parseOnnxGemmMode nd.attributes.toList with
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
    | .ok .staticMatVec =>
      throw "lowerOnnxToCore: Gemm internal attribute mode mismatch"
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

/-- Lower a single ONNX node into one or more CoreIR nodes, updating the symbol map and next `ValueId`. -/
def lowerOnnxNode (inits : List OnnxInitSpec) (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if !nd.domain.isEmpty && nd.domain != "ai.onnx" then
    throw s!"lowerOnnxToCore: unsupported ONNX domain '{nd.domain}'"
  match nd.opType with
  | "Relu" => lowerRelu nextVid mp nd
  | "Clip" => lowerClip inits nextVid mp nd
  | "Sigmoid" => lowerSigmoid nextVid mp nd
  | "HardSigmoid" => lowerHardSigmoid nextVid mp nd
  | "HardSwish" => lowerHardSwish nextVid mp nd
  | "Sub" => lowerSub nextVid mp nd
  | "Add" => lowerAdd nextVid mp nd
  | "Mul" => lowerMul nextVid mp nd
  | "Conv" => lowerConv nextVid mp nd
  | "GlobalAveragePool" => lowerGlobalAveragePool nextVid mp nd
  | "MaxPool" => lowerPool .max nextVid mp nd
  | "AveragePool" => lowerPool .avg nextVid mp nd
  | "Flatten" => lowerFlatten nextVid mp nd
  | "Gemm" => lowerGemm inits nextVid mp nd
  | "Concat" => lowerConcat nextVid mp nd
  | other => throw s!"lowerOnnxToCore: unsupported ONNX op '{other}'"

/-- Lower a topological list of ONNX nodes into CoreIR nodes. -/
def lowerOnnxNodes (inits : List OnnxInitSpec) (nextVid : Nat) (mp : OnnxLowerMap)
    (nodes : List OnnxNode) (acc : List (IRNode CoreOp)) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) :=
  match nodes with
  | [] => .ok (nextVid, mp, acc.reverse)
  | nd :: rest => do
    let (nextVid', mp', coreNds) ← lowerOnnxNode inits nextVid mp nd
    lowerOnnxNodes inits nextVid' mp' rest (coreNds.reverse ++ acc)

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
  checkOnnxOpsetImports model.opsetImports.toList
  let g := model.graph
  let initSpecs ← extractOnnxInitSpecs g
  let inSpecs ← extractOnnxInputSpecs g
  if g.outputs.isEmpty then
    throw "lowerOnnxToCore: ONNX graph has 0 outputs"
  let (nextVid0, mp0, coreInputs) := registerOnnxInputs inSpecs.toList 0 [] []
  let (nextVid1, mp1, initAcc) := registerOnnxInitializers initSpecs.toList nextVid0 mp0 []
  let (_, mpFinal, coreNodes) ← lowerOnnxNodes initSpecs.toList nextVid1 mp1 g.nodes.toList initAcc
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
    0-ULP bit-exact (`Relu`, `Clip`, `Sigmoid`, and `HardSigmoid` with `|preScale| ≥ 1.0`, i.e.,
    `alpha ≥ 0.2`) fuse, while `Conv + HardSigmoid(1/6, 0.5)` (`preScale = f16(5/6) = 0x3aab < 1.0`)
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
    `lowerCoreToAne` →
    (`sealUnifiedSingle` | `sealUnifiedPartitioned` | `sealUnifiedSpatialTiled`). -/
def compileOnnxBytes (rawOnnx : ByteArray) (opts : CompileOnnxOpts := {}) :
    Except String VerifiedUnifiedChain := do
  checkSpatialTilePartitionConflict opts.spatialTileMode (opts.partitionMode != .off)
  let model ← parseOnnx rawOnnx
  let g0 ← lowerOnnxToCore model opts.target
  let g1 := (fuseConvActBitExactCore g0).1
  let g2 := viewSimplify (dce g1) compileOnnxViewFuel
  let aneProg ← lowerCoreToAne g2 {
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
