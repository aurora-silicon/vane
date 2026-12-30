module

public import Vane.WeightTemplate
public import Vane.IR.Rewrite
public import Vane.Frontend.Lower.NormOps
public import Vane.Frontend.Lower.ConvTranspose
public import Vane.Frontend.Lower.ExtendedOps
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

/-- Register validated ONNX inputs sequentially as CoreIR SSA values `0 .. inSpecs.length - 1`. -/
def registerOnnxInputs :
    List OnnxInputSpec → Nat → OnnxLowerMap → List (ValueId × String × TensorType) →
    (Nat × OnnxLowerMap × List (ValueId × String × TensorType))
  | [], nextVid, mp, acc => (nextVid, mp, acc.reverse)
  | spec :: rest, nextVid, mp, acc =>
    let ty : TensorType := { shape := (onnxShapeToCoreShape spec.shape).toArray, dtype := .fp16 }
    registerOnnxInputs rest (nextVid + 1) ((spec.name, nextVid, spec.shape, false) :: mp)
      ((nextVid, spec.name, ty) :: acc)

/-- Extract the optional third input name of an ONNX node (e.g. `Conv` or `Gemm` bias). -/
def optionalInputName (nd : OnnxNode) : Option String :=
  if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none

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
