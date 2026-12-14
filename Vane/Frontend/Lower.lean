module

public import Vane.Spec.OnnxGraphSem
public import Vane.UnifiedChain
import Vane.IR.Passes.CoreFuse
import Vane.IR.Passes.ViewSimplify
import Vane.Backend.LayoutSelect

public section

/-!
# Verified ONNX Frontend Lowering (`Vane.Frontend.Lower`)

Minimal, clean verified ONNX → CoreIR → `fuseConvActCore` → `dce` → `viewSimplify` →
`lowerCoreToAne` → `VerifiedUnifiedChain` compiler pipeline (`compileOnnxBytes`), supporting
static FP16 initializers, `Relu`, `Sub`, and `Conv`.

No unproved IR pass runs inside `compileOnnxBytes`: `fuseConvActCore` is proved bit-exact
(`0 ULP`) in `Vane/Proofs/Fusion.lean`, and `dce`/`viewSimplify` are already composed into
`e2e_core_to_chain_concurrent_sound` and `e2e_core_to_tiledWithViews_concurrent_sound`.
Soundness of `compileOnnxBytes` against `Vane.Spec.evalOnnxBytes` is proved end-to-end in
`Vane/Proofs/E2E.lean`.
-/

namespace Vane.Frontend.Lower

open Vane.TaskStream
open Vane.IR
open Vane.Ane
open Vane.Backend.LayoutSelect
open Vane.Backend.SyncAndEmit
open Vane.Backend.Partition
open Vane.Backend.SpatialTile
open Vane.UnifiedChain
open Vane.Frontend.Onnx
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
    let ty : TensorType := { shape := spec.shape.toArray, dtype := .fp16 }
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

/-- Lower a single binary PE FP16 ONNX node (`Add` or `Sub`) into a CoreIR `.elemBinary` node. -/
def lowerOnnxPeBinary (opName : String) (bop : ElemBinaryOp)
    (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × IRNode CoreOp) := do
  if nd.inputs.size != 2 || nd.outputs.size != 1 then
    throw s!"lowerOnnxToCore: {opName} expects 2 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
  if !nd.attributes.isEmpty then
    throw s!"lowerOnnxToCore: {opName} expects 0 attributes, got {nd.attributes.size}"
  let lhsName := nd.inputs[0]!
  let rhsName := nd.inputs[1]!
  let outName := nd.outputs[0]!
  if outName.isEmpty then
    throw s!"lowerOnnxToCore: {opName} output name is empty"
  if (lookupLowerMap mp outName).isSome then
    throw s!"lowerOnnxToCore: duplicate SSA tensor name '{outName}'"
  let some (lhsVid, lhsShape, lhsIsConst) := lookupLowerMap mp lhsName
    | throw s!"lowerOnnxToCore: unknown lhs input tensor '{lhsName}'"
  let some (rhsVid, rhsShape, rhsIsConst) := lookupLowerMap mp rhsName
    | throw s!"lowerOnnxToCore: unknown rhs input tensor '{rhsName}'"
  if lhsIsConst || rhsIsConst then
    throw s!"lowerOnnxToCore: {opName} on constant initializers ('{lhsName}', '{rhsName}') is unsupported"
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
  pure (nextVid + 1, (outName, outVid, outShape, false) :: mp, coreNode)

/-- Look up a validated static FP16 ONNX initializer descriptor by name. -/
def lookupOnnxInitSpec : List OnnxInitSpec → String → Option OnnxInitSpec
  | [], _ => none
  | spec :: rest, name => if spec.name == name then some spec else lookupOnnxInitSpec rest name

/-- Resolve an optional ONNX `Gemm` bias tensor name `C` into a static initializer `(vid, shape)`. -/
def lookupGemmBias (mp : OnnxLowerMap) (cName? : Option String) :
    Except String (Option (ValueId × List Nat)) :=
  match cName? with
  | none => pure none
  | some cn =>
    match lookupLowerMap mp cn with
    | some (cVid, cShape, cIsConst) =>
      if !cIsConst then
        throw s!"lowerOnnxToCore: Gemm bias C '{cn}' must be a static FP16 initializer"
      else
        pure (some (cVid, cShape))
    | none => throw s!"lowerOnnxToCore: unknown Gemm bias C '{cn}'"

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

/-- Lower a single ONNX node into one or more CoreIR nodes, updating the symbol map and next `ValueId`. -/
def lowerOnnxNode (inits : List OnnxInitSpec) (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if !nd.domain.isEmpty && nd.domain != "ai.onnx" then
    throw s!"lowerOnnxToCore: unsupported ONNX domain '{nd.domain}'"
  match nd.opType with
  | "Relu" =>
    if nd.inputs.size != 1 || nd.outputs.size != 1 then
      throw s!"lowerOnnxToCore: Relu expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
    if !nd.attributes.isEmpty then
      throw s!"lowerOnnxToCore: Relu expects 0 attributes, got {nd.attributes.size}"
    let inName := nd.inputs[0]!
    let outName := nd.outputs[0]!
    if outName.isEmpty then
      throw "lowerOnnxToCore: Relu output name is empty"
    if (lookupLowerMap mp outName).isSome then
      throw s!"lowerOnnxToCore: duplicate SSA tensor name '{outName}'"
    let some (inVid, inShape, inIsConst) := lookupLowerMap mp inName
      | throw s!"lowerOnnxToCore: unknown input tensor '{inName}'"
    if inIsConst then
      throw s!"lowerOnnxToCore: Relu on constant initializer '{inName}' is unsupported"
    let outVid := nextVid
    let outTy : TensorType := { shape := inShape.toArray, dtype := .fp16 }
    let coreNode : IRNode CoreOp := {
      name := if nd.name.isEmpty then outName else nd.name
      op := .lut .relu
      inputs := #[inVid]
      outputs := #[(outVid, outTy)]
    }
    pure (nextVid + 1, (outName, outVid, inShape, false) :: mp, [coreNode])
  | "Clip" =>
    if nd.inputs.size != 3 || nd.outputs.size != 1 then
      throw s!"lowerOnnxToCore: Clip expects 3 inputs (X, min, max) and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
    if !nd.attributes.isEmpty then
      throw s!"lowerOnnxToCore: Clip expects 0 attributes, got {nd.attributes.size}"
    let inName := nd.inputs[0]!
    let minName := nd.inputs[1]!
    let maxName := nd.inputs[2]!
    let outName := nd.outputs[0]!
    if outName.isEmpty then
      throw "lowerOnnxToCore: Clip output name is empty"
    if (lookupLowerMap mp outName).isSome then
      throw s!"lowerOnnxToCore: duplicate SSA tensor name '{outName}'"
    let some (inVid, inShape, inIsConst) := lookupLowerMap mp inName
      | throw s!"lowerOnnxToCore: unknown Clip input tensor '{inName}'"
    if inIsConst then
      throw s!"lowerOnnxToCore: Clip on constant initializer '{inName}' is unsupported"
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
    let outTy : TensorType := { shape := inShape.toArray, dtype := .fp16 }
    let coreNode : IRNode CoreOp := {
      name := if nd.name.isEmpty then outName else nd.name
      op := .lut actSpec
      inputs := #[inVid]
      outputs := #[(outVid, outTy)]
    }
    pure (nextVid + 1, (outName, outVid, inShape, false) :: mp, [coreNode])
  | "Sub" => do
    let (nv', mp', coreNd) ← lowerOnnxPeBinary "Sub" .sub nextVid mp nd
    pure (nv', mp', [coreNd])
  | "Add" => do
    let (nv', mp', coreNd) ← lowerOnnxPeBinary "Add" .add nextVid mp nd
    pure (nv', mp', [coreNd])
  | "Conv" =>
    if (nd.inputs.size != 2 && nd.inputs.size != 3) || nd.outputs.size != 1 then
      throw s!"lowerOnnxToCore: Conv expects 2 or 3 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
    let xName := nd.inputs[0]!
    let wName := nd.inputs[1]!
    let bName? : Option String :=
      if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none
    let outName := nd.outputs[0]!
    if outName.isEmpty then
      throw "lowerOnnxToCore: Conv output name is empty"
    if (lookupLowerMap mp outName).isSome then
      throw s!"lowerOnnxToCore: duplicate SSA tensor name '{outName}'"
    let some (xVid, xShape, xIsConst) := lookupLowerMap mp xName
      | throw s!"lowerOnnxToCore: unknown Conv input tensor '{xName}'"
    if xIsConst then
      throw s!"lowerOnnxToCore: Conv activation input '{xName}' cannot be a constant initializer"
    let some (wVid, wShape, wIsConst) := lookupLowerMap mp wName
      | throw s!"lowerOnnxToCore: unknown Conv weight tensor '{wName}'"
    if !wIsConst then
      throw s!"lowerOnnxToCore: Conv weight '{wName}' must be a static FP16 initializer"
    let bInfo? ← match bName? with
      | none => pure none
      | some bn =>
        match lookupLowerMap mp bn with
        | some (bVid, bShape, bIsConst) =>
          if !bIsConst then
            throw s!"lowerOnnxToCore: Conv bias '{bn}' must be a static FP16 initializer"
          else
            pure (some (bVid, bShape))
        | none => throw s!"lowerOnnxToCore: unknown Conv bias tensor '{bn}'"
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
  | "GlobalAveragePool" =>
    if nd.inputs.size != 1 || nd.outputs.size != 1 then
      throw s!"lowerOnnxToCore: GlobalAveragePool expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
    if !nd.attributes.isEmpty then
      throw s!"lowerOnnxToCore: GlobalAveragePool expects 0 attributes, got {nd.attributes.size}"
    let inName := nd.inputs[0]!
    let outName := nd.outputs[0]!
    if outName.isEmpty then
      throw "lowerOnnxToCore: GlobalAveragePool output name is empty"
    if (lookupLowerMap mp outName).isSome then
      throw s!"lowerOnnxToCore: duplicate SSA tensor name '{outName}'"
    let some (inVid, inShape, inIsConst) := lookupLowerMap mp inName
      | throw s!"lowerOnnxToCore: unknown GlobalAveragePool input tensor '{inName}'"
    if inIsConst then
      throw s!"lowerOnnxToCore: GlobalAveragePool on constant initializer '{inName}' is unsupported"
    match inShape with
    | [1, c, h, w] =>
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
    | _ =>
      throw s!"lowerOnnxToCore: GlobalAveragePool expects 4D [1, C, H, W] input, got {inShape}"
  | "Flatten" =>
    if nd.inputs.size != 1 || nd.outputs.size != 1 then
      throw s!"lowerOnnxToCore: Flatten expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
    let axis ← parseOnnxFlattenAxis nd.attributes.toList
    let inName := nd.inputs[0]!
    let outName := nd.outputs[0]!
    if outName.isEmpty then
      throw "lowerOnnxToCore: Flatten output name is empty"
    if (lookupLowerMap mp outName).isSome then
      throw s!"lowerOnnxToCore: duplicate SSA tensor name '{outName}'"
    let some (inVid, inShape, inIsConst) := lookupLowerMap mp inName
      | throw s!"lowerOnnxToCore: unknown Flatten input tensor '{inName}'"
    if inIsConst then
      throw s!"lowerOnnxToCore: Flatten on constant initializer '{inName}' is unsupported"
    match inShape with
    | [1, c, 1, 1] =>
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
    | _ =>
      throw s!"lowerOnnxToCore: Flatten expects 4D [1, C, 1, 1] input, got {inShape}"
  | "Gemm" =>
    if (nd.inputs.size != 2 && nd.inputs.size != 3) || nd.outputs.size != 1 then
      throw s!"lowerOnnxToCore: Gemm expects 2 or 3 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
    parseOnnxGemmAttrs nd.attributes.toList
    let aName := nd.inputs[0]!
    let bName := nd.inputs[1]!
    let cName? : Option String :=
      if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none
    let outName := nd.outputs[0]!
    if outName.isEmpty then
      throw "lowerOnnxToCore: Gemm output name is empty"
    if (lookupLowerMap mp outName).isSome then
      throw s!"lowerOnnxToCore: duplicate SSA tensor name '{outName}'"
    let some (aVid, aShape, aIsConst) := lookupLowerMap mp aName
      | throw s!"lowerOnnxToCore: unknown Gemm input A '{aName}'"
    if aIsConst then
      throw s!"lowerOnnxToCore: Gemm activation input A '{aName}' cannot be a constant initializer"
    let some bSpec := lookupOnnxInitSpec inits bName
      | throw s!"lowerOnnxToCore: Gemm weight B '{bName}' must be a static FP16 initializer"
    let cInfo? ← lookupGemmBias mp cName?
    match aShape, bSpec.shape with
    | [1, cin], [cout, cinB] =>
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
    | _, _ =>
      throw s!"lowerOnnxToCore: Gemm expects A=[1, Cin] and B=[Cout, Cin], got A={aShape} B={bSpec.shape}"
  | other =>
    throw s!"lowerOnnxToCore: unsupported ONNX op '{other}'"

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

/-- View-simplification fuel fixed for `compileOnnxBytes`. -/
def compileOnnxViewFuel : Nat := 4

/-- Compile raw self-contained static-shape FP16 `.onnx` bytes into a semantically sealed
    `VerifiedUnifiedChain` certificate.

    Pipeline (zero unproved passes):
    `parseOnnx` → `lowerOnnxToCore` → `fuseConvActCore` → `dce` → `viewSimplify` → `lowerCoreToAne` →
    (`sealUnifiedSingle` | `sealUnifiedPartitioned` | `sealUnifiedSpatialTiled`). -/
def compileOnnxBytes (rawOnnx : ByteArray) (opts : CompileOnnxOpts := {}) :
    Except String VerifiedUnifiedChain := do
  checkSpatialTilePartitionConflict opts.spatialTileMode (opts.partitionMode != .off)
  let model ← parseOnnx rawOnnx
  let g0 ← lowerOnnxToCore model opts.target
  let g1 := (fuseConvActCore g0).1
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
