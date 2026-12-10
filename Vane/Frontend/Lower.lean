module

public import Vane.Spec.OnnxGraphSem
public import Vane.UnifiedChain
import Vane.IR.Passes.ViewSimplify
import Vane.Backend.LayoutSelect

public section

/-!
# Verified ONNX Frontend Lowering (`Vane.Frontend.Lower`)

Minimal, clean verified ONNX → CoreIR → `dce` → `viewSimplify` → `lowerCoreToAne` →
`VerifiedUnifiedChain` compiler pipeline (`compileOnnxBytes`), currently supporting `Relu` and `Sub`.

No unproved IR pass runs inside `compileOnnxBytes`: only `dce` and `viewSimplify`
(both already composed into `e2e_core_to_chain_concurrent_sound` and
`e2e_core_to_tiledWithViews_concurrent_sound`). Soundness of `compileOnnxBytes` against
`Vane.Spec.evalOnnxBytes` is proved end-to-end in `Vane/Proofs/E2E.lean`.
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

/-- Association-list map from ONNX tensor name to `(CoreIR ValueId, static logical shape)`. -/
abbrev OnnxLowerMap := List (String × ValueId × List Nat)

/-- Look up an ONNX tensor name in the lowering symbol table. -/
def lookupLowerMap : OnnxLowerMap → String → Option (ValueId × List Nat)
  | [], _ => none
  | (k, v) :: rest, name => if k == name then some v else lookupLowerMap rest name

/-- Register validated ONNX inputs sequentially as CoreIR SSA values `0 .. inSpecs.length - 1`. -/
def registerOnnxInputs :
    List OnnxInputSpec → Nat → OnnxLowerMap → List (ValueId × String × TensorType) →
    (Nat × OnnxLowerMap × List (ValueId × String × TensorType))
  | [], nextVid, mp, acc => (nextVid, mp, acc.reverse)
  | spec :: rest, nextVid, mp, acc =>
    let ty : TensorType := { shape := spec.shape.toArray, dtype := .fp16 }
    registerOnnxInputs rest (nextVid + 1) ((spec.name, nextVid, spec.shape) :: mp)
      ((nextVid, spec.name, ty) :: acc)

/-- Lower a single ONNX node into a CoreIR node (`Relu` and `Sub`). -/
def lowerOnnxNode (nextVid : Nat) (mp : OnnxLowerMap) (nd : OnnxNode) :
    Except String (Nat × OnnxLowerMap × IRNode CoreOp) := do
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
    let some (inVid, inShape) := lookupLowerMap mp inName
      | throw s!"lowerOnnxToCore: unknown input tensor '{inName}'"
    let outVid := nextVid
    let outTy : TensorType := { shape := inShape.toArray, dtype := .fp16 }
    let coreNode : IRNode CoreOp := {
      name := if nd.name.isEmpty then outName else nd.name
      op := .lut .relu
      inputs := #[inVid]
      outputs := #[(outVid, outTy)]
    }
    pure (nextVid + 1, (outName, outVid, inShape) :: mp, coreNode)
  | "Sub" =>
    if nd.inputs.size != 2 || nd.outputs.size != 1 then
      throw s!"lowerOnnxToCore: Sub expects 2 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
    if !nd.attributes.isEmpty then
      throw s!"lowerOnnxToCore: Sub expects 0 attributes, got {nd.attributes.size}"
    let lhsName := nd.inputs[0]!
    let rhsName := nd.inputs[1]!
    let outName := nd.outputs[0]!
    if outName.isEmpty then
      throw "lowerOnnxToCore: Sub output name is empty"
    if (lookupLowerMap mp outName).isSome then
      throw s!"lowerOnnxToCore: duplicate SSA tensor name '{outName}'"
    let some (lhsVid, lhsShape) := lookupLowerMap mp lhsName
      | throw s!"lowerOnnxToCore: unknown lhs input tensor '{lhsName}'"
    let some (rhsVid, rhsShape) := lookupLowerMap mp rhsName
      | throw s!"lowerOnnxToCore: unknown rhs input tensor '{rhsName}'"
    let some outShape := onnxBroadcastShape? lhsShape rhsShape
      | throw s!"lowerOnnxToCore: Sub incompatible broadcast shapes {lhsShape} and {rhsShape}"
    let some outD := logicalToDims? outShape
      | throw s!"lowerOnnxToCore: Sub unsupported output shape {outShape}"
    let some lhsD := alignToLogical? lhsShape outShape
      | throw s!"lowerOnnxToCore: Sub unsupported lhs broadcast shape {lhsShape} -> {outShape}"
    let some rhsD := alignToLogical? rhsShape outShape
      | throw s!"lowerOnnxToCore: Sub unsupported rhs broadcast shape {rhsShape} -> {outShape}"
    if max lhsShape.length rhsShape.length != outShape.length || !bcastCompatible lhsD rhsD outD then
      throw s!"lowerOnnxToCore: Sub unsupported broadcast geometry {lhsShape} - {rhsShape} -> {outShape}"
    let outVid := nextVid
    let outTy : TensorType := { shape := outShape.toArray, dtype := .fp16 }
    let coreNode : IRNode CoreOp := {
      name := if nd.name.isEmpty then outName else nd.name
      op := .elemBinary .sub
      inputs := #[lhsVid, rhsVid]
      outputs := #[(outVid, outTy)]
    }
    pure (nextVid + 1, (outName, outVid, outShape) :: mp, coreNode)
  | other =>
    throw s!"lowerOnnxToCore: unsupported ONNX op '{other}'"

/-- Lower a topological list of ONNX nodes into CoreIR nodes. -/
def lowerOnnxNodes (nextVid : Nat) (mp : OnnxLowerMap)
    (nodes : List OnnxNode) (acc : List (IRNode CoreOp)) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) :=
  match nodes with
  | [] => .ok (nextVid, mp, acc.reverse)
  | nd :: rest => do
    let (nextVid', mp', coreNd) ← lowerOnnxNode nextVid mp nd
    lowerOnnxNodes nextVid' mp' rest (coreNd :: acc)

/-- Resolve ONNX graph outputs into CoreIR output `ValueId`s while validating declared output metadata. -/
def resolveOnnxOutputs (mp : OnnxLowerMap) : List OnnxValueInfo → Except String (List ValueId)
  | [] => .ok []
  | vi :: rest => do
    let some (outVid, outShape) := lookupLowerMap mp vi.name
      | throw s!"lowerOnnxToCore: missing output tensor '{vi.name}'"
    checkOnnxOutputInfo vi outShape
    let tail ← resolveOnnxOutputs mp rest
    pure (outVid :: tail)

/-- Lower a decoded static-shape FP16 `OnnxModel` into a validated `SSAGraph CoreOp`. -/
def lowerOnnxToCore (model : OnnxModel) (target : Target) : Except String (SSAGraph CoreOp) := do
  let g := model.graph
  if !g.initializers.isEmpty then
    throw s!"lowerOnnxToCore: ONNX initializers not yet lowered (found {g.initializers.size})"
  let inSpecs ← extractOnnxInputSpecs g
  if g.outputs.isEmpty then
    throw "lowerOnnxToCore: ONNX graph has 0 outputs"
  let (nextVid0, mp0, coreInputs) := registerOnnxInputs inSpecs.toList 0 [] []
  let (_, mpFinal, coreNodes) ← lowerOnnxNodes nextVid0 mp0 g.nodes.toList []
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
    `parseOnnx` → `lowerOnnxToCore` → `dce` → `viewSimplify` → `lowerCoreToAne` →
    (`sealUnifiedSingle` | `sealUnifiedPartitioned` | `sealUnifiedSpatialTiled`). -/
def compileOnnxBytes (rawOnnx : ByteArray) (opts : CompileOnnxOpts := {}) :
    Except String VerifiedUnifiedChain := do
  checkSpatialTilePartitionConflict opts.spatialTileMode (opts.partitionMode != .off)
  let model ← parseOnnx rawOnnx
  let g0 ← lowerOnnxToCore model opts.target
  let g2 := viewSimplify (dce g0) compileOnnxViewFuel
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
