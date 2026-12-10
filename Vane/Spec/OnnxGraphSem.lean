module

public import Vane.Frontend.Onnx
public import Vane.Spec.CoreFp16Sem
public import Vane.Backend.Partition
public import Vane.Backend.SpatialTile

@[expose] public section

/-!
# Whole-Graph Static-Shape FP16 ONNX Semantics (`Vane.Spec.OnnxGraphSem`)

Defines the ground-truth static-shape FP16 ONNX graph semantics (`evalOnnxBytes` /
`evalOnnxGraph`), explicit input validity (`ValidOnnxInputs`), and explicit FP16 / ANE
`neNorm` input domain predicates (`InputsNonNaN`, `InputsNeNorm`) for the single unbroken
end-to-end ONNX → HWX soundness theorem `Vane.Spec.S_compileOnnxBytes_e2e_sound`.

Commit 1 supports 1 ONNX operator (`Relu`) over self-contained static-shape FP16 `.onnx`
bytes with exact IEEE-754 binary16 `Relu` semantics (`onnxFp16Relu`: `NaN → NaN`,
negative and `-0.0 → +0.0`, non-negative → identity). Subsequent Lane A spec PRs extend
`evalOnnxNode` one operator at a time alongside ORT differential tests.
-/

namespace Vane.Spec

open Vane.TaskStream
open Vane.Pe
open Vane.IR
open Vane.Ane
open Vane.Backend.SyncAndEmit
open Vane.Backend.Partition
open Vane.Backend.SpatialTile
open Vane.Frontend.Onnx
open Vane.Spec.Machine

-- ============================================================================
-- 1. Compilation Options (Visible to Both `compileOnnxBytes` and `evalOnnxBytes`)
-- ============================================================================

/-- Compilation options for `compileOnnxBytes`.
    Commit 1 restricts compilation to self-contained static-shape FP16 `.onnx` bytes
    (no external SafeTensors or shape overrides). -/
structure CompileOnnxOpts where
  target : Target := .h17
  placement : EdgePlacementMode := .auto
  stripMode : StripMode := .off
  partitionMode : PartitionMode := .off
  spatialTileMode : SpatialTileMode := .off
  allowWStrip : Bool := false
  deriving Repr, BEq, Inhabited

-- ============================================================================
-- 2. Exact IEEE-754 FP16 ONNX Scalar Semantics & Input Domain Predicates
-- ============================================================================

/-- Exact IEEE-754 binary16 ONNX `Relu(x) = max(+0.0, x)`:
    - `NaN → NaN` (preserves input NaN bit pattern; honest IEEE ONNX semantics,
      distinct from ANE `neRelu` which maps `NaN → ±Inf` via `neNorm`)
    - `-0.0` and all negative values (including `-Inf`) → `+0.0` (`0x0000`)
    - `+0.0` and all positive values (including `+Inf`) → `x` -/
def onnxFp16Relu (u : UInt16) : UInt16 :=
  if isF16NaN u then u
  else if (u &&& 0x8000) != 0 then 0x0000
  else u

/-- Every populated FP16 cell across all runtime input surfaces is non-NaN. -/
def InputsNonNaN (inputs : Array (Machine.Surface UInt16)) : Prop :=
  ∀ (i : Fin inputs.size) (j : Fin (inputs[i]'i.isLt).size) (u : UInt16),
    (inputs[i]'i.isLt)[j]'j.isLt = some u → isF16NaN u = false

/-- Every populated FP16 cell across all runtime input surfaces is a fixed point of `neNorm`
    (no NaN and no `-0.0`). -/
def InputsNeNorm (inputs : Array (Machine.Surface UInt16)) : Prop :=
  ∀ (i : Fin inputs.size) (j : Fin (inputs[i]'i.isLt).size) (u : UInt16),
    (inputs[i]'i.isLt)[j]'j.isLt = some u → neNorm u = u

-- ============================================================================
-- 3. Static-Shape FP16 ONNX Graph Validation & Surface <-> Tensor Bridges
-- ============================================================================

/-- Validated static FP16 ONNX graph input descriptor. -/
structure OnnxInputSpec where
  name : String
  shape : List Nat
  dims : TensorDims
  shapeValid : logicalToDims? shape = some dims

/-- Parse a static strictly-positive ONNX `TensorShapeProto` dimension list. -/
def parseStaticOnnxShape : List OnnxDim → Except String (List Nat)
  | [] => .ok []
  | d :: rest =>
    if !d.hasValue || !d.param.isEmpty then
      .error s!"dynamic ONNX dimension '{d.param}' is unsupported (static shapes required)"
    else if d.value <= 0 then
      .error s!"non-positive ONNX dimension {d.value} is unsupported"
    else
      match parseStaticOnnxShape rest with
      | .ok tail => .ok (d.value.toNat :: tail)
      | .error e => .error e

/-- Parse and validate one static-shape FP16 ONNX graph input `ValueInfoProto`. -/
def parseOnnxInputSpec (vi : OnnxValueInfo) : Except String OnnxInputSpec := do
  if vi.name.isEmpty then
    throw "ONNX graph input has empty name"
  if vi.elemType != onnxFloat16 then
    throw s!"ONNX input '{vi.name}' has elem_type {vi.elemType} (only FLOAT16=10 is supported)"
  if !vi.hasShape then
    throw s!"ONNX input '{vi.name}' is missing static shape"
  let sh ← parseStaticOnnxShape vi.dims.toList
  match hsh : logicalToDims? sh with
  | some d => pure { name := vi.name, shape := sh, dims := d, shapeValid := hsh }
  | none => throw s!"ONNX input '{vi.name}' has unsupported static shape {sh}"

def extractOnnxInputSpecsAux :
    List OnnxValueInfo → List String → Except String (List OnnxInputSpec)
  | [], _ => .ok []
  | vi :: rest, seen => do
    let spec ← parseOnnxInputSpec vi
    if seen.contains spec.name then
      throw s!"duplicate ONNX graph input name '{spec.name}'"
    let tail ← extractOnnxInputSpecsAux rest (spec.name :: seen)
    pure (spec :: tail)

/-- Extract validated static FP16 runtime input descriptors from an `OnnxGraph`.
    Commit 1 requires self-contained graphs with no initializers and 1..3 inputs. -/
def extractOnnxInputSpecs (g : OnnxGraph) : Except String (Array OnnxInputSpec) := do
  if !g.initializers.isEmpty then
    throw s!"ONNX initializers are unsupported in Commit 1 (found {g.initializers.size})"
  if g.inputs.isEmpty then
    throw "ONNX graph has 0 inputs"
  if g.inputs.size > 3 then
    throw s!"ONNX graph has {g.inputs.size} inputs (supported: 1..3)"
  let specs ← extractOnnxInputSpecsAux g.inputs.toList []
  pure specs.toArray

/-- Validate an optional output `ValueInfoProto` type and static shape declaration against `shape`. -/
def checkOnnxOutputInfo (vi : OnnxValueInfo) (shape : List Nat) : Except String Unit := do
  if vi.name.isEmpty then
    throw "ONNX graph output has empty name"
  if vi.elemType != 0 && vi.elemType != onnxFloat16 then
    throw s!"ONNX output '{vi.name}' has elem_type {vi.elemType} (only FLOAT16=10 is supported)"
  if vi.hasShape then
    let declSh ← parseStaticOnnxShape vi.dims.toList
    if declSh != shape then
      throw s!"ONNX output '{vi.name}' declared shape {declSh} != computed shape {shape}"
  pure ()

/-- Check that every active `(ch, r, col)` coordinate in `d` is populated (`some`) in `s`. -/
def surfaceAllActivePresent (d : TensorDims) (s : Machine.Surface UInt16) : Bool :=
  (List.range d.c).all fun ch =>
    (List.range d.h).all fun r =>
      (List.range d.w).all fun col =>
        (s.getD (surfOffset d ch r col / 2) none).isSome

/-- Read active coordinates `(ch, r, col)` of `s` into a 3D `Tensor UInt16 d`. -/
def surfaceReadTensor (d : TensorDims) (s : Machine.Surface UInt16) : Tensor UInt16 d :=
  fun ch r col => (elem d s ch r col).getD 0x0000

/-- Valid input surfaces for `rawOnnx` (under `opts`): `rawOnnx` parses to a valid static-shape
    FP16 ONNX graph and every runtime input surface `inputs[i]` is the canonical 64B-aligned
    `surfaceOf d t` encoding of a tensor matching input `i`'s declared shape. -/
def ValidOnnxInputs (rawOnnx : ByteArray) (_opts : CompileOnnxOpts)
    (inputs : Array (Machine.Surface UInt16)) : Prop :=
  ∃ (model : OnnxModel) (inSpecs : Array OnnxInputSpec),
    parseOnnx rawOnnx = .ok model ∧
    extractOnnxInputSpecs model.graph = .ok inSpecs ∧
    ∃ (hSz : inputs.size = inSpecs.size),
      ∀ (i : Fin inSpecs.size),
        ∃ (t : Tensor UInt16 (inSpecs[i]'i.isLt).dims),
          inputs[i.val]'(hSz.symm ▸ i.isLt) = surfaceOf (inSpecs[i]'i.isLt).dims t

-- ============================================================================
-- 4. Whole-Graph Executable ONNX FP16 Semantics (`evalOnnxGraph`, `evalOnnxBytes`)
-- ============================================================================

/-- Association-list environment mapping ONNX tensor names to evaluated FP16 `TensorVal`s. -/
abbrev OnnxValEnv := List (String × TensorVal UInt16)

/-- Look up tensor `name` in `env`. -/
def onnxValEnvLookup : OnnxValEnv → String → Option (TensorVal UInt16)
  | [], _ => none
  | (k, v) :: rest, name => if k == name then some v else onnxValEnvLookup rest name

/-- Populate initial `OnnxValEnv` from validated input specs and runtime surfaces. -/
def buildOnnxInputEnv :
    List OnnxInputSpec → List (Machine.Surface UInt16) → OnnxValEnv → Except String OnnxValEnv
  | [], [], acc => .ok acc
  | spec :: specs, surf :: surfs, acc =>
    if surfaceAllActivePresent spec.dims surf then
      let t := surfaceReadTensor spec.dims surf
      let tv := tensorToTensorValLogical spec.shape spec.dims spec.shapeValid t
      buildOnnxInputEnv specs surfs ((spec.name, tv) :: acc)
    else
      .error s!"evalOnnxGraph: input '{spec.name}' surface has missing active elements"
  | _, _, _ => .error "evalOnnxGraph: input count mismatch"

/-- NumPy / ONNX right-aligned positive-dimension broadcast shape inference. -/
def onnxBroadcastShapeAux : List Nat → List Nat → Option (List Nat)
  | [], [] => some []
  | a :: as, b :: bs =>
    if a == 0 || b == 0 then none
    else
      let d? :=
        if a == b then some a
        else if a == 1 then some b
        else if b == 1 then some a
        else none
      match d?, onnxBroadcastShapeAux as bs with
      | some d, some rest => some (d :: rest)
      | _, _ => none
  | _, _ => none

/-- Compute the ONNX right-aligned broadcast output shape of `a` and `b` (positive dims only). -/
def onnxBroadcastShape? (a b : List Nat) : Option (List Nat) :=
  let rank := max a.length b.length
  let a' := List.replicate (rank - a.length) 1 ++ a
  let b' := List.replicate (rank - b.length) 1 ++ b
  onnxBroadcastShapeAux a' b'

/-- Evaluate a single ONNX graph node under Vane's ANE-exact FP16 semantics:
    - `Relu`: exact IEEE-754 binary16 `Relu` (`onnxFp16Relu`, agreeing bit-for-bit with ANE
      `neRelu` on all non-NaN inputs).
    - `Sub`: exact ANE PE FP16 subtraction (`evalCoreBinaryVal .sub`, i.e., `peF16Binary .sub`
      with NumPy right-aligned broadcasting; agrees within `≤ 1 ULP` of IEEE-754 RNE ORT `Sub`
      on finite values). -/
def evalOnnxNode (env : OnnxValEnv) (nd : OnnxNode) : Except String OnnxValEnv := do
  if !nd.domain.isEmpty && nd.domain != "ai.onnx" then
    throw s!"evalOnnxNode: unsupported ONNX domain '{nd.domain}'"
  match nd.opType with
  | "Relu" =>
    if nd.inputs.size != 1 || nd.outputs.size != 1 then
      throw s!"evalOnnxNode: Relu expects 1 input and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
    if !nd.attributes.isEmpty then
      throw s!"evalOnnxNode: Relu expects 0 attributes, got {nd.attributes.size}"
    let inName := nd.inputs[0]!
    let outName := nd.outputs[0]!
    if outName.isEmpty then
      throw "evalOnnxNode: Relu output name is empty"
    if (onnxValEnvLookup env outName).isSome then
      throw s!"evalOnnxNode: duplicate SSA tensor name '{outName}'"
    let some x := onnxValEnvLookup env inName
      | throw s!"evalOnnxNode: unknown input tensor '{inName}'"
    let y : TensorVal UInt16 := {
      shape := x.shape
      data := fun idx => onnxFp16Relu (x.data idx)
    }
    pure ((outName, y) :: env)
  | "Sub" =>
    if nd.inputs.size != 2 || nd.outputs.size != 1 then
      throw s!"evalOnnxNode: Sub expects 2 inputs and 1 output, got {nd.inputs.size} and {nd.outputs.size}"
    if !nd.attributes.isEmpty then
      throw s!"evalOnnxNode: Sub expects 0 attributes, got {nd.attributes.size}"
    let lhsName := nd.inputs[0]!
    let rhsName := nd.inputs[1]!
    let outName := nd.outputs[0]!
    if outName.isEmpty then
      throw "evalOnnxNode: Sub output name is empty"
    if (onnxValEnvLookup env outName).isSome then
      throw s!"evalOnnxNode: duplicate SSA tensor name '{outName}'"
    let some lhs := onnxValEnvLookup env lhsName
      | throw s!"evalOnnxNode: unknown lhs input tensor '{lhsName}'"
    let some rhs := onnxValEnvLookup env rhsName
      | throw s!"evalOnnxNode: unknown rhs input tensor '{rhsName}'"
    let some outSh := onnxBroadcastShape? lhs.shape rhs.shape
      | throw s!"evalOnnxNode: Sub incompatible broadcast shapes {lhs.shape} and {rhs.shape}"
    let outTy : TensorType := { shape := outSh.toArray, dtype := .fp16 }
    match evalCoreBinaryVal .sub lhs rhs outTy with
    | some [y] => pure ((outName, y) :: env)
    | _ => throw s!"evalOnnxNode: Sub unsupported broadcast geometry {lhs.shape} - {rhs.shape} -> {outSh}"
  | other =>
    throw s!"evalOnnxNode: unsupported ONNX op '{other}'"

/-- Evaluate a topological list of ONNX nodes sequentially. -/
def evalOnnxNodes (env : OnnxValEnv) : List OnnxNode → Except String OnnxValEnv
  | [] => .ok env
  | nd :: rest => do
    let env' ← evalOnnxNode env nd
    evalOnnxNodes env' rest

/-- Collect graph outputs from `env` as canonical 64B-aligned `Machine.Surface UInt16`s. -/
def collectOnnxOutputs (env : OnnxValEnv) :
    List OnnxValueInfo → Except String (List (Machine.Surface UInt16))
  | [] => .ok []
  | vi :: rest => do
    let some y := onnxValEnvLookup env vi.name
      | throw s!"evalOnnxGraph: missing output tensor '{vi.name}'"
    checkOnnxOutputInfo vi y.shape
    match hsh : logicalToDims? y.shape with
    | none => throw s!"evalOnnxGraph: output '{vi.name}' has unsupported shape {y.shape}"
    | some d =>
      let surf := surfaceOf d (tensorValToTensorLogical d y hsh)
      let tail ← collectOnnxOutputs env rest
      pure (surf :: tail)

/-- Whole-graph FP16 ONNX semantics on a decoded `OnnxGraph`. -/
def evalOnnxGraph (g : OnnxGraph) (inputs : Array (Machine.Surface UInt16)) :
    Except String (Array (Machine.Surface UInt16)) := do
  let inSpecs ← extractOnnxInputSpecs g
  if g.outputs.isEmpty then
    throw "evalOnnxGraph: graph has 0 outputs"
  let env0 ← buildOnnxInputEnv inSpecs.toList inputs.toList []
  let envFinal ← evalOnnxNodes env0 g.nodes.toList
  let outs ← collectOnnxOutputs envFinal g.outputs.toList
  pure outs.toArray

/-- Top-level ground-truth FP16 ONNX semantics over raw `.onnx` bytes and runtime input surfaces. -/
def evalOnnxBytes (rawOnnx : ByteArray) (_opts : CompileOnnxOpts)
    (inputs : Array (Machine.Surface UInt16)) : Except String (Array (Machine.Surface UInt16)) := do
  let model ← parseOnnx rawOnnx
  evalOnnxGraph model.graph inputs

end Vane.Spec
