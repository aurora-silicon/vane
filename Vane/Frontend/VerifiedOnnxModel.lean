module

public import Vane.Frontend.OnnxSem
public import Vane.Frontend.VerifiedOpWave3
public import Vane.Frontend.VerifiedOpWave5
public import Vane.Frontend.VerifiedOpWave6

public section

/-!
# Type-Sealed Verified ONNX Model (`Vane.Frontend.VerifiedOnnxModel`)

Closes the ONNX frontend boundary at the Lean type level (0 legacy ops):
- `VerifiedOnnxOp` is a closed inductive enumerating all 89 proof-gated ONNX operators across
  Waves 1–6, with 1-to-1 `opTypeName : VerifiedOnnxOp → String` and total `parseVerifiedOnnxOp?`
  backed strictly by the Wave 1–6 verified parsers/predicates;
- `VerifiedOnnxNode` carries `op : VerifiedOnnxOp` and **NO `opType : String` field at all**;
- `VerifiedOnnxNode`, `VerifiedOnnxGraph`, and `VerifiedOnnxModel` have `private mk ::`
  constructors so no code outside this module can construct an unverified ONNX model;
- `sealOnnxModel`, `parseVerifiedOnnx`, and `loadVerifiedOnnx` fail closed with
  `node '{lbl}' ({nd.opType}): unsupported ONNX operator '{nd.opType}'` whenever any node
  carries an operator outside the 89-op verified universe.

Outside the 5-module TCB (`Vane/Verify.lean` does not import this module).
-/

namespace Vane.Frontend.VerifiedOnnxModel

open Vane.Frontend.Onnx
open Vane.Frontend.OnnxSem
open Vane.Frontend.VerifiedOpWave2
open Vane.Frontend.VerifiedOpWave3
open Vane.Frontend.VerifiedOpWave4
open Vane.Frontend.VerifiedOpWave5
open Vane.Frontend.VerifiedOpWave6

-- Re-export non-AST ONNX payload/metadata types and dtype constants so `Vane.Frontend.Lower`
-- never needs to import or open `Vane.Frontend.Onnx` directly.
export Vane.Frontend.Onnx (
  OnnxDim OnnxValueInfo OnnxTensor OnnxAttribute OnnxOpsetImport
  onnxFloat onnxUint8 onnxInt8 onnxInt32 onnxInt64 onnxBool onnxFloat16
  onnxDataExternal
)

/-- Wave 4 verified ONNX reduction operators (7 ops). -/
inductive VerifiedReduceOpKind where
  | l1
  | l2
  | max
  | mean
  | min
  | sum
  | sumSquare
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Closed inductive universe of all 89 proof-gated ONNX operators across Waves 1–6.
    Every constructor inhabitant maps bijectively to a verified ONNX `op_type` string backed
    by a kernel-checked soundness certificate in `Vane.Proofs`. -/
inductive VerifiedOnnxOp where
  -- Wave 1 (20 ops): stateless elementwise unary & binary
  | wave1Unary (k : OnnxScalarUnaryOp)
  | swish
  | wave1Binary (k : OnnxScalarBinaryOp)
  -- Wave 2 (14 ops): parameterized/composite activations & inference passthroughs
  | paramUnary (k : ParamUnaryCoreKind)
  | compositeUnary (k : CompositeUnaryCoreKind)
  | highUnary (k : HighUnaryOpKind)
  | passthrough (k : PassthroughOpKind)
  -- Wave 3 (12 ops): comparisons, logical ops, Where, PRelu, Cast
  | compare (k : CompareOpKind)
  | logic (k : LogicOpKind)
  | whereOp
  | prelu
  | cast
  -- Wave 4 (11 ops): reductions, Softmax, LogSoftmax, ArgMax/ArgMin
  | reduce (k : VerifiedReduceOpKind)
  | softmax
  | logSoftmax
  | argExtremum (k : ArgExtremumKind)
  -- Wave 5 (16 ops): Constant, core views, partition, replication/pad, spatial layout
  | constant
  | viewCore (k : ViewCoreOpKind)
  | partition (k : PartitionOpKind)
  | repPad (k : RepPadOpKind)
  | spatialLayout (k : SpatialLayoutOpKind)
  -- Wave 6 (16 ops): Conv, Pool, Linear, Norm, Gather, DequantizeLinear
  | conv (k : ConvOpKind)
  | pool (k : PoolOpKind)
  | linear (k : LinearOpKind)
  | norm (k : NormOpKind)
  | gather
  | dequantizeLinear
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Canonical ONNX `op_type` string for every `VerifiedOnnxOp` constructor. -/
@[expose] def VerifiedOnnxOp.opTypeName : VerifiedOnnxOp → String
  | .wave1Unary .abs         => "Abs"
  | .wave1Unary .neg         => "Neg"
  | .wave1Unary .log         => "Log"
  | .wave1Unary .softplus    => "Softplus"
  | .wave1Unary .relu        => "Relu"
  | .wave1Unary .sigmoid     => "Sigmoid"
  | .wave1Unary .tanh        => "Tanh"
  | .wave1Unary .exp         => "Exp"
  | .wave1Unary .erf         => "Erf"
  | .wave1Unary .sqrt        => "Sqrt"
  | .wave1Unary .sign        => "Sign"
  | .wave1Unary .silu        => "Silu"
  | .wave1Unary .reciprocal  => "Reciprocal"
  | .swish                   => "Swish"
  | .wave1Binary .add        => "Add"
  | .wave1Binary .sub        => "Sub"
  | .wave1Binary .mul        => "Mul"
  | .wave1Binary .div        => "Div"
  | .wave1Binary .max        => "Max"
  | .wave1Binary .min        => "Min"
  | .paramUnary .elu         => "Elu"
  | .paramUnary .leakyRelu   => "LeakyRelu"
  | .paramUnary .hardSigmoid => "HardSigmoid"
  | .paramUnary .clip        => "Clip"
  | .compositeUnary .hardSwish => "HardSwish"
  | .compositeUnary .mish      => "Mish"
  | .compositeUnary .selu      => "Selu"
  | .compositeUnary .celu      => "Celu"
  | .compositeUnary .softsign  => "Softsign"
  | .compositeUnary .shrink    => "Shrink"
  | .highUnary .gelu         => "Gelu"
  | .highUnary .pow          => "Pow"
  | .passthrough .identity   => "Identity"
  | .passthrough .dropout    => "Dropout"
  | .compare .equal          => "Equal"
  | .compare .greater        => "Greater"
  | .compare .greaterOrEqual => "GreaterOrEqual"
  | .compare .less           => "Less"
  | .compare .lessOrEqual    => "LessOrEqual"
  | .logic .not              => "Not"
  | .logic .and              => "And"
  | .logic .or               => "Or"
  | .logic .xor              => "Xor"
  | .whereOp                 => "Where"
  | .prelu                   => "PRelu"
  | .cast                    => "Cast"
  | .reduce .l1              => "ReduceL1"
  | .reduce .l2              => "ReduceL2"
  | .reduce .max             => "ReduceMax"
  | .reduce .mean            => "ReduceMean"
  | .reduce .min             => "ReduceMin"
  | .reduce .sum             => "ReduceSum"
  | .reduce .sumSquare       => "ReduceSumSquare"
  | .softmax                 => "Softmax"
  | .logSoftmax              => "LogSoftmax"
  | .argExtremum .argMax     => "ArgMax"
  | .argExtremum .argMin     => "ArgMin"
  | .constant                => "Constant"
  | .viewCore .reshape       => "Reshape"
  | .viewCore .flatten       => "Flatten"
  | .viewCore .squeeze       => "Squeeze"
  | .viewCore .unsqueeze     => "Unsqueeze"
  | .viewCore .transpose     => "Transpose"
  | .partition .concat       => "Concat"
  | .partition .split        => "Split"
  | .partition .slice        => "Slice"
  | .repPad .expand          => "Expand"
  | .repPad .tile            => "Tile"
  | .repPad .pad             => "Pad"
  | .spatialLayout .depthToSpace => "DepthToSpace"
  | .spatialLayout .spaceToDepth => "SpaceToDepth"
  | .spatialLayout .resize       => "Resize"
  | .spatialLayout .upsample     => "Upsample"
  | .conv .conv              => "Conv"
  | .conv .convTranspose     => "ConvTranspose"
  | .pool .maxPool           => "MaxPool"
  | .pool .averagePool       => "AveragePool"
  | .pool .globalAveragePool => "GlobalAveragePool"
  | .pool .globalMaxPool     => "GlobalMaxPool"
  | .linear .gemm            => "Gemm"
  | .linear .matMul          => "MatMul"
  | .norm .batchNorm         => "BatchNormalization"
  | .norm .layerNorm         => "LayerNormalization"
  | .norm .rmsNorm           => "RMSNormalization"
  | .norm .simplifiedLayerNorm => "SimplifiedLayerNormalization"
  | .norm .instanceNorm      => "InstanceNormalization"
  | .norm .groupNorm         => "GroupNormalization"
  | .gather                  => "Gather"
  | .dequantizeLinear        => "DequantizeLinear"

/-- Total parser mapping an ONNX `op_type` string into `VerifiedOnnxOp`, backed strictly by the
    Wave 1–6 verified parsers and predicates. Returns `none` for any unverified operator. -/
@[expose] def parseVerifiedOnnxOp? (opType : String) : Option VerifiedOnnxOp :=
  if opType == "Swish" then some .swish
  else if let some u := parseOnnxUnaryOp? opType then some (.wave1Unary u)
  else if let some b := parseOnnxBinaryOp? opType then some (.wave1Binary b)
  else if let some p := parseParamUnaryCoreOp? opType then some (.paramUnary p)
  else if let some c := parseCompositeUnaryCoreOp? opType then some (.compositeUnary c)
  else if let some h := parseHighUnaryOp? opType then some (.highUnary h)
  else if let some pt := parsePassthroughOp? opType then some (.passthrough pt)
  else if let some cmp := parseCompareOp? opType then some (.compare cmp)
  else if let some lg := parseLogicOp? opType then some (.logic lg)
  else if isVerifiedWhereOp opType then some .whereOp
  else if isVerifiedPReluOp opType then some .prelu
  else if isVerifiedCastOp opType then some .cast
  else if let some r := parseReduceOp? opType then
    match r with
    | .l1        => some (.reduce .l1)
    | .l2        => some (.reduce .l2)
    | .max       => some (.reduce .max)
    | .mean      => some (.reduce .mean)
    | .min       => some (.reduce .min)
    | .sum       => some (.reduce .sum)
    | .sumSquare => some (.reduce .sumSquare)
    | _          => none
  else if isVerifiedSoftmaxOp opType then some .softmax
  else if isVerifiedLogSoftmaxOp opType then some .logSoftmax
  else if let some ae := parseArgExtremumOp? opType then some (.argExtremum ae)
  else if isVerifiedConstantOp opType then some .constant
  else if let some vc := parseViewCoreOp? opType then some (.viewCore vc)
  else if let some pt := parsePartitionOp? opType then some (.partition pt)
  else if let some rp := parseRepPadOp? opType then some (.repPad rp)
  else if let some sl := parseSpatialLayoutOp? opType then some (.spatialLayout sl)
  else if let some cv := parseConvOp? opType then some (.conv cv)
  else if let some pl := parsePoolOp? opType then some (.pool pl)
  else if let some ln := parseLinearOp? opType then some (.linear ln)
  else if let some nm := parseNormOp? opType then some (.norm nm)
  else if isVerifiedGatherOp opType then some .gather
  else if isVerifiedDequantizeLinearOp opType then some .dequantizeLinear
  else none

/-- Sealed ONNX node carrying a closed `op : VerifiedOnnxOp` and NO raw `opType : String` field. -/
structure VerifiedOnnxNode where
  private mk ::
  inputs : Array String
  outputs : Array String
  name : String
  op : VerifiedOnnxOp
  domain : String
  attributes : Array OnnxAttribute
  deriving BEq

/-- Sealed ONNX graph whose nodes are all `VerifiedOnnxNode`s. -/
structure VerifiedOnnxGraph where
  private mk ::
  name : String
  nodes : Array VerifiedOnnxNode
  initializers : Array OnnxTensor
  inputs : Array OnnxValueInfo
  outputs : Array OnnxValueInfo
  deriving BEq

/-- Sealed ONNX model witnessing `hasGraph = true` and that every node's operator belongs to the
    closed 89-op `VerifiedOnnxOp` universe. Constructor is private so unverified models cannot be
    forged outside this module. -/
structure VerifiedOnnxModel where
  private mk ::
  irVersion : Int
  producerName : String
  opsetImports : Array OnnxOpsetImport
  graph : VerifiedOnnxGraph
  deriving BEq

namespace VerifiedOnnxModel

def defaultOpsetVersion (m : VerifiedOnnxModel) : Int :=
  match m.opsetImports.find? fun op => op.domain == "" || op.domain == "ai.onnx" with
  | some op => op.version
  | none => 0

end VerifiedOnnxModel

namespace VerifiedOnnxNode

def attr? (nd : VerifiedOnnxNode) (name : String) : Option OnnxAttribute :=
  nd.attributes.find? fun a => a.name == name

def attrInt (nd : VerifiedOnnxNode) (name : String) (defaultVal : Int) : Int :=
  match nd.attr? name with
  | some a => a.i
  | none => defaultVal

def attrInts? (nd : VerifiedOnnxNode) (name : String) : Option (Array Int) :=
  (nd.attr? name).map fun a => a.ints

def attrFloats? (nd : VerifiedOnnxNode) (name : String) : Option (Array Float) :=
  (nd.attr? name).map fun a => a.floats

def attrStringChecked (nd : VerifiedOnnxNode) (name : String) (defaultVal : String) :
    Except String String :=
  match nd.attr? name with
  | some a =>
    match String.fromUTF8? a.s with
    | some s => pure s
    | none => throw s!"attribute '{name}' contains invalid UTF-8 bytes"
  | none => pure defaultVal

end VerifiedOnnxNode

private def rawNodeLabel (nd : OnnxNode) (idx : Nat) : String :=
  if !nd.name.isEmpty then nd.name
  else if !nd.outputs.isEmpty && !nd.outputs[0]!.isEmpty then nd.outputs[0]!
  else s!"{nd.opType.toLower}_{idx}"

/-- Seal a parsed `OnnxModel` into a `VerifiedOnnxModel`, failing closed if the model has no graph
    or if any node carries an unverified ONNX operator. -/
def sealOnnxModel (m : OnnxModel) : Except String VerifiedOnnxModel := do
  if !m.hasGraph then
    throw "onnx model has no graph"
  let g := m.graph
  let mut sealedNodes : Array VerifiedOnnxNode := Array.mkEmpty g.nodes.size
  for idx in [:g.nodes.size] do
    let nd := g.nodes[idx]!
    match parseVerifiedOnnxOp? nd.opType with
    | some op =>
      sealedNodes := sealedNodes.push {
        inputs := nd.inputs
        outputs := nd.outputs
        name := nd.name
        op := op
        domain := nd.domain
        attributes := nd.attributes
      }
    | none =>
      let lbl := rawNodeLabel nd idx
      throw s!"node '{lbl}' ({nd.opType}): unsupported ONNX operator '{nd.opType}'"
  pure {
    irVersion := m.irVersion
    producerName := m.producerName
    opsetImports := m.opsetImports
    graph := {
      name := g.name
      nodes := sealedNodes
      initializers := g.initializers
      inputs := g.inputs
      outputs := g.outputs
    }
  }

/-- Parse an ONNX protobuf byte buffer and immediately seal it into a `VerifiedOnnxModel`. -/
def parseVerifiedOnnx (data : ByteArray) : Except String VerifiedOnnxModel :=
  parseOnnx data >>= sealOnnxModel

/-- Load an ONNX model from disk and immediately seal it into a `VerifiedOnnxModel`. -/
def loadVerifiedOnnx (path : System.FilePath) : IO (Except String VerifiedOnnxModel) := do
  match ← loadOnnx path with
  | .ok m => return sealOnnxModel m
  | .error e => return .error e

end Vane.Frontend.VerifiedOnnxModel
