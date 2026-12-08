module

public import Vane.Frontend.VerifiedOpWave2

@[expose] public section

/-!
# Proof-Gated Verified ONNX Operator Lowering Registry — Wave 3 (`VerifiedOpWave3`)

Extends the Wave 1 (`Vane/Frontend/VerifiedOp.lean`, 20 ops) and Wave 2
(`Vane/Frontend/VerifiedOpWave2.lean`, 14 ops) verified ONNX lowering registries with
12 comparison, logical, conditional, parametric pointwise, and cast ONNX operators
backed by machine-checked ANE-exact FP16 soundness proofs in `Vane/Proofs/VerifiedOpWave3.lean`:

1. Comparisons (5): `Equal`, `Greater`, `GreaterOrEqual`, `Less`, `LessOrEqual`
2. Logical ops (4): `Not`, `And`, `Or`, `Xor`
3. Conditional & parametric pointwise (2): `Where`, `PRelu`
4. Cast (1): `Cast` (`FLOAT`/`FLOAT16` passthrough, `BOOL` via `isNonZero`, integer targets
   constant-fold only and rejected fail-closed at runtime)

Enforced structurally by `lean-guard legacy-ratchet` and formally by the frozen specifications in
`Vane/Spec/FrozenVerifiedOpWave3.lean` and theorems in `Vane/Proofs/VerifiedOpWave3.lean`.
-/

namespace Vane.Frontend.VerifiedOpWave3

open Vane.Float16
open Vane.Lut
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.VerifiedOpWave2

-- ============================================================================
-- 1. Shared Multi-Node CoreOpTemplate Helpers
-- ============================================================================

/-- Pure 2-step `CoreOpTemplate` sequence canonicalizing 1-input `%0` to a `{0.0, 1.0}` FP16 bool
    mask (`isNonZero(x) = abs(sign(x))`). Bit-exact across all finite FP16 values including `-0.0`,
    `+0.0`, and `±2^-24` subnormals. -/
def isNonZeroCoreTemplates : Array CoreOpTemplate := #[
  { suffix := "sgn", op := .lut (.lut .sign), inputRefs := #[0] },
  { suffix := "",    op := .elemUnary .abs,   inputRefs := #[1] }
]

-- ============================================================================
-- 2. Family 1: Comparisons (Equal, Greater, GreaterOrEqual, Less, LessOrEqual)
-- ============================================================================

/-- Semantic taxonomy of Wave 3 2-input comparison ONNX operators. -/
inductive CompareOpKind where
  | equal
  | greater
  | greaterOrEqual
  | less
  | lessOrEqual
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Parse an ONNX `op_type` into a Wave 3 comparison operator, if supported. -/
def parseCompareOp? : String → Option CompareOpKind
  | "Equal"          => some .equal
  | "Greater"        => some .greater
  | "GreaterOrEqual" => some .greaterOrEqual
  | "Less"           => some .less
  | "LessOrEqual"    => some .lessOrEqual
  | _                => none

/-- Pure 2-input `CoreOpTemplate` DAG (`0 = a`, `1 = b`, `k + 2 = step k`) for each Wave 3
    comparison operator, matching `Vane/Frontend/Lower.lean` bit-for-bit:
    - `Equal`:          `1 - abs(sign(a - b))` (4 nodes)
    - `Greater`:        `relu(sign(a - b))` (3 nodes)
    - `Less`:           `relu(sign(b - a))` (3 nodes)
    - `GreaterOrEqual`: `1 - relu(sign(b - a))` (4 nodes)
    - `LessOrEqual`:    `1 - relu(sign(a - b))` (4 nodes) -/
def compareCoreTemplates : CompareOpKind → Array CoreOpTemplate
  | .equal => #[
      { suffix := "sub", op := .elemBinary .sub,                 inputRefs := #[0, 1] },
      { suffix := "sgn", op := .lut (.lut .sign),                inputRefs := #[2] },
      { suffix := "abs", op := .elemUnary .abs,                  inputRefs := #[3] },
      { suffix := "",    op := .elemUnary (.scalarRSub f16PosOne), inputRefs := #[4] }
    ]
  | .greater => #[
      { suffix := "sub", op := .elemBinary .sub,  inputRefs := #[0, 1] },
      { suffix := "sgn", op := .lut (.lut .sign), inputRefs := #[2] },
      { suffix := "",    op := .lut .relu,        inputRefs := #[3] }
    ]
  | .less => #[
      { suffix := "sub", op := .elemBinary .sub,  inputRefs := #[1, 0] },
      { suffix := "sgn", op := .lut (.lut .sign), inputRefs := #[2] },
      { suffix := "",    op := .lut .relu,        inputRefs := #[3] }
    ]
  | .greaterOrEqual => #[
      { suffix := "sub", op := .elemBinary .sub,                   inputRefs := #[1, 0] },
      { suffix := "sgn", op := .lut (.lut .sign),                  inputRefs := #[2] },
      { suffix := "lt",  op := .lut .relu,                         inputRefs := #[3] },
      { suffix := "",    op := .elemUnary (.scalarRSub f16PosOne), inputRefs := #[4] }
    ]
  | .lessOrEqual => #[
      { suffix := "sub", op := .elemBinary .sub,                   inputRefs := #[0, 1] },
      { suffix := "sgn", op := .lut (.lut .sign),                  inputRefs := #[2] },
      { suffix := "gt",  op := .lut .relu,                         inputRefs := #[3] },
      { suffix := "",    op := .elemUnary (.scalarRSub f16PosOne), inputRefs := #[4] }
    ]

/-- Pure computable lowering for Wave 3 comparison operators (`Equal`, `Greater`,
    `GreaterOrEqual`, `Less`, `LessOrEqual`). -/
def lowerVerifiedCompareOp? (opType : String) : Option (Array CoreOpTemplate) :=
  (parseCompareOp? opType).map compareCoreTemplates

/-- Exact `Int` constant-folding comparator for Wave 3 comparison operators. -/
def evalCompareIntConst (k : CompareOpKind) (a b : Int) : Float :=
  let ok := match k with
    | .equal          => a == b
    | .greater        => a > b
    | .greaterOrEqual => a >= b
    | .less           => a < b
    | .lessOrEqual    => a <= b
  if ok then 1.0 else 0.0

/-- Exact `Float` constant-folding comparator for Wave 3 comparison operators. -/
def evalCompareFloatConst (k : CompareOpKind) (a b : Float) : Float :=
  let ok := match k with
    | .equal          => a == b
    | .greater        => a > b
    | .greaterOrEqual => a >= b
    | .less           => a < b
    | .lessOrEqual    => a <= b
  if ok then 1.0 else 0.0

-- ============================================================================
-- 3. Family 2: Logical Ops (Not, And, Or, Xor)
-- ============================================================================

/-- Semantic taxonomy of Wave 3 logical ONNX operators. -/
inductive LogicOpKind where
  | not
  | and
  | or
  | xor
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Parse an ONNX `op_type` into a Wave 3 logical operator, if supported. -/
def parseLogicOp? : String → Option LogicOpKind
  | "Not" => some .not
  | "And" => some .and
  | "Or"  => some .or
  | "Xor" => some .xor
  | _     => none

/-- Input arity of each Wave 3 logical operator (`1` for `Not`, `2` for `And`/`Or`/`Xor`). -/
def logicOpArity : LogicOpKind → Nat
  | .not => 1
  | .and | .or | .xor => 2

/-- Pure `CoreOpTemplate` DAG for each Wave 3 logical operator:
    - `Not` (1-input, 3 steps): `1 - abs(sign(x))`
    - `And` (2-input, 5 steps): `abs(sign(a)) * abs(sign(b))`
    - `Or`  (2-input, 5 steps): `max(abs(sign(a)), abs(sign(b)))`
    - `Xor` (2-input, 6 steps): `abs(abs(sign(a)) - abs(sign(b)))` -/
def logicCoreTemplates : LogicOpKind → Array CoreOpTemplate
  | .not => #[
      { suffix := "bool_sgn", op := .lut (.lut .sign),                  inputRefs := #[0] },
      { suffix := "bool",     op := .elemUnary .abs,                    inputRefs := #[1] },
      { suffix := "",         op := .elemUnary (.scalarRSub f16PosOne), inputRefs := #[2] }
    ]
  | .and => #[
      { suffix := "lhs_bool_sgn", op := .lut (.lut .sign),  inputRefs := #[0] },
      { suffix := "lhs_bool",     op := .elemUnary .abs,    inputRefs := #[2] },
      { suffix := "rhs_bool_sgn", op := .lut (.lut .sign),  inputRefs := #[1] },
      { suffix := "rhs_bool",     op := .elemUnary .abs,    inputRefs := #[4] },
      { suffix := "",             op := .elemBinary .mul,   inputRefs := #[3, 5] }
    ]
  | .or => #[
      { suffix := "lhs_bool_sgn", op := .lut (.lut .sign),  inputRefs := #[0] },
      { suffix := "lhs_bool",     op := .elemUnary .abs,    inputRefs := #[2] },
      { suffix := "rhs_bool_sgn", op := .lut (.lut .sign),  inputRefs := #[1] },
      { suffix := "rhs_bool",     op := .elemUnary .abs,    inputRefs := #[4] },
      { suffix := "",             op := .elemBinary .max,   inputRefs := #[3, 5] }
    ]
  | .xor => #[
      { suffix := "lhs_bool_sgn", op := .lut (.lut .sign),  inputRefs := #[0] },
      { suffix := "lhs_bool",     op := .elemUnary .abs,    inputRefs := #[2] },
      { suffix := "rhs_bool_sgn", op := .lut (.lut .sign),  inputRefs := #[1] },
      { suffix := "rhs_bool",     op := .elemUnary .abs,    inputRefs := #[4] },
      { suffix := "sub",          op := .elemBinary .sub,   inputRefs := #[3, 5] },
      { suffix := "",             op := .elemUnary .abs,    inputRefs := #[6] }
    ]

/-- Pure 2-input combine `CoreOpTemplate` DAG (`0 = a_norm`, `1 = b_norm`, `k + 2 = step k`) for
    combining already-normalized `{0.0, 1.0}` inputs (used for broadcast / mixed-constant binary
    logical ops in `Vane/Frontend/Lower.lean`). -/
def logicBinaryCombineTemplates : LogicOpKind → Option (Array CoreOpTemplate)
  | .and => some #[
      { suffix := "", op := .elemBinary .mul, inputRefs := #[0, 1] }
    ]
  | .or => some #[
      { suffix := "", op := .elemBinary .max, inputRefs := #[0, 1] }
    ]
  | .xor => some #[
      { suffix := "sub", op := .elemBinary .sub, inputRefs := #[0, 1] },
      { suffix := "",    op := .elemUnary .abs,  inputRefs := #[2] }
    ]
  | .not => none

/-- Pure computable lowering for Wave 3 logical operators (`Not`, `And`, `Or`, `Xor`),
    returning `(arity, steps)`. -/
def lowerVerifiedLogicOp? (opType : String) : Option (Nat × Array CoreOpTemplate) :=
  (parseLogicOp? opType).map fun k => (logicOpArity k, logicCoreTemplates k)

/-- Exact `Bool` constant-folding evaluator for binary logical operators (`And`, `Or`, `Xor`). -/
def evalLogicBinaryConst (k : LogicOpKind) (a b : Bool) : Float :=
  let r := match k with
    | .and => a && b
    | .or  => a || b
    | .xor => a != b
    | .not => !a
  if r then 1.0 else 0.0

-- ============================================================================
-- 4. Family 3: Conditional & Parametric Pointwise (Where, PRelu)
-- ============================================================================

/-- Pure predicate identifying ONNX `Where`. -/
def isVerifiedWhereOp (opType : String) : Bool :=
  opType == "Where"

/-- Pure 3-input `CoreOpTemplate` DAG (`0 = cond`, `1 = x`, `2 = y`, `k + 3 = step k`) for
    runtime `Where(cond, x, y)`:
    `m = abs(sign(cond))`, `notc = 1 - m`, `mx = m * x`, `ny = notc * y`, `out = mx + ny`. -/
def whereCoreTemplates : Array CoreOpTemplate := #[
  { suffix := "cond_sgn", op := .lut (.lut .sign),                  inputRefs := #[0] },
  { suffix := "cond",     op := .elemUnary .abs,                    inputRefs := #[3] },
  { suffix := "notc",     op := .elemUnary (.scalarRSub f16PosOne), inputRefs := #[4] },
  { suffix := "t_mul",    op := .elemBinary .mul,                   inputRefs := #[4, 1] },
  { suffix := "f_mul",    op := .elemBinary .mul,                   inputRefs := #[5, 2] },
  { suffix := "",         op := .elemBinary .add,                   inputRefs := #[6, 7] }
]

/-- Pure computable lowering for ONNX `Where`. -/
def lowerVerifiedWhereOp? (opType : String) : Option (Array CoreOpTemplate) :=
  if isVerifiedWhereOp opType then some whereCoreTemplates else none

/-- Pure predicate identifying ONNX `PRelu`. -/
def isVerifiedPReluOp (opType : String) : Bool :=
  opType == "PRelu"

/-- Pure 2-input 5-node `CoreOpTemplate` DAG (`0 = x`, `1 = slope`, `k + 2 = step k`) for
    `PRelu(x, slope) = relu(x) - relu(-x) * slope`, matching `Vane/Frontend/Lower.lean` bit-for-bit. -/
def preluCoreTemplates : Array CoreOpTemplate := #[
  { suffix := "pos",  op := .lut .relu,       inputRefs := #[0] },
  { suffix := "neg",  op := .elemUnary .neg,  inputRefs := #[0] },
  { suffix := "npos", op := .lut .relu,       inputRefs := #[3] },
  { suffix := "sneg", op := .elemBinary .mul, inputRefs := #[4, 1] },
  { suffix := "",     op := .elemBinary .sub, inputRefs := #[2, 5] }
]

/-- Pure computable lowering for ONNX `PRelu`. -/
def lowerVerifiedPReluOp? (opType : String) : Option (Array CoreOpTemplate) :=
  if isVerifiedPReluOp opType then some preluCoreTemplates else none

-- ============================================================================
-- 5. Family 4: Cast (FLOAT/FLOAT16 passthrough, BOOL isNonZero, fail-closed int/other)
-- ============================================================================

/-- Pure predicate identifying ONNX `Cast`. -/
def isVerifiedCastOp (opType : String) : Bool :=
  opType == "Cast"

/-- Supported ONNX `Cast` target `TensorProto.DataType` variants. -/
inductive CastTargetKind where
  | float32 -- ONNX FLOAT (1)
  | float16 -- ONNX FLOAT16 (10)
  | bool    -- ONNX BOOL (9)
  | uint8   -- ONNX UINT8 (2)
  | int8    -- ONNX INT8 (3)
  | int16   -- ONNX INT16 (5)
  | int32   -- ONNX INT32 (6)
  | int64   -- ONNX INT64 (7)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Map a validated `CastTargetKind` back to its ONNX `TensorProto.DataType` code. -/
def CastTargetKind.toOnnxType : CastTargetKind → Nat
  | .float32 => 1
  | .uint8   => 2
  | .int8    => 3
  | .int16   => 5
  | .int32   => 6
  | .int64   => 7
  | .bool    => 9
  | .float16 => 10

/-- Validate and classify the required ONNX `Cast` `to` attribute fail-closed.
    Supported: `FLOAT(1)`, `UINT8(2)`, `INT8(3)`, `INT16(5)`, `INT32(6)`, `INT64(7)`,
    `BOOL(9)`, `FLOAT16(10)`. Missing or unknown codes are rejected fail-closed. -/
def classifyCastTarget? (attrs : Array OnnxAttribute) : Except String CastTargetKind :=
  match attrWave2? attrs "to" with
  | none => .error "Cast missing required 'to' attribute"
  | some a =>
    match a.i with
    | 1  => .ok .float32
    | 2  => .ok .uint8
    | 3  => .ok .int8
    | 5  => .ok .int16
    | 6  => .ok .int32
    | 7  => .ok .int64
    | 9  => .ok .bool
    | 10 => .ok .float16
    | other =>
      .error s!"unsupported Cast target data_type {other} (supported: FLOAT=1, UINT8=2, INT8=3, INT16=5, INT32=6, INT64=7, BOOL=9, FLOAT16=10)"

/-- Pure computable runtime lowering for ONNX `Cast`:
    - `FLOAT(1)` / `FLOAT16(10)` -> 0-step passthrough identity (`#[]`);
    - `BOOL(9)` -> 2-step `isNonZeroCoreTemplates` (`sign`, `abs`);
    - integer targets (`UINT8=2`, `INT8=3`, `INT16=5`, `INT32=6`, `INT64=7`) -> rejected fail-closed
      at runtime (constant folding only);
    - missing or unsupported `to` attribute -> rejected fail-closed;
    - non-`Cast` opType -> `.ok none`. -/
def lowerVerifiedCastRuntime? (opType : String) (attrs : Array OnnxAttribute) :
    Except String (Option (Array CoreOpTemplate)) :=
  if !isVerifiedCastOp opType then .ok none
  else do
    let tgt ← classifyCastTarget? attrs
    match tgt with
    | .float32 | .float16 => .ok (some #[])
    | .bool => .ok (some isNonZeroCoreTemplates)
    | .uint8 | .int8 | .int16 | .int32 | .int64 =>
      .error s!"runtime Cast to integer data_type {tgt.toOnnxType} is not supported (ANE executes in FP16; integer Cast is supported on constant initializers)"

-- ============================================================================
-- 6. Canonical Sorted Wave 3 Registry List
-- ============================================================================

/-- Strictly sorted canonical list of all 12 Wave 3 ONNX `op_type`s dispatched through the
    proof-gated Wave 3 verified lowering registry. Strictly disjoint from Wave 1's
    `verifiedOnnxOps`, Wave 2's `verifiedOnnxOpsWave2`, and `Vane/Frontend/legacy-onnx-ops.txt`. -/
def verifiedOnnxOpsWave3 : Array String := #[
  "And",
  "Cast",
  "Equal",
  "Greater",
  "GreaterOrEqual",
  "Less",
  "LessOrEqual",
  "Not",
  "Or",
  "PRelu",
  "Where",
  "Xor"
]

end Vane.Frontend.VerifiedOpWave3
