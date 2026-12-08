module

public import Vane.Frontend.VerifiedOpWave3
public import Vane.Spec.FrozenVerifiedOpWave2

@[expose] public section

/-!
# Frozen Specifications for Proof-Gated ONNX Lowering — Wave 3 (`FrozenVerifiedOpWave3`)

Spec-owned frozen definitions and statement signatures for Phase 3 (`VerifiedOpWave3`, 12 ops):
- Multi-arity CoreIR sub-DAG graph builder (`mkWave3CoreGraph` for 1, 2, or 3 inputs);
- Independent ANE-hardware-exact FP16 operator semantics for all 4 Wave 3 families:
  1. Comparisons (5): `Equal`, `Greater`, `GreaterOrEqual`, `Less`, `LessOrEqual` (full
     broadcast-compatible binary FP16 semantics);
  2. Logical ops (4): `Not` (1-input) and `And`, `Or`, `Xor` (2-input full normalized DAGs plus
     broadcast-compatible normalized-input combine DAGs);
  3. Conditional & parametric pointwise (2): `Where` (3-input runtime selection DAG) and `PRelu`
     (2-input unidirectional-broadcast `relu(x) - relu(-x) * slope` DAG);
  4. Cast (1): `Cast` (`FLOAT(1)`/`FLOAT16(10)` 0-step passthrough identity, `BOOL(9)` 2-step
     `isNonZero` DAG, and fail-closed rejection of runtime integer targets and invalid/missing `to`);
- Proof-carrying per-op Wave 3 certificate (`VerifiedOpWave3Proof`);
- All 9 frozen `Prop` specifications (`S_wave3_compare_sound`, `S_wave3_logic_sound`,
  `S_wave3_where_sound`, `S_wave3_prelu_sound`, `S_wave3_cast_sound`,
  `S_verifiedOnnxOpsWave3_nodup`, `S_verifiedOnnxOpsWave3_disjoint`,
  `S_verifiedOnnxOpsWave3_complete`, `S_wave3_nonvacuous`) pinned in `spec-pins.sha256` and
  `Test/Audit.lean`.

## Scope & Honest Framing (ANE-Exact Semantics vs. IEEE-754 ONNX Conformance)

**What is proven:** ANE-hardware-exact FP16 lowering soundness of the Wave 3 lowering rules against
`Vane.Spec.coreFp16Sem` bit-for-bit — **NOT** strict IEEE-754 ONNX specification conformance on
non-finite or overflow edge cases.

**Known per-op divergences from strict IEEE-754 ONNX semantics:**
- Comparisons (`Equal`, `Greater`, `GreaterOrEqual`, `Less`, `LessOrEqual`) execute via FP16
  subtraction (`a - b` or `b - a`) followed by ANE NE-PWL `Sign` / `Relu` / PE `Abs` / `1 - x`.
  Because `a - b` executes in FP16 and ANE `Sign(NaN)` normalizes `NaN` to `±1` rather than
  returning `false`, `NaN` inputs and `±Inf - ±Inf` follow ANE FP16 arithmetic rather than strict
  IEEE-754 unordered comparison semantics (finite FP16 inputs including `-0.0`/`+0.0`, subnormals,
  and opposite-sign overflow deltas that saturate to `±Inf` produce exact `{0.0, 1.0}` masks);
- Logical ops (`Not`, `And`, `Or`, `Xor`) normalize runtime inputs via `abs(sign(x))`; on `NaN`,
  ANE `Sign(NaN)` produces `±1` (so `abs(sign(NaN)) = 1.0`);
- `Where(cond, x, y)` is lowered to `m * x + (1 - m) * y` with `m = abs(sign(cond))`. For finite
  FP16 `x, y`, `0.0 * v = 0.0` and `1.0 * v = v` (with `-0.0` canonicalized to `+0.0` by `add`),
  whereas on `x` or `y` equal to `±Inf` or `NaN`, IEEE-754 `0 * Inf` / `0 * NaN` yields `NaN`
  rather than discarding the unselected branch;
- `PRelu(x, slope)` is lowered to `relu(x) - relu(-x) * slope`. On finite FP16 values this matches
  `x ≥ 0 ? x : slope * x` (with `-0.0` canonicalized to `+0.0`), whereas `NaN` inputs follow ANE
  `neRelu` / PE FP16 arithmetic rather than IEEE-754 `NaN` propagation;
- `Cast` executes natively in FP16 on ANE: runtime `Cast` to `FLOAT(1)` or `FLOAT16(10)` is a
  0-step FP16 identity passthrough (no FP32 precision widening at runtime), runtime `Cast` to
  `BOOL(9)` executes `abs(sign(x))` into `{0.0, 1.0}` FP16, and runtime integer `Cast` targets
  (`UINT8`, `INT8`, `INT16`, `INT32`, `INT64`) are rejected fail-closed (supported on constant
  initializers only).

Does not import `Vane.Verify` or any backend module; keeps `Vane.Verify` TCB unchanged (5 modules).
-/

namespace Vane.Spec

open Vane.Float16
open Vane.Pe
open Vane.Lut
open Vane.TaskStream
open Vane.IR
open Vane.Spec.Machine
open Vane.Frontend.Onnx
open Vane.Frontend.VerifiedOp
open Vane.Frontend.VerifiedOpWave2
open Vane.Frontend.VerifiedOpWave3

-- ============================================================================
-- 1. Multi-Arity CoreIR Sub-DAG Graph Builder
-- ============================================================================

/-- Canonical multi-arity, multi-step CoreIR sub-DAG graph built from `inTys` (`1..3` inputs
    bound to `%0 .. %(inTys.size - 1)`) and a `CoreOpTemplate` sequence `steps`.
    Step `k` (`0 ≤ k < steps.size`) reads from `steps[k].inputRefs` (`0 .. inTys.size - 1` =
    graph inputs, `inTys.size + j` = output of step `j` with `j < k`) and binds output
    `%(inTys.size + k)` with type `outTy`.
    The graph output is `%(inTys.size + steps.size - 1)` when `steps.size > 0`, and `%0` when
    `steps.size = 0` (modeling 0-step passthrough such as runtime `Cast` to `FLOAT`/`FLOAT16`). -/
def mkWave3CoreGraph (target : Target) (inTys : Array TensorType) (steps : Array CoreOpTemplate)
    (outTy : TensorType) : SSAGraph CoreOp where
  target := target
  inputs := Array.ofFn (n := inTys.size) fun i => (i.val, s!"x{i.val}", inTys[i.val])
  nodes := Array.ofFn (n := steps.size) fun k =>
    let st := steps[k.val]
    {
      name := st.nodeName "op"
      op := st.op
      inputs := st.inputRefs
      outputs := #[(inTys.size + k.val, outTy)]
    }
  outputs := #[if steps.size == 0 then 0 else inTys.size + steps.size - 1]

-- ============================================================================
-- 2. Independent ANE-Exact FP16 Tensor Combinators & Wave 3 Semantics
-- ============================================================================

/-- Apply a binary scalar FP16 function `fn : UInt16 → UInt16 → UInt16` elementwise over two
    broadcast-compatible 2D/3D/4D `TensorVal UInt16` operands matching `outTy` (mirroring
    `evalCoreBinaryVal`'s exact broadcast legality). -/
def evalFp16BinaryTensorWith (fn : UInt16 → UInt16 → UInt16)
    (a b : TensorVal UInt16) (outTy : TensorType) : Option (TensorVal UInt16) :=
  if outTy.dtype != .fp16 then none
  else
    let outSh := outTy.shape.toList
    if max a.shape.length b.shape.length != outSh.length then none
    else match hOut : logicalToDims? outSh with
    | none => none
    | some outD =>
      match alignToLogical? a.shape outSh, alignToLogical? b.shape outSh with
      | some da, some db =>
        if h : shapeProd a.shape = da.c * (da.h * da.w) ∧
               shapeProd b.shape = db.c * (db.h * db.w) ∧
               outD = bcastDims da db then
          if hb : BcastValid da outD ∧ BcastValid db outD then
            let ta := tensorValToTensorAligned da a h.1
            let tb := tensorValToTensorAligned db b h.2.1
            some (tensorToTensorValLogical outSh outD hOut
              (fun ch r col => fn (ta.bget hb.1 ch r col) (tb.bget hb.2 ch r col)))
          else none
        else none
      | _, _ => none

/-- Apply a binary scalar FP16 function `fn` elementwise over two same-shape 2D/3D/4D
    `TensorVal UInt16` operands matching `outTy`. -/
def evalFp16SameShapeBinaryTensorWith (fn : UInt16 → UInt16 → UInt16)
    (a b : TensorVal UInt16) (outTy : TensorType) : Option (TensorVal UInt16) :=
  if outTy.dtype != .fp16 then none
  else match hOut : logicalToDims? outTy.shape.toList with
    | none => none
    | some outD =>
      if ha : a.shape = outTy.shape.toList then
        if hb : b.shape = outTy.shape.toList then
          let ta := tensorValToTensorLogical outD a (ha ▸ hOut)
          let tb := tensorValToTensorLogical outD b (hb ▸ hOut)
          some (tensorToTensorValLogical outTy.shape.toList outD hOut
            (fun ch r col => fn (ta ch r col) (tb ch r col)))
        else none
      else none

/-- Apply a ternary scalar FP16 function `fn` elementwise over three same-shape 2D/3D/4D
    `TensorVal UInt16` operands matching `outTy`. -/
def evalFp16SameShapeTernaryTensorWith (fn : UInt16 → UInt16 → UInt16 → UInt16)
    (c x y : TensorVal UInt16) (outTy : TensorType) : Option (TensorVal UInt16) :=
  if outTy.dtype != .fp16 then none
  else match hOut : logicalToDims? outTy.shape.toList with
    | none => none
    | some outD =>
      if hc : c.shape = outTy.shape.toList then
        if hx : x.shape = outTy.shape.toList then
          if hy : y.shape = outTy.shape.toList then
            let tc := tensorValToTensorLogical outD c (hc ▸ hOut)
            let tx := tensorValToTensorLogical outD x (hx ▸ hOut)
            let ty_ := tensorValToTensorLogical outD y (hy ▸ hOut)
            some (tensorToTensorValLogical outTy.shape.toList outD hOut
              (fun ch r col => fn (tc ch r col) (tx ch r col) (ty_ ch r col)))
          else none
        else none
      else none

/-- Independent ANE-exact scalar FP16 helper: `abs(sign(u))`. -/
def evalWave3IsNonZeroScalarFp16 (u : UInt16) : UInt16 :=
  peF16Unary .abs (NeActOpDesc.eval .sign u)

/-- Independent ANE-exact scalar FP16 helper: `1.0 - u` (`scalarRSub f16PosOne`). -/
def evalWave3OneMinusScalarFp16 (u : UInt16) : UInt16 :=
  evalDagUnaryOp (.peChain (some f16NegOne) (some f16PosOne) none) u

/-- Independent ANE-exact scalar FP16 semantics for Wave 3 comparisons (`Equal`, `Greater`,
    `GreaterOrEqual`, `Less`, `LessOrEqual`). -/
def evalWave3CompareScalarFp16? (opType : String) : Option (UInt16 → UInt16 → UInt16) :=
  match parseCompareOp? opType with
  | none => none
  | some .equal =>
    some fun a b => evalWave3OneMinusScalarFp16 (evalWave3IsNonZeroScalarFp16 (peF16Binary .sub a b))
  | some .greater =>
    some fun a b => neRelu (NeActOpDesc.eval .sign (peF16Binary .sub a b))
  | some .less =>
    some fun a b => neRelu (NeActOpDesc.eval .sign (peF16Binary .sub b a))
  | some .greaterOrEqual =>
    some fun a b => evalWave3OneMinusScalarFp16 (neRelu (NeActOpDesc.eval .sign (peF16Binary .sub b a)))
  | some .lessOrEqual =>
    some fun a b => evalWave3OneMinusScalarFp16 (neRelu (NeActOpDesc.eval .sign (peF16Binary .sub a b)))

/-- Tensor-level ANE-exact FP16 semantics for Wave 3 comparison operators (supporting arbitrary
    broadcast-compatible inputs accepted by `coreFp16Sem`). -/
def evalWave3CompareFp16 (opType : String) (a b : TensorVal UInt16) (outTy : TensorType) :
    Option (TensorVal UInt16) :=
  match evalWave3CompareScalarFp16? opType with
  | none => none
  | some fn => evalFp16BinaryTensorWith fn a b outTy

/-- Independent ANE-exact scalar FP16 semantics for `Not`: `1.0 - abs(sign(x))`. -/
def evalWave3LogicUnaryScalarFp16? (opType : String) : Option (UInt16 → UInt16) :=
  match parseLogicOp? opType with
  | some .not => some fun x => evalWave3OneMinusScalarFp16 (evalWave3IsNonZeroScalarFp16 x)
  | _ => none

/-- Tensor-level ANE-exact FP16 semantics for unary Wave 3 logical operator (`Not`). -/
def evalWave3LogicUnaryFp16 (opType : String) (x : TensorVal UInt16) (outTy : TensorType) :
    Option (TensorVal UInt16) :=
  match evalWave3LogicUnaryScalarFp16? opType with
  | none => none
  | some fn => evalFp16UnaryTensorWith fn x outTy

/-- Independent ANE-exact scalar FP16 semantics for binary Wave 3 logical operators
    (`And`, `Or`, `Xor`) on unnormalized FP16 operands. -/
def evalWave3LogicBinaryScalarFp16? (opType : String) : Option (UInt16 → UInt16 → UInt16) :=
  match parseLogicOp? opType with
  | some .and =>
    some fun a b => peF16Binary .mul (evalWave3IsNonZeroScalarFp16 a) (evalWave3IsNonZeroScalarFp16 b)
  | some .or =>
    some fun a b => peF16Binary .max (evalWave3IsNonZeroScalarFp16 a) (evalWave3IsNonZeroScalarFp16 b)
  | some .xor =>
    some fun a b =>
      peF16Unary .abs (peF16Binary .sub (evalWave3IsNonZeroScalarFp16 a) (evalWave3IsNonZeroScalarFp16 b))
  | _ => none

/-- Tensor-level ANE-exact FP16 semantics for binary Wave 3 logical operators (`And`, `Or`, `Xor`)
    over same-shape FP16 inputs. -/
def evalWave3LogicBinaryFp16 (opType : String) (a b : TensorVal UInt16) (outTy : TensorType) :
    Option (TensorVal UInt16) :=
  match evalWave3LogicBinaryScalarFp16? opType with
  | none => none
  | some fn => evalFp16SameShapeBinaryTensorWith fn a b outTy

/-- Independent ANE-exact scalar FP16 combine semantics for already-normalized `{0.0, 1.0}`
    binary logical operands (`And`, `Or`, `Xor`). -/
def evalWave3LogicCombineScalarFp16? : LogicOpKind → Option (UInt16 → UInt16 → UInt16)
  | .and => some fun a b => peF16Binary .mul a b
  | .or  => some fun a b => peF16Binary .max a b
  | .xor => some fun a b => peF16Unary .abs (peF16Binary .sub a b)
  | .not => none

/-- Tensor-level broadcast-capable ANE-exact FP16 combine semantics for normalized binary logical
    operands (`And`, `Or`, `Xor`). -/
def evalWave3LogicCombineFp16 (k : LogicOpKind) (a b : TensorVal UInt16) (outTy : TensorType) :
    Option (TensorVal UInt16) :=
  match evalWave3LogicCombineScalarFp16? k with
  | none => none
  | some fn => evalFp16BinaryTensorWith fn a b outTy

/-- Independent ANE-exact scalar FP16 semantics for `Where(cond, x, y)`:
    `m * x + (1 - m) * y` where `m = abs(sign(cond))`. -/
def evalWave3WhereScalarFp16 (c x y : UInt16) : UInt16 :=
  let m := evalWave3IsNonZeroScalarFp16 c
  let notm := evalWave3OneMinusScalarFp16 m
  peF16Binary .add (peF16Binary .mul m x) (peF16Binary .mul notm y)

/-- Tensor-level ANE-exact FP16 semantics for runtime `Where(cond, x, y)` on matching-shape
    FP16 tensors. -/
def evalWave3WhereFp16 (opType : String) (c x y : TensorVal UInt16) (outTy : TensorType) :
    Option (TensorVal UInt16) :=
  if !isVerifiedWhereOp opType then none
  else evalFp16SameShapeTernaryTensorWith evalWave3WhereScalarFp16 c x y outTy

/-- Independent ANE-exact scalar FP16 semantics for `PRelu(x, slope)`:
    `relu(x) - relu(-x) * slope`. -/
def evalWave3PReluScalarFp16 (x slope : UInt16) : UInt16 :=
  let pos := neRelu x
  let neg := evalDagUnaryOp (.peChain none none (some f16NegOne)) x
  let npos := neRelu neg
  let sneg := peF16Binary .mul npos slope
  peF16Binary .sub pos sneg

/-- Tensor-level ANE-exact FP16 semantics for `PRelu(x, slope)` supporting full unidirectional
    broadcasting of `slope` to `x`'s shape (`x.shape = outTy.shape.toList`). -/
def evalWave3PReluFp16 (opType : String) (x slope : TensorVal UInt16) (outTy : TensorType) :
    Option (TensorVal UInt16) :=
  if !isVerifiedPReluOp opType then none
  else if x.shape != outTy.shape.toList then none
  else evalFp16BinaryTensorWith evalWave3PReluScalarFp16 x slope outTy

/-- Tensor-level ANE-exact FP16 runtime semantics for ONNX `Cast`:
    - `FLOAT(1)` / `FLOAT16(10)` -> 0-step identity passthrough;
    - `BOOL(9)` -> elementwise `abs(sign(x))`;
    - integer / invalid / missing `to` -> `none` (rejected fail-closed). -/
def evalWave3CastRuntimeFp16 (opType : String) (attrs : Array OnnxAttribute)
    (x : TensorVal UInt16) (outTy : TensorType) : Option (TensorVal UInt16) :=
  if !isVerifiedCastOp opType then none
  else match classifyCastTarget? attrs with
    | .ok .float32 | .ok .float16 =>
      if outTy.dtype != .fp16 then none
      else match logicalToDims? outTy.shape.toList with
        | some _ => if x.shape == outTy.shape.toList then some x else none
        | none => none
    | .ok .bool =>
      evalFp16UnaryTensorWith evalWave3IsNonZeroScalarFp16 x outTy
    | _ => none

-- ============================================================================
-- 3. Proof-Carrying Per-Op Wave 3 Certificate
-- ============================================================================

/-- Unified proof-carrying soundness certificate witnessing that `opType` belongs to one of the
    Wave 3 verified lowering families with a kernel-checked ANE-exact FP16 proof. -/
inductive VerifiedOpWave3Proof (opType : String) : Prop where
  | compare (k : CompareOpKind)
      (hParse : parseCompareOp? opType = some k)
      (hSound : ∀ steps,
        lowerVerifiedCompareOp? opType = some steps →
        steps.size > 0 ∧
        (∀ (idx : Nat) (hidx : idx < steps.size), ∀ r ∈ steps[idx].inputRefs.toList, r < 2 + idx) ∧
        ∀ target a b y aTy bTy outTy env,
          evalWave3CompareFp16 opType a b outTy = some y →
          a.shape = aTy.shape.toList →
          b.shape = bTy.shape.toList →
          env 0 = some a →
          env 1 = some b →
          evalCoreFp16Outputs (mkWave3CoreGraph target #[aTy, bTy] steps outTy) env = some [y])
  | logicUnary
      (hParse : parseLogicOp? opType = some .not)
      (hSound : ∀ arity steps,
        lowerVerifiedLogicOp? opType = some (arity, steps) →
        arity = 1 ∧ steps.size > 0 ∧
        (∀ (idx : Nat) (hidx : idx < steps.size), ∀ r ∈ steps[idx].inputRefs.toList, r < 1 + idx) ∧
        ∀ target x y outTy env,
          evalWave3LogicUnaryFp16 opType x outTy = some y →
          env 0 = some x →
          evalCoreFp16Outputs (mkWave3CoreGraph target #[outTy] steps outTy) env = some [y])
  | logicBinary (k : LogicOpKind)
      (hParse : parseLogicOp? opType = some k)
      (hBin : k = .and ∨ k = .or ∨ k = .xor)
      (hSound : ∀ arity steps,
        lowerVerifiedLogicOp? opType = some (arity, steps) →
        arity = 2 ∧ steps.size > 0 ∧
        (∀ (idx : Nat) (hidx : idx < steps.size), ∀ r ∈ steps[idx].inputRefs.toList, r < 2 + idx) ∧
        (∀ target a b y outTy env,
          evalWave3LogicBinaryFp16 opType a b outTy = some y →
          env 0 = some a →
          env 1 = some b →
          evalCoreFp16Outputs (mkWave3CoreGraph target #[outTy, outTy] steps outTy) env = some [y]) ∧
        (∀ cSteps, logicBinaryCombineTemplates k = some cSteps →
          cSteps.size > 0 ∧
          (∀ (idx : Nat) (hidx : idx < cSteps.size), ∀ r ∈ cSteps[idx].inputRefs.toList, r < 2 + idx) ∧
          ∀ target a b y aTy bTy outTy env,
            evalWave3LogicCombineFp16 k a b outTy = some y →
            a.shape = aTy.shape.toList →
            b.shape = bTy.shape.toList →
            env 0 = some a →
            env 1 = some b →
            evalCoreFp16Outputs (mkWave3CoreGraph target #[aTy, bTy] cSteps outTy) env = some [y]))
  | whereOp
      (hIs : isVerifiedWhereOp opType = true)
      (hSound : ∀ steps,
        lowerVerifiedWhereOp? opType = some steps →
        steps.size > 0 ∧
        (∀ (idx : Nat) (hidx : idx < steps.size), ∀ r ∈ steps[idx].inputRefs.toList, r < 3 + idx) ∧
        ∀ target c x y outV outTy env,
          evalWave3WhereFp16 opType c x y outTy = some outV →
          env 0 = some c →
          env 1 = some x →
          env 2 = some y →
          evalCoreFp16Outputs (mkWave3CoreGraph target #[outTy, outTy, outTy] steps outTy) env =
            some [outV])
  | prelu
      (hIs : isVerifiedPReluOp opType = true)
      (hSound : ∀ steps,
        lowerVerifiedPReluOp? opType = some steps →
        steps.size > 0 ∧
        (∀ (idx : Nat) (hidx : idx < steps.size), ∀ r ∈ steps[idx].inputRefs.toList, r < 2 + idx) ∧
        ∀ target x slope y slopeTy outTy env,
          evalWave3PReluFp16 opType x slope outTy = some y →
          slope.shape = slopeTy.shape.toList →
          env 0 = some x →
          env 1 = some slope →
          evalCoreFp16Outputs (mkWave3CoreGraph target #[outTy, slopeTy] steps outTy) env = some [y])
  | cast
      (hIs : isVerifiedCastOp opType = true)
      (hSound : ∀ attrs steps,
        lowerVerifiedCastRuntime? opType attrs = .ok (some steps) →
        (∀ (idx : Nat) (hidx : idx < steps.size), ∀ r ∈ steps[idx].inputRefs.toList, r < 1 + idx) ∧
        ∀ target x y outTy env,
          evalWave3CastRuntimeFp16 opType attrs x outTy = some y →
          env 0 = some x →
          evalCoreFp16Outputs (mkWave3CoreGraph target #[outTy] steps outTy) env = some [y])

-- ============================================================================
-- 4. Frozen Top-Level Wave 3 Theorem Specifications (9 Pinned Specs)
-- ============================================================================

/-- 1. Comparisons (`Equal`, `Greater`, `GreaterOrEqual`, `Less`, `LessOrEqual`):
       non-emptiness, strict topological SSA scoping (`r < 2 + k`), and broadcast-capable
       multi-node CoreIR DAG soundness against `evalCoreFp16Outputs`. -/
def S_wave3_compare_sound : Prop :=
  ∀ (opType : String) (steps : Array CoreOpTemplate),
    lowerVerifiedCompareOp? opType = some steps →
    steps.size > 0 ∧
    (∀ (k : Nat) (hk : k < steps.size), ∀ r ∈ steps[k].inputRefs.toList, r < 2 + k) ∧
    ∀ (target : Target) (a b y : TensorVal UInt16) (aTy bTy outTy : TensorType) (env : Env UInt16),
      evalWave3CompareFp16 opType a b outTy = some y →
      a.shape = aTy.shape.toList →
      b.shape = bTy.shape.toList →
      env 0 = some a →
      env 1 = some b →
      evalCoreFp16Outputs (mkWave3CoreGraph target #[aTy, bTy] steps outTy) env = some [y]

/-- 2. Logical ops (`Not`, `And`, `Or`, `Xor`):
       non-emptiness, strict topological SSA scoping (`r < arity + k`), full multi-node CoreIR DAG
       soundness for 1-input `Not` and 2-input `And`/`Or`/`Xor`, plus broadcast-capable soundness
       of `logicBinaryCombineTemplates` on normalized `{0.0, 1.0}` operands. -/
def S_wave3_logic_sound : Prop :=
  (∀ (opType : String) (arity : Nat) (steps : Array CoreOpTemplate),
    lowerVerifiedLogicOp? opType = some (arity, steps) →
    steps.size > 0 ∧
    (∀ (k : Nat) (hk : k < steps.size), ∀ r ∈ steps[k].inputRefs.toList, r < arity + k) ∧
    (arity = 1 →
      ∀ (target : Target) (x y : TensorVal UInt16) (outTy : TensorType) (env : Env UInt16),
        evalWave3LogicUnaryFp16 opType x outTy = some y →
        env 0 = some x →
        evalCoreFp16Outputs (mkWave3CoreGraph target #[outTy] steps outTy) env = some [y]) ∧
    (arity = 2 →
      ∀ (target : Target) (a b y : TensorVal UInt16) (outTy : TensorType) (env : Env UInt16),
        evalWave3LogicBinaryFp16 opType a b outTy = some y →
        env 0 = some a →
        env 1 = some b →
        evalCoreFp16Outputs (mkWave3CoreGraph target #[outTy, outTy] steps outTy) env = some [y])) ∧
  (∀ (k : LogicOpKind) (cSteps : Array CoreOpTemplate),
    logicBinaryCombineTemplates k = some cSteps →
    cSteps.size > 0 ∧
    (∀ (idx : Nat) (hidx : idx < cSteps.size), ∀ r ∈ cSteps[idx].inputRefs.toList, r < 2 + idx) ∧
    ∀ (target : Target) (a b y : TensorVal UInt16) (aTy bTy outTy : TensorType) (env : Env UInt16),
      evalWave3LogicCombineFp16 k a b outTy = some y →
      a.shape = aTy.shape.toList →
      b.shape = bTy.shape.toList →
      env 0 = some a →
      env 1 = some b →
      evalCoreFp16Outputs (mkWave3CoreGraph target #[aTy, bTy] cSteps outTy) env = some [y])

/-- 3. Conditional `Where(cond, x, y)`:
       non-emptiness, strict topological SSA scoping (`r < 3 + k`), and 6-node 3-input CoreIR DAG
       soundness against `evalCoreFp16Outputs`. -/
def S_wave3_where_sound : Prop :=
  ∀ (opType : String) (steps : Array CoreOpTemplate),
    lowerVerifiedWhereOp? opType = some steps →
    steps.size > 0 ∧
    (∀ (k : Nat) (hk : k < steps.size), ∀ r ∈ steps[k].inputRefs.toList, r < 3 + k) ∧
    ∀ (target : Target) (c x y outV : TensorVal UInt16) (outTy : TensorType) (env : Env UInt16),
      evalWave3WhereFp16 opType c x y outTy = some outV →
      env 0 = some c →
      env 1 = some x →
      env 2 = some y →
      evalCoreFp16Outputs (mkWave3CoreGraph target #[outTy, outTy, outTy] steps outTy) env =
        some [outV]

/-- 4. Parametric pointwise `PRelu(x, slope)`:
       non-emptiness, strict topological SSA scoping (`r < 2 + k`), and 5-node CoreIR DAG
       soundness across all unidirectionally broadcastable `slope` shapes. -/
def S_wave3_prelu_sound : Prop :=
  ∀ (opType : String) (steps : Array CoreOpTemplate),
    lowerVerifiedPReluOp? opType = some steps →
    steps.size > 0 ∧
    (∀ (k : Nat) (hk : k < steps.size), ∀ r ∈ steps[k].inputRefs.toList, r < 2 + k) ∧
    ∀ (target : Target) (x slope y : TensorVal UInt16) (slopeTy outTy : TensorType)
      (env : Env UInt16),
      evalWave3PReluFp16 opType x slope outTy = some y →
      slope.shape = slopeTy.shape.toList →
      env 0 = some x →
      env 1 = some slope →
      evalCoreFp16Outputs (mkWave3CoreGraph target #[outTy, slopeTy] steps outTy) env = some [y]

/-- 5. `Cast`:
       runtime soundness for `FLOAT(1)`/`FLOAT16(10)` (0-step passthrough) and `BOOL(9)` (2-step
       `isNonZero`), plus fail-closed rejection of missing `to`, runtime integer targets
       (`UINT8=2`, `INT8=3`, `INT16=5`, `INT32=6`, `INT64=7`), and unsupported target types. -/
def S_wave3_cast_sound : Prop :=
  (∀ (opType : String) (attrs : Array OnnxAttribute) (steps : Array CoreOpTemplate),
    lowerVerifiedCastRuntime? opType attrs = .ok (some steps) →
    isVerifiedCastOp opType = true ∧
    (∀ (k : Nat) (hk : k < steps.size), ∀ r ∈ steps[k].inputRefs.toList, r < 1 + k) ∧
    ∀ (target : Target) (x y : TensorVal UInt16) (outTy : TensorType) (env : Env UInt16),
      evalWave3CastRuntimeFp16 opType attrs x outTy = some y →
      env 0 = some x →
      evalCoreFp16Outputs (mkWave3CoreGraph target #[outTy] steps outTy) env = some [y]) ∧
  (lowerVerifiedCastRuntime? "Cast" #[]).isOk = false ∧
  (∀ code ∈ ([2, 3, 5, 6, 7] : List Int),
    (lowerVerifiedCastRuntime? "Cast" #[{ name := "to", attrType := 2, i := code }]).isOk = false) ∧
  (lowerVerifiedCastRuntime? "Cast" #[{ name := "to", attrType := 2, i := 8 }]).isOk = false ∧
  (lowerVerifiedCastRuntime? "Cast" #[{ name := "to", attrType := 2, i := 11 }]).isOk = false

/-- 6. `verifiedOnnxOpsWave3` has no duplicate opType names. -/
def S_verifiedOnnxOpsWave3_nodup : Prop :=
  verifiedOnnxOpsWave3.toList.Nodup

/-- 7. `verifiedOnnxOpsWave3` is strictly disjoint from both Wave 1 (`verifiedOnnxOps`) and
       Wave 2 (`verifiedOnnxOpsWave2`). -/
def S_verifiedOnnxOpsWave3_disjoint : Prop :=
  ∀ opType ∈ verifiedOnnxOpsWave3.toList,
    opType ∉ verifiedOnnxOps.toList ∧ opType ∉ verifiedOnnxOpsWave2.toList

/-- 8. Completeness, mutual family disjointness, and per-op soundness across all 12 Wave 3 ops:
       every op accepted by any Wave 3 family parser/predicate is in `verifiedOnnxOpsWave3`,
       every op in `verifiedOnnxOpsWave3` belongs to exactly one Wave 3 family, and
       every op in `verifiedOnnxOpsWave3` carries a `VerifiedOpWave3Proof`. -/
def S_verifiedOnnxOpsWave3_complete : Prop :=
  (∀ opType,
    (parseCompareOp? opType).isSome ∨
    (parseLogicOp? opType).isSome ∨
    isVerifiedWhereOp opType = true ∨
    isVerifiedPReluOp opType = true ∨
    isVerifiedCastOp opType = true →
    opType ∈ verifiedOnnxOpsWave3.toList) ∧
  (∀ opType ∈ verifiedOnnxOpsWave3.toList,
    ((if (parseCompareOp? opType).isSome then 1 else 0) +
     (if (parseLogicOp? opType).isSome then 1 else 0) +
     (if isVerifiedWhereOp opType then 1 else 0) +
     (if isVerifiedPReluOp opType then 1 else 0) +
     (if isVerifiedCastOp opType then 1 else 0)) = 1 ∧
    VerifiedOpWave3Proof opType)

/-- Concrete 4D FP16 broadcast tensor type `[1, 2, 1, 1]` for unconditional non-vacuity checks. -/
def nonvacuousBcastOutTy : TensorType :=
  { shape := #[1, 2, 1, 1], dtype := .fp16 }

/-- Concrete 4D FP16 2-channel `TensorVal UInt16` `[1, 2, 1, 1]` for unconditional broadcast
    non-vacuity checks. -/
def nonvacuousBcastTensorVal (w0 w1 : UInt16) : TensorVal UInt16 :=
  { shape := [1, 2, 1, 1], data := fun i => if i.val == 0 then w0 else w1 }

/-- 9. Unconditional (zero `GeneralLutOpsReady` / zero `Float` opaque assumption) tensor-level
       non-vacuity across ALL 12 Wave 3 ops on concrete `TensorVal UInt16` inputs (including
       broadcasting for `Equal` and `PRelu`, and both `FLOAT`/`FLOAT16` passthrough and `BOOL`
       for `Cast`). -/
def S_wave3_nonvacuous : Prop :=
  let v1 := nonvacuousFp16TensorVal 0x3c00 -- 1.0
  let v2 := nonvacuousFp16TensorVal 0xc000 -- -2.0
  let v3 := nonvacuousFp16TensorVal 0x3800 -- 0.5
  let vb := nonvacuousBcastTensorVal 0x3c00 0xc000
  let env1 := Env.set Env.empty 0 v2
  let env2 := Env.set (Env.set Env.empty 0 v1) 1 v2
  let env2b := Env.set (Env.set Env.empty 0 vb) 1 v3
  let env3 := Env.set (Env.set (Env.set Env.empty 0 v1) 1 v2) 2 v3
  -- Comparisons (all 5 + broadcast Equal)
  (evalCoreFp16Outputs (mkWave3CoreGraph .h17 #[nonvacuousFp16TensorTy, nonvacuousFp16TensorTy] (compareCoreTemplates .equal) nonvacuousFp16TensorTy) env2).isSome = true ∧
  (evalCoreFp16Outputs (mkWave3CoreGraph .h17 #[nonvacuousBcastOutTy, nonvacuousFp16TensorTy] (compareCoreTemplates .equal) nonvacuousBcastOutTy) env2b).isSome = true ∧
  (evalCoreFp16Outputs (mkWave3CoreGraph .h17 #[nonvacuousFp16TensorTy, nonvacuousFp16TensorTy] (compareCoreTemplates .greater) nonvacuousFp16TensorTy) env2).isSome = true ∧
  (evalCoreFp16Outputs (mkWave3CoreGraph .h17 #[nonvacuousFp16TensorTy, nonvacuousFp16TensorTy] (compareCoreTemplates .greaterOrEqual) nonvacuousFp16TensorTy) env2).isSome = true ∧
  (evalCoreFp16Outputs (mkWave3CoreGraph .h17 #[nonvacuousFp16TensorTy, nonvacuousFp16TensorTy] (compareCoreTemplates .less) nonvacuousFp16TensorTy) env2).isSome = true ∧
  (evalCoreFp16Outputs (mkWave3CoreGraph .h17 #[nonvacuousFp16TensorTy, nonvacuousFp16TensorTy] (compareCoreTemplates .lessOrEqual) nonvacuousFp16TensorTy) env2).isSome = true ∧
  -- Logical ops (all 4)
  (evalCoreFp16Outputs (mkWave3CoreGraph .h17 #[nonvacuousFp16TensorTy] (logicCoreTemplates .not) nonvacuousFp16TensorTy) env1).isSome = true ∧
  (evalCoreFp16Outputs (mkWave3CoreGraph .h17 #[nonvacuousFp16TensorTy, nonvacuousFp16TensorTy] (logicCoreTemplates .and) nonvacuousFp16TensorTy) env2).isSome = true ∧
  (evalCoreFp16Outputs (mkWave3CoreGraph .h17 #[nonvacuousFp16TensorTy, nonvacuousFp16TensorTy] (logicCoreTemplates .or) nonvacuousFp16TensorTy) env2).isSome = true ∧
  (evalCoreFp16Outputs (mkWave3CoreGraph .h17 #[nonvacuousFp16TensorTy, nonvacuousFp16TensorTy] (logicCoreTemplates .xor) nonvacuousFp16TensorTy) env2).isSome = true ∧
  -- Where (3-input)
  (evalCoreFp16Outputs (mkWave3CoreGraph .h17 #[nonvacuousFp16TensorTy, nonvacuousFp16TensorTy, nonvacuousFp16TensorTy] whereCoreTemplates nonvacuousFp16TensorTy) env3).isSome = true ∧
  -- PRelu (same-shape + broadcast slope)
  (evalCoreFp16Outputs (mkWave3CoreGraph .h17 #[nonvacuousFp16TensorTy, nonvacuousFp16TensorTy] preluCoreTemplates nonvacuousFp16TensorTy) env2).isSome = true ∧
  (evalCoreFp16Outputs (mkWave3CoreGraph .h17 #[nonvacuousBcastOutTy, nonvacuousFp16TensorTy] preluCoreTemplates nonvacuousBcastOutTy) env2b).isSome = true ∧
  -- Cast (FLOAT/FLOAT16 0-step passthrough + BOOL 2-step isNonZero)
  (evalCoreFp16Outputs (mkWave3CoreGraph .h17 #[nonvacuousFp16TensorTy] #[] nonvacuousFp16TensorTy) env1).isSome = true ∧
  (evalCoreFp16Outputs (mkWave3CoreGraph .h17 #[nonvacuousFp16TensorTy] isNonZeroCoreTemplates nonvacuousFp16TensorTy) env1).isSome = true

end Vane.Spec
