module

public import Vane.Frontend.Onnx
public import Vane.IR.Ops

@[expose] public section

/-!
# Proof-Gated Verified ONNX Operator Lowering Registry — Wave 2 (`VerifiedOpWave2`)

Extends the Wave 1 verified ONNX lowering registry (`Vane/Frontend/VerifiedOp.lean`, 20 ops) with
14 unary, parameterized activation, composite multi-node activation, and passthrough ONNX operators
backed by machine-checked ANE-exact FP16 soundness proofs in `Vane/Proofs/VerifiedOpWave2.lean`:

1. Parameterized 1-node `CoreOp` activations (4): `Elu`, `LeakyRelu`, `HardSigmoid`, `Clip`
2. Parameterized 1-node `HighOp` activations (2): `Gelu`, `Pow`
3. Composite multi-node `CoreOp` activations (6): `HardSwish`, `Mish`, `Selu`, `Celu`, `Softsign`, `Shrink`
4. Identity / passthrough ops (2): `Identity`, `Dropout`

Enforced structurally by `lean-guard legacy-ratchet` and formally by the frozen specifications in
`Vane/Spec/FrozenVerifiedOpWave2.lean` and theorems in `Vane/Proofs/VerifiedOpWave2.lean`.
-/

namespace Vane.Frontend.VerifiedOpWave2

open Vane.Float16
open Vane.Lut
open Vane.IR
open Vane.Frontend.Onnx

-- ============================================================================
-- 1. Pure Attribute Access & Finite FP16 Scalar Validation Helpers
-- ============================================================================

/-- Look up a named attribute in an ONNX attribute array. -/
def attrWave2? (attrs : Array OnnxAttribute) (name : String) : Option OnnxAttribute :=
  attrs.find? fun a => a.name == name

/-- Look up an optional float attribute in an ONNX attribute array. -/
def attrFloatWave2? (attrs : Array OnnxAttribute) (name : String) : Option Float :=
  (attrWave2? attrs name).map fun a => a.f

/-- Look up a float attribute with default value in an ONNX attribute array. -/
def attrFloatWave2 (attrs : Array OnnxAttribute) (name : String) (defaultVal : Float) : Float :=
  match attrWave2? attrs name with
  | some a => a.f
  | none => defaultVal

/-- Look up a UTF-8 string attribute with default value, rejecting invalid UTF-8 fail-closed. -/
def attrStringCheckedWave2 (attrs : Array OnnxAttribute) (name : String)
    (defaultVal : String) : Except String String :=
  match attrWave2? attrs name with
  | some a =>
    match String.fromUTF8? a.s with
    | some s => pure s
    | none => throw s!"attribute '{name}' contains invalid UTF-8 bytes"
  | none => pure defaultVal

/-- Validate that a `Float` attribute/bound is finite and fits within finite IEEE-754 binary16
    range `[-65504, 65504]`, returning its canonical-zero fp16 bit pattern. -/
def validateFiniteFp16ScalarWave2 (v : Float) (label : String := "") : Except String UInt16 := do
  let pfx := if label.isEmpty then "" else s!"{label}: "
  if v.isNaN || v.isInf then
    throw s!"{pfx}scalar {v} must be finite"
  let h := floatToF16CanonicalZero v
  if !f16IsFinite h then
    throw s!"{pfx}scalar {v} overflows finite fp16 range"
  pure h

-- ============================================================================
-- 2. Family 1: Parameterized 1-Node CoreOp Activations (Elu, LeakyRelu, HardSigmoid, Clip)
-- ============================================================================

/-- Semantic taxonomy of Wave 2 parameterized 1-node `CoreOp` activations. -/
inductive ParamUnaryCoreKind where
  | elu
  | leakyRelu
  | hardSigmoid
  | clip
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Parse an ONNX `op_type` into a Wave 2 parameterized 1-node `CoreOp` activation, if supported. -/
def parseParamUnaryCoreOp? : String → Option ParamUnaryCoreKind
  | "Elu"         => some .elu
  | "LeakyRelu"   => some .leakyRelu
  | "HardSigmoid" => some .hardSigmoid
  | "Clip"        => some .clip
  | _             => none

/-- Pure computable lowering for Wave 2 parameterized 1-node `CoreOp` activations (`Elu`,
    `LeakyRelu`, `HardSigmoid`, `Clip`) with fail-closed attribute and bound validation.
    For `Clip`, `optMin?` and `optMax?` supply optional constant-tensor input bounds (opset 11+);
    when `none`, falls back to opset-6 `"min"` / `"max"` float attributes. -/
def lowerVerifiedParamUnaryCoreOp? (opType : String) (attrs : Array OnnxAttribute)
    (optMin? : Option Float := none) (optMax? : Option Float := none) :
    Except String (Option CoreOp) :=
  match parseParamUnaryCoreOp? opType with
  | none => .ok none
  | some .elu => do
    let alpha := attrFloatWave2 attrs "alpha" 1.0
    let _ ← validateFiniteFp16ScalarWave2 alpha
    pure (some (.lut (.lut (.elu alpha))))
  | some .leakyRelu => do
    let alpha := attrFloatWave2 attrs "alpha" 0.01
    let _ ← validateFiniteFp16ScalarWave2 alpha
    pure (some (.lut (.lut (.leakyRelu alpha))))
  | some .hardSigmoid => do
    let alpha := attrFloatWave2 attrs "alpha" 0.2
    let beta := attrFloatWave2 attrs "beta" 0.5
    if alpha.isNaN || alpha.isInf || alpha <= 0.0 then
      throw s!"HardSigmoid alpha must be finite and > 0 (got {alpha})"
    let _ ← validateFiniteFp16ScalarWave2 alpha
    let _ ← validateFiniteFp16ScalarWave2 beta
    let preBits ← validateFiniteFp16ScalarWave2 (alpha / 0.2)
    if (preBits &&& 0x7fff) == 0 then
      throw s!"HardSigmoid alpha ({alpha}) underflows pre-LUT scale to 0"
    pure (some (.lut (.lut (.hardSigmoid alpha beta))))
  | some .clip => do
    let some lo := optMin? <|> attrFloatWave2? attrs "min"
      | throw "Clip requires both constant min and max bounds"
    let some hi := optMax? <|> attrFloatWave2? attrs "max"
      | throw "Clip requires both constant min and max bounds"
    let _ ← validateFiniteFp16ScalarWave2 lo
    let _ ← validateFiniteFp16ScalarWave2 hi
    if lo > hi then
      throw s!"Clip requires min <= max (got min={lo}, max={hi})"
    let lspec := if lo == 0.0 && hi == 6.0 then LutSpec.relu6 else LutSpec.clip lo hi
    pure (some (.lut (.lut lspec)))

-- ============================================================================
-- 3. Family 2: Parameterized 1-Node HighOp Activations (Gelu, Pow)
-- ============================================================================

/-- Semantic taxonomy of Wave 2 parameterized 1-node `HighOp` activations. -/
inductive HighUnaryOpKind where
  | gelu
  | pow
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Parse an ONNX `op_type` into a Wave 2 parameterized 1-node `HighOp` activation, if supported. -/
def parseHighUnaryOp? : String → Option HighUnaryOpKind
  | "Gelu" => some .gelu
  | "Pow"  => some .pow
  | _      => none

/-- Pure computable lowering for Wave 2 parameterized 1-node `HighOp` activations (`Gelu`, `Pow`)
    with fail-closed attribute / exponent validation. -/
def lowerVerifiedHighUnaryOp? (opType : String) (attrs : Array OnnxAttribute)
    (optExponent? : Option Float := none) : Except String (Option HighOp) :=
  match parseHighUnaryOp? opType with
  | none => .ok none
  | some .gelu => do
    let approxStr ← attrStringCheckedWave2 attrs "approximate" ""
    let approx ← classifyGeluApprox approxStr
    pure (some (.gelu approx))
  | some .pow => do
    let some expVal := optExponent?
      | throw "Pow exponent must be a constant scalar"
    let k ← classifyPowExponent expVal "Pow"
    pure (some (.pow k))

-- ============================================================================
-- 4. Family 3: Composite Multi-Node CoreOp Activations (HardSwish, Mish, Selu, Celu, Softsign, Shrink)
-- ============================================================================

/-- One node in a pure multi-node composite unary `CoreOp` DAG template.
    - `suffix`: empty string emits the base node label `lbl`; non-empty emits `s!"{lbl}_{suffix}"`.
    - `op`: closed `CoreOp` executed at this step.
    - `inputRefs`: relative SSA value references (`0` = primary input `x`, `k + 1` = output of
      template step `k` with `k < currentStepIdx`). -/
structure CoreOpTemplate where
  suffix : String
  op : CoreOp
  inputRefs : Array Nat
  deriving BEq, Inhabited

/-- Format the concrete SSA node name for a `CoreOpTemplate` step from base label `lbl`. -/
def CoreOpTemplate.nodeName (step : CoreOpTemplate) (lbl : String) : String :=
  if step.suffix.isEmpty then lbl else s!"{lbl}_{step.suffix}"

/-- Semantic taxonomy of Wave 2 composite multi-node `CoreOp` activations. -/
inductive CompositeUnaryCoreKind where
  | hardSwish
  | mish
  | selu
  | celu
  | softsign
  | shrink
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Parse an ONNX `op_type` into a Wave 2 composite multi-node `CoreOp` activation, if supported. -/
def parseCompositeUnaryCoreOp? : String → Option CompositeUnaryCoreKind
  | "HardSwish" => some .hardSwish
  | "Mish"      => some .mish
  | "Selu"      => some .selu
  | "Celu"      => some .celu
  | "Softsign"  => some .softsign
  | "Shrink"    => some .shrink
  | _           => none

/-- Pure zero-`Float` template builder for `Shrink` given finite FP16 bit patterns for
    `(lambd, -lambd, bias)`. Emits 8 nodes when `bias = ±0.0` and 11 nodes when `bias ≠ 0`. -/
def shrinkCoreTemplates (lamBits negLamBits biasBits : UInt16) : Array CoreOpTemplate :=
  if (biasBits &&& 0x7fff) == 0 then
    #[
      { suffix := "dpos", op := .elemUnary (.scalarSub lamBits), inputRefs := #[0] },
      { suffix := "spos", op := .lut (.lut .sign), inputRefs := #[1] },
      { suffix := "mpos", op := .lut .relu, inputRefs := #[2] },
      { suffix := "dneg", op := .elemUnary (.scalarRSub negLamBits), inputRefs := #[0] },
      { suffix := "sneg", op := .lut (.lut .sign), inputRefs := #[4] },
      { suffix := "mneg", op := .lut .relu, inputRefs := #[5] },
      { suffix := "act",  op := .elemBinary .add, inputRefs := #[3, 6] },
      { suffix := "",     op := .elemBinary .mul, inputRefs := #[7, 0] }
    ]
  else
    #[
      { suffix := "dpos",   op := .elemUnary (.scalarSub lamBits), inputRefs := #[0] },
      { suffix := "spos",   op := .lut (.lut .sign), inputRefs := #[1] },
      { suffix := "mpos",   op := .lut .relu, inputRefs := #[2] },
      { suffix := "dneg",   op := .elemUnary (.scalarRSub negLamBits), inputRefs := #[0] },
      { suffix := "sneg",   op := .lut (.lut .sign), inputRefs := #[4] },
      { suffix := "mneg",   op := .lut .relu, inputRefs := #[5] },
      { suffix := "act",    op := .elemBinary .add, inputRefs := #[3, 6] },
      { suffix := "kept",   op := .elemBinary .mul, inputRefs := #[7, 0] },
      { suffix := "sdiff",  op := .elemBinary .sub, inputRefs := #[6, 3] },
      { suffix := "bshift", op := .elemUnary (.scalarMul biasBits), inputRefs := #[9] },
      { suffix := "",       op := .elemBinary .add, inputRefs := #[8, 10] }
    ]

/-- Pure computable multi-node lowering for Wave 2 composite unary `CoreOp` activations
    (`HardSwish`, `Mish`, `Selu`, `Celu`, `Softsign`, `Shrink`) with fail-closed attribute
    validation, returning the exact sequence of `CoreOpTemplate` DAG steps. -/
def lowerVerifiedCompositeUnaryCoreOp? (opType : String) (attrs : Array OnnxAttribute) :
    Except String (Option (Array CoreOpTemplate)) :=
  match parseCompositeUnaryCoreOp? opType with
  | none => .ok none
  | some .hardSwish =>
    pure (some #[
      { suffix := "hsig", op := .lut (.lut (.hardSigmoid (1.0 / 6.0) 0.5)), inputRefs := #[0] },
      { suffix := "",     op := .elemBinary .mul, inputRefs := #[0, 1] }
    ])
  | some .mish =>
    pure (some #[
      { suffix := "sp",   op := .elemUnary .softplus, inputRefs := #[0] },
      { suffix := "tanh", op := .lut (.lut .tanh), inputRefs := #[1] },
      { suffix := "",     op := .elemBinary .mul, inputRefs := #[0, 2] }
    ])
  | some .selu => do
    let alpha := attrFloatWave2 attrs "alpha" 1.6732632423543772
    let gamma := attrFloatWave2 attrs "gamma" 1.0507009873554805
    let _ ← validateFiniteFp16ScalarWave2 alpha "alpha"
    let _ ← validateFiniteFp16ScalarWave2 (-alpha) "-alpha"
    let gammaBits ← validateFiniteFp16ScalarWave2 gamma "gamma"
    if gammaBits == f16PosOne then
      pure (some #[
        { suffix := "", op := .lut (.lut (.elu alpha)), inputRefs := #[0] }
      ])
    else
      pure (some #[
        { suffix := "elu", op := .lut (.lut (.elu alpha)), inputRefs := #[0] },
        { suffix := "",    op := .elemUnary (.scalarMul gammaBits), inputRefs := #[1] }
      ])
  | some .celu => do
    let alpha := attrFloatWave2 attrs "alpha" 1.0
    if alpha.isNaN || alpha.isInf || alpha <= 0.0 then
      throw s!"Celu alpha must be finite and > 0 (got {alpha})"
    let _ ← validateFiniteFp16ScalarWave2 alpha "alpha"
    let _ ← validateFiniteFp16ScalarWave2 (-alpha) "-alpha"
    let invAlphaBits ← validateFiniteFp16ScalarWave2 (1.0 / alpha) "1/alpha"
    if (invAlphaBits &&& 0x7fff) == 0 then
      throw s!"Celu 1/alpha ({1.0 / alpha}) underflows fp16 to 0"
    if alpha == 1.0 then
      pure (some #[
        { suffix := "", op := .lut (.lut (.elu 1.0)), inputRefs := #[0] }
      ])
    else
      -- Celu(x, alpha) = max(0, x) + elu(min(0, x) / alpha, alpha)
      pure (some #[
        { suffix := "pos",  op := .lut .relu, inputRefs := #[0] },
        { suffix := "neg",  op := .lut (.lut (.clampMin 0.0)), inputRefs := #[0] },
        { suffix := "diva", op := .elemUnary (.scalarMul invAlphaBits), inputRefs := #[2] },
        { suffix := "elu",  op := .lut (.lut (.elu alpha)), inputRefs := #[3] },
        { suffix := "",     op := .elemBinary .add, inputRefs := #[1, 4] }
      ])
  | some .softsign =>
    pure (some #[
      { suffix := "abs", op := .elemUnary .abs, inputRefs := #[0] },
      { suffix := "den", op := .elemUnary (.scalarAdd f16PosOne), inputRefs := #[1] },
      { suffix := "",    op := .elemBinary .div, inputRefs := #[0, 2] }
    ])
  | some .shrink => do
    let bias := attrFloatWave2 attrs "bias" 0.0
    let lambd := attrFloatWave2 attrs "lambd" 0.5
    if lambd.isNaN || lambd.isInf || lambd < 0.0 then
      throw s!"Shrink lambd must be finite and >= 0 (got {lambd})"
    let biasBits ← validateFiniteFp16ScalarWave2 bias "bias"
    let lamBits ← validateFiniteFp16ScalarWave2 lambd "lambd"
    let negLamBits ← validateFiniteFp16ScalarWave2 (-lambd) "-lambd"
    pure (some (shrinkCoreTemplates lamBits negLamBits biasBits))

/-- Pure f64 constant-folding evaluator for the 6 Wave 2 composite unary activations,
    preserving exact `Vane/Frontend/Lower.lean` constant-folding parity. -/
def evalCompositeUnaryConstF64? (opType : String) (attrs : Array OnnxAttribute)
    (vals : Array Float) : Option (Array Float) :=
  match parseCompositeUnaryCoreOp? opType with
  | none => none
  | some .hardSwish =>
    some (vals.map fun x =>
      let hs := max 0.0 (min 1.0 (x / 6.0 + 0.5))
      x * hs)
  | some .mish =>
    some (vals.map fun x =>
      let sp := if x > 20.0 then x else Float.log (1.0 + Float.exp x)
      x * Float.tanh sp)
  | some .selu =>
    let alpha := attrFloatWave2 attrs "alpha" 1.6732632423543772
    let gamma := attrFloatWave2 attrs "gamma" 1.0507009873554805
    some (vals.map fun x =>
      gamma * (if x >= 0.0 then x else alpha * expm1 x))
  | some .celu =>
    let alpha := attrFloatWave2 attrs "alpha" 1.0
    some (vals.map fun x =>
      if x >= 0.0 then x else alpha * expm1 (x / alpha))
  | some .softsign =>
    some (vals.map fun x => x / (1.0 + Float.abs x))
  | some .shrink =>
    let bias := attrFloatWave2 attrs "bias" 0.0
    let lambd := attrFloatWave2 attrs "lambd" 0.5
    some (vals.map fun x =>
      if x < -lambd then x + bias
      else if x > lambd then x - bias
      else 0.0)

-- ============================================================================
-- 5. Family 4: Identity / Passthrough Ops (Identity, Dropout)
-- ============================================================================

/-- Semantic taxonomy of Wave 2 identity / passthrough ONNX operators. -/
inductive PassthroughOpKind where
  | identity
  | dropout
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Parse an ONNX `op_type` into a Wave 2 identity / passthrough operator, if supported. -/
def parsePassthroughOp? : String → Option PassthroughOpKind
  | "Identity" => some .identity
  | "Dropout"  => some .dropout
  | _          => none

/-- Pure predicate identifying Wave 2 identity / passthrough ONNX operators (`Identity`, `Dropout`). -/
def isVerifiedPassthroughOp (opType : String) : Bool :=
  (parsePassthroughOp? opType).isSome

/-- Pure inference-mode validator for Wave 2 passthrough operators:
    - `Identity` always succeeds (`ok true`);
    - `Dropout` rejects `trainingMode? = some true` fail-closed and succeeds for absent / `false`;
    - all other `opType`s return `ok false`. -/
def checkVerifiedPassthroughMode (opType : String) (trainingMode? : Option Bool := none) :
    Except String Bool :=
  match parsePassthroughOp? opType with
  | none => .ok false
  | some .identity => .ok true
  | some .dropout =>
    match trainingMode? with
    | some true => .error "Dropout training_mode=true is not supported (inference mode only)"
    | _ => .ok true

-- ============================================================================
-- 6. Canonical Sorted Wave 2 Registry List
-- ============================================================================

/-- Strictly sorted canonical list of all 14 Wave 2 ONNX `op_type`s dispatched through the
    proof-gated Wave 2 verified lowering registry. Strictly disjoint from Wave 1's
    `verifiedOnnxOps` and from `Vane/Frontend/legacy-onnx-ops.txt`. -/
def verifiedOnnxOpsWave2 : Array String := #[
  "Celu",
  "Clip",
  "Dropout",
  "Elu",
  "Gelu",
  "HardSigmoid",
  "HardSwish",
  "Identity",
  "LeakyRelu",
  "Mish",
  "Pow",
  "Selu",
  "Shrink",
  "Softsign"
]

end Vane.Frontend.VerifiedOpWave2
