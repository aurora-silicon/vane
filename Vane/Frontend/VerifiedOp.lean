module

public import Vane.Frontend.Onnx
public import Vane.Frontend.OnnxSem

@[expose] public section

/-!
# Proof-Gated Verified ONNX Operator Lowering Registry (`VerifiedOp`)

Defines the closed, pure computable lowering registry for ONNX operators backed by machine-checked
ANE-exact FP16 soundness proofs in `Vane/Proofs/VerifiedOp.lean`:
- `lowerVerifiedUnaryOp? : String → Option CoreOp` (14 stateless unary ops)
- `lowerVerifiedUnaryOpWithAttrs? : String → Array OnnxAttribute → Except String (Option CoreOp)`
  (validates operator attributes such as `Swish`'s `alpha = 1.0` fail-closed)
- `lowerVerifiedBinaryOp? : String → Option ElemBinaryOp` (6 stateless broadcast binary ops)
- `verifiedOnnxOps : Array String` (sorted canonical list of all 20 proven ONNX opTypes)

Enforced structurally by `lean-guard legacy-ratchet` and formally by
`Vane.Proofs.verifiedOnnxOps_all_sound`.
-/

namespace Vane.Frontend.VerifiedOp

open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.OnnxSem

/-- Declarative unary lowering rule binding an ONNX `op_type` to its `OnnxSem` op and `CoreOp`. -/
structure VerifiedUnaryRule where
  opType : String
  onnxOp : OnnxScalarUnaryOp
  coreOp : CoreOp
  deriving BEq, Inhabited

/-- Declarative binary lowering rule binding an ONNX `op_type` to its `OnnxSem` op and `ElemBinaryOp`. -/
structure VerifiedBinaryRule where
  opType : String
  onnxOp : OnnxScalarBinaryOp
  binOp : ElemBinaryOp
  deriving BEq, Inhabited

/-- Pure lowering from a parsed `OnnxScalarUnaryOp` to its target `CoreOp`. -/
def lowerUnaryScalarOp : OnnxScalarUnaryOp → CoreOp
  | .abs => .elemUnary .abs
  | .neg => .elemUnary .neg
  | .log => .elemUnary .log
  | .softplus => .elemUnary .softplus
  | .relu => .lut .relu
  | .sigmoid => .lut (.lut .sigmoid)
  | .tanh => .lut (.lut .tanh)
  | .exp => .lut (.lut .exp)
  | .erf => .lut (.lut .erf)
  | .sqrt => .lut (.lut .sqrt)
  | .sign => .lut (.lut .sign)
  | .silu => .lut (.lut .silu)
  | .reciprocal => .lut (.lut .inverse)

/-- Pure lowering from a parsed `OnnxScalarBinaryOp` to its target `ElemBinaryOp`. -/
def lowerBinaryScalarOp : OnnxScalarBinaryOp → ElemBinaryOp
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .div => .div
  | .max => .max
  | .min => .min

/-- Pure computable lowering for verified stateless unary ONNX operators. -/
def lowerVerifiedUnaryOp? (opType : String) : Option CoreOp :=
  (parseOnnxUnaryOp? opType).map lowerUnaryScalarOp

/-- Pure attribute validator for verified stateless unary ONNX operators.
    ONNX `Swish(x; alpha=1.0)` computes `x * sigmoid(alpha * x)`. Because the verified ANE LUT path
    lowers `Swish` to `.lut (.lut .silu)` (`alpha = 1.0` only), any explicit `alpha` attribute that
    is not a float equal to `1.0` (including `NaN`, non-`1.0` floats, and non-float attribute types)
    is rejected fail-closed. -/
def checkVerifiedUnaryAttrs (opType : String) (attrs : Array OnnxAttribute) : Except String Unit := do
  if opType == "Swish" then
    for a in attrs do
      if a.name == "alpha" then
        let validFloatType := a.attrType == 0 || a.attrType == 1
        let hasOtherPayload := a.i != 0 || !a.s.isEmpty || a.t.isSome ||
          !a.floats.isEmpty || !a.ints.isEmpty || !a.strings.isEmpty
        if !validFloatType || hasOtherPayload || !(a.f == 1.0) then
          throw "Swish: only alpha=1.0 is supported on the verified path"
  pure ()

/-- Pure computable lowering for verified stateless unary ONNX operators with fail-closed attribute
    validation (e.g. requiring `Swish` `alpha = 1.0`). -/
def lowerVerifiedUnaryOpWithAttrs? (opType : String) (attrs : Array OnnxAttribute) :
    Except String (Option CoreOp) :=
  match lowerVerifiedUnaryOp? opType with
  | none => .ok none
  | some cop =>
    match checkVerifiedUnaryAttrs opType attrs with
    | .ok () => .ok (some cop)
    | .error e => .error e

/-- Pure computable lowering for verified stateless broadcast binary ONNX operators. -/
def lowerVerifiedBinaryOp? (opType : String) : Option ElemBinaryOp :=
  (parseOnnxBinaryOp? opType).map lowerBinaryScalarOp

/-- Sorted registry of all verified Wave 1 unary ONNX lowering rules. -/
def verifiedUnaryRules : Array VerifiedUnaryRule := #[
  { opType := "Abs",        onnxOp := .abs,        coreOp := .elemUnary .abs },
  { opType := "Erf",        onnxOp := .erf,        coreOp := .lut (.lut .erf) },
  { opType := "Exp",        onnxOp := .exp,        coreOp := .lut (.lut .exp) },
  { opType := "Log",        onnxOp := .log,        coreOp := .elemUnary .log },
  { opType := "Neg",        onnxOp := .neg,        coreOp := .elemUnary .neg },
  { opType := "Reciprocal", onnxOp := .reciprocal, coreOp := .lut (.lut .inverse) },
  { opType := "Relu",       onnxOp := .relu,       coreOp := .lut .relu },
  { opType := "Sigmoid",    onnxOp := .sigmoid,    coreOp := .lut (.lut .sigmoid) },
  { opType := "Sign",       onnxOp := .sign,       coreOp := .lut (.lut .sign) },
  { opType := "Silu",       onnxOp := .silu,       coreOp := .lut (.lut .silu) },
  { opType := "Softplus",   onnxOp := .softplus,   coreOp := .elemUnary .softplus },
  { opType := "Sqrt",       onnxOp := .sqrt,       coreOp := .lut (.lut .sqrt) },
  { opType := "Swish",      onnxOp := .silu,       coreOp := .lut (.lut .silu) },
  { opType := "Tanh",       onnxOp := .tanh,       coreOp := .lut (.lut .tanh) }
]

/-- Sorted registry of all verified Wave 1 binary ONNX lowering rules. -/
def verifiedBinaryRules : Array VerifiedBinaryRule := #[
  { opType := "Add", onnxOp := .add, binOp := .add },
  { opType := "Div", onnxOp := .div, binOp := .div },
  { opType := "Max", onnxOp := .max, binOp := .max },
  { opType := "Min", onnxOp := .min, binOp := .min },
  { opType := "Mul", onnxOp := .mul, binOp := .mul },
  { opType := "Sub", onnxOp := .sub, binOp := .sub }
]

/-- Sorted canonical list of every ONNX `op_type` dispatched through the proof-gated verified
    lowering registry. Must stay strictly disjoint from `Vane/Frontend/legacy-onnx-ops.txt` and
    every entry must carry a kernel-checked soundness proof in `Vane/Proofs/VerifiedOp.lean`. -/
def verifiedOnnxOps : Array String := #[
  "Abs",
  "Add",
  "Div",
  "Erf",
  "Exp",
  "Log",
  "Max",
  "Min",
  "Mul",
  "Neg",
  "Reciprocal",
  "Relu",
  "Sigmoid",
  "Sign",
  "Silu",
  "Softplus",
  "Sqrt",
  "Sub",
  "Swish",
  "Tanh"
]

end Vane.Frontend.VerifiedOp
