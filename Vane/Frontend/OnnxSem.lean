module

public import Vane.Spec.CoreFp16Sem

@[expose] public section

/-!
# Pure Computable ANE-Hardware-Exact FP16 Operator-Level ONNX Semantics (`OnnxSem`)

Defines the ANE-hardware-exact FP16 operator-level denotational semantics for the first proven
wave of stateless elementwise ONNX operators:
- 14 unary ONNX operators (`Abs`, `Neg`, `Log`, `Softplus`, `Relu`, `Sigmoid`, `Tanh`, `Exp`,
  `Erf`, `Sqrt`, `Sign`, `Silu`, `Swish`, `Reciprocal`);
- 6 broadcast binary ONNX operators (`Add`, `Sub`, `Mul`, `Div`, `Max`, `Min`).

## Scope & Honest Framing (ANE-Exact Semantics vs. IEEE-754 ONNX Conformance)

**What is proven:** `Vane/Proofs/VerifiedOp.lean` proves **ANE-hardware-exact FP16 lowering
soundness** of the `VerifiedOp` dispatch table against this frozen `OnnxSem` / `Vane.Spec.coreFp16Sem`
primitive semantics bit-for-bit. It does **NOT** claim IEEE-754 ONNX specification conformance.

**Known per-op divergences from IEEE-754 ONNX semantics:**
- `Relu(NaN)` produces `±Inf` via ANE `neNorm` (ONNX specifies `NaN`);
- `Sign(NaN)` produces `±1` (ONNX specifies `NaN`);
- `Max` / `Min` do not propagate `NaN` (hardware PE comparison semantics);
- `Log`, `Sqrt`, `Reciprocal`, `Div` (as well as `Exp`, `Erf`, `Sigmoid`, `Tanh`, `Softplus`,
  and `Silu`/`Swish`) use compiled 128-byte ANE LUT approximations; domain edge values such as
  `Log(≤0)` and `Sqrt(<0)` return the compiled ANE LUT output rather than IEEE-754 `NaN`/`-Inf`.

**Non-standard operator alias & attribute note:**
- `Silu` is a common non-standard ONNX alias (not in the standard `ai.onnx` opset) lowered
  identically to `Swish` with `alpha = 1.0`.
- ONNX `Swish(x; alpha=1.0)` computes `x * sigmoid(alpha * x)`; the verified path supports only
  `alpha = 1.0` and rejects any non-`1.0`, `NaN`, or non-float `alpha` attribute fail-closed in
  `Vane.Frontend.VerifiedOp.lowerVerifiedUnaryOpWithAttrs?`.

Hardware primitive breakdown modeled by this module:
- PE FP16 arithmetic (`peF16Unary`, `peF16Chain`, `peF16Binary`) for `Abs`, `Neg`, `Add`, `Sub`,
  `Mul`, `Max`, `Min`;
- Exact NE PWL semantics (`neRelu`, `NeActOpDesc.eval .sign`) for `Relu` and `Sign`;
- Compiled 128-byte ANE LUT table evaluation (`extractNeActOp?` / `NeActOpDesc.eval`) for
  `Sigmoid`, `Tanh`, `Exp`, `Erf`, `Sqrt`, `Silu`/`Swish`, and `Reciprocal`;
- Inverse-LUT + PE FP16 multiply for `Div`, `log2` LUT × `f16Ln2` for `Log`, and
  `exp` LUT → `+1` → `log2` LUT × `f16Ln2` for `Softplus`.
-/

namespace Vane.Frontend.OnnxSem

open Vane.Float16
open Vane.Pe
open Vane.Lut
open Vane.IR
open Vane.Spec
open Vane.Spec.Machine

/-- Semantic taxonomy of stateless elementwise unary ONNX operators in Wave 1. -/
inductive OnnxScalarUnaryOp where
  | abs
  | neg
  | log
  | softplus
  | relu
  | sigmoid
  | tanh
  | exp
  | erf
  | sqrt
  | sign
  | silu
  | reciprocal
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Semantic taxonomy of stateless elementwise broadcast binary ONNX operators in Wave 1. -/
inductive OnnxScalarBinaryOp where
  | add
  | sub
  | mul
  | div
  | max
  | min
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Parse an ONNX `op_type` string into its Wave 1 `OnnxScalarUnaryOp` semantics, if supported. -/
def parseOnnxUnaryOp? : String → Option OnnxScalarUnaryOp
  | "Abs" => some .abs
  | "Neg" => some .neg
  | "Log" => some .log
  | "Softplus" => some .softplus
  | "Relu" => some .relu
  | "Sigmoid" => some .sigmoid
  | "Tanh" => some .tanh
  | "Exp" => some .exp
  | "Erf" => some .erf
  | "Sqrt" => some .sqrt
  | "Sign" => some .sign
  | "Silu" | "Swish" => some .silu
  | "Reciprocal" => some .reciprocal
  | _ => none

/-- Parse an ONNX `op_type` string into its Wave 1 `OnnxScalarBinaryOp` semantics, if supported. -/
def parseOnnxBinaryOp? : String → Option OnnxScalarBinaryOp
  | "Add" => some .add
  | "Sub" => some .sub
  | "Mul" => some .mul
  | "Div" => some .div
  | "Max" => some .max
  | "Min" => some .min
  | _ => none

/-- Pure computable ANE-hardware-exact scalar FP16 semantics for each Wave 1 `OnnxScalarUnaryOp`
    (matching `Vane.Spec.coreFp16Sem` bit-for-bit: PE FP16 ops for `abs`/`neg`, exact NE PWL for
    `relu`/`sign`, and compiled 128-byte ANE LUT evaluation for `log`/`softplus`/`sigmoid`/`tanh`/
    `exp`/`erf`/`sqrt`/`silu`/`reciprocal`). Returns the exact `UInt16 → UInt16` transfer function
    when any required compiled ANE LUT descriptor is well-formed. -/
def evalOnnxScalarUnaryFp16? : OnnxScalarUnaryOp → Option (UInt16 → UInt16)
  | .abs => some (peF16Unary .abs)
  | .neg => some (evalDagUnaryOp (.peChain none none (some f16NegOne)))
  | .log =>
    (extractNeActOp? (.lut .log2)).map fun log2Act u =>
      evalDagUnaryOp (.peChain none none (some f16Ln2)) (log2Act.eval u)
  | .softplus =>
    match extractNeActOp? (.lut .exp), extractNeActOp? (.lut .log2) with
    | some expAct, some log2Act =>
      some fun u =>
        evalDagUnaryOp (.peChain none none (some f16Ln2))
          (log2Act.eval
            (evalDagUnaryOp (.peChain none (some f16PosOne) none) (expAct.eval u)))
    | _, _ => none
  | .relu => some neRelu
  | .sign => some (NeActOpDesc.eval .sign)
  | .sigmoid => (extractNeActOp? (.lut .sigmoid)).map NeActOpDesc.eval
  | .tanh => (extractNeActOp? (.lut .tanh)).map NeActOpDesc.eval
  | .exp => (extractNeActOp? (.lut .exp)).map NeActOpDesc.eval
  | .erf => (extractNeActOp? (.lut .erf)).map NeActOpDesc.eval
  | .sqrt => (extractNeActOp? (.lut .sqrt)).map NeActOpDesc.eval
  | .silu => (extractNeActOp? (.lut .silu)).map NeActOpDesc.eval
  | .reciprocal => (extractNeActOp? (.lut .inverse)).map NeActOpDesc.eval

/-- Pure computable ANE-hardware-exact scalar FP16 semantics for each Wave 1 `OnnxScalarBinaryOp`
    (matching `Vane.Spec.coreFp16Sem` bit-for-bit: PE FP16 `add`/`sub`/`mul`/`max`/`min`, and
    hardware inverse-LUT + PE FP16 multiply for `div`). -/
def evalOnnxScalarBinaryFp16? : OnnxScalarBinaryOp → Option (UInt16 → UInt16 → UInt16)
  | .add => some (peF16Binary .add)
  | .sub => some (peF16Binary .sub)
  | .mul => some (peF16Binary .mul)
  | .max => some (peF16Binary .max)
  | .min => some (peF16Binary .min)
  | .div =>
    (extractNeActOp? (.lut .inverse)).map fun invAct a b =>
      peF16Binary .mul a (invAct.eval b)

/-- Tensor-level FP16 semantics of a parsed `OnnxScalarUnaryOp` over 2D/3D/4D `TensorVal UInt16`. -/
def evalOnnxUnaryTensorFp16 (uop : OnnxScalarUnaryOp) (x : TensorVal UInt16)
    (outTy : TensorType) : Option (TensorVal UInt16) :=
  if outTy.dtype != .fp16 then none
  else match hOut : logicalToDims? outTy.shape.toList, evalOnnxScalarUnaryFp16? uop with
    | some outD, some fn =>
      if hsh : x.shape = outTy.shape.toList then
        let tx := tensorValToTensorLogical outD x (hsh ▸ hOut)
        some (tensorToTensorValLogical outTy.shape.toList outD hOut
          (fun ch r col => fn (tx ch r col)))
      else none
    | _, _ => none

/-- Tensor-level FP16 semantics of an ONNX unary `opType` string over 2D/3D/4D `TensorVal UInt16`. -/
def evalOnnxUnaryFp16 (opType : String) (x : TensorVal UInt16) (outTy : TensorType) :
    Option (TensorVal UInt16) :=
  match parseOnnxUnaryOp? opType with
  | none => none
  | some uop => evalOnnxUnaryTensorFp16 uop x outTy

/-- Tensor-level FP16 broadcast semantics of a parsed `OnnxScalarBinaryOp` over 2D/3D/4D
    `TensorVal UInt16` (supporting rank-aligned ANE broadcasting). -/
def evalOnnxBinaryTensorFp16 (bop : OnnxScalarBinaryOp) (x z : TensorVal UInt16)
    (outTy : TensorType) : Option (TensorVal UInt16) :=
  if outTy.dtype != .fp16 then none
  else
    let outSh := outTy.shape.toList
    if max x.shape.length z.shape.length != outSh.length then none
    else match hOut : logicalToDims? outSh, evalOnnxScalarBinaryFp16? bop with
      | some outD, some fn =>
        match alignToLogical? x.shape outSh, alignToLogical? z.shape outSh with
        | some dx, some dz =>
          if h : shapeProd x.shape = dx.c * (dx.h * dx.w) ∧
                 shapeProd z.shape = dz.c * (dz.h * dz.w) ∧
                 outD = bcastDims dx dz then
            if hb : BcastValid dx outD ∧ BcastValid dz outD then
              let tx := tensorValToTensorAligned dx x h.1
              let tz := tensorValToTensorAligned dz z h.2.1
              some (tensorToTensorValLogical outSh outD hOut
                (fun ch r col => fn (tx.bget hb.1 ch r col) (tz.bget hb.2 ch r col)))
            else none
          else none
        | _, _ => none
      | _, _ => none

/-- Tensor-level FP16 broadcast semantics of an ONNX binary `opType` string over 2D/3D/4D
    `TensorVal UInt16`. -/
def evalOnnxBinaryFp16 (opType : String) (x z : TensorVal UInt16) (outTy : TensorType) :
    Option (TensorVal UInt16) :=
  match parseOnnxBinaryOp? opType with
  | none => none
  | some bop => evalOnnxBinaryTensorFp16 bop x z outTy

end Vane.Frontend.OnnxSem
