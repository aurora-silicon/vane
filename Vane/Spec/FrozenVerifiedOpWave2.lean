module

public import Vane.Frontend.VerifiedOpWave2
public import Vane.Spec.FrozenVerifiedOp

@[expose] public section

/-!
# Frozen Specifications for Proof-Gated ONNX Lowering — Wave 2 (`FrozenVerifiedOpWave2`)

Spec-owned frozen definitions and statement signatures for Phase 3 (`VerifiedOpWave2`, 14 ops):
- Multi-step CoreIR sub-DAG graph builder (`mkWave2CoreGraph`) and single-node HighIR builder
  (`mkSingleHighUnaryGraph`);
- Independent ANE-hardware-exact FP16 operator semantics for all 4 Wave 2 families:
  1. Parameterized 1-node `CoreOp` activations (`Elu`, `LeakyRelu`, `HardSigmoid`, `Clip`);
  2. Composite multi-node `CoreOp` activations (`HardSwish`, `Mish`, `Selu`, `Celu`, `Softsign`, `Shrink`);
  3. Parameterized 1-node `HighOp` activations (`Gelu`, `Pow`) with `wave2HighFp16Sem` and
     `decomposeWave2HighTemplates` matching `Vane.IR.decomposeGraph`;
  4. Identity / passthrough ops (`Identity`, `Dropout` in inference mode, fail-closed when
     `training_mode = true`);
- Proof-carrying per-op Wave 2 certificate (`VerifiedOpWave2Proof`);
- All 8 frozen `Prop` specifications (`S_wave2_paramUnaryCore_sound`,
  `S_wave2_compositeUnaryCore_sound`, `S_wave2_highUnary_sound`, `S_wave2_passthrough_sound`,
  `S_verifiedOnnxOpsWave2_nodup`, `S_verifiedOnnxOpsWave2_disjoint_wave1`,
  `S_verifiedOnnxOpsWave2_complete`, `S_wave2_nonvacuous`) pinned in `spec-pins.sha256` and
  `Test/Audit.lean`.

## Scope & Honest Framing (ANE-Exact Semantics vs. IEEE-754 ONNX Conformance)

**What is proven:** ANE-hardware-exact FP16 lowering soundness of the Wave 2 lowering rules against
`Vane.Spec.coreFp16Sem` and `wave2HighFp16Sem` bit-for-bit — **NOT** strict IEEE-754 ONNX
specification conformance on edge cases.

**Known per-op divergences from strict IEEE-754 ONNX semantics:**
- `Clip` (and `relu6`) uses ANE PWL `neNorm` / `f16Ord` clamping (`NaN` is normalized to `±Inf`
  and clamped to `[lo, hi]` rather than propagating `NaN`);
- `Elu`, `LeakyRelu`, `HardSigmoid`, `Gelu`, `Pow(0.5 / -0.5 / -1.0)`, `HardSwish`, `Mish`,
  `Selu`, `Celu`, and `Softsign` use compiled 128-byte ANE LUT approximations (`.generalLut`
  tables, plus `softplus` / `div` LUT pipelines); domain edge values and transcendental rounding
  return the compiled ANE LUT output rather than exact IEEE-754 binary16 / binary32 results;
- `Shrink` is lowered to an 8- or 11-node PE + NE-PWL (`sign` / `relu`) FP16 graph; because ANE
  `Sign(NaN)` returns `±1` and intermediate `x - lambd` / `(-lambd) - x` execute in FP16, `NaN`
  and overflow edge cases follow ANE FP16 arithmetic rather than IEEE-754 `NaN` propagation;
- `Dropout` is verified strictly for inference mode (`training_mode` absent or constant `false`,
  unused mask output); `training_mode = true` is rejected fail-closed.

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

-- ============================================================================
-- 1. Multi-Step CoreIR Sub-DAG Builder & Single-Node HighIR Graph Builder
-- ============================================================================

/-- Canonical multi-node CoreIR sub-DAG graph built from a `CoreOpTemplate` sequence on input `%0`.
    Step `k` (`0 ≤ k < steps.size`) reads from `steps[k].inputRefs` (`0` = input `%0`, `j + 1` =
    output of step `j`) and binds output `%(k + 1)` with type `ty`.
    The graph output is `%steps.size` (so a 0-step graph outputs `%0`, modeling passthrough). -/
def mkWave2CoreGraph (target : Target) (steps : Array CoreOpTemplate) (ty : TensorType) :
    SSAGraph CoreOp where
  target := target
  inputs := #[(0, "x", ty)]
  nodes := Array.ofFn (n := steps.size) fun k =>
    let st := steps[k.val]
    {
      name := st.nodeName "op"
      op := st.op
      inputs := st.inputRefs
      outputs := #[(k.val + 1, ty)]
    }
  outputs := #[steps.size]

/-- Canonical single-node HighIR graph applying a verified `HighOp` to input `%0`. -/
def mkSingleHighUnaryGraph (target : Target) (hop : HighOp) (ty : TensorType) :
    SSAGraph HighOp where
  target := target
  inputs := #[(0, "x", ty)]
  nodes := #[{ name := "op", op := hop, inputs := #[0], outputs := #[(1, ty)] }]
  outputs := #[1]

-- ============================================================================
-- 2. ANE-Exact FP16 Semantics for Wave 2 Families
-- ============================================================================

/-- Apply a scalar FP16 transfer function `fn : UInt16 → UInt16` elementwise over a 2D/3D/4D
    `TensorVal UInt16` matching `outTy`. -/
def evalFp16UnaryTensorWith (fn : UInt16 → UInt16) (x : TensorVal UInt16)
    (outTy : TensorType) : Option (TensorVal UInt16) :=
  if outTy.dtype != .fp16 then none
  else match hOut : logicalToDims? outTy.shape.toList with
    | none => none
    | some outD =>
      if hsh : x.shape = outTy.shape.toList then
        let tx := tensorValToTensorLogical outD x (hsh ▸ hOut)
        some (tensorToTensorValLogical outTy.shape.toList outD hOut
          (fun ch r col => fn (tx ch r col)))
      else none

/-- Independent ANE-exact scalar FP16 semantics for Wave 2 parameterized 1-node `CoreOp`
    activations (`Elu`, `LeakyRelu`, `HardSigmoid`, `Clip`). -/
def evalWave2ParamUnaryScalarFp16? (opType : String) (attrs : Array OnnxAttribute)
    (optMin? optMax? : Option Float) : Option (UInt16 → UInt16) :=
  match parseParamUnaryCoreOp? opType with
  | none => none
  | some .elu =>
    let alpha := attrFloatWave2 attrs "alpha" 1.0
    (extractNeActOp? (.lut (.elu alpha))).map NeActOpDesc.eval
  | some .leakyRelu =>
    let alpha := attrFloatWave2 attrs "alpha" 0.01
    (extractNeActOp? (.lut (.leakyRelu alpha))).map NeActOpDesc.eval
  | some .hardSigmoid =>
    let alpha := attrFloatWave2 attrs "alpha" 0.2
    let beta := attrFloatWave2 attrs "beta" 0.5
    (extractNeActOp? (.lut (.hardSigmoid alpha beta))).map NeActOpDesc.eval
  | some .clip =>
    match optMin? <|> attrFloatWave2? attrs "min", optMax? <|> attrFloatWave2? attrs "max" with
    | some lo, some hi =>
      let lspec := if lo == 0.0 && hi == 6.0 then LutSpec.relu6 else LutSpec.clip lo hi
      (extractNeActOp? (.lut lspec)).map NeActOpDesc.eval
    | _, _ => none

/-- Tensor-level ANE-exact FP16 semantics for Wave 2 parameterized 1-node `CoreOp` activations. -/
def evalWave2ParamUnaryFp16 (opType : String) (attrs : Array OnnxAttribute)
    (optMin? optMax? : Option Float) (x : TensorVal UInt16) (outTy : TensorType) :
    Option (TensorVal UInt16) :=
  match evalWave2ParamUnaryScalarFp16? opType attrs optMin? optMax? with
  | none => none
  | some fn => evalFp16UnaryTensorWith fn x outTy

/-- Independent ANE-exact scalar FP16 semantics for Wave 2 composite multi-node `CoreOp`
    activations (`HardSwish`, `Mish`, `Selu`, `Celu`, `Softsign`, `Shrink`). -/
def evalWave2CompositeUnaryScalarFp16? (opType : String) (attrs : Array OnnxAttribute) :
    Option (UInt16 → UInt16) :=
  match parseCompositeUnaryCoreOp? opType with
  | none => none
  | some .hardSwish =>
    (extractNeActOp? (.lut (.hardSigmoid (1.0 / 6.0) 0.5))).map fun hsAct u =>
      peF16Binary .mul u (hsAct.eval u)
  | some .mish =>
    match extractNeActOp? (.lut .exp), extractNeActOp? (.lut .log2),
          extractNeActOp? (.lut .tanh) with
    | some expAct, some log2Act, some tanhAct =>
      some fun u =>
        let sp := evalDagUnaryOp (.peChain none none (some f16Ln2))
          (log2Act.eval (evalDagUnaryOp (.peChain none (some f16PosOne) none) (expAct.eval u)))
        peF16Binary .mul u (tanhAct.eval sp)
    | _, _, _ => none
  | some .selu =>
    let alpha := attrFloatWave2 attrs "alpha" 1.6732632423543772
    let gamma := attrFloatWave2 attrs "gamma" 1.0507009873554805
    let gammaBits := floatToF16CanonicalZero gamma
    (extractNeActOp? (.lut (.elu alpha))).map fun eluAct u =>
      if gammaBits == f16PosOne then
        eluAct.eval u
      else
        evalDagUnaryOp (.peChain none none (some gammaBits)) (eluAct.eval u)
  | some .celu =>
    let alpha := attrFloatWave2 attrs "alpha" 1.0
    let invAlphaBits := floatToF16CanonicalZero (1.0 / alpha)
    if alpha == 1.0 then
      (extractNeActOp? (.lut (.elu 1.0))).map NeActOpDesc.eval
    else
      match extractNeActOp? (.lut (.clampMin 0.0)), extractNeActOp? (.lut (.elu alpha)) with
      | some cmAct, some eluAct =>
        some fun u =>
          let pos := neRelu u
          let neg := cmAct.eval u
          let sc := evalDagUnaryOp (.peChain none none (some invAlphaBits)) neg
          peF16Binary .add pos (eluAct.eval sc)
      | _, _ => none
  | some .softsign =>
    (extractNeActOp? (.lut .inverse)).map fun invAct u =>
      let den := evalDagUnaryOp (.peChain none (some f16PosOne) none) (peF16Unary .abs u)
      peF16Binary .mul u (invAct.eval den)
  | some .shrink =>
    let bias := attrFloatWave2 attrs "bias" 0.0
    let lambd := attrFloatWave2 attrs "lambd" 0.5
    let biasBits := floatToF16CanonicalZero bias
    let lamBits := floatToF16CanonicalZero lambd
    let negLamBits := floatToF16CanonicalZero (-lambd)
    let hasBias := (biasBits &&& 0x7fff) != 0
    some fun u =>
      let mPos := neRelu (NeActOpDesc.eval .sign
        (evalDagUnaryOp (.peChain none (some (negF16CanonicalZero lamBits)) none) u))
      let mNeg := neRelu (NeActOpDesc.eval .sign
        (evalDagUnaryOp (.peChain (some f16NegOne) (some negLamBits) none) u))
      let kept := peF16Binary .mul (peF16Binary .add mPos mNeg) u
      if !hasBias then kept
      else
        let shift := evalDagUnaryOp (.peChain none none (some biasBits))
          (peF16Binary .sub mNeg mPos)
        peF16Binary .add kept shift

/-- Tensor-level ANE-exact FP16 semantics for Wave 2 composite multi-node `CoreOp` activations. -/
def evalWave2CompositeUnaryFp16 (opType : String) (attrs : Array OnnxAttribute)
    (x : TensorVal UInt16) (outTy : TensorType) : Option (TensorVal UInt16) :=
  match evalWave2CompositeUnaryScalarFp16? opType attrs with
  | none => none
  | some fn => evalFp16UnaryTensorWith fn x outTy

/-- Pure ANE-exact FP16 `HighOp` compute evaluator extending `coreFp16Sem` with Wave 2 `HighOp`s
    (`HighOp.gelu` and `HighOp.pow`), matching `Vane.IR.decomposeGraph` bit-for-bit. -/
def evalWave2HighOpFp16 :
    HighOp → List (TensorVal UInt16) → List TensorType → Option (List (TensorVal UInt16))
  | .core cop, ins, outTys => coreFp16Sem.evalOp cop ins outTys
  | .gelu .exact, [x], [outTy] =>
    coreFp16Sem.evalOp (.lut (.lut .gelu)) [x] [outTy]
  | .pow .identity, [x], [outTy] =>
    if outTy.dtype != .fp16 then none
    else match logicalToDims? outTy.shape.toList with
      | some _ => if x.shape == outTy.shape.toList then some [x] else none
      | none => none
  | .pow .square, [x], [outTy] =>
    coreFp16Sem.evalOp (.elemBinary .mul) [x, x] [outTy]
  | .pow .sqrt, [x], [outTy] =>
    coreFp16Sem.evalOp (.lut (.lut .sqrt)) [x] [outTy]
  | .pow .rsqrt, [x], [outTy] =>
    coreFp16Sem.evalOp (.lut (.lut (.rsqrt 0.0))) [x] [outTy]
  | .pow .reciprocal, [x], [outTy] =>
    coreFp16Sem.evalOp (.lut (.lut .inverse)) [x] [outTy]
  | _, _, _ => none

theorem evalWave2HighOpFp16_len :
    ∀ op ins outTys outs, evalWave2HighOpFp16 op ins outTys = some outs →
      outs.length = outTys.length := by
  intro op ins outTys outs h
  cases op with
  | core cop => exact coreFp16Sem.evalOp_len cop ins outTys outs h
  | gelu approx =>
    cases approx; cases ins with
    | nil => cases h
    | cons x xs =>
      cases xs with
      | cons _ _ => cases h
      | nil =>
        cases outTys with
        | nil => cases h
        | cons ty tys =>
          cases tys with
          | cons _ _ => cases h
          | nil => exact coreFp16Sem.evalOp_len _ _ _ _ h
  | pow kind =>
    cases ins with
    | nil => cases kind <;> cases h
    | cons x xs =>
      cases xs with
      | cons _ _ => cases kind <;> cases h
      | nil =>
        cases outTys with
        | nil => cases kind <;> cases h
        | cons ty tys =>
          cases tys with
          | cons _ _ => cases kind <;> cases h
          | nil =>
            cases kind with
            | identity =>
              simp only [evalWave2HighOpFp16] at h
              split at h
              · cases h
              · split at h
                · split at h
                  · cases h; rfl
                  · cases h
                · cases h
            | square | sqrt | rsqrt | reciprocal =>
              exact coreFp16Sem.evalOp_len _ _ _ _ h
  | batchNorm _ | layerNorm _ _ _ _ | rmsNorm _ _ _ | softmax _ _ | split _ _ => cases h

/-- Concrete ANE-exact FP16 `OpSemantics HighOp UInt16` for Wave 2 `HighOp` lowering. -/
def wave2HighFp16Sem : OpSemantics HighOp UInt16 where
  evalOp := evalWave2HighOpFp16
  evalOp_len := evalWave2HighOpFp16_len

/-- CoreIR template decomposition of Wave 2 `HighOp`s (`HighOp.gelu`, `HighOp.pow`), mirroring
    `Vane.IR.decomposeNode` bit-for-bit. -/
def decomposeWave2HighTemplates : HighOp → Option (Array CoreOpTemplate)
  | .gelu .exact    => some #[{ suffix := "", op := .lut (.lut .gelu), inputRefs := #[0] }]
  | .pow .identity  => some #[]
  | .pow .square    => some #[{ suffix := "", op := .elemBinary .mul, inputRefs := #[0, 0] }]
  | .pow .sqrt      => some #[{ suffix := "", op := .lut (.lut .sqrt), inputRefs := #[0] }]
  | .pow .rsqrt     => some #[{ suffix := "", op := .lut (.lut (.rsqrt 0.0)), inputRefs := #[0] }]
  | .pow .reciprocal => some #[{ suffix := "", op := .lut (.lut .inverse), inputRefs := #[0] }]
  | _ => none

/-- Tensor-level ANE-exact FP16 semantics for Wave 2 `HighOp` unary activations (`Gelu`, `Pow`). -/
def evalWave2HighUnaryFp16 (opType : String) (attrs : Array OnnxAttribute)
    (optExp? : Option Float) (x : TensorVal UInt16) (outTy : TensorType) :
    Option (TensorVal UInt16) :=
  match parseHighUnaryOp? opType with
  | none => none
  | some .gelu =>
    match attrStringCheckedWave2 attrs "approximate" "" with
    | .ok raw =>
      match classifyGeluApprox raw with
      | .ok .exact =>
        match (extractNeActOp? (.lut .gelu)).map NeActOpDesc.eval with
        | some fn => evalFp16UnaryTensorWith fn x outTy
        | none => none
      | .error _ => none
    | .error _ => none
  | some .pow =>
    match optExp? with
    | none => none
    | some expVal =>
      match classifyPowBits expVal.toBits with
      | none => none
      | some .identity =>
        if outTy.dtype != .fp16 then none
        else match logicalToDims? outTy.shape.toList with
          | some _ => if x.shape == outTy.shape.toList then some x else none
          | none => none
      | some .square =>
        evalFp16UnaryTensorWith (fun u => peF16Binary .mul u u) x outTy
      | some .sqrt =>
        match (extractNeActOp? (.lut .sqrt)).map NeActOpDesc.eval with
        | some fn => evalFp16UnaryTensorWith fn x outTy
        | none => none
      | some .rsqrt =>
        match (extractNeActOp? (.lut (.rsqrt 0.0))).map NeActOpDesc.eval with
        | some fn => evalFp16UnaryTensorWith fn x outTy
        | none => none
      | some .reciprocal =>
        match (extractNeActOp? (.lut .inverse)).map NeActOpDesc.eval with
        | some fn => evalFp16UnaryTensorWith fn x outTy
        | none => none

-- ============================================================================
-- 3. Proof-Carrying Per-Op Wave 2 Certificate
-- ============================================================================

/-- Unified proof-carrying soundness certificate witnessing that `opType` belongs to one of the
    four Wave 2 verified lowering families with a kernel-checked ANE-exact FP16 proof. -/
inductive VerifiedOpWave2Proof (opType : String) : Prop where
  | paramUnaryCore (k : ParamUnaryCoreKind)
      (hParse : parseParamUnaryCoreOp? opType = some k)
      (hSound : ∀ attrs optMin? optMax? cop x outTy,
        lowerVerifiedParamUnaryCoreOp? opType attrs optMin? optMax? = .ok (some cop) →
        coreFp16Sem.evalOp cop [x] [outTy] =
          (evalWave2ParamUnaryFp16 opType attrs optMin? optMax? x outTy).map (fun r => [r]) ∧
        ∀ target y env,
          evalWave2ParamUnaryFp16 opType attrs optMin? optMax? x outTy = some y →
          env 0 = some x →
          evalCoreFp16Outputs
            (mkWave2CoreGraph target #[{ suffix := "", op := cop, inputRefs := #[0] }] outTy) env =
            some [y])
  | compositeUnaryCore (k : CompositeUnaryCoreKind)
      (hParse : parseCompositeUnaryCoreOp? opType = some k)
      (hSound : ∀ attrs steps,
        lowerVerifiedCompositeUnaryCoreOp? opType attrs = .ok (some steps) →
        steps.size > 0 ∧
        (∀ (idx : Nat) (hidx : idx < steps.size), ∀ r ∈ steps[idx].inputRefs.toList, r ≤ idx) ∧
        ∀ target x y outTy env,
          evalWave2CompositeUnaryFp16 opType attrs x outTy = some y →
          env 0 = some x →
          evalCoreFp16Outputs (mkWave2CoreGraph target steps outTy) env = some [y])
  | highUnary (k : HighUnaryOpKind)
      (hParse : parseHighUnaryOp? opType = some k)
      (hSound : ∀ attrs optExp? hop,
        lowerVerifiedHighUnaryOp? opType attrs optExp? = .ok (some hop) →
        (∀ x outTy,
          wave2HighFp16Sem.evalOp hop [x] [outTy] =
            (evalWave2HighUnaryFp16 opType attrs optExp? x outTy).map (fun r => [r])) ∧
        ∃ steps, decomposeWave2HighTemplates hop = some steps ∧
          ∀ target x y outTy env,
            evalWave2HighUnaryFp16 opType attrs optExp? x outTy = some y →
            env 0 = some x →
            evalGraphOutputs wave2HighFp16Sem (mkSingleHighUnaryGraph target hop outTy) env = some [y] ∧
            evalCoreFp16Outputs (mkWave2CoreGraph target steps outTy) env = some [y])
  | passthrough (k : PassthroughOpKind)
      (hParse : parsePassthroughOp? opType = some k)
      (hSound : ∀ trainingMode?,
        checkVerifiedPassthroughMode opType trainingMode? = .ok true →
        isVerifiedPassthroughOp opType = true ∧
        ∀ target x outTy env,
          x.shape = outTy.shape.toList →
          env 0 = some x →
          evalCoreFp16Outputs (mkWave2CoreGraph target #[] outTy) env = some [x])

-- ============================================================================
-- 4. Frozen Top-Level Wave 2 Theorem Specifications (8 Pinned Specs)
-- ============================================================================

/-- 1. Parameterized 1-node `CoreOp` activations (`Elu`, `LeakyRelu`, `HardSigmoid`, `Clip`):
       node-level `coreFp16Sem` and graph-level `evalCoreFp16Outputs` soundness. -/
def S_wave2_paramUnaryCore_sound : Prop :=
  ∀ (opType : String) (attrs : Array OnnxAttribute) (optMin? optMax? : Option Float)
    (cop : CoreOp) (x : TensorVal UInt16) (outTy : TensorType),
    lowerVerifiedParamUnaryCoreOp? opType attrs optMin? optMax? = .ok (some cop) →
    coreFp16Sem.evalOp cop [x] [outTy] =
      (evalWave2ParamUnaryFp16 opType attrs optMin? optMax? x outTy).map (fun r => [r]) ∧
    ∀ (target : Target) (y : TensorVal UInt16) (env : Env UInt16),
      evalWave2ParamUnaryFp16 opType attrs optMin? optMax? x outTy = some y →
      env 0 = some x →
      evalCoreFp16Outputs
        (mkWave2CoreGraph target #[{ suffix := "", op := cop, inputRefs := #[0] }] outTy) env =
        some [y]

/-- 2. Composite multi-node `CoreOp` activations (`HardSwish`, `Mish`, `Selu`, `Celu`, `Softsign`,
       `Shrink`): non-emptiness, strict topological SSA scoping (`r ≤ k`), and multi-node
       CoreIR DAG soundness against `evalCoreFp16Outputs`. -/
def S_wave2_compositeUnaryCore_sound : Prop :=
  ∀ (opType : String) (attrs : Array OnnxAttribute) (steps : Array CoreOpTemplate),
    lowerVerifiedCompositeUnaryCoreOp? opType attrs = .ok (some steps) →
    steps.size > 0 ∧
    (∀ (k : Nat) (hk : k < steps.size), ∀ r ∈ steps[k].inputRefs.toList, r ≤ k) ∧
    ∀ (target : Target) (x y : TensorVal UInt16) (outTy : TensorType) (env : Env UInt16),
      evalWave2CompositeUnaryFp16 opType attrs x outTy = some y →
      env 0 = some x →
      evalCoreFp16Outputs (mkWave2CoreGraph target steps outTy) env = some [y]

/-- 3. Parameterized 1-node `HighOp` activations (`Gelu`, `Pow`): node-level & graph-level
       `wave2HighFp16Sem` soundness AND CoreIR decomposition soundness via `evalCoreFp16Outputs`. -/
def S_wave2_highUnary_sound : Prop :=
  ∀ (opType : String) (attrs : Array OnnxAttribute) (optExp? : Option Float) (hop : HighOp),
    lowerVerifiedHighUnaryOp? opType attrs optExp? = .ok (some hop) →
    (∀ (x : TensorVal UInt16) (outTy : TensorType),
      wave2HighFp16Sem.evalOp hop [x] [outTy] =
        (evalWave2HighUnaryFp16 opType attrs optExp? x outTy).map (fun r => [r])) ∧
    ∃ steps, decomposeWave2HighTemplates hop = some steps ∧
      ∀ (target : Target) (x y : TensorVal UInt16) (outTy : TensorType) (env : Env UInt16),
        evalWave2HighUnaryFp16 opType attrs optExp? x outTy = some y →
        env 0 = some x →
        evalGraphOutputs wave2HighFp16Sem (mkSingleHighUnaryGraph target hop outTy) env = some [y] ∧
        evalCoreFp16Outputs (mkWave2CoreGraph target steps outTy) env = some [y]

/-- 4. Identity / passthrough ops (`Identity`, `Dropout`): 0-node identity graph bit-for-bit
       soundness in inference mode + fail-closed rejection of `Dropout` with `training_mode = true`. -/
def S_wave2_passthrough_sound : Prop :=
  (∀ (opType : String) (trainingMode? : Option Bool),
    checkVerifiedPassthroughMode opType trainingMode? = .ok true →
    isVerifiedPassthroughOp opType = true ∧
    ∀ (target : Target) (x : TensorVal UInt16) (outTy : TensorType) (env : Env UInt16),
      x.shape = outTy.shape.toList →
      env 0 = some x →
      evalCoreFp16Outputs (mkWave2CoreGraph target #[] outTy) env = some [x]) ∧
  (checkVerifiedPassthroughMode "Dropout" (some true)).isOk = false

/-- 5. `verifiedOnnxOpsWave2` has no duplicate opType names. -/
def S_verifiedOnnxOpsWave2_nodup : Prop :=
  verifiedOnnxOpsWave2.toList.Nodup

/-- 6. `verifiedOnnxOpsWave2` is strictly disjoint from Wave 1's `verifiedOnnxOps`. -/
def S_verifiedOnnxOpsWave2_disjoint_wave1 : Prop :=
  ∀ opType ∈ verifiedOnnxOpsWave2.toList, opType ∉ verifiedOnnxOps.toList

/-- 7. Completeness and mutual disjointness across all 4 Wave 2 families:
       every op accepted by any Wave 2 family parser is in `verifiedOnnxOpsWave2`,
       every op in `verifiedOnnxOpsWave2` belongs to exactly one Wave 2 family, and
       every op in `verifiedOnnxOpsWave2` carries a `VerifiedOpWave2Proof`. -/
def S_verifiedOnnxOpsWave2_complete : Prop :=
  (∀ opType,
    (parseParamUnaryCoreOp? opType).isSome ∨
    (parseCompositeUnaryCoreOp? opType).isSome ∨
    (parseHighUnaryOp? opType).isSome ∨
    isVerifiedPassthroughOp opType = true →
    opType ∈ verifiedOnnxOpsWave2.toList) ∧
  (∀ opType ∈ verifiedOnnxOpsWave2.toList,
    ((if (parseParamUnaryCoreOp? opType).isSome then 1 else 0) +
     (if (parseCompositeUnaryCoreOp? opType).isSome then 1 else 0) +
     (if (parseHighUnaryOp? opType).isSome then 1 else 0) +
     (if isVerifiedPassthroughOp opType then 1 else 0)) = 1 ∧
    VerifiedOpWave2Proof opType)

/-- 8. Unconditional (zero `GeneralLutOpsReady` / zero `Float` opaque assumption) tensor-level
       non-vacuity across all 4 Wave 2 families on concrete `TensorVal UInt16` inputs:
       - Param unary CoreOp (`Clip(0, 6)` = `relu6`);
       - Composite multi-node CoreOp (`Shrink` 8-node `bias=0` and 11-node `bias=0.25` DAGs);
       - HighOp unary (`Pow .square` and `Pow .identity`, both HighIR and decomposed CoreIR);
       - Passthrough (`Identity` / `Dropout` 0-node CoreIR graph). -/
def S_wave2_nonvacuous : Prop :=
  let env1 := Env.set Env.empty 0 (nonvacuousFp16TensorVal 0x3c00)
  let env2 := Env.set Env.empty 0 (nonvacuousFp16TensorVal 0x4000)
  (evalCoreFp16Outputs
    (mkWave2CoreGraph .h17 #[{ suffix := "", op := .lut (.lut .relu6), inputRefs := #[0] }]
      nonvacuousFp16TensorTy) env1).isSome = true ∧
  (evalCoreFp16Outputs
    (mkWave2CoreGraph .h17 (shrinkCoreTemplates 0x3800 0xb800 0x0000)
      nonvacuousFp16TensorTy) env2).isSome = true ∧
  (evalCoreFp16Outputs
    (mkWave2CoreGraph .h17 (shrinkCoreTemplates 0x3800 0xb800 0x3400)
      nonvacuousFp16TensorTy) env2).isSome = true ∧
  (evalGraphOutputs wave2HighFp16Sem
    (mkSingleHighUnaryGraph .h17 (.pow .square) nonvacuousFp16TensorTy) env2).isSome = true ∧
  (evalGraphOutputs wave2HighFp16Sem
    (mkSingleHighUnaryGraph .h17 (.pow .identity) nonvacuousFp16TensorTy) env2).isSome = true ∧
  (evalCoreFp16Outputs
    (mkWave2CoreGraph .h17 #[{ suffix := "", op := .elemBinary .mul, inputRefs := #[0, 0] }]
      nonvacuousFp16TensorTy) env2).isSome = true ∧
  (evalCoreFp16Outputs
    (mkWave2CoreGraph .h17 #[] nonvacuousFp16TensorTy) env1).isSome = true

end Vane.Spec
