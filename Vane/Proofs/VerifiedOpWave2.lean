module

public import Vane.Spec.FrozenVerifiedOpWave2
import Vane.Proofs.CoreToHwx.Common

public section

/-!
# Machine-Checked Bit-Exact FP16 Soundness of Proof-Gated ONNX Lowering — Wave 2 (`VerifiedOpWave2`)

Proves all 8 frozen Wave 2 specifications from `Vane/Spec/FrozenVerifiedOpWave2.lean`, typed
directly `: Vane.Spec.S_...`:
1. `wave2_paramUnaryCore_sound : Vane.Spec.S_wave2_paramUnaryCore_sound` (`Elu`, `LeakyRelu`, `HardSigmoid`, `Clip`);
2. `wave2_compositeUnaryCore_sound : Vane.Spec.S_wave2_compositeUnaryCore_sound` (`HardSwish`, `Mish`, `Selu`, `Celu`, `Softsign`, `Shrink`);
3. `wave2_highUnary_sound : Vane.Spec.S_wave2_highUnary_sound` (`Gelu`, `Pow`, both HighIR and decomposed CoreIR);
4. `wave2_passthrough_sound : Vane.Spec.S_wave2_passthrough_sound` (`Identity`, `Dropout` inference mode + fail-closed `training_mode = true`);
5. `verifiedOnnxOpsWave2_nodup : Vane.Spec.S_verifiedOnnxOpsWave2_nodup`;
6. `verifiedOnnxOpsWave2_disjoint_wave1 : Vane.Spec.S_verifiedOnnxOpsWave2_disjoint_wave1`;
7. `verifiedOnnxOpsWave2_complete : Vane.Spec.S_verifiedOnnxOpsWave2_complete`;
8. `wave2_nonvacuous : Vane.Spec.S_wave2_nonvacuous` (unconditional concrete tensor-level non-vacuity across all 4 families, zero `Float` / zero opaque assumptions).

Also provides explicit named per-op soundness witnesses `verifiedOpWave2Proof_<Op>` for every op
in `verifiedOnnxOpsWave2` (enforced 1-to-1 by `lean-guard legacy-ratchet`).
-/

namespace Vane.Proofs

open Vane.Float16
open Vane.Pe
open Vane.Lut
open Vane.TaskStream
open Vane.IR
open Vane.Spec
open Vane.Spec.Machine
open Vane.Frontend.Onnx
open Vane.Frontend.VerifiedOp
open Vane.Frontend.VerifiedOpWave2

-- ============================================================================
-- 1. Core Helper Lemmas (Same-Shape CoreIR Unary / Binary Evaluation & Validation)
-- ============================================================================

private theorem dtype_eq_fp16_of_not_bne {d : DType} (h : (d != .fp16) = false) : d = .fp16 := by
  cases d <;> first | rfl | cases h

private theorem dtype_bne_fp16_false {d : DType} (h : d = .fp16) : (d != .fp16) = false := by
  subst h; rfl

private theorem validateFiniteFp16ScalarWave2_ok {v : Float} {label : String} {h : UInt16}
    (hok : validateFiniteFp16ScalarWave2 v label = .ok h) :
    h = floatToF16CanonicalZero v := by
  unfold validateFiniteFp16ScalarWave2 at hok
  dsimp only at hok
  split at hok
  · cases hok
  · split at hok
    · cases hok
    · cases hok; rfl

private theorem evalFp16UnaryTensorWith_unpack {fn : UInt16 → UInt16}
    {x y : TensorVal UInt16} {outTy : TensorType}
    (h : evalFp16UnaryTensorWith fn x outTy = some y) :
    outTy.dtype = .fp16 ∧
    ∃ (outD : TensorDims) (hOut : logicalToDims? outTy.shape.toList = some outD)
      (hsh : x.shape = outTy.shape.toList),
      y = tensorToTensorValLogical outTy.shape.toList outD hOut
        (fun ch r col => fn (tensorValToTensorLogical outD x (hsh ▸ hOut) ch r col)) := by
  unfold evalFp16UnaryTensorWith at h
  cases hdt : (outTy.dtype != .fp16) with
  | true => simp [hdt] at h
  | false =>
    simp only [hdt, Bool.false_eq_true, ↓reduceIte] at h
    have hdtEq : outTy.dtype = .fp16 := dtype_eq_fp16_of_not_bne hdt
    split at h
    · cases h
    · rename_i outD hOut
      split at h
      · rename_i hsh
        cases h
        exact ⟨hdtEq, outD, hOut, hsh, rfl⟩
      · cases h

private theorem coreFp16Sem_evalLut_eq (spec : NeActSpec) (x : TensorVal UInt16)
    (outTy : TensorType) :
    coreFp16Sem.evalOp (.lut spec) [x] [outTy] =
      (match (extractNeActOp? spec).map NeActOpDesc.eval with
       | none => none
       | some fn => evalFp16UnaryTensorWith fn x outTy).map (fun r => [r]) := by
  simp only [coreFp16Sem, mkCoreSemantics, coreFp16EvalCompute, evalFp16UnaryTensorWith]
  cases hAct : extractNeActOp? spec with
  | none =>
    simp only [Option.map_none]
    by_cases hdt : (outTy.dtype != .fp16) = true
    · simp [hdt]
    · simp [hdt]
  | some actOp =>
    simp only [Option.map_some]
    by_cases hdt : (outTy.dtype != .fp16) = true
    · simp [hdt]
    · simp only [hdt, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i actOp' outD hAct' hOut
        cases hAct'
        by_cases hsh : x.shape = outTy.shape.toList
        · simp only [hsh, ↓reduceDIte]
          split
          · rename_i hOut'; rw [hOut] at hOut'; cases hOut'
          · rename_i outD' hOut'; rw [hOut] at hOut'; cases hOut'; rfl
        · simp only [hsh, ↓reduceDIte]
          split
          · rfl
          · rename_i outD' hOut'; rw [hOut] at hOut'; cases hOut'; rfl
      · rename_i hNone
        split
        · rfl
        · rename_i outD hOut
          exact absurd hOut (hNone actOp outD rfl)

private theorem alignToLogical_self {sh : List Nat} {d : TensorDims}
    (h : logicalToDims? sh = some d) :
    alignToLogical? sh sh = some d := by
  unfold logicalToDims? at h
  unfold alignToLogical?
  split at h
  · rename_i c hh w
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hall : ([1, c, hh, w].all (· > 0)) = true := by
        simp [hc.1.1, hc.1.2, hc.2]
      simp [hall, hc.1.1, hc.1.2, hc.2]
    · cases h
  · rename_i hh m k
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hall : ([hh, m, k].all (· > 0)) = true := by
        simp [hc.1.1, hc.1.2, hc.2]
      simp [hall, hc.1.1, hc.1.2, hc.2]
    · cases h
  · rename_i c
    split at h
    · rename_i hc
      cases h
      have hall : ([1, c].all (· > 0)) = true := by
        simp [hc]
      simp [hall, hc]
    · cases h
  · cases h

private theorem bcastDims_self (d : TensorDims) : bcastDims d d = d := by
  unfold bcastDims
  cases d
  simp

private theorem bcastValid_self {d : TensorDims} (hp : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w) :
    BcastValid d d :=
  ⟨hp.1, hp.2.1, hp.2.2, Or.inr rfl, Or.inr rfl, Or.inr rfl⟩

private theorem bcastIdx_self {n : Nat} (i : Fin n) : Machine.bcastIdx n i.val = i.val := by
  unfold Machine.bcastIdx
  split
  · rename_i h1
    have hn : n = 1 := by simpa using h1
    have hi := i.isLt
    omega
  · rfl

private theorem tensor_bget_self {d : TensorDims} (t : Tensor UInt16 d) (hb : BcastValid d d)
    (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    t.bget hb ch r col = t ch r col := by
  unfold Tensor.bget
  congr 1
  · exact Fin.ext (bcastIdx_self ch)
  · exact Fin.ext (bcastIdx_self r)
  · exact Fin.ext (bcastIdx_self col)

private theorem tensorValToTensorAligned_eq_logical {outSh : List Nat} {d : TensorDims}
    {x : TensorVal UInt16} (hOut : logicalToDims? outSh = some d) (hx : x.shape = outSh)
    (hProd : shapeProd x.shape = d.c * (d.h * d.w)) :
    tensorValToTensorAligned d x hProd = tensorValToTensorLogical d x (hx ▸ hOut) := by
  funext ch r col
  rfl

private theorem evalCoreUnary_dag_sameShape {uop : ElemUnaryOp} {dagOp : DagNodeOp}
    {x : TensorVal UInt16} {outTy : TensorType} {outD : TensorDims}
    (hDag : coreUnaryToDagOp? uop = some dagOp)
    (hdt : outTy.dtype = .fp16)
    (hOut : logicalToDims? outTy.shape.toList = some outD)
    (hsh : x.shape = outTy.shape.toList) :
    coreFp16Sem.evalOp (.elemUnary uop) [x] [outTy] =
      some [tensorToTensorValLogical outTy.shape.toList outD hOut
        (fun ch r col => evalDagUnaryOp dagOp (tensorValToTensorLogical outD x (hsh ▸ hOut) ch r col))] := by
  have hdtF := dtype_bne_fp16_false hdt
  simp only [coreFp16Sem, mkCoreSemantics, coreFp16EvalCompute, evalCoreUnaryVal,
    hdtF, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i hOut'; rw [hOut] at hOut'; cases hOut'
  · rename_i outD' hOut'
    rw [hOut] at hOut'; cases hOut'
    simp only [hsh, ↓reduceDIte, hDag]

private theorem evalCoreUnary_softplus_sameShape {x : TensorVal UInt16} {outTy : TensorType}
    {outD : TensorDims} {expAct log2Act : NeActOpDesc}
    (hExp : extractNeActOp? (.lut .exp) = some expAct)
    (hLog2 : extractNeActOp? (.lut .log2) = some log2Act)
    (hdt : outTy.dtype = .fp16)
    (hOut : logicalToDims? outTy.shape.toList = some outD)
    (hsh : x.shape = outTy.shape.toList) :
    coreFp16Sem.evalOp (.elemUnary .softplus) [x] [outTy] =
      some [tensorToTensorValLogical outTy.shape.toList outD hOut (fun ch r col =>
        evalDagUnaryOp (.peChain none none (some f16Ln2))
          (log2Act.eval
            (evalDagUnaryOp (.peChain none (some f16PosOne) none)
              (expAct.eval (tensorValToTensorLogical outD x (hsh ▸ hOut) ch r col)))))] := by
  have hdtF := dtype_bne_fp16_false hdt
  simp only [coreFp16Sem, mkCoreSemantics, coreFp16EvalCompute, evalCoreUnaryVal,
    hdtF, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i hOut'; rw [hOut] at hOut'; cases hOut'
  · rename_i outD' hOut'
    rw [hOut] at hOut'; cases hOut'
    simp only [hsh, ↓reduceDIte, coreUnaryToDagOp?, hExp, hLog2, evalDagUnaryOp]

private theorem evalCoreLut_sameShape {spec : NeActSpec} {actOp : NeActOpDesc}
    {x : TensorVal UInt16} {outTy : TensorType} {outD : TensorDims}
    (hAct : extractNeActOp? spec = some actOp)
    (hdt : outTy.dtype = .fp16)
    (hOut : logicalToDims? outTy.shape.toList = some outD)
    (hsh : x.shape = outTy.shape.toList) :
    coreFp16Sem.evalOp (.lut spec) [x] [outTy] =
      some [tensorToTensorValLogical outTy.shape.toList outD hOut
        (fun ch r col => actOp.eval (tensorValToTensorLogical outD x (hsh ▸ hOut) ch r col))] := by
  have hdtF := dtype_bne_fp16_false hdt
  simp only [coreFp16Sem, mkCoreSemantics, coreFp16EvalCompute,
    hdtF, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i actOp' outD' hAct' hOut'
    rw [hAct] at hAct'; cases hAct'
    rw [hOut] at hOut'; cases hOut'
    simp only [hsh, ↓reduceDIte]
  · rename_i hNone
    exact absurd hOut (hNone actOp outD hAct)

private theorem evalCoreBinary_pe_sameShape {bop : ElemBinaryOp} {peBin : PeBinOp}
    {x1 x2 : TensorVal UInt16} {outTy : TensorType} {outD : TensorDims}
    (hPe : coreBinaryToPeBinOp? bop = some peBin)
    (hdt : outTy.dtype = .fp16)
    (hOut : logicalToDims? outTy.shape.toList = some outD)
    (hx1 : x1.shape = outTy.shape.toList)
    (hx2 : x2.shape = outTy.shape.toList) :
    coreFp16Sem.evalOp (.elemBinary bop) [x1, x2] [outTy] =
      some [tensorToTensorValLogical outTy.shape.toList outD hOut (fun ch r col =>
        peF16Binary (peBinOpToMachine peBin)
          (tensorValToTensorLogical outD x1 (hx1 ▸ hOut) ch r col)
          (tensorValToTensorLogical outD x2 (hx2 ▸ hOut) ch r col))] := by
  have hdtF := dtype_bne_fp16_false hdt
  have hAl1 : alignToLogical? x1.shape outTy.shape.toList = some outD := by
    rw [hx1]; exact alignToLogical_self hOut
  have hAl2 : alignToLogical? x2.shape outTy.shape.toList = some outD := by
    rw [hx2]; exact alignToLogical_self hOut
  have hProd1 : shapeProd x1.shape = outD.c * (outD.h * outD.w) := by
    rw [hx1]; exact shapeProd_of_logicalToDims hOut
  have hProd2 : shapeProd x2.shape = outD.c * (outD.h * outD.w) := by
    rw [hx2]; exact shapeProd_of_logicalToDims hOut
  have hBcast : outD = bcastDims outD outD := (bcastDims_self outD).symm
  have hBv : BcastValid outD outD := bcastValid_self (logicalToDims_pos hOut)
  have hCond : shapeProd x1.shape = outD.c * (outD.h * outD.w) ∧
      shapeProd x2.shape = outD.c * (outD.h * outD.w) ∧
      outD = bcastDims outD outD := ⟨hProd1, hProd2, hBcast⟩
  have hBvPair : BcastValid outD outD ∧ BcastValid outD outD := ⟨hBv, hBv⟩
  have hLen : (max x1.shape.length x2.shape.length != outTy.shape.toList.length) = false := by
    rw [hx1, hx2, Nat.max_self]; exact bne_self_eq_false _
  simp only [coreFp16Sem, mkCoreSemantics, coreFp16EvalCompute, evalCoreBinaryVal,
    hdtF, Bool.false_eq_true, ↓reduceIte, hLen]
  split
  · rename_i hOut'; rw [hOut] at hOut'; cases hOut'
  · rename_i outD' hOut'
    rw [hOut] at hOut'; cases hOut'
    simp only [hAl1, hAl2]
    rw [dite_eq_left hCond, dite_eq_left hBvPair]
    simp only [hPe]
    congr 3
    funext ch r col
    rw [tensor_bget_self, tensor_bget_self,
      tensorValToTensorAligned_eq_logical hOut hx1 hProd1,
      tensorValToTensorAligned_eq_logical hOut hx2 hProd2]

private theorem evalCoreBinary_div_sameShape {invAct : NeActOpDesc}
    {x1 x2 : TensorVal UInt16} {outTy : TensorType} {outD : TensorDims}
    (hInv : extractNeActOp? (.lut .inverse) = some invAct)
    (hdt : outTy.dtype = .fp16)
    (hOut : logicalToDims? outTy.shape.toList = some outD)
    (hx1 : x1.shape = outTy.shape.toList)
    (hx2 : x2.shape = outTy.shape.toList) :
    coreFp16Sem.evalOp (.elemBinary .div) [x1, x2] [outTy] =
      some [tensorToTensorValLogical outTy.shape.toList outD hOut (fun ch r col =>
        peF16Binary .mul
          (tensorValToTensorLogical outD x1 (hx1 ▸ hOut) ch r col)
          (invAct.eval (tensorValToTensorLogical outD x2 (hx2 ▸ hOut) ch r col)))] := by
  have hdtF := dtype_bne_fp16_false hdt
  have hAl1 : alignToLogical? x1.shape outTy.shape.toList = some outD := by
    rw [hx1]; exact alignToLogical_self hOut
  have hAl2 : alignToLogical? x2.shape outTy.shape.toList = some outD := by
    rw [hx2]; exact alignToLogical_self hOut
  have hProd1 : shapeProd x1.shape = outD.c * (outD.h * outD.w) := by
    rw [hx1]; exact shapeProd_of_logicalToDims hOut
  have hProd2 : shapeProd x2.shape = outD.c * (outD.h * outD.w) := by
    rw [hx2]; exact shapeProd_of_logicalToDims hOut
  have hBcast : outD = bcastDims outD outD := (bcastDims_self outD).symm
  have hBv : BcastValid outD outD := bcastValid_self (logicalToDims_pos hOut)
  have hCond : shapeProd x1.shape = outD.c * (outD.h * outD.w) ∧
      shapeProd x2.shape = outD.c * (outD.h * outD.w) ∧
      outD = bcastDims outD outD := ⟨hProd1, hProd2, hBcast⟩
  have hBvPair : BcastValid outD outD ∧ BcastValid outD outD := ⟨hBv, hBv⟩
  have hLen : (max x1.shape.length x2.shape.length != outTy.shape.toList.length) = false := by
    rw [hx1, hx2, Nat.max_self]; exact bne_self_eq_false _
  simp only [coreFp16Sem, mkCoreSemantics, coreFp16EvalCompute, evalCoreBinaryVal,
    hdtF, Bool.false_eq_true, ↓reduceIte, hLen]
  split
  · rename_i hOut'; rw [hOut] at hOut'; cases hOut'
  · rename_i outD' hOut'
    rw [hOut] at hOut'; cases hOut'
    simp only [hAl1, hAl2]
    rw [dite_eq_left hCond, dite_eq_left hBvPair]
    simp only [coreBinaryToPeBinOp?, hInv]
    congr 3
    funext ch r col
    rw [tensor_bget_self, tensor_bget_self,
      tensorValToTensorAligned_eq_logical hOut hx1 hProd1,
      tensorValToTensorAligned_eq_logical hOut hx2 hProd2]

private theorem mkLogical_shape (outSh : List Nat) (outD : TensorDims)
    (hOut : logicalToDims? outSh = some outD) (t : Tensor UInt16 outD) :
    (tensorToTensorValLogical outSh outD hOut t).shape = outSh := rfl

-- Helper to cleanly step one node in `evalNodes` during multi-node composite proofs.
private theorem evalNodes_cons_step {Op α : Type} {sem : OpSemantics Op α}
    {env : Env α} {nd : IRNode Op} {rest : List (IRNode Op)} {outV : TensorVal α}
    {inVals : List (TensorVal α)} {outId : ValueId} {outTy : TensorType}
    (hOut : nd.outputs = #[(outId, outTy)])
    (hLookup : lookupAll env nd.inputs.toList = some inVals)
    (hEval : sem.evalOp nd.op inVals [outTy] = some [outV])
    (hSh : outV.shape = outTy.shape.toList) :
    evalNodes sem env (nd :: rest) = evalNodes sem (Env.set env outId outV) rest := by
  simp only [evalNodes, evalNode, hLookup, hOut, List.map, hEval, shapesMatch,
    hSh, beq_self_eq_true, Bool.and_true, ↓reduceIte, bindOutputs]

private theorem env_set_self {α : Type} (env : Env α) (k : ValueId) (v : TensorVal α) :
    Env.set env k v k = some v := by
  simp [Env.set]

private theorem env_set_ne {α : Type} (env : Env α) {k j : ValueId} (v : TensorVal α)
    (hne : j ≠ k) : Env.set env k v j = env j := by
  simp [Env.set, hne]

-- ============================================================================
-- 2. Frozen Spec 1: Parameterized 1-Node CoreOp Activations
-- ============================================================================

private theorem evalSingleCoreGraph_of_evalOp {target : Target} {cop : CoreOp}
    {x y : TensorVal UInt16} {outTy : TensorType} {env : Env UInt16}
    (hxSh : x.shape = outTy.shape.toList) (hySh : y.shape = outTy.shape.toList)
    (hEnv : env 0 = some x)
    (hSem : coreFp16Sem.evalOp cop [x] [outTy] = some [y]) :
    evalCoreFp16Outputs
      (mkWave2CoreGraph target #[{ suffix := "", op := cop, inputRefs := #[0] }] outTy) env =
      some [y] := by
  apply evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs
  simp only [evalGraphOutputs, evalGraph, mkWave2CoreGraph, Array.toList_ofFn,
    List.size_toArray, List.length_cons, List.length_nil, List.ofFn_succ, List.ofFn_zero,
    inputShapesMatch, hEnv, hxSh, beq_self_eq_true, Bool.and_true, ↓reduceIte]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv]) hSem hySh]
  simp [evalNodes, lookupAll, Env.set]

/-- Frozen Spec 1: Soundness of Wave 2 parameterized 1-node `CoreOp` activations
    (`Elu`, `LeakyRelu`, `HardSigmoid`, `Clip`). -/
theorem wave2_paramUnaryCore_sound : Vane.Spec.S_wave2_paramUnaryCore_sound := by
  intro opType attrs optMin? optMax? cop x outTy hLow
  unfold lowerVerifiedParamUnaryCoreOp? at hLow
  have hCoreEq :
      coreFp16Sem.evalOp cop [x] [outTy] =
        (evalWave2ParamUnaryFp16 opType attrs optMin? optMax? x outTy).map (fun r => [r]) := by
    cases hp : parseParamUnaryCoreOp? opType with
    | none => rw [hp] at hLow; cases hLow
    | some kind =>
      rw [hp] at hLow
      unfold evalWave2ParamUnaryFp16 evalWave2ParamUnaryScalarFp16?
      rw [hp]
      cases kind with
      | elu =>
        dsimp only [bind, Except.bind, pure, Except.pure] at hLow
        cases hv : validateFiniteFp16ScalarWave2 (attrFloatWave2 attrs "alpha" 1.0) "" with
        | error e => rw [hv] at hLow; cases hLow
        | ok _ =>
          rw [hv] at hLow; cases hLow
          exact coreFp16Sem_evalLut_eq _ x outTy
      | leakyRelu =>
        dsimp only [bind, Except.bind, pure, Except.pure] at hLow
        cases hv : validateFiniteFp16ScalarWave2 (attrFloatWave2 attrs "alpha" 0.01) "" with
        | error e => rw [hv] at hLow; cases hLow
        | ok _ =>
          rw [hv] at hLow; cases hLow
          exact coreFp16Sem_evalLut_eq _ x outTy
      | hardSigmoid =>
        dsimp only [bind, Except.bind, pure, Except.pure] at hLow
        split at hLow
        · cases hLow
        · cases hv1 : validateFiniteFp16ScalarWave2 (attrFloatWave2 attrs "alpha" 0.2) "" with
          | error e => rw [hv1] at hLow; cases hLow
          | ok _ =>
            rw [hv1] at hLow; dsimp only at hLow
            cases hv2 : validateFiniteFp16ScalarWave2 (attrFloatWave2 attrs "beta" 0.5) "" with
            | error e => rw [hv2] at hLow; cases hLow
            | ok _ =>
              rw [hv2] at hLow; dsimp only at hLow
              cases hv3 : validateFiniteFp16ScalarWave2 (attrFloatWave2 attrs "alpha" 0.2 / 0.2) "" with
              | error e => rw [hv3] at hLow; cases hLow
              | ok preBits =>
                rw [hv3] at hLow; dsimp only at hLow
                split at hLow
                · cases hLow
                · cases hLow
                  exact coreFp16Sem_evalLut_eq _ x outTy
      | clip =>
        dsimp only [bind, Except.bind, pure, Except.pure] at hLow
        cases hlo : optMin? <|> attrFloatWave2? attrs "min" with
        | none => rw [hlo] at hLow; cases hLow
        | some lo =>
          rw [hlo] at hLow; dsimp only at hLow
          cases hhi : optMax? <|> attrFloatWave2? attrs "max" with
          | none => rw [hhi] at hLow; cases hLow
          | some hi =>
            rw [hhi] at hLow; dsimp only at hLow
            cases hv1 : validateFiniteFp16ScalarWave2 lo "" with
            | error e => rw [hv1] at hLow; cases hLow
            | ok _ =>
              rw [hv1] at hLow; dsimp only at hLow
              cases hv2 : validateFiniteFp16ScalarWave2 hi "" with
              | error e => rw [hv2] at hLow; cases hLow
              | ok _ =>
                rw [hv2] at hLow; dsimp only at hLow
                split at hLow
                · cases hLow
                · cases hLow
                  exact coreFp16Sem_evalLut_eq _ x outTy
  refine ⟨hCoreEq, fun target y env hEval hEnv => ?_⟩
  have hSem : coreFp16Sem.evalOp cop [x] [outTy] = some [y] := by
    rw [hCoreEq, hEval]; rfl
  unfold evalWave2ParamUnaryFp16 at hEval
  cases hSc : evalWave2ParamUnaryScalarFp16? opType attrs optMin? optMax? with
  | none => rw [hSc] at hEval; cases hEval
  | some fn =>
    rw [hSc] at hEval
    obtain ⟨_, _, _, hxSh, hyEq⟩ := evalFp16UnaryTensorWith_unpack hEval
    exact evalSingleCoreGraph_of_evalOp hxSh (hyEq ▸ rfl) hEnv hSem

-- ============================================================================
-- 3. Frozen Spec 2: Composite Multi-Node CoreOp Activations
-- ============================================================================

private theorem evalComposite_hardSwish {target : Target} {x y : TensorVal UInt16}
    {outTy : TensorType} {env : Env UInt16} {hsAct : NeActOpDesc}
    (hHs : extractNeActOp? (.lut (.hardSigmoid (1.0 / 6.0) 0.5)) = some hsAct)
    (hEval : evalFp16UnaryTensorWith (fun u => peF16Binary .mul u (hsAct.eval u)) x outTy = some y)
    (hEnv : env 0 = some x) :
    evalCoreFp16Outputs (mkWave2CoreGraph target #[
      { suffix := "hsig", op := .lut (.lut (.hardSigmoid (1.0 / 6.0) 0.5)), inputRefs := #[0] },
      { suffix := "",     op := .elemBinary .mul, inputRefs := #[0, 1] }
    ] outTy) env = some [y] := by
  obtain ⟨hdt, outD, hOut, hxSh, rfl⟩ := evalFp16UnaryTensorWith_unpack hEval
  apply evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs
  let tx := tensorValToTensorLogical outD x (hxSh ▸ hOut)
  let t1 : Tensor UInt16 outD := fun ch r col => hsAct.eval (tx ch r col)
  let y1 := tensorToTensorValLogical outTy.shape.toList outD hOut t1
  have hStep0 : coreFp16Sem.evalOp (.lut (.lut (.hardSigmoid (1.0 / 6.0) 0.5))) [x] [outTy] = some [y1] :=
    evalCoreLut_sameShape hHs hdt hOut hxSh
  have hStep1 : coreFp16Sem.evalOp (.elemBinary .mul) [x, y1] [outTy] =
      some [tensorToTensorValLogical outTy.shape.toList outD hOut
        (fun ch r col => peF16Binary .mul (tx ch r col) (t1 ch r col))] := by
    have h := evalCoreBinary_pe_sameShape (bop := .mul) (peBin := .mul) rfl hdt hOut hxSh
      (mkLogical_shape _ _ hOut t1)
    simpa only [y1, tensorValToTensorLogical_tensorToTensorValLogical, peBinOpToMachine] using h
  simp only [evalGraphOutputs, evalGraph, mkWave2CoreGraph, Array.toList_ofFn,
    List.size_toArray, List.length_cons, List.length_nil, List.ofFn_succ, List.ofFn_zero,
    inputShapesMatch, hEnv, hxSh, beq_self_eq_true, Bool.and_true, ↓reduceIte]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv]) hStep0 rfl]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set, hEnv]) hStep1 rfl]
  simp only [evalNodes, lookupAll, Env.set]; rfl

private theorem evalComposite_mish {target : Target} {x y : TensorVal UInt16}
    {outTy : TensorType} {env : Env UInt16} {expAct log2Act tanhAct : NeActOpDesc}
    (hExp : extractNeActOp? (.lut .exp) = some expAct)
    (hLog2 : extractNeActOp? (.lut .log2) = some log2Act)
    (hTanh : extractNeActOp? (.lut .tanh) = some tanhAct)
    (hEval : evalFp16UnaryTensorWith (fun u =>
      let sp := evalDagUnaryOp (.peChain none none (some f16Ln2))
        (log2Act.eval (evalDagUnaryOp (.peChain none (some f16PosOne) none) (expAct.eval u)))
      peF16Binary .mul u (tanhAct.eval sp)) x outTy = some y)
    (hEnv : env 0 = some x) :
    evalCoreFp16Outputs (mkWave2CoreGraph target #[
      { suffix := "sp",   op := .elemUnary .softplus, inputRefs := #[0] },
      { suffix := "tanh", op := .lut (.lut .tanh), inputRefs := #[1] },
      { suffix := "",     op := .elemBinary .mul, inputRefs := #[0, 2] }
    ] outTy) env = some [y] := by
  obtain ⟨hdt, outD, hOut, hxSh, rfl⟩ := evalFp16UnaryTensorWith_unpack hEval
  apply evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs
  let tx := tensorValToTensorLogical outD x (hxSh ▸ hOut)
  let t1 : Tensor UInt16 outD := fun ch r col =>
    evalDagUnaryOp (.peChain none none (some f16Ln2))
      (log2Act.eval (evalDagUnaryOp (.peChain none (some f16PosOne) none) (expAct.eval (tx ch r col))))
  let y1 := tensorToTensorValLogical outTy.shape.toList outD hOut t1
  let t2 : Tensor UInt16 outD := fun ch r col => tanhAct.eval (t1 ch r col)
  let y2 := tensorToTensorValLogical outTy.shape.toList outD hOut t2
  have hStep0 : coreFp16Sem.evalOp (.elemUnary .softplus) [x] [outTy] = some [y1] :=
    evalCoreUnary_softplus_sameShape hExp hLog2 hdt hOut hxSh
  have hStep1 : coreFp16Sem.evalOp (.lut (.lut .tanh)) [y1] [outTy] = some [y2] := by
    have h := evalCoreLut_sameShape hTanh hdt hOut (mkLogical_shape _ _ hOut t1)
    simpa only [y1, tensorValToTensorLogical_tensorToTensorValLogical] using h
  have hStep2 : coreFp16Sem.evalOp (.elemBinary .mul) [x, y2] [outTy] =
      some [tensorToTensorValLogical outTy.shape.toList outD hOut
        (fun ch r col => peF16Binary .mul (tx ch r col) (t2 ch r col))] := by
    have h := evalCoreBinary_pe_sameShape (bop := .mul) (peBin := .mul) rfl hdt hOut hxSh
      (mkLogical_shape _ _ hOut t2)
    simpa only [y2, tensorValToTensorLogical_tensorToTensorValLogical, peBinOpToMachine] using h
  simp only [evalGraphOutputs, evalGraph, mkWave2CoreGraph, Array.toList_ofFn,
    List.size_toArray, List.length_cons, List.length_nil, List.ofFn_succ, List.ofFn_zero,
    inputShapesMatch, hEnv, hxSh, beq_self_eq_true, Bool.and_true, ↓reduceIte]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv]) hStep0 rfl]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hStep1 rfl]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set, hEnv]) hStep2 rfl]
  simp only [evalNodes, lookupAll, Env.set]; rfl

private theorem evalComposite_selu2 {target : Target} {alpha : Float} {gammaBits : UInt16}
    {x y : TensorVal UInt16} {outTy : TensorType} {env : Env UInt16} {eluAct : NeActOpDesc}
    (hElu : extractNeActOp? (.lut (.elu alpha)) = some eluAct)
    (hEval : evalFp16UnaryTensorWith
      (fun u => evalDagUnaryOp (.peChain none none (some gammaBits)) (eluAct.eval u)) x outTy = some y)
    (hEnv : env 0 = some x) :
    evalCoreFp16Outputs (mkWave2CoreGraph target #[
      { suffix := "elu", op := .lut (.lut (.elu alpha)), inputRefs := #[0] },
      { suffix := "",    op := .elemUnary (.scalarMul gammaBits), inputRefs := #[1] }
    ] outTy) env = some [y] := by
  obtain ⟨hdt, outD, hOut, hxSh, rfl⟩ := evalFp16UnaryTensorWith_unpack hEval
  apply evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs
  let tx := tensorValToTensorLogical outD x (hxSh ▸ hOut)
  let t1 : Tensor UInt16 outD := fun ch r col => eluAct.eval (tx ch r col)
  let y1 := tensorToTensorValLogical outTy.shape.toList outD hOut t1
  have hStep0 : coreFp16Sem.evalOp (.lut (.lut (.elu alpha))) [x] [outTy] = some [y1] :=
    evalCoreLut_sameShape hElu hdt hOut hxSh
  have hStep1 : coreFp16Sem.evalOp (.elemUnary (.scalarMul gammaBits)) [y1] [outTy] =
      some [tensorToTensorValLogical outTy.shape.toList outD hOut
        (fun ch r col => evalDagUnaryOp (.peChain none none (some gammaBits)) (t1 ch r col))] := by
    have h := evalCoreUnary_dag_sameShape (uop := .scalarMul gammaBits) rfl hdt hOut
      (mkLogical_shape _ _ hOut t1)
    simpa only [y1, tensorValToTensorLogical_tensorToTensorValLogical] using h
  simp only [evalGraphOutputs, evalGraph, mkWave2CoreGraph, Array.toList_ofFn,
    List.size_toArray, List.length_cons, List.length_nil, List.ofFn_succ, List.ofFn_zero,
    inputShapesMatch, hEnv, hxSh, beq_self_eq_true, Bool.and_true, ↓reduceIte]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv]) hStep0 rfl]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hStep1 rfl]
  simp only [evalNodes, lookupAll, Env.set]; rfl

private theorem evalComposite_celu5 {target : Target} {alpha : Float} {invAlphaBits : UInt16}
    {x y : TensorVal UInt16} {outTy : TensorType} {env : Env UInt16}
    {cmAct eluAct : NeActOpDesc}
    (hCm : extractNeActOp? (.lut (.clampMin 0.0)) = some cmAct)
    (hElu : extractNeActOp? (.lut (.elu alpha)) = some eluAct)
    (hEval : evalFp16UnaryTensorWith (fun u =>
      let pos := neRelu u
      let neg := cmAct.eval u
      let sc := evalDagUnaryOp (.peChain none none (some invAlphaBits)) neg
      peF16Binary .add pos (eluAct.eval sc)) x outTy = some y)
    (hEnv : env 0 = some x) :
    evalCoreFp16Outputs (mkWave2CoreGraph target #[
      { suffix := "pos",  op := .lut .relu, inputRefs := #[0] },
      { suffix := "neg",  op := .lut (.lut (.clampMin 0.0)), inputRefs := #[0] },
      { suffix := "diva", op := .elemUnary (.scalarMul invAlphaBits), inputRefs := #[2] },
      { suffix := "elu",  op := .lut (.lut (.elu alpha)), inputRefs := #[3] },
      { suffix := "",     op := .elemBinary .add, inputRefs := #[1, 4] }
    ] outTy) env = some [y] := by
  obtain ⟨hdt, outD, hOut, hxSh, rfl⟩ := evalFp16UnaryTensorWith_unpack hEval
  apply evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs
  let tx := tensorValToTensorLogical outD x (hxSh ▸ hOut)
  let t1 : Tensor UInt16 outD := fun ch r col => neRelu (tx ch r col)
  let y1 := tensorToTensorValLogical outTy.shape.toList outD hOut t1
  let t2 : Tensor UInt16 outD := fun ch r col => cmAct.eval (tx ch r col)
  let y2 := tensorToTensorValLogical outTy.shape.toList outD hOut t2
  let t3 : Tensor UInt16 outD := fun ch r col =>
    evalDagUnaryOp (.peChain none none (some invAlphaBits)) (t2 ch r col)
  let y3 := tensorToTensorValLogical outTy.shape.toList outD hOut t3
  let t4 : Tensor UInt16 outD := fun ch r col => eluAct.eval (t3 ch r col)
  let y4 := tensorToTensorValLogical outTy.shape.toList outD hOut t4
  have hStep0 : coreFp16Sem.evalOp (.lut .relu) [x] [outTy] = some [y1] :=
    evalCoreLut_sameShape (spec := .relu) (actOp := .relu) rfl hdt hOut hxSh
  have hStep1 : coreFp16Sem.evalOp (.lut (.lut (.clampMin 0.0))) [x] [outTy] = some [y2] :=
    evalCoreLut_sameShape hCm hdt hOut hxSh
  have hStep2 : coreFp16Sem.evalOp (.elemUnary (.scalarMul invAlphaBits)) [y2] [outTy] = some [y3] := by
    have h := evalCoreUnary_dag_sameShape (uop := .scalarMul invAlphaBits) rfl hdt hOut
      (mkLogical_shape _ _ hOut t2)
    simpa only [y2, tensorValToTensorLogical_tensorToTensorValLogical] using h
  have hStep3 : coreFp16Sem.evalOp (.lut (.lut (.elu alpha))) [y3] [outTy] = some [y4] := by
    have h := evalCoreLut_sameShape hElu hdt hOut (mkLogical_shape _ _ hOut t3)
    simpa only [y3, tensorValToTensorLogical_tensorToTensorValLogical] using h
  have hStep4 : coreFp16Sem.evalOp (.elemBinary .add) [y1, y4] [outTy] =
      some [tensorToTensorValLogical outTy.shape.toList outD hOut
        (fun ch r col => peF16Binary .add (t1 ch r col) (t4 ch r col))] := by
    have h := evalCoreBinary_pe_sameShape (bop := .add) (peBin := .add) rfl hdt hOut
      (mkLogical_shape _ _ hOut t1) (mkLogical_shape _ _ hOut t4)
    simpa only [y1, y4, tensorValToTensorLogical_tensorToTensorValLogical, peBinOpToMachine] using h
  simp only [evalGraphOutputs, evalGraph, mkWave2CoreGraph, Array.toList_ofFn,
    List.size_toArray, List.length_cons, List.length_nil, List.ofFn_succ, List.ofFn_zero,
    Fin.val_zero, Fin.val_succ, inputShapesMatch, hEnv, hxSh, beq_self_eq_true, Bool.and_true, ↓reduceIte]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv]) hStep0 rfl]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set, hEnv]) hStep1 rfl]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hStep2 rfl]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hStep3 rfl]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hStep4 rfl]
  simp only [evalNodes, lookupAll, Env.set]; rfl

private theorem evalComposite_softsign {target : Target} {x y : TensorVal UInt16}
    {outTy : TensorType} {env : Env UInt16} {invAct : NeActOpDesc}
    (hInv : extractNeActOp? (.lut .inverse) = some invAct)
    (hEval : evalFp16UnaryTensorWith (fun u =>
      let den := evalDagUnaryOp (.peChain none (some f16PosOne) none) (peF16Unary .abs u)
      peF16Binary .mul u (invAct.eval den)) x outTy = some y)
    (hEnv : env 0 = some x) :
    evalCoreFp16Outputs (mkWave2CoreGraph target #[
      { suffix := "abs", op := .elemUnary .abs, inputRefs := #[0] },
      { suffix := "den", op := .elemUnary (.scalarAdd f16PosOne), inputRefs := #[1] },
      { suffix := "",    op := .elemBinary .div, inputRefs := #[0, 2] }
    ] outTy) env = some [y] := by
  obtain ⟨hdt, outD, hOut, hxSh, rfl⟩ := evalFp16UnaryTensorWith_unpack hEval
  apply evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs
  let tx := tensorValToTensorLogical outD x (hxSh ▸ hOut)
  let t1 : Tensor UInt16 outD := fun ch r col => peF16Unary .abs (tx ch r col)
  let y1 := tensorToTensorValLogical outTy.shape.toList outD hOut t1
  let t2 : Tensor UInt16 outD := fun ch r col =>
    evalDagUnaryOp (.peChain none (some f16PosOne) none) (t1 ch r col)
  let y2 := tensorToTensorValLogical outTy.shape.toList outD hOut t2
  have hStep0 : coreFp16Sem.evalOp (.elemUnary .abs) [x] [outTy] = some [y1] :=
    evalCoreUnary_dag_sameShape (uop := .abs) rfl hdt hOut hxSh
  have hStep1 : coreFp16Sem.evalOp (.elemUnary (.scalarAdd f16PosOne)) [y1] [outTy] = some [y2] := by
    have h := evalCoreUnary_dag_sameShape (uop := .scalarAdd f16PosOne) rfl hdt hOut
      (mkLogical_shape _ _ hOut t1)
    simpa only [y1, tensorValToTensorLogical_tensorToTensorValLogical] using h
  have hStep2 : coreFp16Sem.evalOp (.elemBinary .div) [x, y2] [outTy] =
      some [tensorToTensorValLogical outTy.shape.toList outD hOut
        (fun ch r col => peF16Binary .mul (tx ch r col) (invAct.eval (t2 ch r col)))] := by
    have h := evalCoreBinary_div_sameShape hInv hdt hOut hxSh (mkLogical_shape _ _ hOut t2)
    simpa only [y2, tensorValToTensorLogical_tensorToTensorValLogical] using h
  simp only [evalGraphOutputs, evalGraph, mkWave2CoreGraph, Array.toList_ofFn,
    List.size_toArray, List.length_cons, List.length_nil, List.ofFn_succ, List.ofFn_zero,
    inputShapesMatch, hEnv, hxSh, beq_self_eq_true, Bool.and_true, ↓reduceIte]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv]) hStep0 rfl]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hStep1 rfl]
  rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set, hEnv]) hStep2 rfl]
  simp only [evalNodes, lookupAll, Env.set]; rfl

private theorem evalComposite_shrink {target : Target} {lamBits negLamBits biasBits : UInt16}
    {x y : TensorVal UInt16} {outTy : TensorType} {env : Env UInt16}
    (hEval : evalFp16UnaryTensorWith (fun u =>
      let mPos := neRelu (NeActOpDesc.eval .sign
        (evalDagUnaryOp (.peChain none (some (negF16CanonicalZero lamBits)) none) u))
      let mNeg := neRelu (NeActOpDesc.eval .sign
        (evalDagUnaryOp (.peChain (some f16NegOne) (some negLamBits) none) u))
      let kept := peF16Binary .mul (peF16Binary .add mPos mNeg) u
      if !((biasBits &&& 0x7fff) != 0) then kept
      else
        let shift := evalDagUnaryOp (.peChain none none (some biasBits))
          (peF16Binary .sub mNeg mPos)
        peF16Binary .add kept shift) x outTy = some y)
    (hEnv : env 0 = some x) :
    evalCoreFp16Outputs
      (mkWave2CoreGraph target (shrinkCoreTemplates lamBits negLamBits biasBits) outTy) env =
      some [y] := by
  obtain ⟨hdt, outD, hOut, hxSh, rfl⟩ := evalFp16UnaryTensorWith_unpack hEval
  apply evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs
  let tx := tensorValToTensorLogical outD x (hxSh ▸ hOut)
  let t1 : Tensor UInt16 outD := fun ch r col =>
    evalDagUnaryOp (.peChain none (some (negF16CanonicalZero lamBits)) none) (tx ch r col)
  let y1 := tensorToTensorValLogical outTy.shape.toList outD hOut t1
  let t2 : Tensor UInt16 outD := fun ch r col => NeActOpDesc.eval .sign (t1 ch r col)
  let y2 := tensorToTensorValLogical outTy.shape.toList outD hOut t2
  let t3 : Tensor UInt16 outD := fun ch r col => neRelu (t2 ch r col)
  let y3 := tensorToTensorValLogical outTy.shape.toList outD hOut t3
  let t4 : Tensor UInt16 outD := fun ch r col =>
    evalDagUnaryOp (.peChain (some f16NegOne) (some negLamBits) none) (tx ch r col)
  let y4 := tensorToTensorValLogical outTy.shape.toList outD hOut t4
  let t5 : Tensor UInt16 outD := fun ch r col => NeActOpDesc.eval .sign (t4 ch r col)
  let y5 := tensorToTensorValLogical outTy.shape.toList outD hOut t5
  let t6 : Tensor UInt16 outD := fun ch r col => neRelu (t5 ch r col)
  let y6 := tensorToTensorValLogical outTy.shape.toList outD hOut t6
  let t7 : Tensor UInt16 outD := fun ch r col => peF16Binary .add (t3 ch r col) (t6 ch r col)
  let y7 := tensorToTensorValLogical outTy.shape.toList outD hOut t7
  let t8 : Tensor UInt16 outD := fun ch r col => peF16Binary .mul (t7 ch r col) (tx ch r col)
  let y8 := tensorToTensorValLogical outTy.shape.toList outD hOut t8
  have hS0 : coreFp16Sem.evalOp (.elemUnary (.scalarSub lamBits)) [x] [outTy] = some [y1] :=
    evalCoreUnary_dag_sameShape (uop := .scalarSub lamBits) rfl hdt hOut hxSh
  have hS1 : coreFp16Sem.evalOp (.lut (.lut .sign)) [y1] [outTy] = some [y2] := by
    have h := evalCoreLut_sameShape (spec := .lut .sign) (actOp := .sign) rfl hdt hOut
      (mkLogical_shape _ _ hOut t1)
    simpa only [y1, tensorValToTensorLogical_tensorToTensorValLogical] using h
  have hS2 : coreFp16Sem.evalOp (.lut .relu) [y2] [outTy] = some [y3] := by
    have h := evalCoreLut_sameShape (spec := .relu) (actOp := .relu) rfl hdt hOut
      (mkLogical_shape _ _ hOut t2)
    simpa only [y2, NeActOpDesc.eval, tensorValToTensorLogical_tensorToTensorValLogical] using h
  have hS3 : coreFp16Sem.evalOp (.elemUnary (.scalarRSub negLamBits)) [x] [outTy] = some [y4] :=
    evalCoreUnary_dag_sameShape (uop := .scalarRSub negLamBits) rfl hdt hOut hxSh
  have hS4 : coreFp16Sem.evalOp (.lut (.lut .sign)) [y4] [outTy] = some [y5] := by
    have h := evalCoreLut_sameShape (spec := .lut .sign) (actOp := .sign) rfl hdt hOut
      (mkLogical_shape _ _ hOut t4)
    simpa only [y4, tensorValToTensorLogical_tensorToTensorValLogical] using h
  have hS5 : coreFp16Sem.evalOp (.lut .relu) [y5] [outTy] = some [y6] := by
    have h := evalCoreLut_sameShape (spec := .relu) (actOp := .relu) rfl hdt hOut
      (mkLogical_shape _ _ hOut t5)
    simpa only [y5, NeActOpDesc.eval, tensorValToTensorLogical_tensorToTensorValLogical] using h
  have hS6 : coreFp16Sem.evalOp (.elemBinary .add) [y3, y6] [outTy] = some [y7] := by
    have h := evalCoreBinary_pe_sameShape (bop := .add) (peBin := .add) rfl hdt hOut
      (mkLogical_shape _ _ hOut t3) (mkLogical_shape _ _ hOut t6)
    simpa only [y3, y6, tensorValToTensorLogical_tensorToTensorValLogical, peBinOpToMachine] using h
  have hS7 : coreFp16Sem.evalOp (.elemBinary .mul) [y7, x] [outTy] = some [y8] := by
    have h := evalCoreBinary_pe_sameShape (bop := .mul) (peBin := .mul) rfl hdt hOut
      (mkLogical_shape _ _ hOut t7) hxSh
    simpa only [y7, tensorValToTensorLogical_tensorToTensorValLogical, peBinOpToMachine] using h
  cases hb : ((biasBits &&& 0x7fff) == 0) with
  | true =>
    have hbNot : ((biasBits &&& 0x7fff) != 0) = false := by simp [bne, hb]
    simp only [shrinkCoreTemplates, hb, ↓reduceIte]
    simp only [evalGraphOutputs, evalGraph, mkWave2CoreGraph, Array.toList_ofFn,
      List.size_toArray, List.length_cons, List.length_nil, List.ofFn_succ, List.ofFn_zero,
      Fin.val_zero, Fin.val_succ, inputShapesMatch, hEnv, hxSh, beq_self_eq_true, Bool.and_true, ↓reduceIte]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv]) hS0 rfl]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS1 rfl]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS2 rfl]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set, hEnv]) hS3 rfl]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS4 rfl]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS5 rfl]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS6 rfl]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set, hEnv]) hS7 rfl]
    simp only [evalNodes, lookupAll, Env.set, hbNot, Bool.not_false, ↓reduceIte]
    rfl
  | false =>
    have hbNot : ((biasBits &&& 0x7fff) != 0) = true := by simp [bne, hb]
    let t9 : Tensor UInt16 outD := fun ch r col => peF16Binary .sub (t6 ch r col) (t3 ch r col)
    let y9 := tensorToTensorValLogical outTy.shape.toList outD hOut t9
    let t10 : Tensor UInt16 outD := fun ch r col =>
      evalDagUnaryOp (.peChain none none (some biasBits)) (t9 ch r col)
    let y10 := tensorToTensorValLogical outTy.shape.toList outD hOut t10
    let t11 : Tensor UInt16 outD := fun ch r col => peF16Binary .add (t8 ch r col) (t10 ch r col)
    let y11 := tensorToTensorValLogical outTy.shape.toList outD hOut t11
    have hS8 : coreFp16Sem.evalOp (.elemBinary .sub) [y6, y3] [outTy] = some [y9] := by
      have h := evalCoreBinary_pe_sameShape (bop := .sub) (peBin := .sub) rfl hdt hOut
        (mkLogical_shape _ _ hOut t6) (mkLogical_shape _ _ hOut t3)
      simpa only [y6, y3, tensorValToTensorLogical_tensorToTensorValLogical, peBinOpToMachine] using h
    have hS9 : coreFp16Sem.evalOp (.elemUnary (.scalarMul biasBits)) [y9] [outTy] = some [y10] := by
      have h := evalCoreUnary_dag_sameShape (uop := .scalarMul biasBits) rfl hdt hOut
        (mkLogical_shape _ _ hOut t9)
      simpa only [y9, tensorValToTensorLogical_tensorToTensorValLogical] using h
    have hS10 : coreFp16Sem.evalOp (.elemBinary .add) [y8, y10] [outTy] = some [y11] := by
      have h := evalCoreBinary_pe_sameShape (bop := .add) (peBin := .add) rfl hdt hOut
        (mkLogical_shape _ _ hOut t8) (mkLogical_shape _ _ hOut t10)
      simpa only [y8, y10, tensorValToTensorLogical_tensorToTensorValLogical, peBinOpToMachine] using h
    simp only [shrinkCoreTemplates, hb, Bool.false_eq_true, ↓reduceIte]
    simp only [evalGraphOutputs, evalGraph, mkWave2CoreGraph, Array.toList_ofFn,
      List.size_toArray, List.length_cons, List.length_nil,
      List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, inputShapesMatch, hEnv, hxSh,
      beq_self_eq_true, Bool.and_true, ↓reduceIte]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv]) hS0 rfl]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS1 rfl]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS2 rfl]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set, hEnv]) hS3 rfl]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS4 rfl]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS5 rfl]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS6 rfl]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set, hEnv]) hS7 rfl]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS8 rfl]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS9 rfl]
    rw [evalNodes_cons_step rfl (by simp [lookupAll, Env.set]) hS10 rfl]
    simp only [evalNodes, lookupAll, Env.set, hbNot, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl

private theorem shrinkCoreTemplates_scoped (lamBits negLamBits biasBits : UInt16) :
    (shrinkCoreTemplates lamBits negLamBits biasBits).size > 0 ∧
    ∀ (k : Nat) (hk : k < (shrinkCoreTemplates lamBits negLamBits biasBits).size),
      ∀ r ∈ (shrinkCoreTemplates lamBits negLamBits biasBits)[k].inputRefs.toList, r ≤ k := by
  unfold shrinkCoreTemplates
  cases hb : ((biasBits &&& 0x7fff) == 0) with
  | true =>
    simp only [↓reduceIte]
    refine ⟨by simp, fun k hk r hr => ?_⟩
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
      simp at hr; omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨by simp, fun k hk r hr => ?_⟩
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ =>
      simp at hr; omega

/-- Frozen Spec 2: Soundness of Wave 2 composite multi-node `CoreOp` activations
    (`HardSwish`, `Mish`, `Selu`, `Celu`, `Softsign`, `Shrink`). -/
theorem wave2_compositeUnaryCore_sound : Vane.Spec.S_wave2_compositeUnaryCore_sound := by
  intro opType attrs steps hLow
  unfold lowerVerifiedCompositeUnaryCoreOp? at hLow
  cases hp : parseCompositeUnaryCoreOp? opType with
  | none => rw [hp] at hLow; cases hLow
  | some kind =>
    rw [hp] at hLow
    cases kind with
    | hardSwish =>
      cases hLow
      refine ⟨by simp, fun k hk r hr => ?_, fun target x y outTy env hEval hEnv => ?_⟩
      · match k, hk with
        | 0, _ | 1, _ => simp at hr; omega
      · unfold evalWave2CompositeUnaryFp16 evalWave2CompositeUnaryScalarFp16? at hEval
        rw [hp] at hEval
        cases hHs : extractNeActOp? (.lut (.hardSigmoid (1.0 / 6.0) 0.5)) with
        | none => rw [hHs] at hEval; cases hEval
        | some hsAct =>
          rw [hHs] at hEval; dsimp only at hEval
          exact evalComposite_hardSwish hHs hEval hEnv
    | mish =>
      cases hLow
      refine ⟨by simp, fun k hk r hr => ?_, fun target x y outTy env hEval hEnv => ?_⟩
      · match k, hk with
        | 0, _ | 1, _ | 2, _ => simp at hr; omega
      · unfold evalWave2CompositeUnaryFp16 evalWave2CompositeUnaryScalarFp16? at hEval
        rw [hp] at hEval
        cases hExp : extractNeActOp? (.lut .exp) with
        | none => rw [hExp] at hEval; cases hEval
        | some expAct =>
          cases hLog2 : extractNeActOp? (.lut .log2) with
          | none => rw [hExp, hLog2] at hEval; cases hEval
          | some log2Act =>
            cases hTanh : extractNeActOp? (.lut .tanh) with
            | none => rw [hExp, hLog2, hTanh] at hEval; cases hEval
            | some tanhAct =>
              rw [hExp, hLog2, hTanh] at hEval; dsimp only at hEval
              exact evalComposite_mish hExp hLog2 hTanh hEval hEnv
    | selu =>
      dsimp only [bind, Except.bind, pure, Except.pure] at hLow
      cases hv1 : validateFiniteFp16ScalarWave2 (attrFloatWave2 attrs "alpha" 1.6732632423543772) "alpha" with
      | error e => rw [hv1] at hLow; cases hLow
      | ok _ =>
        rw [hv1] at hLow; dsimp only at hLow
        cases hv2 : validateFiniteFp16ScalarWave2 (-attrFloatWave2 attrs "alpha" 1.6732632423543772) "-alpha" with
        | error e => rw [hv2] at hLow; cases hLow
        | ok _ =>
          rw [hv2] at hLow; dsimp only at hLow
          cases hv3 : validateFiniteFp16ScalarWave2 (attrFloatWave2 attrs "gamma" 1.0507009873554805) "gamma" with
          | error e => rw [hv3] at hLow; cases hLow
          | ok gammaBits =>
            rw [hv3] at hLow; dsimp only at hLow
            have hGB : gammaBits = floatToF16CanonicalZero (attrFloatWave2 attrs "gamma" 1.0507009873554805) :=
              validateFiniteFp16ScalarWave2_ok hv3
            cases hEq1 : (gammaBits == f16PosOne) with
            | true =>
              rw [hEq1] at hLow; simp only [↓reduceIte] at hLow; cases hLow
              refine ⟨by simp, fun k hk r hr => ?_, fun target x y outTy env hEval hEnv => ?_⟩
              · match k, hk with
                | 0, _ => simp at hr; omega
              · unfold evalWave2CompositeUnaryFp16 evalWave2CompositeUnaryScalarFp16? at hEval
                rw [hp] at hEval; dsimp only at hEval
                rw [← hGB, hEq1] at hEval; simp only [↓reduceIte] at hEval
                cases hElu : extractNeActOp? (.lut (.elu (attrFloatWave2 attrs "alpha" 1.6732632423543772))) with
                | none => rw [hElu] at hEval; cases hEval
                | some eluAct =>
                  rw [hElu] at hEval
                  obtain ⟨hdt, outD, hOut, hxSh, rfl⟩ := evalFp16UnaryTensorWith_unpack hEval
                  exact evalSingleCoreGraph_of_evalOp hxSh rfl hEnv
                    (evalCoreLut_sameShape hElu hdt hOut hxSh)
            | false =>
              rw [hEq1] at hLow; simp only [Bool.false_eq_true, ↓reduceIte] at hLow; cases hLow
              refine ⟨by simp, fun k hk r hr => ?_, fun target x y outTy env hEval hEnv => ?_⟩
              · match k, hk with
                | 0, _ | 1, _ => simp at hr; omega
              · unfold evalWave2CompositeUnaryFp16 evalWave2CompositeUnaryScalarFp16? at hEval
                rw [hp] at hEval; dsimp only at hEval
                rw [← hGB, hEq1] at hEval; simp only [Bool.false_eq_true, ↓reduceIte] at hEval
                cases hElu : extractNeActOp? (.lut (.elu (attrFloatWave2 attrs "alpha" 1.6732632423543772))) with
                | none => rw [hElu] at hEval; cases hEval
                | some eluAct =>
                  rw [hElu] at hEval
                  exact evalComposite_selu2 hElu hEval hEnv
    | celu =>
      dsimp only [bind, Except.bind, pure, Except.pure] at hLow
      split at hLow
      · cases hLow
      · cases hv1 : validateFiniteFp16ScalarWave2 (attrFloatWave2 attrs "alpha" 1.0) "alpha" with
        | error e => rw [hv1] at hLow; cases hLow
        | ok _ =>
          rw [hv1] at hLow; dsimp only at hLow
          cases hv2 : validateFiniteFp16ScalarWave2 (-attrFloatWave2 attrs "alpha" 1.0) "-alpha" with
          | error e => rw [hv2] at hLow; cases hLow
          | ok _ =>
            rw [hv2] at hLow; dsimp only at hLow
            cases hv3 : validateFiniteFp16ScalarWave2 (1.0 / attrFloatWave2 attrs "alpha" 1.0) "1/alpha" with
            | error e => rw [hv3] at hLow; cases hLow
            | ok invAlphaBits =>
              rw [hv3] at hLow; dsimp only at hLow
              split at hLow
              · cases hLow
              · have hInvB : invAlphaBits = floatToF16CanonicalZero (1.0 / attrFloatWave2 attrs "alpha" 1.0) :=
                  validateFiniteFp16ScalarWave2_ok hv3
                cases hA1 : (attrFloatWave2 attrs "alpha" 1.0 == 1.0) with
                | true =>
                  rw [hA1] at hLow; simp only [↓reduceIte] at hLow; cases hLow
                  refine ⟨by simp, fun k hk r hr => ?_, fun target x y outTy env hEval hEnv => ?_⟩
                  · match k, hk with
                    | 0, _ => simp at hr; omega
                  · unfold evalWave2CompositeUnaryFp16 evalWave2CompositeUnaryScalarFp16? at hEval
                    rw [hp] at hEval; dsimp only at hEval
                    rw [hA1] at hEval; simp only [↓reduceIte] at hEval
                    cases hElu : extractNeActOp? (.lut (.elu 1.0)) with
                    | none => rw [hElu] at hEval; cases hEval
                    | some eluAct =>
                      rw [hElu] at hEval
                      obtain ⟨hdt, outD, hOut, hxSh, rfl⟩ := evalFp16UnaryTensorWith_unpack hEval
                      exact evalSingleCoreGraph_of_evalOp hxSh rfl hEnv
                        (evalCoreLut_sameShape hElu hdt hOut hxSh)
                | false =>
                  rw [hA1] at hLow; simp only [Bool.false_eq_true, ↓reduceIte] at hLow; cases hLow
                  refine ⟨by simp, fun k hk r hr => ?_, fun target x y outTy env hEval hEnv => ?_⟩
                  · match k, hk with
                    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp at hr; omega
                  · unfold evalWave2CompositeUnaryFp16 evalWave2CompositeUnaryScalarFp16? at hEval
                    rw [hp] at hEval; dsimp only at hEval
                    rw [hA1, ← hInvB] at hEval; simp only [Bool.false_eq_true, ↓reduceIte] at hEval
                    cases hCm : extractNeActOp? (.lut (.clampMin 0.0)) with
                    | none => rw [hCm] at hEval; cases hEval
                    | some cmAct =>
                      cases hElu : extractNeActOp? (.lut (.elu (attrFloatWave2 attrs "alpha" 1.0))) with
                      | none => rw [hCm, hElu] at hEval; cases hEval
                      | some eluAct =>
                        rw [hCm, hElu] at hEval; dsimp only at hEval
                        exact evalComposite_celu5 hCm hElu hEval hEnv
    | softsign =>
      cases hLow
      refine ⟨by simp, fun k hk r hr => ?_, fun target x y outTy env hEval hEnv => ?_⟩
      · match k, hk with
        | 0, _ | 1, _ | 2, _ => simp at hr; omega
      · unfold evalWave2CompositeUnaryFp16 evalWave2CompositeUnaryScalarFp16? at hEval
        rw [hp] at hEval
        cases hInv : extractNeActOp? (.lut .inverse) with
        | none => rw [hInv] at hEval; cases hEval
        | some invAct =>
          rw [hInv] at hEval; dsimp only at hEval
          exact evalComposite_softsign hInv hEval hEnv
    | shrink =>
      dsimp only [bind, Except.bind, pure, Except.pure] at hLow
      split at hLow
      · cases hLow
      · cases hv1 : validateFiniteFp16ScalarWave2 (attrFloatWave2 attrs "bias" 0.0) "bias" with
        | error e => rw [hv1] at hLow; cases hLow
        | ok biasBits =>
          rw [hv1] at hLow; dsimp only at hLow
          cases hv2 : validateFiniteFp16ScalarWave2 (attrFloatWave2 attrs "lambd" 0.5) "lambd" with
          | error e => rw [hv2] at hLow; cases hLow
          | ok lamBits =>
            rw [hv2] at hLow; dsimp only at hLow
            cases hv3 : validateFiniteFp16ScalarWave2 (-attrFloatWave2 attrs "lambd" 0.5) "-lambd" with
            | error e => rw [hv3] at hLow; cases hLow
            | ok negLamBits =>
              rw [hv3] at hLow; cases hLow
              have hBB := validateFiniteFp16ScalarWave2_ok hv1
              have hLB := validateFiniteFp16ScalarWave2_ok hv2
              have hNLB := validateFiniteFp16ScalarWave2_ok hv3
              obtain ⟨hPos, hScp⟩ := shrinkCoreTemplates_scoped lamBits negLamBits biasBits
              refine ⟨hPos, hScp, fun target x y outTy env hEval hEnv => ?_⟩
              unfold evalWave2CompositeUnaryFp16 evalWave2CompositeUnaryScalarFp16? at hEval
              rw [hp] at hEval; dsimp only at hEval
              rw [← hBB, ← hLB, ← hNLB] at hEval
              exact evalComposite_shrink hEval hEnv

-- ============================================================================
-- 4. Frozen Spec 3: Parameterized 1-Node HighOp Activations (Gelu, Pow)
-- ============================================================================

private theorem evalSingleHighGraph_of_evalOp {target : Target} {hop : HighOp}
    {x y : TensorVal UInt16} {outTy : TensorType} {env : Env UInt16}
    (hxSh : x.shape = outTy.shape.toList) (hySh : y.shape = outTy.shape.toList)
    (hEnv : env 0 = some x)
    (hSem : wave2HighFp16Sem.evalOp hop [x] [outTy] = some [y]) :
    evalGraphOutputs wave2HighFp16Sem (mkSingleHighUnaryGraph target hop outTy) env = some [y] := by
  simp only [evalGraphOutputs, evalGraph, mkSingleHighUnaryGraph, inputShapesMatch,
    evalNodes, evalNode, lookupAll, shapesMatch, bindOutputs, Env.set,
    List.map, hEnv, hxSh, hySh, hSem, beq_self_eq_true, Bool.and_true, ↓reduceIte]

private theorem alignToLogical_eq_self_of_same_len_dims {inSh outSh : List Nat} {outD : TensorDims}
    (hLen : inSh.length = outSh.length)
    (hOut : logicalToDims? outSh = some outD)
    (hAl : alignToLogical? inSh outSh = some outD) :
    inSh = outSh := by
  unfold alignToLogical? at hAl
  split at hAl
  · cases hAl
  · simp only [hLen, Nat.sub_self, List.replicate_zero, List.nil_append] at hAl
    split at hAl
    · -- 4D: [1, cX, hX, wX], [1, cO, hO, wO]
      simp only [logicalToDims?] at hOut
      split at hOut
      · cases hOut
        split at hAl
        · cases hAl; rfl
        · cases hAl
      · cases hOut
    · -- 3D: [hX, mX, kX], [hO, mO, kO]
      simp only [logicalToDims?] at hOut
      split at hOut
      · cases hOut
        split at hAl
        · rename_i hCondAl
          have hProdEq : _ = _ := Option.some.inj (congrArg (Option.map TensorDims.c) hAl)
          have hKEq : _ = _ := Option.some.inj (congrArg (Option.map TensorDims.w) hAl)
          dsimp only at hProdEq hKEq
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
            beq_iff_eq] at hCondAl
          rcases hCondAl.1.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hKEq]
          · have hOne : _ * _ = 1 := hProdEq.symm
            have hPair : ∀ {m n : Nat}, m * n = 1 → m = 1 ∧ n = 1 := by
              intro m n hmn
              cases m with
              | zero => simp at hmn
              | succ m' =>
                cases m' with
                | zero => simp at hmn; exact ⟨rfl, hmn⟩
                | succ m'' =>
                  cases n with
                  | zero => simp at hmn
                  | succ n' => simp [Nat.succ_mul, Nat.mul_succ] at hmn; omega
            rcases hPair hOne with ⟨rfl, rfl⟩
            rw [hKEq]
        · cases hAl
      · cases hOut
    · -- 2D: [1, cX], [1, cO]
      simp only [logicalToDims?] at hOut
      split at hOut
      · cases hOut
        split at hAl
        · cases hAl; rfl
        · cases hAl
      · cases hOut
    · cases hAl

private theorem evalCoreBinary_mul_self_eq (x : TensorVal UInt16) (outTy : TensorType) :
    coreFp16Sem.evalOp (.elemBinary .mul) [x, x] [outTy] =
      (evalFp16UnaryTensorWith (fun u => peF16Binary .mul u u) x outTy).map (fun r => [r]) := by
  cases hdt : (outTy.dtype != .fp16) with
  | true =>
    simp [coreFp16Sem, mkCoreSemantics, coreFp16EvalCompute, evalCoreBinaryVal,
      evalFp16UnaryTensorWith, hdt]
  | false =>
    have hdtEq : outTy.dtype = .fp16 := dtype_eq_fp16_of_not_bne hdt
    cases hOut : logicalToDims? outTy.shape.toList with
    | none =>
      simp only [coreFp16Sem, mkCoreSemantics, coreFp16EvalCompute, evalCoreBinaryVal,
        evalFp16UnaryTensorWith, hdt, Bool.false_eq_true, ↓reduceIte]
      split
      · split
        · rfl
        · rename_i outD hOut'; rw [hOut] at hOut'; cases hOut'
      · split
        · split
          · rfl
          · rename_i outD hOut'; rw [hOut] at hOut'; cases hOut'
        · rename_i outD hOut'; rw [hOut] at hOut'; cases hOut'
    | some outD =>
      by_cases hsh : x.shape = outTy.shape.toList
      · have hMul := evalCoreBinary_pe_sameShape (bop := .mul) (peBin := .mul) rfl hdtEq hOut hsh hsh
        rw [hMul]
        unfold evalFp16UnaryTensorWith
        simp only [hdt, Bool.false_eq_true, ↓reduceIte]
        split
        · rename_i hOut'; rw [hOut] at hOut'; cases hOut'
        · rename_i outD' hOut'
          rw [hOut] at hOut'; cases hOut'
          simp [hsh, peBinOpToMachine]
      · have hRhsNone : evalFp16UnaryTensorWith (fun u => peF16Binary .mul u u) x outTy = none := by
          unfold evalFp16UnaryTensorWith
          simp only [hdt, Bool.false_eq_true, ↓reduceIte]
          split
          · rfl
          · rename_i outD' hOut'
            rw [hOut] at hOut'; cases hOut'
            simp [hsh]
        rw [hRhsNone, Option.map_none]
        simp only [coreFp16Sem, mkCoreSemantics, coreFp16EvalCompute, evalCoreBinaryVal,
          hdt, Bool.false_eq_true, ↓reduceIte]
        cases hLen : (max x.shape.length x.shape.length != outTy.shape.toList.length) with
        | true => simp
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          split
          · rfl
          · rename_i outD' hOut'
            rw [hOut] at hOut'; cases hOut'
            cases hAl : alignToLogical? x.shape outTy.shape.toList with
            | none => rfl
            | some dx =>
              dsimp only
              split
              · rename_i hCond
                have hEqD : outD = dx := by
                  have hb := hCond.2.2
                  rw [bcastDims_self] at hb; exact hb
                subst hEqD
                have hLenEq : x.shape.length = outTy.shape.toList.length := by
                  rw [Nat.max_self] at hLen
                  simpa [bne] using hLen
                exact absurd (alignToLogical_eq_self_of_same_len_dims hLenEq hOut hAl) hsh
              · rfl

/-- Frozen Spec 3: Soundness of Wave 2 parameterized 1-node `HighOp` activations (`Gelu`, `Pow`)
    under both `wave2HighFp16Sem` and decomposed CoreIR `evalCoreFp16Outputs`. -/
theorem wave2_highUnary_sound : Vane.Spec.S_wave2_highUnary_sound := by
  intro opType attrs optExp? hop hLow
  unfold lowerVerifiedHighUnaryOp? at hLow
  cases hp : parseHighUnaryOp? opType with
  | none => rw [hp] at hLow; cases hLow
  | some kind =>
    rw [hp] at hLow
    cases kind with
    | gelu =>
      dsimp only [bind, Except.bind, pure, Except.pure] at hLow
      cases ha : attrStringCheckedWave2 attrs "approximate" "" with
      | error e => rw [ha] at hLow; cases hLow
      | ok raw =>
        rw [ha] at hLow; dsimp only at hLow
        cases hc : classifyGeluApprox raw with
        | error e => rw [hc] at hLow; cases hLow
        | ok approx =>
          cases approx
          rw [hc] at hLow; cases hLow
          have hNode : ∀ (x : TensorVal UInt16) (outTy : TensorType),
              wave2HighFp16Sem.evalOp (.gelu .exact) [x] [outTy] =
                (evalWave2HighUnaryFp16 opType attrs optExp? x outTy).map (fun r => [r]) := by
            intro x outTy
            simp only [evalWave2HighUnaryFp16, hp, ha, hc, wave2HighFp16Sem, evalWave2HighOpFp16]
            rw [coreFp16Sem_evalLut_eq (.lut .gelu) x outTy]
            cases extractNeActOp? (.lut .gelu) <;> rfl
          refine ⟨hNode, #[{ suffix := "", op := .lut (.lut .gelu), inputRefs := #[0] }], rfl, ?_⟩
          intro target x y outTy env hEval hEnv
          have hSemH : wave2HighFp16Sem.evalOp (.gelu .exact) [x] [outTy] = some [y] := by
            rw [hNode x outTy, hEval]; rfl
          have hSemC : coreFp16Sem.evalOp (.lut (.lut .gelu)) [x] [outTy] = some [y] := hSemH
          simp only [evalWave2HighUnaryFp16, hp, ha, hc] at hEval
          cases hG : (extractNeActOp? (.lut .gelu)).map NeActOpDesc.eval with
          | none => rw [hG] at hEval; cases hEval
          | some fn =>
            rw [hG] at hEval
            obtain ⟨_, _, _, hxSh, hyEq⟩ := evalFp16UnaryTensorWith_unpack hEval
            exact ⟨evalSingleHighGraph_of_evalOp hxSh (hyEq ▸ rfl) hEnv hSemH,
                   evalSingleCoreGraph_of_evalOp hxSh (hyEq ▸ rfl) hEnv hSemC⟩
    | pow =>
      dsimp only [bind, Except.bind, pure, Except.pure] at hLow
      cases he : optExp? with
      | none => rw [he] at hLow; cases hLow
      | some expVal =>
        rw [he] at hLow; dsimp only at hLow
        unfold classifyPowExponent at hLow
        cases hk : classifyPowBits expVal.toBits with
        | none => rw [hk] at hLow; cases hLow
        | some pKind =>
          rw [hk] at hLow; cases hLow
          cases pKind with
          | identity =>
            have hNode : ∀ (x : TensorVal UInt16) (outTy : TensorType),
                wave2HighFp16Sem.evalOp (.pow .identity) [x] [outTy] =
                  (evalWave2HighUnaryFp16 opType attrs (some expVal) x outTy).map (fun r => [r]) := by
              intro x outTy
              simp only [evalWave2HighUnaryFp16, hp, hk]
              simp only [wave2HighFp16Sem, evalWave2HighOpFp16]
              by_cases hdt : (outTy.dtype != .fp16) = true
              · simp [hdt]
              · simp only [hdt, Bool.false_eq_true, ↓reduceIte]
                cases logicalToDims? outTy.shape.toList with
                | none => rfl
                | some _ =>
                  by_cases hsh : (x.shape == outTy.shape.toList) = true
                  · simp [hsh]
                  · simp [hsh]
            refine ⟨hNode, #[], rfl, ?_⟩
            intro target x y outTy env hEval hEnv
            have hSemH : wave2HighFp16Sem.evalOp (.pow .identity) [x] [outTy] = some [y] := by
              rw [hNode x outTy, hEval]; rfl
            simp only [evalWave2HighUnaryFp16, hp, hk] at hEval
            split at hEval
            · cases hEval
            · split at hEval
              · split at hEval
                · rename_i hshB
                  cases hEval
                  have hxSh : x.shape = outTy.shape.toList := beq_iff_eq.mp hshB
                  refine ⟨evalSingleHighGraph_of_evalOp hxSh hxSh hEnv hSemH, ?_⟩
                  apply evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs
                  simp only [evalGraphOutputs, evalGraph, mkWave2CoreGraph, Array.toList_ofFn,
                    List.size_toArray, List.length_nil, List.ofFn_zero, inputShapesMatch,
                    evalNodes, lookupAll, hEnv, hxSh, beq_self_eq_true, Bool.and_true, ↓reduceIte]
                · cases hEval
              · cases hEval
          | square =>
            have hNode : ∀ (x : TensorVal UInt16) (outTy : TensorType),
                wave2HighFp16Sem.evalOp (.pow .square) [x] [outTy] =
                  (evalWave2HighUnaryFp16 opType attrs (some expVal) x outTy).map (fun r => [r]) := by
              intro x outTy
              simp only [evalWave2HighUnaryFp16, hp, hk]
              exact evalCoreBinary_mul_self_eq x outTy
            refine ⟨hNode, #[{ suffix := "", op := .elemBinary .mul, inputRefs := #[0, 0] }], rfl, ?_⟩
            intro target x y outTy env hEval hEnv
            have hSemH : wave2HighFp16Sem.evalOp (.pow .square) [x] [outTy] = some [y] := by
              rw [hNode x outTy, hEval]; rfl
            have hSemC : coreFp16Sem.evalOp (.elemBinary .mul) [x, x] [outTy] = some [y] := hSemH
            simp only [evalWave2HighUnaryFp16, hp, hk] at hEval
            obtain ⟨_, _, _, hxSh, hyEq⟩ := evalFp16UnaryTensorWith_unpack hEval
            refine ⟨evalSingleHighGraph_of_evalOp hxSh (hyEq ▸ rfl) hEnv hSemH, ?_⟩
            apply evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs
            simp only [evalGraphOutputs, evalGraph, mkWave2CoreGraph, Array.toList_ofFn,
              List.size_toArray, List.length_cons, List.length_nil, List.ofFn_succ, List.ofFn_zero,
              inputShapesMatch, hEnv, hxSh, beq_self_eq_true, Bool.and_true, ↓reduceIte]
            rw [evalNodes_cons_step rfl (by simp [lookupAll, hEnv]) hSemC (hyEq ▸ rfl)]
            simp [evalNodes, lookupAll, Env.set]
          | sqrt =>
            have hNode : ∀ (x : TensorVal UInt16) (outTy : TensorType),
                wave2HighFp16Sem.evalOp (.pow .sqrt) [x] [outTy] =
                  (evalWave2HighUnaryFp16 opType attrs (some expVal) x outTy).map (fun r => [r]) := by
              intro x outTy
              simp only [evalWave2HighUnaryFp16, hp, hk, wave2HighFp16Sem, evalWave2HighOpFp16]
              rw [coreFp16Sem_evalLut_eq (.lut .sqrt) x outTy]
              cases extractNeActOp? (.lut .sqrt) <;> rfl
            refine ⟨hNode, #[{ suffix := "", op := .lut (.lut .sqrt), inputRefs := #[0] }], rfl, ?_⟩
            intro target x y outTy env hEval hEnv
            have hSemH : wave2HighFp16Sem.evalOp (.pow .sqrt) [x] [outTy] = some [y] := by
              rw [hNode x outTy, hEval]; rfl
            simp only [evalWave2HighUnaryFp16, hp, hk] at hEval
            cases hL : (extractNeActOp? (.lut .sqrt)).map NeActOpDesc.eval with
            | none => rw [hL] at hEval; cases hEval
            | some fn =>
              rw [hL] at hEval
              obtain ⟨_, _, _, hxSh, hyEq⟩ := evalFp16UnaryTensorWith_unpack hEval
              exact ⟨evalSingleHighGraph_of_evalOp hxSh (hyEq ▸ rfl) hEnv hSemH,
                     evalSingleCoreGraph_of_evalOp hxSh (hyEq ▸ rfl) hEnv hSemH⟩
          | rsqrt =>
            have hNode : ∀ (x : TensorVal UInt16) (outTy : TensorType),
                wave2HighFp16Sem.evalOp (.pow .rsqrt) [x] [outTy] =
                  (evalWave2HighUnaryFp16 opType attrs (some expVal) x outTy).map (fun r => [r]) := by
              intro x outTy
              simp only [evalWave2HighUnaryFp16, hp, hk, wave2HighFp16Sem, evalWave2HighOpFp16]
              rw [coreFp16Sem_evalLut_eq (.lut (.rsqrt 0.0)) x outTy]
              cases extractNeActOp? (.lut (.rsqrt 0.0)) <;> rfl
            refine ⟨hNode, #[{ suffix := "", op := .lut (.lut (.rsqrt 0.0)), inputRefs := #[0] }], rfl, ?_⟩
            intro target x y outTy env hEval hEnv
            have hSemH : wave2HighFp16Sem.evalOp (.pow .rsqrt) [x] [outTy] = some [y] := by
              rw [hNode x outTy, hEval]; rfl
            simp only [evalWave2HighUnaryFp16, hp, hk] at hEval
            cases hL : (extractNeActOp? (.lut (.rsqrt 0.0))).map NeActOpDesc.eval with
            | none => rw [hL] at hEval; cases hEval
            | some fn =>
              rw [hL] at hEval
              obtain ⟨_, _, _, hxSh, hyEq⟩ := evalFp16UnaryTensorWith_unpack hEval
              exact ⟨evalSingleHighGraph_of_evalOp hxSh (hyEq ▸ rfl) hEnv hSemH,
                     evalSingleCoreGraph_of_evalOp hxSh (hyEq ▸ rfl) hEnv hSemH⟩
          | reciprocal =>
            have hNode : ∀ (x : TensorVal UInt16) (outTy : TensorType),
                wave2HighFp16Sem.evalOp (.pow .reciprocal) [x] [outTy] =
                  (evalWave2HighUnaryFp16 opType attrs (some expVal) x outTy).map (fun r => [r]) := by
              intro x outTy
              simp only [evalWave2HighUnaryFp16, hp, hk, wave2HighFp16Sem, evalWave2HighOpFp16]
              rw [coreFp16Sem_evalLut_eq (.lut .inverse) x outTy]
              cases extractNeActOp? (.lut .inverse) <;> rfl
            refine ⟨hNode, #[{ suffix := "", op := .lut (.lut .inverse), inputRefs := #[0] }], rfl, ?_⟩
            intro target x y outTy env hEval hEnv
            have hSemH : wave2HighFp16Sem.evalOp (.pow .reciprocal) [x] [outTy] = some [y] := by
              rw [hNode x outTy, hEval]; rfl
            simp only [evalWave2HighUnaryFp16, hp, hk] at hEval
            cases hL : (extractNeActOp? (.lut .inverse)).map NeActOpDesc.eval with
            | none => rw [hL] at hEval; cases hEval
            | some fn =>
              rw [hL] at hEval
              obtain ⟨_, _, _, hxSh, hyEq⟩ := evalFp16UnaryTensorWith_unpack hEval
              exact ⟨evalSingleHighGraph_of_evalOp hxSh (hyEq ▸ rfl) hEnv hSemH,
                     evalSingleCoreGraph_of_evalOp hxSh (hyEq ▸ rfl) hEnv hSemH⟩

-- ============================================================================
-- 5. Frozen Spec 4: Identity / Passthrough Ops (Identity, Dropout)
-- ============================================================================

/-- Frozen Spec 4: 0-node identity graph soundness for `Identity` / `Dropout` (inference mode)
    plus fail-closed rejection of `Dropout` with `training_mode = true`. -/
theorem wave2_passthrough_sound : Vane.Spec.S_wave2_passthrough_sound := by
  refine ⟨fun opType trainingMode? hChk => ?_, rfl⟩
  unfold checkVerifiedPassthroughMode at hChk
  cases hp : parsePassthroughOp? opType with
  | none => rw [hp] at hChk; cases hChk
  | some k =>
    have hIs : isVerifiedPassthroughOp opType = true := by
      unfold isVerifiedPassthroughOp; rw [hp]; rfl
    refine ⟨hIs, fun target x outTy env hxSh hEnv => ?_⟩
    apply evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs
    simp only [evalGraphOutputs, evalGraph, mkWave2CoreGraph, Array.toList_ofFn,
      List.size_toArray, List.length_nil, List.ofFn_zero, inputShapesMatch,
      evalNodes, lookupAll, hEnv, hxSh, beq_self_eq_true, Bool.and_true, ↓reduceIte]

-- ============================================================================
-- 6. Per-Op Named Soundness Witnesses (14 Ops, 1-to-1 with `verifiedOnnxOpsWave2`)
-- ============================================================================

private theorem mkWave2ParamProof {opType : String} {k : ParamUnaryCoreKind}
    (h : parseParamUnaryCoreOp? opType = some k) : VerifiedOpWave2Proof opType :=
  .paramUnaryCore k h fun attrs optMin? optMax? cop x outTy hLow =>
    wave2_paramUnaryCore_sound opType attrs optMin? optMax? cop x outTy hLow

private theorem mkWave2CompositeProof {opType : String} {k : CompositeUnaryCoreKind}
    (h : parseCompositeUnaryCoreOp? opType = some k) : VerifiedOpWave2Proof opType :=
  .compositeUnaryCore k h fun attrs steps hLow =>
    wave2_compositeUnaryCore_sound opType attrs steps hLow

private theorem mkWave2HighProof {opType : String} {k : HighUnaryOpKind}
    (h : parseHighUnaryOp? opType = some k) : VerifiedOpWave2Proof opType :=
  .highUnary k h fun attrs optExp? hop hLow =>
    wave2_highUnary_sound opType attrs optExp? hop hLow

private theorem mkWave2PassthroughProof {opType : String} {k : PassthroughOpKind}
    (h : parsePassthroughOp? opType = some k) : VerifiedOpWave2Proof opType :=
  .passthrough k h fun trainingMode? hChk =>
    wave2_passthrough_sound.1 opType trainingMode? hChk

-- Explicit named per-op Wave 2 soundness witnesses (1-to-1 with `verifiedOnnxOpsWave2`,
-- enforced structurally by `lean-guard legacy-ratchet`).
theorem verifiedOpWave2Proof_Celu        : VerifiedOpWave2Proof "Celu"        := mkWave2CompositeProof rfl
theorem verifiedOpWave2Proof_Clip        : VerifiedOpWave2Proof "Clip"        := mkWave2ParamProof rfl
theorem verifiedOpWave2Proof_Dropout     : VerifiedOpWave2Proof "Dropout"     := mkWave2PassthroughProof rfl
theorem verifiedOpWave2Proof_Elu         : VerifiedOpWave2Proof "Elu"         := mkWave2ParamProof rfl
theorem verifiedOpWave2Proof_Gelu        : VerifiedOpWave2Proof "Gelu"        := mkWave2HighProof rfl
theorem verifiedOpWave2Proof_HardSigmoid : VerifiedOpWave2Proof "HardSigmoid" := mkWave2ParamProof rfl
theorem verifiedOpWave2Proof_HardSwish   : VerifiedOpWave2Proof "HardSwish"   := mkWave2CompositeProof rfl
theorem verifiedOpWave2Proof_Identity    : VerifiedOpWave2Proof "Identity"    := mkWave2PassthroughProof rfl
theorem verifiedOpWave2Proof_LeakyRelu   : VerifiedOpWave2Proof "LeakyRelu"   := mkWave2ParamProof rfl
theorem verifiedOpWave2Proof_Mish        : VerifiedOpWave2Proof "Mish"        := mkWave2CompositeProof rfl
theorem verifiedOpWave2Proof_Pow         : VerifiedOpWave2Proof "Pow"         := mkWave2HighProof rfl
theorem verifiedOpWave2Proof_Selu        : VerifiedOpWave2Proof "Selu"        := mkWave2CompositeProof rfl
theorem verifiedOpWave2Proof_Shrink      : VerifiedOpWave2Proof "Shrink"      := mkWave2CompositeProof rfl
theorem verifiedOpWave2Proof_Softsign    : VerifiedOpWave2Proof "Softsign"    := mkWave2CompositeProof rfl

-- ============================================================================
-- 7. Frozen Specs 5, 6, 7, 8: Registry Nodup, Wave-1 Disjointness, Completeness, Non-Vacuity
-- ============================================================================

/-- Frozen Spec 5: `verifiedOnnxOpsWave2` has no duplicate entries. -/
theorem verifiedOnnxOpsWave2_nodup : Vane.Spec.S_verifiedOnnxOpsWave2_nodup := by
  unfold S_verifiedOnnxOpsWave2_nodup
  decide

/-- Frozen Spec 6: `verifiedOnnxOpsWave2` is strictly disjoint from Wave 1's `verifiedOnnxOps`. -/
theorem verifiedOnnxOpsWave2_disjoint_wave1 : Vane.Spec.S_verifiedOnnxOpsWave2_disjoint_wave1 := by
  intro opType hmem
  simp only [verifiedOnnxOpsWave2, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

/-- Frozen Spec 7: Completeness, mutual family disjointness, and per-op soundness across all 14
    Wave 2 operators. -/
theorem verifiedOnnxOpsWave2_complete : Vane.Spec.S_verifiedOnnxOpsWave2_complete := by
  refine ⟨fun opType h => ?_, fun opType hmem => ?_⟩
  · rcases h with hP | hC | hH | hT
    · unfold parseParamUnaryCoreOp? at hP
      split at hP <;> simp_all [verifiedOnnxOpsWave2]
    · unfold parseCompositeUnaryCoreOp? at hC
      split at hC <;> simp_all [verifiedOnnxOpsWave2]
    · unfold parseHighUnaryOp? at hH
      split at hH <;> simp_all [verifiedOnnxOpsWave2]
    · unfold isVerifiedPassthroughOp parsePassthroughOp? at hT
      split at hT <;> simp_all [verifiedOnnxOpsWave2]
  · simp only [verifiedOnnxOpsWave2, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, verifiedOpWave2Proof_Celu⟩
    · exact ⟨rfl, verifiedOpWave2Proof_Clip⟩
    · exact ⟨rfl, verifiedOpWave2Proof_Dropout⟩
    · exact ⟨rfl, verifiedOpWave2Proof_Elu⟩
    · exact ⟨rfl, verifiedOpWave2Proof_Gelu⟩
    · exact ⟨rfl, verifiedOpWave2Proof_HardSigmoid⟩
    · exact ⟨rfl, verifiedOpWave2Proof_HardSwish⟩
    · exact ⟨rfl, verifiedOpWave2Proof_Identity⟩
    · exact ⟨rfl, verifiedOpWave2Proof_LeakyRelu⟩
    · exact ⟨rfl, verifiedOpWave2Proof_Mish⟩
    · exact ⟨rfl, verifiedOpWave2Proof_Pow⟩
    · exact ⟨rfl, verifiedOpWave2Proof_Selu⟩
    · exact ⟨rfl, verifiedOpWave2Proof_Shrink⟩
    · exact ⟨rfl, verifiedOpWave2Proof_Softsign⟩

/-- Frozen Spec 8: Unconditional (zero `GeneralLutOpsReady` / zero `Float` opaque assumption)
    tensor-level non-vacuity across all 4 Wave 2 families on concrete `TensorVal UInt16` inputs. -/
theorem wave2_nonvacuous : Vane.Spec.S_wave2_nonvacuous := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

/-- Bundle witnessing all 8 frozen specifications in `Vane.Spec.FrozenVerifiedOpWave2`. -/
theorem verifiedOpWave2_frozen_bundle :
    S_wave2_paramUnaryCore_sound ∧
    S_wave2_compositeUnaryCore_sound ∧
    S_wave2_highUnary_sound ∧
    S_wave2_passthrough_sound ∧
    S_verifiedOnnxOpsWave2_nodup ∧
    S_verifiedOnnxOpsWave2_disjoint_wave1 ∧
    S_verifiedOnnxOpsWave2_complete ∧
    S_wave2_nonvacuous :=
  ⟨wave2_paramUnaryCore_sound,
   wave2_compositeUnaryCore_sound,
   wave2_highUnary_sound,
   wave2_passthrough_sound,
   verifiedOnnxOpsWave2_nodup,
   verifiedOnnxOpsWave2_disjoint_wave1,
   verifiedOnnxOpsWave2_complete,
   wave2_nonvacuous⟩

end Vane.Proofs
