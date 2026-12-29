module

import all Vane.Frontend.Lower
import all Vane.Pe
import all Vane.Pool
import Vane.Proofs.E2E.Surface
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimTensorOpsHelpers.Concat2D
import Vane.Proofs.E2E.SimTensorOpsHelpers.Const
public import Vane.Proofs.E2E.SimHelpers.Lowering
import Vane.Proofs.E2E.SimHelpers
import Vane.Proofs.BackendDag.Core.NeNorm

public section

/-!
2D lift / shape helpers and per-primitive step lemmas (`Vane.Proofs.E2E.SimNormActHelpers.ShapeSteps`).
-/

namespace Vane.Proofs.E2E
open Vane.Pe
open Vane.IR
open Vane.Pool
open Vane.Lut
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 1. 2D Lift / Unlift & Shape Helpers
-- ============================================================================

theorem liftOnnxToCoreTensorVal_eq_2DTo3D {x : TensorVal UInt16} {m k : Nat}
    (hSh : x.shape = [m, k]) (hm : m ≥ 2) (hk : k ≥ 1) :
    liftOnnxToCoreTensorVal x = liftOnnxTensorVal2DTo3D x := by
  have hL3Sh : (liftOnnxTensorVal2DTo3D x).shape = [1, m, k] := by
    unfold liftOnnxTensorVal2DTo3D
    cases x with | mk sh data => dsimp only at hSh; subst hSh; rfl
  apply tensorVal_ext_u16
  · rw [liftOnnxToCoreTensorVal_shape, hSh, hL3Sh]
    simp [onnxShapeToCoreShape, hm, hk]
  · intro i hi1 hi2
    have hi0 : i < shapeProd x.shape := by
      rw [liftOnnxToCoreTensorVal_shape, shapeProd_onnxShapeToCoreShape] at hi1; exact hi1
    rw [liftOnnxToCoreTensorVal_data x i hi1 hi0]
    exact (liftOnnxTensorVal2DTo3D_data x hSh i hi2 hi0).symm

theorem unliftOnnxTensorVal3DTo2D_some {m k : Nat} {y3 : TensorVal UInt16}
    (hSh : y3.shape = [1, m, k]) :
    ∃ y : TensorVal UInt16,
      unliftOnnxTensorVal3DTo2D m k y3 = some y ∧
      y.shape = [m, k] ∧
      ∀ (i : Nat) (h1 : i < shapeProd y.shape) (h2 : i < shapeProd y3.shape),
        y.data ⟨i, h1⟩ = y3.data ⟨i, h2⟩ := by
  unfold unliftOnnxTensorVal3DTo2D
  rw [dite_eq_left hSh]
  exact ⟨_, rfl, rfl, fun _ _ _ => rfl⟩

theorem liftOnnxToCoreTensorVal_unlift3DTo2D {m k : Nat} {y3 y : TensorVal UInt16}
    (hm : m ≥ 2) (hk : k ≥ 1) (hSh3 : y3.shape = [1, m, k])
    (hUn : unliftOnnxTensorVal3DTo2D m k y3 = some y) :
    liftOnnxToCoreTensorVal y = y3 := by
  unfold unliftOnnxTensorVal3DTo2D at hUn
  rw [dite_eq_left hSh3] at hUn
  cases hUn
  apply tensorVal_ext_u16
  · simp [liftOnnxToCoreTensorVal, onnxShapeToCoreShape, hm, hk, hSh3]
  · intro i hi1 hi2
    simp [liftOnnxToCoreTensorVal]

theorem onnxShapeToCoreShape_eq_self_of_logicalToDims {sh : List Nat} {d : TensorDims}
    (hLog : logicalToDims? sh = some d) :
    onnxShapeToCoreShape sh = sh := by
  unfold logicalToDims? at hLog
  unfold onnxShapeToCoreShape
  split at hLog <;> simp_all

theorem validateCoreLutShape_coreShape {opName : String} {inShape coreSh : List Nat}
    (hVal : validateCoreLutShape opName inShape = .ok coreSh) :
    coreSh = onnxShapeToCoreShape inShape := by
  unfold validateCoreLutShape at hVal
  cases hLog : logicalToDims? inShape with
  | some d =>
    rw [hLog] at hVal
    obtain ⟨⟨⟩, _, hPure⟩ := except_bind_ok hVal
    cases hPure
    exact (onnxShapeToCoreShape_eq_self_of_logicalToDims hLog).symm
  | none =>
    rw [hLog] at hVal
    match hSh : inShape with
    | [m, k] =>
      dsimp only at hVal
      split at hVal
      · rename_i hCond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
        cases hL3 : logicalToDims? [1, m, k] with
        | none => rw [hL3] at hVal; cases hVal
        | some d3 =>
          rw [hL3] at hVal
          obtain ⟨⟨⟩, _, hPure⟩ := except_bind_ok hVal
          cases hPure
          simp [onnxShapeToCoreShape, hCond.1, hCond.2]
      · cases hVal
    | [] | [_] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      dsimp only at hVal; cases hVal

theorem validateCoreLutShape_dimsSome {opName : String} {inShape coreSh : List Nat}
    (hVal : validateCoreLutShape opName inShape = .ok coreSh) :
    (onnxShapeToDims? inShape).isSome = true := by
  unfold validateCoreLutShape at hVal
  cases hLog : logicalToDims? inShape with
  | some d =>
    rw [onnxShapeToDims?_of_logicalToDims? hLog]; rfl
  | none =>
    rw [hLog] at hVal
    match hSh : inShape with
    | [m, k] =>
      dsimp only at hVal
      split at hVal
      · rename_i hCond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
        cases hL3 : logicalToDims? [1, m, k] with
        | none => rw [hL3] at hVal; cases hVal
        | some d3 =>
          rw [onnxShapeToDims?_eq_logicalToDims?_core]
          simp [onnxShapeToCoreShape, hCond.1, hCond.2, hL3]
      · cases hVal
    | [] | [_] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      dsimp only at hVal; cases hVal

theorem validateCoreLutShape_all_pos {opName : String} {inShape coreSh : List Nat}
    (hVal : validateCoreLutShape opName inShape = .ok coreSh) :
    inShape.all (· > 0) = true := by
  unfold validateCoreLutShape at hVal
  cases hLog : logicalToDims? inShape with
  | some d => exact logicalToDims?_all_pos hLog
  | none =>
    rw [hLog] at hVal
    match hSh : inShape with
    | [m, k] =>
      dsimp only at hVal
      split at hVal
      · rename_i hCond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
        omega
      · cases hVal
    | [] | [_] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      dsimp only at hVal; cases hVal

theorem validateTensorDims_bounds {d : TensorDims} {label : String}
    (h : validateTensorDims d label = .ok ()) :
    0 < d.c ∧ d.c ≤ 65535 ∧ 0 < d.h ∧ d.h ≤ 65535 ∧ 0 < d.w ∧ d.w ≤ 65535 := by
  unfold validateTensorDims at h
  obtain ⟨h1, h⟩ := except_ite_throw_ok h
  obtain ⟨h2, h⟩ := except_ite_throw_ok h
  obtain ⟨h3, _⟩ := except_ite_throw_ok h
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at h1 h2 h3
  omega

-- ============================================================================
-- 2. Per-Primitive Step Lemmas (Pointwise LUT/Unary, Reduce, Binary)
-- ============================================================================

/-- Shared `validateCoreLutShape` dispatch for 1-input pointwise CoreIR ops (`evalOnnxCoreLutTensor`
    and `evalOnnxCoreUnaryTensor`): handles direct `logicalToDims? inShape = some d` and 2D
    `[m, k]` (`m ≥ 2`) lift-eval-unlift once. -/
private theorem evalOnnxCorePointwise_step
    {opName : String} {inShape coreSh : List Nat} {inVid : ValueId}
    {envCur : Env CoreQuantScalar} {xOnnx : TensorVal UInt16}
    {evalCore : TensorVal UInt16 → TensorType → Option (List (TensorVal UInt16))}
    {P : TensorVal UInt16 → Prop}
    (hVal : validateCoreLutShape opName inShape = .ok coreSh)
    (hXSh : xOnnx.shape = inShape)
    (hEnv : envCur inVid = some (liftFp16Tensor (liftOnnxToCoreTensorVal xOnnx)))
    (hCore : ∀ (d : TensorDims), logicalToDims? coreSh = some d →
      ∀ (xCore : TensorVal UInt16), xCore.shape = coreSh →
      envCur inVid = some (liftFp16Tensor xCore) →
      ∃ yCore : TensorVal UInt16,
        yCore.shape = coreSh ∧
        evalCore xCore { shape := coreSh.toArray, dtype := .fp16 } = some [yCore] ∧
        P yCore) :
    ∃ yOnnx : TensorVal UInt16,
      yOnnx.shape = inShape ∧
      P (liftOnnxToCoreTensorVal yOnnx) ∧
      ((∃ d, logicalToDims? inShape = some d ∧ validateTensorDims d opName = .ok () ∧
          coreSh = inShape ∧
          evalCore xOnnx { shape := coreSh.toArray, dtype := .fp16 } = some [yOnnx]) ∨
       (∃ m k d3, logicalToDims? inShape = none ∧ inShape = [m, k] ∧ m ≥ 2 ∧ k ≥ 1 ∧
          coreSh = [1, m, k] ∧ logicalToDims? [1, m, k] = some d3 ∧
          validateTensorDims d3 opName = .ok () ∧
          (liftOnnxTensorVal2DTo3D xOnnx).shape = [1, m, k] ∧
          evalCore (liftOnnxTensorVal2DTo3D xOnnx) { shape := #[1, m, k], dtype := .fp16 } =
            some [liftOnnxToCoreTensorVal yOnnx] ∧
          unliftOnnxTensorVal3DTo2D m k (liftOnnxToCoreTensorVal yOnnx) = some yOnnx)) := by
  unfold validateCoreLutShape at hVal
  cases hLog : logicalToDims? inShape with
  | some d =>
    rw [hLog] at hVal
    obtain ⟨⟨⟩, hVDims, hPure⟩ := except_bind_ok hVal
    cases hPure
    have hCoreEq := onnxShapeToCoreShape_eq_self_of_logicalToDims hLog
    have hLiftX : liftOnnxToCoreTensorVal xOnnx = xOnnx :=
      liftOnnxToCoreTensorVal_eq_self xOnnx (by rw [hXSh, hCoreEq])
    rw [hLiftX] at hEnv
    obtain ⟨yOnnx, hYSh, hCoreEval, hP⟩ := hCore d hLog xOnnx hXSh hEnv
    have hLiftY : liftOnnxToCoreTensorVal yOnnx = yOnnx :=
      liftOnnxToCoreTensorVal_eq_self yOnnx (by rw [hYSh, hCoreEq])
    exact ⟨yOnnx, hYSh, by rw [hLiftY]; exact hP, Or.inl ⟨d, rfl, hVDims, rfl, hCoreEval⟩⟩
  | none =>
    rw [hLog] at hVal
    match hSh : inShape with
    | [m, k] =>
      dsimp only at hVal
      split at hVal
      · rename_i hCond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
        cases hLog3 : logicalToDims? [1, m, k] with
        | none => rw [hLog3] at hVal; cases hVal
        | some d3 =>
          rw [hLog3] at hVal
          obtain ⟨⟨⟩, hVDims, hPure⟩ := except_bind_ok hVal
          cases hPure
          have hLiftX : liftOnnxToCoreTensorVal xOnnx = liftOnnxTensorVal2DTo3D xOnnx :=
            liftOnnxToCoreTensorVal_eq_2DTo3D hXSh hCond.1 hCond.2
          rw [hLiftX] at hEnv
          have hX3Sh : (liftOnnxTensorVal2DTo3D xOnnx).shape = [1, m, k] := by
            unfold liftOnnxTensorVal2DTo3D
            cases xOnnx with | mk sh data => dsimp only at hXSh; subst hXSh; rfl
          obtain ⟨y3, hY3Sh, hCoreEval, hP⟩ :=
            hCore d3 hLog3 (liftOnnxTensorVal2DTo3D xOnnx) hX3Sh hEnv
          obtain ⟨yOnnx, hUn, hYSh, _⟩ := unliftOnnxTensorVal3DTo2D_some (m := m) (k := k) hY3Sh
          have hLiftY : liftOnnxToCoreTensorVal yOnnx = y3 :=
            liftOnnxToCoreTensorVal_unlift3DTo2D hCond.1 hCond.2 hY3Sh hUn
          exact ⟨yOnnx, hYSh, by rw [hLiftY]; exact hP,
            Or.inr ⟨m, k, d3, rfl, rfl, hCond.1, hCond.2, rfl, hLog3, hVDims, hX3Sh,
              by rw [hLiftY]; exact hCoreEval, by rw [hLiftY]; exact hUn⟩⟩
      · cases hVal
    | [] | [_] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      dsimp only at hVal; cases hVal

/-- One-step simulation for any unshifted general NE LUT (`Gelu`, `Reciprocal`, `Sqrt`, `Exp`,
    `Rsqrt`), covering 4D/3D/2D `[1, C]` and lifted 2D `[M, K]` (`M ≥ 2`). -/
theorem evalOnnxCoreLutTensor_step
    {opName nodeName : String} {lspec : Lut.LutSpec}
    {inShape coreSh : List Nat} {inVid outVid : ValueId}
    {envCur : Env CoreQuantScalar} {xOnnx : TensorVal UInt16}
    (hVal : validateCoreLutShape opName inShape = .ok coreSh)
    (hLut : checkUnshiftedGeneralLut opName lspec = .ok ())
    (hXSh : xOnnx.shape = inShape)
    (hEnv : envCur inVid = some (liftFp16Tensor (liftOnnxToCoreTensorVal xOnnx))) :
    ∃ yOnnx : TensorVal UInt16,
      evalOnnxCoreLutTensor opName (.lut lspec) xOnnx = .ok yOnnx ∧
      yOnnx.shape = inShape ∧
      (∀ idx, isF16NaN (yOnnx.data idx) = false) ∧
      let lutNd : IRNode CoreOp := {
        name := nodeName
        op := .lut (.lut lspec)
        inputs := #[inVid]
        outputs := #[(outVid, { shape := coreSh.toArray, dtype := .fp16 })]
      }
      evalNode onnxCoreQuantSem envCur lutNd =
        some (Env.set envCur outVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) ∧
      evalNode coreFp16QuantSem envCur lutNd =
        some (Env.set envCur outVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
  unfold checkUnshiftedGeneralLut at hLut
  cases hExt : extractNeActOp? (.lut lspec) with
  | none => rw [hExt] at hLut; cases hLut
  | some actOp =>
    rw [hExt] at hLut
    cases actOp with
    | generalLut tbl preScale shift? =>
      cases shift? with
      | some _ => cases hLut
      | none =>
        let lutNd : IRNode CoreOp := {
          name := nodeName
          op := .lut (.lut lspec)
          inputs := #[inVid]
          outputs := #[(outVid, { shape := coreSh.toArray, dtype := .fp16 })]
        }
        obtain ⟨yOnnx, hYSh, ⟨hNdOnnx, hNdCore, hYCoreNN⟩, hEvalCases⟩ :=
          evalOnnxCorePointwise_step (evalCore := evalCoreLutVal (.lut lspec))
            (P := fun yCore =>
              evalNode onnxCoreQuantSem envCur lutNd = some (Env.set envCur outVid (liftFp16Tensor yCore)) ∧
              evalNode coreFp16QuantSem envCur lutNd = some (Env.set envCur outVid (liftFp16Tensor yCore)) ∧
              ∀ idx, isF16NaN (yCore.data idx) = false)
            hVal hXSh hEnv fun d hLog xCore hXCoreSh hEnvC => by
              let yCore := tensorToTensorValLogical coreSh d hLog
                (fun ch r col => (NeActOpDesc.generalLut tbl preScale none).eval
                  (tensorValToTensorLogical d xCore (hXCoreSh ▸ hLog) ch r col))
              have hCoreEval : coreFp16EvalCompute (.lut (.lut lspec)) [xCore]
                  [{ shape := coreSh.toArray, dtype := .fp16 }] = some [yCore] :=
                evalCoreLutVal_any (.lut lspec) (.generalLut tbl preScale none) hExt coreSh d hLog xCore hXCoreSh
              have hOnnxEval : onnxCoreEvalCompute (.lut (.lut lspec)) [xCore]
                  [{ shape := coreSh.toArray, dtype := .fp16 }] = some [yCore] := by
                have h := evalCoreLutVal_onnx (.lut lspec) (.generalLut tbl preScale none) hExt coreSh d hLog xCore hXCoreSh
                simpa [yCore, onnxNeActEval] using h
              refine ⟨yCore, rfl, hCoreEval,
                evalSingleOutputNode_sem onnxCoreQuantSem envCur lutNd [liftFp16Tensor xCore]
                  outVid { shape := coreSh.toArray, dtype := .fp16 } yCore rfl
                  (by simp [lutNd, lookupAll, hEnvC])
                  (by simp [lutNd, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
                        unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor, hOnnxEval])
                  (by simp [yCore, tensorToTensorValLogical]),
                evalSingleOutputNode_sem coreFp16QuantSem envCur lutNd [liftFp16Tensor xCore]
                  outVid { shape := coreSh.toArray, dtype := .fp16 } yCore rfl
                  (by simp [lutNd, lookupAll, hEnvC])
                  (by simp [lutNd, coreFp16QuantSem, mkCoreSemantics, coreFp16QuantEvalCompute,
                        unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor, hCoreEval])
                  (by simp [yCore, tensorToTensorValLogical]),
                fun idx => isF16NaN_lutTable_eval tbl preScale none _ false⟩
        have hYNN : ∀ idx, isF16NaN (yOnnx.data idx) = false := fun idx => by
          have hiC : idx.val < shapeProd (liftOnnxToCoreTensorVal yOnnx).shape := by
            rw [liftOnnxToCoreTensorVal_shape, shapeProd_onnxShapeToCoreShape]; exact idx.isLt
          rw [← liftOnnxToCoreTensorVal_data yOnnx idx.val hiC idx.isLt]
          exact hYCoreNN ⟨idx.val, hiC⟩
        refine ⟨yOnnx, ?_, hYSh, hYNN, hNdOnnx, hNdCore⟩
        rcases hEvalCases with ⟨d, hLog, hVDims, rfl, hCoreEval⟩ |
            ⟨m, k, d3, hLog, rfl, hm, hk, rfl, hLog3, hVDims, hX3Sh, hCoreEval, hUn⟩
        · unfold evalOnnxCoreLutTensor
          rw [hXSh, hLog]
          simp only [bind, Except.bind, hVDims, hCoreEval, pure, Except.pure]
        · unfold evalOnnxCoreLutTensor
          rw [hXSh, hLog]
          simp only [hm, hk, decide_true, Bool.and_self, ↓reduceIte, hX3Sh, hLog3,
            bind, Except.bind, hVDims, hCoreEval, hUn, pure, Except.pure]
    | copy | relu | relu6 | clip _ _ | abs | sign | threshold _
    | thresholdedRelu _ | clampMax _ | clampMin _ => cases hLut

/-- One-step simulation for single-node PE unary ops (`.square`, `.scalarAdd epsBits`) under
    `evalOnnxCoreUnaryTensor`, covering 4D/3D/2D `[1, C]` and lifted 2D `[M, K]` (`M ≥ 2`). -/
theorem evalOnnxCoreUnaryTensor_step
    {opName nodeName : String} {uop : ElemUnaryOp} {dagOp : DagNodeOp}
    {inShape coreSh : List Nat} {inVid outVid : ValueId}
    {envCur : Env CoreQuantScalar} {xOnnx : TensorVal UInt16}
    (hDag : coreUnaryToDagOp? uop = some dagOp)
    (hVal : validateCoreLutShape opName inShape = .ok coreSh)
    (hXSh : xOnnx.shape = inShape)
    (hEnv : envCur inVid = some (liftFp16Tensor (liftOnnxToCoreTensorVal xOnnx))) :
    ∃ yOnnx : TensorVal UInt16,
      evalOnnxCoreUnaryTensor opName uop xOnnx = .ok yOnnx ∧
      yOnnx.shape = inShape ∧
      let uNd : IRNode CoreOp := {
        name := nodeName
        op := .elemUnary uop
        inputs := #[inVid]
        outputs := #[(outVid, { shape := coreSh.toArray, dtype := .fp16 })]
      }
      evalNode onnxCoreQuantSem envCur uNd =
        some (Env.set envCur outVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
  let uNd : IRNode CoreOp := {
    name := nodeName
    op := .elemUnary uop
    inputs := #[inVid]
    outputs := #[(outVid, { shape := coreSh.toArray, dtype := .fp16 })]
  }
  obtain ⟨yOnnx, hYSh, hNdOnnx, hEvalCases⟩ :=
    evalOnnxCorePointwise_step (evalCore := evalCoreUnaryVal uop)
      (P := fun yCore =>
        evalNode onnxCoreQuantSem envCur uNd = some (Env.set envCur outVid (liftFp16Tensor yCore)))
      hVal hXSh hEnv fun d hLog xCore hXCoreSh hEnvC => by
        let yCore := tensorToTensorValLogical coreSh d hLog
          (fun ch r col => evalDagUnaryOp dagOp
            (tensorValToTensorLogical d xCore (hXCoreSh ▸ hLog) ch r col))
        have hDtF : (DType.fp16 != DType.fp16) = false := rfl
        have hCoreEval : evalCoreUnaryVal uop xCore { shape := coreSh.toArray, dtype := .fp16 } =
            some [yCore] := by
          unfold evalCoreUnaryVal
          simp only [hDtF, Bool.false_eq_true, ↓reduceIte, List.toList_toArray]
          split
          · rename_i hN; rw [hLog] at hN; cases hN
          · rename_i d' hLog'
            have hEq : d' = d := Option.some.inj (hLog'.symm.trans hLog)
            subst hEq
            simp only [hXCoreSh, ↓reduceDIte, hDag]
            rfl
        refine ⟨yCore, rfl, hCoreEval,
          evalSingleOutputNode_sem onnxCoreQuantSem envCur uNd [liftFp16Tensor xCore]
            outVid { shape := coreSh.toArray, dtype := .fp16 } yCore rfl
            (by simp [uNd, lookupAll, hEnvC])
            (by simp [uNd, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
                  coreFp16QuantEvalCompute, unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor,
                  coreFp16EvalCompute, hCoreEval])
            (by simp [yCore, tensorToTensorValLogical])⟩
  refine ⟨yOnnx, ?_, hYSh, hNdOnnx⟩
  rcases hEvalCases with ⟨d, hLog, hVDims, rfl, hCoreEval⟩ |
      ⟨m, k, d3, hLog, rfl, hm, hk, rfl, hLog3, hVDims, hX3Sh, hCoreEval, hUn⟩
  · unfold evalOnnxCoreUnaryTensor
    rw [hXSh, hLog]
    simp only [bind, Except.bind, hVDims, hCoreEval, pure, Except.pure]
  · unfold evalOnnxCoreUnaryTensor
    rw [hXSh, hLog]
    simp only [hm, hk, decide_true, Bool.and_self, ↓reduceIte, hX3Sh, hLog3,
      bind, Except.bind, hVDims, hCoreEval, hUn, pure, Except.pure]

/-- Any valid PE unary op produces strictly non-NaN FP16 outputs under `evalOnnxCoreUnaryTensor`. -/
theorem evalOnnxCoreUnaryTensor_nonNaN
    {opName : String} {uop : ElemUnaryOp} {dagOp : DagNodeOp}
    {xOnnx yOnnx : TensorVal UInt16}
    (hDag : coreUnaryToDagOp? uop = some dagOp)
    (hValid : dagOp.Valid)
    (hEval : evalOnnxCoreUnaryTensor opName uop xOnnx = .ok yOnnx) :
    ∀ idx, isF16NaN (yOnnx.data idx) = false := by
  have hCoreNN : ∀ {x y : TensorVal UInt16} {outTy : TensorType},
      evalCoreUnaryVal uop x outTy = some [y] →
      ∀ idx, isF16NaN (y.data idx) = false := by
    intro x y outTy hEv
    unfold evalCoreUnaryVal at hEv
    split at hEv
    · cases hEv
    · split at hEv
      · cases hEv
      · split at hEv
        · rw [hDag] at hEv; cases hEv
          intro idx
          dsimp only [tensorToTensorValLogical]
          exact isF16NaN_false_of_neNorm (neNorm_evalDagUnaryOp hValid _)
        · cases hEv
  unfold evalOnnxCoreUnaryTensor at hEval
  cases hLog : logicalToDims? xOnnx.shape with
  | some d =>
    rw [hLog] at hEval
    obtain ⟨⟨⟩, _, hEval⟩ := except_bind_ok hEval
    cases hEv : evalCoreUnaryVal uop xOnnx { shape := xOnnx.shape.toArray, dtype := .fp16 } with
    | none => simp [hEv] at hEval
    | some ys =>
      cases ys with
      | nil => simp [hEv] at hEval
      | cons y ys' =>
        cases ys' with
        | nil =>
          simp only [hEv, pure, Except.pure, Except.ok.injEq] at hEval
          subst hEval; exact hCoreNN hEv
        | cons _ _ => simp [hEv] at hEval
  | none =>
    rw [hLog] at hEval
    dsimp only at hEval
    split at hEval
    · rename_i m k _
      split at hEval
      · cases hLog3 : logicalToDims? (liftOnnxTensorVal2DTo3D xOnnx).shape with
        | none => simp [hLog3] at hEval
        | some d3 =>
          simp only [hLog3] at hEval
          obtain ⟨⟨⟩, _, hEval⟩ := except_bind_ok hEval
          cases hEv3 : evalCoreUnaryVal uop (liftOnnxTensorVal2DTo3D xOnnx) { shape := #[1, m, k], dtype := .fp16 } with
          | none => simp [hEv3] at hEval
          | some ys =>
            cases ys with
            | nil => simp [hEv3] at hEval
            | cons y3 ys' =>
              cases ys' with
              | nil =>
                simp only [hEv3] at hEval
                cases hUn : unliftOnnxTensorVal3DTo2D m k y3 with
                | none => simp [hUn] at hEval
                | some y =>
                  simp only [hUn, pure, Except.pure, Except.ok.injEq] at hEval
                  subst hEval
                  unfold unliftOnnxTensorVal3DTo2D at hUn
                  split at hUn
                  · cases hUn; intro idx; exact hCoreNN hEv3 _
                  · cases hUn
              | cons _ _ => simp [hEv3] at hEval
      · cases hEval
    · cases hEval

/-- One-step simulation for `evalOnnxCoreReduceTensor` with `op ∈ {.mean, .max, .invSum}` and
    `eps = 0`, covering PE reduce, NE channel reduce, NE channel `.invSum`, and 2D `[M, K]` lift. -/
theorem evalOnnxCoreReduceTensor_step
    {opName nodeName : String} {op : ReduceOp}
    {inShape redOnnxSh redCoreSh : List Nat} {axes emitAxes : Array Nat}
    {inVid outVid : ValueId} {envCur : Env CoreQuantScalar} {xOnnx : TensorVal UInt16}
    (hOpAllowed : op = .mean ∨ op = .max ∨ op = .invSum)
    (hRes : resolveCoreReduceStep opName op inShape axes = .ok (redOnnxSh, redCoreSh, emitAxes))
    (hXSh : xOnnx.shape = inShape)
    (hEnv : envCur inVid = some (liftFp16Tensor (liftOnnxToCoreTensorVal xOnnx))) :
    ∃ yOnnx : TensorVal UInt16,
      evalOnnxCoreReduceTensor opName op axes 0 xOnnx = .ok yOnnx ∧
      yOnnx.shape = redOnnxSh ∧
      (∀ idx, isF16NaN (yOnnx.data idx) = false) ∧
      let redNd : IRNode CoreOp := {
        name := nodeName
        op := .reduce op emitAxes true 0
        inputs := #[inVid]
        outputs := #[(outVid, { shape := redCoreSh.toArray, dtype := .fp16 })]
      }
      evalNode onnxCoreQuantSem envCur redNd =
        some (Env.set envCur outVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
  have hNoEps : op.usesEps = false := by
    rcases hOpAllowed with rfl | rfl | rfl <;> rfl
  have hMkNode : ∀ (xCore yCore : TensorVal UInt16),
      evalCoreReduceVal op emitAxes true 0 xCore { shape := redCoreSh.toArray, dtype := .fp16 } = some [yCore] →
      yCore.shape = redCoreSh →
      envCur inVid = some (liftFp16Tensor xCore) →
      evalNode onnxCoreQuantSem envCur {
        name := nodeName
        op := .reduce op emitAxes true 0
        inputs := #[inVid]
        outputs := #[(outVid, { shape := redCoreSh.toArray, dtype := .fp16 })]
      } = some (Env.set envCur outVid (liftFp16Tensor yCore)) := by
    intro xCore yCore hEval hYCoreSh hEC
    exact evalSingleOutputNode_sem onnxCoreQuantSem envCur {
      name := nodeName
      op := .reduce op emitAxes true 0
      inputs := #[inVid]
      outputs := #[(outVid, { shape := redCoreSh.toArray, dtype := .fp16 })]
    } [liftFp16Tensor xCore] outVid { shape := redCoreSh.toArray, dtype := .fp16 } yCore rfl
      (by simp [lookupAll, hEC])
      (by simp [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
            coreFp16QuantEvalCompute, unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor,
            coreFp16EvalCompute, hEval])
      (by simpa using hYCoreSh)
  unfold resolveCoreReduceStep at hRes
  dsimp only at hRes
  cases hLog : logicalToDims? inShape with
  | some d =>
    rw [hLog] at hRes
    obtain ⟨⟨⟩, hVDims, hRes⟩ := except_bind_ok hRes
    have hBounds := validateTensorDims_bounds hVDims
    cases hLogOut : logicalToDims? (onnxReduceKeepDimsShape inShape axes) with
    | none => rw [hLogOut] at hRes; cases hRes
    | some outD =>
      rw [hLogOut] at hRes
      cases hParseAx : parseCoreReduceAxesLogical? inShape.length axes with
      | none => rw [hParseAx] at hRes; cases hRes
      | some rcRhRw =>
        rcases rcRhRw with ⟨rc, rh, rw_⟩
        rw [hParseAx] at hRes
        obtain ⟨hExpShNe, hRes⟩ := except_ite_throw_ok hRes
        have hExpSh : expectedReduceLogicalShape? inShape rc rh rw_ =
            some (onnxReduceKeepDimsShape inShape axes) := by
          simpa using hExpShNe
        obtain ⟨hDimsNe, hRes⟩ := except_ite_throw_ok hRes
        have hDimsOk : (outD.c != (if rc then 1 else d.c) || outD.h != (if rh then 1 else d.h) ||
            outD.w != (if rw_ then 1 else d.w)) = false := hDimsNe
        have hCoreEqIn := onnxShapeToCoreShape_eq_self_of_logicalToDims hLog
        have hCoreEqOut := onnxShapeToCoreShape_eq_self_of_logicalToDims hLogOut
        have hLiftX : liftOnnxToCoreTensorVal xOnnx = xOnnx :=
          liftOnnxToCoreTensorVal_eq_self xOnnx (by rw [hXSh, hCoreEqIn])
        rw [hLiftX] at hEnv
        have hWrapVal : ∀ (t : Tensor UInt16 outD),
            evalCoreReduceTensor? op rc rh rw_ 0 d outD
              (tensorValToTensorLogical d xOnnx (hXSh.symm ▸ hLog)) = some t →
            (∀ ch r col, isF16NaN (t ch r col) = false) →
            redOnnxSh = onnxReduceKeepDimsShape inShape axes →
            redCoreSh = onnxReduceKeepDimsShape inShape axes →
            emitAxes = axes →
            ∃ yOnnx : TensorVal UInt16,
              evalOnnxCoreReduceTensor opName op axes 0 xOnnx = .ok yOnnx ∧
              yOnnx.shape = redOnnxSh ∧
              (∀ idx, isF16NaN (yOnnx.data idx) = false) ∧
              evalNode onnxCoreQuantSem envCur {
                name := nodeName
                op := .reduce op emitAxes true 0
                inputs := #[inVid]
                outputs := #[(outVid, { shape := redCoreSh.toArray, dtype := .fp16 })]
              } = some (Env.set envCur outVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
          intro t hT hTNN hRO hRC hEA
          subst hRO hRC hEA
          let yOnnx := tensorToTensorValLogical (onnxReduceKeepDimsShape inShape emitAxes) outD hLogOut t
          have hDtF : (DType.fp16 != DType.fp16) = false := rfl
          have hLogX : logicalToDims? xOnnx.shape = some d := by rw [hXSh]; exact hLog
          have hRedVal : evalCoreReduceVal op emitAxes true 0 xOnnx
              { shape := (onnxReduceKeepDimsShape inShape emitAxes).toArray, dtype := .fp16 } = some [yOnnx] := by
            unfold evalCoreReduceVal
            simp only [Bool.not_true, hDtF, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
              List.toList_toArray]
            split
            · rename_i d' outD' rc' rh' rw' hIn' hOut' hPA'
              have hdEq : d' = d := Option.some.inj (hIn'.symm.trans hLogX)
              have hoEq : outD' = outD := Option.some.inj (hOut'.symm.trans hLogOut)
              rw [hXSh] at hPA'
              have hAxEq : (rc', rh', rw') = (rc, rh, rw_) := Option.some.inj (hPA'.symm.trans hParseAx)
              rcases Prod.mk.inj hAxEq with ⟨rfl, hAxEq2⟩
              rcases Prod.mk.inj hAxEq2 with ⟨rfl, rfl⟩
              rcases hdEq with rfl
              rcases hoEq with rfl
              simp only [hXSh, hExpSh, beq_self_eq_true, ↓reduceIte]
              rw [show tensorValToTensorLogical d' xOnnx hIn' =
                tensorValToTensorLogical d' xOnnx (hXSh.symm ▸ hLog) from rfl, hT]
              rfl
            · rename_i hContra
              exact False.elim (hContra d outD rc rh rw_ hLogX hLogOut (by rw [hXSh]; exact hParseAx))
          have hLiftY : liftOnnxToCoreTensorVal yOnnx = yOnnx :=
            liftOnnxToCoreTensorVal_eq_self yOnnx (by simp [yOnnx, tensorToTensorValLogical, hCoreEqOut])
          refine ⟨yOnnx, ?_, rfl, fun idx => hTNN _ _ _, by rw [hLiftY]; exact hMkNode xOnnx yOnnx hRedVal rfl hEnv⟩
          unfold evalOnnxCoreReduceTensor
          rw [hXSh, hLog]
          simp only [bind, Except.bind, hVDims, hRedVal, pure, Except.pure]
        by_cases hPe : (rw_ || d.w == 1) = true
        · simp only [hPe, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hRes
          rcases hRes with ⟨rfl, rfl, rfl⟩
          have hT : evalCoreReduceTensor? op rc rh rw_ 0 d outD
              (tensorValToTensorLogical d xOnnx (hXSh.symm ▸ hLog)) =
              some (peReduceEvalTensor d outD rc rh
                (peReduceKindOf op ((if rc then d.c else 1) * (if rh then d.h else 1) * d.w) 0)
                (tensorValToTensorLogical d xOnnx (hXSh.symm ▸ hLog))) := by
            unfold evalCoreReduceTensor?
            simp only [hDimsOk, Bool.false_eq_true, ↓reduceIte, hPe, hNoEps, Bool.not_false,
              Bool.true_or, hBounds.2.1, hBounds.2.2.2.1, hBounds.2.2.2.2.2, decide_true,
              Bool.and_self]
          exact hWrapVal _ hT (fun ch r col => isF16NaN_evalPeReduceCell _ _ _ _ _) rfl rfl rfl
        · have hPeF : (rw_ || d.w == 1) = false := Bool.eq_false_iff.mpr hPe
          simp only [hPeF, Bool.false_eq_true, ↓reduceIte] at hRes
          by_cases hCh : (rc && !rh && !rw_ && decide (d.w > 1)) = true
          · simp only [hCh, ↓reduceIte] at hRes
            rcases hOpAllowed with rfl | rfl | rfl
            · dsimp only at hRes
              split at hRes
              · rename_i hCLe
                cases hRes
                have hT : evalCoreReduceTensor? .mean rc rh rw_ 0 d outD
                    (tensorValToTensorLogical d xOnnx (hXSh.symm ▸ hLog)) =
                    some (fun _ r col => evalNeChannelReducePixel d.c (.sum (invF16 d.c))
                      (fun ch y x => if hc : ch < d.c ∧ y < d.h ∧ x < d.w then
                        tensorValToTensorLogical d xOnnx (hXSh.symm ▸ hLog) ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
                        else 0x0000) r.val col.val) := by
                  unfold evalCoreReduceTensor?
                  simp only [hDimsOk, Bool.false_eq_true, ↓reduceIte, hPeF, hCh,
                    ReduceOp.isNeChannelSupported, hCLe, hBounds.2.1]
                exact hWrapVal _ hT (fun _ r col =>
                  isF16NaN_false_of_neNorm (neNorm_evalNeChannelReducePixel _ _ _ _ _)) rfl rfl rfl
              · cases hRes
            · cases hRes
              have hT : evalCoreReduceTensor? .max rc rh rw_ 0 d outD
                  (tensorValToTensorLogical d xOnnx (hXSh.symm ▸ hLog)) =
                  some (fun _ r col => evalNeChannelReducePixel d.c .max
                    (fun ch y x => if hc : ch < d.c ∧ y < d.h ∧ x < d.w then
                      tensorValToTensorLogical d xOnnx (hXSh.symm ▸ hLog) ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
                      else 0x0000) r.val col.val) := by
                unfold evalCoreReduceTensor?
                simp only [hDimsOk, Bool.false_eq_true, ↓reduceIte, hPeF, hCh,
                  ReduceOp.isNeChannelSupported, hBounds.2.1]
              exact hWrapVal _ hT (fun _ r col =>
                isF16NaN_false_of_neNorm (neNorm_evalNeChannelReducePixel _ _ _ _ _)) rfl rfl rfl
            · dsimp only at hRes
              obtain ⟨⟨⟩, hInvLut, hPure⟩ := except_bind_ok hRes
              cases hPure
              unfold checkUnshiftedGeneralLut at hInvLut
              cases hExtInv : extractNeActOp? (.lut .inverse) with
              | none => rw [hExtInv] at hInvLut; cases hInvLut
              | some actOp =>
                rw [hExtInv] at hInvLut
                cases actOp with
                | generalLut tbl preScale shift? =>
                  cases shift? with
                  | some _ => cases hInvLut
                  | none =>
                    have hT : evalCoreReduceTensor? .invSum rc rh rw_ 0 d outD
                        (tensorValToTensorLogical d xOnnx (hXSh.symm ▸ hLog)) =
                        some (fun _ r col => evalDagUnaryOp (.neAct (.generalLut tbl preScale none))
                          (evalNeChannelReducePixel d.c (.sum 0x3c00)
                            (fun ch y x => if hc : ch < d.c ∧ y < d.h ∧ x < d.w then
                              tensorValToTensorLogical d xOnnx (hXSh.symm ▸ hLog) ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
                              else 0x0000) r.val col.val)) := by
                      unfold evalCoreReduceTensor?
                      simp only [hDimsOk, Bool.false_eq_true, ↓reduceIte, hPeF, hCh,
                        ReduceOp.isNeChannelSupported, hBounds.2.1, hExtInv]
                    exact hWrapVal _ hT (fun _ r col => by
                      dsimp only [evalDagUnaryOp, NeActOpDesc.eval]
                      exact isF16NaN_lutTable_eval tbl preScale none _ false) rfl rfl rfl
                | copy | relu | relu6 | clip _ _ | abs | sign | threshold _
                | thresholdedRelu _ | clampMax _ | clampMin _ => cases hInvLut
          · have hChF : (rc && !rh && !rw_ && decide (d.w > 1)) = false := Bool.eq_false_iff.mpr hCh
            simp only [hChF, Bool.false_eq_true, ↓reduceIte] at hRes
            cases hRes
  | none =>
    rw [hLog] at hRes
    match hSh : inShape with
    | [m, k] =>
      dsimp only at hRes
      split at hRes
      · rename_i hCond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
        rcases hCond with ⟨⟨⟨hm, hk⟩, hNeEmpty⟩, hAll1⟩
        cases hLog3 : logicalToDims? [1, m, k] with
        | none => rw [hLog3] at hRes; cases hRes
        | some d3 =>
          rw [hLog3] at hRes
          obtain ⟨⟨⟩, hVDims, hPure⟩ := except_bind_ok hRes
          cases hPure
          have hBounds := validateTensorDims_bounds hVDims
          have hD3Eq : d3 = { c := m, h := 1, w := k } := by
            unfold logicalToDims? at hLog3
            have hPos : (decide (1 > 0) && decide (m > 0) && decide (k > 0)) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
            simp only [hPos, ↓reduceIte, Nat.one_mul, Option.some.injEq] at hLog3
            exact hLog3.symm
          have hLogOut3 : logicalToDims? [1, m, 1] = some { c := m, h := 1, w := 1 } := by
            unfold logicalToDims?
            have hm0 : m ≠ 0 := by omega
            simp [hm0]
          have hLiftX : liftOnnxToCoreTensorVal xOnnx = liftOnnxTensorVal2DTo3D xOnnx :=
            liftOnnxToCoreTensorVal_eq_2DTo3D hXSh hm hk
          rw [hLiftX] at hEnv
          have hX3Sh : (liftOnnxTensorVal2DTo3D xOnnx).shape = [1, m, k] := by
            unfold liftOnnxTensorVal2DTo3D
            cases xOnnx with | mk sh data => dsimp only at hXSh; subst hXSh; rfl
          let outD3 : TensorDims := { c := m, h := 1, w := 1 }
          have hT3 : evalCoreReduceTensor? op false false true 0 d3 outD3
              (tensorValToTensorLogical d3 (liftOnnxTensorVal2DTo3D xOnnx) (hX3Sh.symm ▸ hLog3)) =
              some (peReduceEvalTensor d3 outD3 false false
                (peReduceKindOf op (1 * 1 * d3.w) 0)
                (tensorValToTensorLogical d3 (liftOnnxTensorVal2DTo3D xOnnx) (hX3Sh.symm ▸ hLog3))) := by
            unfold evalCoreReduceTensor?
            have hB : (decide (d3.c ≤ 65535) && decide (d3.h ≤ 65535) && decide (d3.w ≤ 65535)) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
            have hB2 : (decide (m ≤ 65535) && decide (1 ≤ 65535) && decide (k ≤ 65535)) = true := by
              simpa [hD3Eq] using hB
            simp only [hD3Eq, outD3, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false,
              Bool.or_false, Bool.true_or, hNoEps, Bool.not_false, hB2, Bool.and_true]
          let y3 := tensorToTensorValLogical [1, m, 1] outD3 hLogOut3
            (peReduceEvalTensor d3 outD3 false false (peReduceKindOf op (1 * 1 * d3.w) 0)
              (tensorValToTensorLogical d3 (liftOnnxTensorVal2DTo3D xOnnx) (hX3Sh.symm ▸ hLog3)))
          have hDtF : (DType.fp16 != DType.fp16) = false := rfl
          have hLogX3 : logicalToDims? (liftOnnxTensorVal2DTo3D xOnnx).shape = some d3 := by
            rw [hX3Sh]; exact hLog3
          have hPA : parseCoreReduceAxesLogical? 3 #[2] = some (false, false, true) := by
            simp [parseCoreReduceAxesLogical?]
          have hRedVal3 : evalCoreReduceVal op #[2] true 0 (liftOnnxTensorVal2DTo3D xOnnx)
              { shape := #[1, m, 1], dtype := .fp16 } = some [y3] := by
            unfold evalCoreReduceVal
            simp only [Bool.not_true, hDtF, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
              List.toList_toArray]
            split
            · rename_i d' outD' rc' rh' rw' hIn' hOut' hPA'
              have hdEq : d' = d3 := Option.some.inj (hIn'.symm.trans hLogX3)
              have hoEq : outD' = outD3 := Option.some.inj (hOut'.symm.trans hLogOut3)
              rw [hX3Sh] at hPA'
              have hAxEq : (rc', rh', rw') = (false, false, true) := Option.some.inj (hPA'.symm.trans hPA)
              rcases Prod.mk.inj hAxEq with ⟨rfl, hAxEq2⟩
              rcases Prod.mk.inj hAxEq2 with ⟨rfl, rfl⟩
              rcases hdEq with rfl
              rcases hoEq with rfl
              simp only [hX3Sh, expectedReduceLogicalShape?, Bool.not_false, Bool.and_true,
                ↓reduceIte, beq_self_eq_true]
              rw [show tensorValToTensorLogical d' (liftOnnxTensorVal2DTo3D xOnnx) hIn' =
                tensorValToTensorLogical d' (liftOnnxTensorVal2DTo3D xOnnx) (hX3Sh.symm ▸ hLog3) from rfl, hT3]
              rfl
            · rename_i hContra
              exact False.elim (hContra d3 outD3 false false true hLogX3 hLogOut3 (by rw [hX3Sh]; exact hPA))
          obtain ⟨yOnnx, hUn, hYSh, hYData⟩ := unliftOnnxTensorVal3DTo2D_some (m := m) (k := 1) (y3 := y3) rfl
          have hLiftY : liftOnnxToCoreTensorVal yOnnx = y3 :=
            liftOnnxToCoreTensorVal_unlift3DTo2D hm (by omega) rfl hUn
          refine ⟨yOnnx, ?_, hYSh, fun idx => by
              have hProdEq : shapeProd yOnnx.shape = shapeProd y3.shape := by
                rw [hYSh]; simp [y3, tensorToTensorValLogical, shapeProd]
              rw [hYData idx.val idx.isLt (Nat.lt_of_lt_of_eq idx.isLt hProdEq)]
              dsimp only [y3, tensorToTensorValLogical]
              exact isF16NaN_evalPeReduceCell _ _ _ _ _,
            by rw [hLiftY]; exact hMkNode _ y3 hRedVal3 rfl hEnv⟩
          unfold evalOnnxCoreReduceTensor
          rw [hXSh, hLog]
          simp only [hm, hk, hNeEmpty, hAll1, decide_true, Bool.and_self, ↓reduceIte,
            hX3Sh, hLog3, bind, Except.bind, hVDims, hRedVal3, pure, Except.pure]
          change (match unliftOnnxTensorVal3DTo2D m 1 y3 with
            | some y => Except.ok y
            | none => _) = Except.ok yOnnx
          rw [hUn]
      · cases hRes
    | [] | [_] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      dsimp only at hRes; cases hRes


end Vane.Proofs.E2E

