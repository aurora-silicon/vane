module

import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.Surface
public import Vane.Proofs.E2E.SimHelpers.LookupConcat

public section

/-!
# ONNX → CoreIR LUT-Variant Simulation Lemmas (`Vane.Proofs.E2E.Sim.LutVariants`)

Per-op simulation lemmas for general LUT, `HardSigmoid`, and `HardSwish`. Split from `Vane.Proofs.E2E.Sim`.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Pool
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Proofs.ProofHelpers

private theorem lowerGeneralLut_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap} {nd : OnnxNode}
    {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (lspec : Lut.LutSpec) (tbl : Machine.LutTable) (preScale : UInt16)
    (inVid : ValueId) (inShape : List Nat) (dIn : TensorDims)
    (hAct : extractNeActOp? (.lut lspec) = some (.generalLut tbl preScale none))
    (hDIn : logicalToDims? inShape = some dIn)
    (hLu : lookupLowerMap mp nd.inputs[0]! = some (inVid, inShape, false))
    (hNotDup : (lookupLowerMap mp nd.outputs[0]!).isSome = false)
    (hEvalOnnxFn : ∀ tvIn yOnnx,
      onnxValEnvLookup envOnnx nd.inputs[0]! = some tvIn →
      tvIn.shape = inShape →
      evalCoreLutVal (.lut lspec) tvIn { shape := inShape.toArray, dtype := .fp16 } = some [yOnnx] →
      evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
        .ok (((nd.outputs[0]!, yOnnx) :: envOnnx), int64Inits, deqEnv))
    (hEqTuple : (nv1, mp1, coreNds) = (nextVid + 1, (nd.outputs[0]!, nextVid, inShape, false) :: mp, [({
      name := if nd.name.isEmpty then nd.outputs[0]! else nd.name
      op := .lut (.lut lspec)
      inputs := #[inVid]
      outputs := #[(nextVid, { shape := inShape.toArray, dtype := .fp16 })]
    } : IRNode CoreOp)]))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds
      deqEnv envOnnx envCore := by
  rcases Prod.mk.inj hEqTuple with ⟨rfl, hTuple2⟩
  rcases Prod.mk.inj hTuple2 with ⟨rfl, rfl⟩
  obtain ⟨_, tvIn, hOnnxIn, hCoreIn, hTvSh, _⟩ :=
    hRel.2.1 nd.inputs[0]! inVid inShape false hLu
  simp only [Bool.false_eq_true, ↓reduceIte] at hCoreIn
  have hInNoLift : onnxShapeToCoreShape inShape = inShape := onnxShapeToCoreShape_of_logicalToDims? hDIn
  have hLiftIn : liftOnnxToCoreTensorVal tvIn = tvIn :=
    liftOnnxToCoreTensorVal_eq_self tvIn (by rw [hTvSh, hInNoLift])
  rw [hLiftIn] at hCoreIn
  let actOp : NeActOpDesc := .generalLut tbl preScale none
  let outName := nd.outputs[0]!
  let yOnnx : TensorVal UInt16 := tensorToTensorValLogical inShape dIn hDIn
    (fun ch r col => actOp.eval (tensorValToTensorLogical dIn tvIn (hTvSh ▸ hDIn) ch r col))
  have hLiftY : liftOnnxToCoreTensorVal yOnnx = yOnnx :=
    liftOnnxToCoreTensorVal_of_logicalToDims (by simpa [yOnnx, tensorToTensorValLogical] using hDIn)
  have hEvalO : evalCoreLutVal (.lut lspec) tvIn { shape := inShape.toArray, dtype := .fp16 } = some [yOnnx] :=
    evalCoreLutVal_any (.lut lspec) actOp hAct inShape dIn hDIn tvIn hTvSh
  have hEvalOnnxLut : onnxCoreEvalCompute (.lut (.lut lspec)) [tvIn] [{ shape := inShape.toArray, dtype := .fp16 }] =
      some [yOnnx] :=
    evalCoreLutVal_onnx (.lut lspec) actOp hAct inShape dIn hDIn tvIn hTvSh
  have hEvalCoreLut : coreFp16EvalCompute (.lut (.lut lspec)) [tvIn] [{ shape := inShape.toArray, dtype := .fp16 }] =
      some [yOnnx] :=
    evalCoreLutVal_any (.lut lspec) actOp hAct inShape dIn hDIn tvIn hTvSh
  have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
    rw [← hRel.1 outName]; exact hNotDup
  let coreNdDef : IRNode CoreOp := {
    name := if nd.name.isEmpty then outName else nd.name
    op := .lut (.lut lspec)
    inputs := #[inVid]
    outputs := #[(nextVid, { shape := inShape.toArray, dtype := .fp16 })]
  }
  have hEvalOnnxStep : evalNodes onnxCoreQuantSem envCore [coreNdDef] =
      some (Env.set envCore nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
    rw [hLiftY]
    have hNd := evalSingleOutputNode_sem onnxCoreQuantSem envCore coreNdDef [liftFp16Tensor tvIn] nextVid _ yOnnx rfl
      (by simp [coreNdDef, lookupAll, hCoreIn])
      (by simp [coreNdDef, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
            unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor, hEvalOnnxLut])
      (by simp [yOnnx, tensorToTensorValLogical])
    simp [evalNodes, hNd]
  have hEvalCoreStep : evalNodes coreFp16QuantSem envCore [coreNdDef] =
      some (Env.set envCore nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
    rw [hLiftY]
    have hNd := evalSingleOutputNode_sem coreFp16QuantSem envCore coreNdDef [liftFp16Tensor tvIn] nextVid _ yOnnx rfl
      (by simp [coreNdDef, lookupAll, hCoreIn])
      (by simp [coreNdDef, coreFp16QuantSem, mkCoreSemantics, coreFp16QuantEvalCompute,
            unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor, hEvalCoreLut])
      (by simp [yOnnx, tensorToTensorValLogical])
    simp [evalNodes, hNd]
  exact lowerOnnxNodeResult_single (emitted := [coreNdDef]) (envMid := envCore) (outShape := inShape)
    hRel (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ => rfl) rfl
    (by rw [onnxShapeToDims?_of_logicalToDims? hDIn]; rfl) hNotDupOnnx
    (hEvalOnnxFn tvIn yOnnx hOnnxIn hTvSh hEvalO) hEvalOnnxStep
    (fun _ =>
      ⟨hEvalCoreStep, fun idx => by
        dsimp only [yOnnx, tensorToTensorValLogical, actOp, NeActOpDesc.eval]
        exact isF16NaN_lutTable_eval tbl preScale none _ false⟩)

theorem lowerHardSigmoid_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap} {nd : OnnxNode}
    {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisj : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok ())
    (hOp : nd.opType = "HardSigmoid")
    (hStep : lowerHardSigmoid nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds
      deqEnv envOnnx envCore := by
  unfold lowerHardSigmoid at hStep
  obtain ⟨hArity, hS1⟩ := except_ite_throw_ok hStep
  obtain ⟨hs, hHsAttrs, hS2⟩ := except_bind_ok hS1
  obtain ⟨⟨⟩, hFresh, hS3⟩ := except_bind_ok hS2
  obtain ⟨hOutNonEmpty, hNotDup⟩ := checkOutFresh_ok hFresh
  obtain ⟨⟨inVid, inShape⟩, hInAct, hS4⟩ := except_bind_ok hS3
  obtain ⟨dIn, hValSh, hS5⟩ := except_bind_ok hS4
  obtain ⟨⟨⟩, hLutOk, hS6⟩ := except_bind_ok hS5
  cases hS6
  obtain ⟨hDIn, _⟩ := validateOnnxActShape_ok hValSh
  obtain ⟨tbl, preScale, hEx⟩ := checkUnshiftedGeneralLut_ok hLutOk
  exact lowerGeneralLut_sim (.hardSigmoid hs.alpha 0.5) tbl preScale inVid inShape dIn hEx hDIn
    (lookupActivation_ok hInAct) hNotDup
    (fun tvIn yOnnx hOnnxIn hTvSh hEvalO => by
      unfold evalOnnxNode
      simp only [bind, Except.bind, hDomOk, hDisj, hDisjQ, hDisjD, hOp,
        Bool.false_eq_true, ↓reduceIte]
      unfold evalOnnxHardSigmoid
      have hNotDupOnnx : (onnxValEnvLookup envOnnx nd.outputs[0]!).isSome = false := by
        rw [← hRel.1 nd.outputs[0]!]; exact hNotDup
      simp only [bind, Except.bind, hArity, hHsAttrs, hOutNonEmpty, hNotDupOnnx,
        Bool.false_eq_true, ↓reduceIte, hOnnxIn, hTvSh, hValSh, hEvalO, pure, Except.pure])
    rfl hRel

theorem lowerHardSwish_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap} {nd : OnnxNode}
    {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisj : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok ())
    (hOp : nd.opType = "HardSwish")
    (hStep : lowerHardSwish nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds
      deqEnv envOnnx envCore := by
  unfold lowerHardSwish at hStep
  obtain ⟨hArity, hS1⟩ := except_ite_throw_ok hStep
  obtain ⟨hAttrs, hS2⟩ := except_ite_throw_ok hS1
  obtain ⟨⟨⟩, hFresh, hS3⟩ := except_bind_ok hS2
  obtain ⟨hOutNonEmpty, hNotDup⟩ := checkOutFresh_ok hFresh
  obtain ⟨⟨inVid, inShape⟩, hInAct, hS4⟩ := except_bind_ok hS3
  obtain ⟨dIn, hValSh, hS5⟩ := except_bind_ok hS4
  obtain ⟨⟨⟩, hLutOk, hS6⟩ := except_bind_ok hS5
  cases hS6
  obtain ⟨hDIn, _⟩ := validateOnnxActShape_ok hValSh
  obtain ⟨tbl, preScale, hEx⟩ := checkUnshiftedGeneralLut_ok hLutOk
  have hLu := lookupActivation_ok hInAct
  obtain ⟨hInLt, tvIn, hOnnxIn, hCoreIn, hTvSh, _⟩ :=
    hRel.2.1 nd.inputs[0]! inVid inShape false hLu
  simp only [Bool.false_eq_true, ↓reduceIte] at hCoreIn
  have hInNoLift : onnxShapeToCoreShape inShape = inShape := onnxShapeToCoreShape_of_logicalToDims? hDIn
  have hLiftIn : liftOnnxToCoreTensorVal tvIn = tvIn :=
    liftOnnxToCoreTensorVal_eq_self tvIn (by rw [hTvSh, hInNoLift])
  rw [hLiftIn] at hCoreIn
  obtain ⟨hAlignSelf, hBcSelf⟩ := alignToLogical_self_of_logicalToDims hDIn
  let actOp : NeActOpDesc := .generalLut tbl preScale none
  let lspec : Lut.LutSpec := .hardSigmoid hardSwishAlpha 0.5
  let outTy : TensorType := { shape := inShape.toArray, dtype := .fp16 }
  let hVal : TensorVal UInt16 := tensorToTensorValLogical inShape dIn hDIn
    (fun ch r col => actOp.eval (tensorValToTensorLogical dIn tvIn (hTvSh ▸ hDIn) ch r col))
  have hEvalHO : evalCoreLutVal (.lut lspec) tvIn outTy = some [hVal] :=
    evalCoreLutVal_any (.lut lspec) actOp hEx inShape dIn hDIn tvIn hTvSh
  have hEvalHOnnx : onnxCoreEvalCompute (.lut (.lut lspec)) [tvIn] [outTy] = some [hVal] :=
    evalCoreLutVal_onnx (.lut lspec) actOp hEx inShape dIn hDIn tvIn hTvSh
  have hEvalHCore : coreFp16EvalCompute (.lut (.lut lspec)) [tvIn] [outTy] = some [hVal] :=
    evalCoreLutVal_any (.lut lspec) actOp hEx inShape dIn hDIn tvIn hTvSh
  have hHValSh : hVal.shape = inShape := rfl
  obtain ⟨yOnnx, hEvalMul, hYOnnxSh, hYOnnxNN⟩ :=
    evalCoreBinaryVal_pe_exists .mul (Or.inr (Or.inr (Or.inl rfl))) (fun h => by cases h)
      tvIn hVal inShape dIn dIn dIn hDIn
      (hTvSh.symm ▸ hAlignSelf) (hHValSh.symm ▸ hAlignSelf)
      (by rw [hTvSh, hHValSh]; exact Nat.max_self _) hBcSelf
  have hLiftY : liftOnnxToCoreTensorVal yOnnx = yOnnx :=
    liftOnnxToCoreTensorVal_eq_self yOnnx (by rw [hYOnnxSh, hInNoLift])
  let outName := nd.outputs[0]!
  let baseName := if nd.name.isEmpty then outName else nd.name
  let hNode : IRNode CoreOp := {
    name := s!"{baseName}_hsig"
    op := .lut (.lut lspec)
    inputs := #[inVid]
    outputs := #[(nextVid, outTy)]
  }
  let mulNode : IRNode CoreOp := {
    name := baseName
    op := .elemBinary .mul
    inputs := #[inVid, nextVid]
    outputs := #[(nextVid + 1, outTy)]
  }
  let envMid : Env CoreQuantScalar := Env.set envCore nextVid (liftFp16Tensor hVal)
  have hMidPresLo : ∀ v, v < nextVid → envMid v = envCore v := fun v hv => by
    simp only [envMid, Env.set]
    have hNe : (v == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hv)
    simp [hNe]
  have hMidPresHi : ∀ v, nextVid + 1 ≤ v → envMid v = envCore v := fun v hv => by
    simp only [envMid, Env.set]
    have hNe : (v == nextVid) = false := beq_false_of_ne (by omega)
    simp [hNe]
  have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
    rw [← hRel.1 outName]; exact hNotDup
  have hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
      .ok (((outName, yOnnx) :: envOnnx), int64Inits, deqEnv) := by
    unfold evalOnnxNode
    simp only [bind, Except.bind, hDomOk, hDisj, hDisjQ, hDisjD, hOp,
      Bool.false_eq_true, ↓reduceIte]
    unfold evalOnnxHardSwish
    simp only [bind, Except.bind, hArity, hAttrs, outName, hOutNonEmpty, hNotDupOnnx,
      Bool.false_eq_true, ↓reduceIte, hOnnxIn, hTvSh, hValSh, pure, Except.pure]
    change ((match evalCoreLutVal (.lut lspec) tvIn outTy with
      | some [h] =>
        match evalCoreBinaryVal .mul tvIn h outTy with
        | some [y] => Except.ok ((outName, y) :: envOnnx)
        | _ => _
      | _ => _) >>= fun env' => Except.ok (env', int64Inits, deqEnv)) =
      Except.ok (((outName, yOnnx) :: envOnnx), int64Inits, deqEnv)
    rw [hEvalHO]
    dsimp only [outTy]
    rw [hEvalMul]
    rfl
  have hEnvMidIn : envMid inVid = some (liftFp16Tensor tvIn) := by
    rw [hMidPresLo inVid hInLt]; exact hCoreIn
  have hEnvMidH : envMid nextVid = some (liftFp16Tensor hVal) := by
    simp [envMid, Env.set]
  have hNd2Onnx : evalNode onnxCoreQuantSem envMid mulNode =
      some (Env.set envMid (nextVid + 1) (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
    rw [hLiftY]
    exact evalSingleOutputNode_sem onnxCoreQuantSem envMid mulNode
      [liftFp16Tensor tvIn, liftFp16Tensor hVal] (nextVid + 1) outTy yOnnx rfl
      (by simp [mulNode, lookupAll, hEnvMidIn, hEnvMidH])
      (by simp [mulNode, outTy, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
            coreFp16QuantEvalCompute, unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor,
            coreFp16EvalCompute, hEvalMul])
      (by simpa [outTy] using hYOnnxSh)
  have hNd2Core : evalNode coreFp16QuantSem envMid mulNode =
      some (Env.set envMid (nextVid + 1) (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
    rw [evalNode_onnx_eq_core_of_ne_lut envMid mulNode (fun _ h => by cases h)]
    exact hNd2Onnx
  have hEvalOnnxStep : evalNodes onnxCoreQuantSem envCore [hNode, mulNode] =
      some (Env.set envMid (nextVid + 1) (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
    have hNd1 := evalSingleOutputNode_sem onnxCoreQuantSem envCore hNode [liftFp16Tensor tvIn] nextVid outTy hVal rfl
      (by simp [hNode, lookupAll, hCoreIn])
      (by simp [hNode, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
            unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor, hEvalHOnnx])
      (by simp [outTy, hHValSh])
    simp [evalNodes, hNd1, envMid, hNd2Onnx]
  have hEvalCoreStep : evalNodes coreFp16QuantSem envCore [hNode, mulNode] =
      some (Env.set envMid (nextVid + 1) (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
    have hNd1 := evalSingleOutputNode_sem coreFp16QuantSem envCore hNode [liftFp16Tensor tvIn] nextVid outTy hVal rfl
      (by simp [hNode, lookupAll, hCoreIn])
      (by simp [hNode, coreFp16QuantSem, mkCoreSemantics, coreFp16QuantEvalCompute,
            unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor, hEvalHCore])
      (by simp [outTy, hHValSh])
    simp [evalNodes, hNd1, envMid, hNd2Core]
  exact lowerOnnxNodeResult_single (emitted := [hNode, mulNode]) (envMid := envMid) (nvMid := nextVid + 1)
    hRel (Nat.le_succ _) hMidPresLo hMidPresHi hYOnnxSh
    (by rw [onnxShapeToDims?_of_logicalToDims? hDIn]; rfl) hNotDupOnnx
    hEvalNd hEvalOnnxStep
    (fun _ => ⟨hEvalCoreStep, hYOnnxNN⟩)

end Vane.Proofs.E2E
