module

public import Vane.Proofs.E2E.SimHelpers
import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers
import Vane.Proofs.CoreToHwx
import Vane.Proofs.E2E.Surface
import Vane.Proofs.E2E.SimNormAct
import Vane.Proofs.E2E.SimTensorOps
import Vane.Proofs.E2E.SimQuant
import Vane.Proofs.E2E.SimConv1DSplit

public section

/-!
# ONNX → CoreIR Node Simulation & Input/Output Bridges (`Vane.Proofs.E2E.Sim`)

Proves `lowerOnnxNodes_sim` by dispatching to clean per-op simulation lemmas
(`lowerRelu_sim`, `lowerClip_sim`, `lowerSigmoid_sim`, `lowerHardSigmoid_sim`, `lowerHardSwish_sim`,
`lowerConv_sim`, `lowerGlobalAveragePool_sim`, `lowerPool_sim`, `lowerFlatten_sim`, `lowerGemm_sim`,
plus `lowerOnnxPeBinary_sim`, `lowerConcat_sim`, `lowerReshape_sim`, `lowerTranspose_sim`,
`lowerSlice_sim`, `lowerMatMul_sim` in `SimTensorOps`, `lowerGelu_sim`, `lowerReciprocal_sim`,
`lowerSqrt_sim`, `lowerReduceMean_sim`, `lowerSoftmax_sim`, `lowerLayerNorm_sim`, `lowerNeg_sim`,
`lowerRmsNorm_sim`, `lowerGroupNorm_sim`, `lowerBatchNorm_sim` in `SimNormAct`,
`lowerCastQuantToInt64_sim`, `lowerGatherPal_sim`,
`lowerDequantizeLinear_sim`, `lowerConvQuant_sim`, `lowerGemmQuant_sim` in `SimQuant`, and
`lowerConv1D_sim`, `lowerConvQuant1D_sim`, `lowerSplit_sim`, `lowerUnsqueeze_sim`,
`lowerSqueeze_sim`, `lowerPad_sim` in `SimConv1DSplit`)
built on `lowerOnnxNodeResult_single` / `lowerNodesQuantSim_of_step`,
plus `resolveOnnxOutputs_sim` and input/surface alignment helpers used by
`Vane.Proofs.E2E.compileOnnxBytes_e2e_sound`.

Every step proves unconditional bit-exact simulation under `onnxCoreQuantSem` (including
arbitrary NaN payloads) and conditional agreement with `coreFp16QuantSem` under `AllNonNaN`.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Pool
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- Shared optional-bias and per-op simulation lemmas
-- ============================================================================

private theorem lookupOptionalConstInit_sim
    {opName : String} {nextVid : Nat} {mp : OnnxLowerMap}
    {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    {name? : Option String} {info? : Option (ValueId × List Nat)}
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hOk : lookupOptionalConstInit opName mp name? = .ok info?) :
    ∃ tv? : Option (TensorVal UInt16),
      ((name? = none ∧ tv? = none) ∨
       (∃ nm tv, name? = some nm ∧ onnxValEnvLookup envOnnx nm = some tv ∧ tv? = some tv)) ∧
      tv?.map TensorVal.shape = info?.map Prod.snd ∧
      (match info?.map Prod.fst, tv? with
        | none, none => True
        | some vid, some tv => vid < nextVid ∧ envCore vid = some (liftFp16Tensor tv)
        | _, _ => False) := by
  rcases lookupOptionalConstInit_ok hOk with ⟨rfl, rfl⟩ | ⟨nm, vid, sh, rfl, rfl, hLu⟩
  · exact ⟨none, Or.inl ⟨rfl, rfl⟩, rfl, trivial⟩
  · obtain ⟨hLt, tv, hOnnx, hCore, hSh, _⟩ := hRel.2.1 nm vid sh true hLu
    simp only [↓reduceIte] at hCore
    exact ⟨some tv, Or.inr ⟨nm, tv, rfl, hOnnx, rfl⟩, by simp [hSh], ⟨hLt, hCore⟩⟩

private theorem lowerLut_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap} {nd : OnnxNode}
    {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (actSpec : Lut.NeActSpec) (actOp : NeActOpDesc) (onnxFn : UInt16 → UInt16)
    (inVid : ValueId) (inShape : List Nat)
    (hAct : extractNeActOp? actSpec = some actOp)
    (hAgreeOnnx : ∀ u, onnxFn u = onnxNeActEval actOp u)
    (hAgreeCore : ∀ u, isF16NaN u = false → onnxFn u = actOp.eval u)
    (hPresNN : ∀ u, isF16NaN u = false → isF16NaN (onnxFn u) = false)
    (hLu : lookupLowerMap mp nd.inputs[0]! = some (inVid, inShape, false))
    (hNotDup : (lookupLowerMap mp nd.outputs[0]!).isSome = false)
    (hEvalOnnxFn : ∀ tvIn, onnxValEnvLookup envOnnx nd.inputs[0]! = some tvIn →
      evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd = .ok (((nd.outputs[0]!, {
        shape := tvIn.shape
        data := fun idx => onnxFn (tvIn.data idx)
      }) :: envOnnx), int64Inits, deqEnv))
    (hEqTuple : (nv1, mp1, coreNds) = (nextVid + 1, (nd.outputs[0]!, nextVid, inShape, false) :: mp, [({
      name := if nd.name.isEmpty then nd.outputs[0]! else nd.name
      op := .lut actSpec
      inputs := #[inVid]
      outputs := #[(nextVid, { shape := (onnxShapeToCoreShape inShape).toArray, dtype := .fp16 })]
    } : IRNode CoreOp)]))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds
      deqEnv envOnnx envCore := by
  rcases Prod.mk.inj hEqTuple with ⟨rfl, hTuple2⟩
  rcases Prod.mk.inj hTuple2 with ⟨rfl, rfl⟩
  obtain ⟨_, tvIn, hOnnxIn, hCoreIn, hTvSh, hDimsFn⟩ :=
    hRel.2.1 nd.inputs[0]! inVid inShape false hLu
  simp only [Bool.false_eq_true, ↓reduceIte] at hCoreIn
  have hDimsSome : (onnxShapeToDims? inShape).isSome = true := hDimsFn rfl
  obtain ⟨dIn, hDInOnnx⟩ := Option.isSome_iff_exists.mp hDimsSome
  have hDIn : logicalToDims? (onnxShapeToCoreShape inShape) = some dIn :=
    (onnxShapeToDims?_eq_logicalToDims?_core inShape).symm.trans hDInOnnx
  let outName := nd.outputs[0]!
  let yOnnx : TensorVal UInt16 := {
    shape := tvIn.shape
    data := fun idx => onnxFn (tvIn.data idx)
  }
  have hLiftInSh : (liftOnnxToCoreTensorVal tvIn).shape = onnxShapeToCoreShape inShape := by
    simp [liftOnnxToCoreTensorVal, hTvSh]
  have hLiftYSh : (liftOnnxToCoreTensorVal yOnnx).shape = onnxShapeToCoreShape inShape := by
    simp [liftOnnxToCoreTensorVal, yOnnx, hTvSh]
  have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
    rw [← hRel.1 outName]; exact hNotDup
  let coreNdDef : IRNode CoreOp := {
    name := if nd.name.isEmpty then outName else nd.name
    op := .lut actSpec
    inputs := #[inVid]
    outputs := #[(nextVid, { shape := (onnxShapeToCoreShape inShape).toArray, dtype := .fp16 })]
  }
  have hOnnxActEq : tensorToTensorValLogical (onnxShapeToCoreShape inShape) dIn hDIn
      (fun ch r col => onnxNeActEval actOp
        (tensorValToTensorLogical dIn (liftOnnxToCoreTensorVal tvIn) (hLiftInSh ▸ hDIn) ch r col)) =
      liftOnnxToCoreTensorVal yOnnx := by
    have hFunEq : (fun ch r col => onnxNeActEval actOp
        (tensorValToTensorLogical dIn (liftOnnxToCoreTensorVal tvIn) (hLiftInSh ▸ hDIn) ch r col)) =
        tensorValToTensorLogical dIn (liftOnnxToCoreTensorVal yOnnx) (hLiftYSh ▸ hDIn) := by
      funext ch r col
      dsimp only [tensorValToTensorLogical, liftOnnxToCoreTensorVal, yOnnx]
      exact (hAgreeOnnx _).symm
    rw [hFunEq]
    exact tensorToTensorValLogical_tensorValToTensorLogical
      (onnxShapeToCoreShape inShape) dIn hDIn (liftOnnxToCoreTensorVal yOnnx) hLiftYSh
  have hEvalOnnxStep : evalNodes onnxCoreQuantSem envCore [coreNdDef] =
      some (Env.set envCore nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
    have hLut := evalCoreLutVal_onnx actSpec actOp hAct (onnxShapeToCoreShape inShape) dIn hDIn
      (liftOnnxToCoreTensorVal tvIn) hLiftInSh
    rw [hOnnxActEq] at hLut
    have hNd := evalSingleOutputNode_sem onnxCoreQuantSem envCore coreNdDef
      [liftFp16Tensor (liftOnnxToCoreTensorVal tvIn)] nextVid _ (liftOnnxToCoreTensorVal yOnnx) rfl
      (by simp [coreNdDef, lookupAll, hCoreIn])
      (by simp [coreNdDef, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
            unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor, hLut])
      (by simpa using hLiftYSh)
    simp [evalNodes, hNd]
  exact lowerOnnxNodeResult_single (emitted := [coreNdDef]) (envMid := envCore) (yOnnx := yOnnx)
    hRel (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ => rfl) hTvSh hDimsSome hNotDupOnnx
    (hEvalOnnxFn tvIn hOnnxIn) hEvalOnnxStep
    (fun hNN => by
      have hInNN := allNonNaN_val hNN hLu hOnnxIn
      refine ⟨?_, fun idx => hPresNN _ (hInNN idx)⟩
      have hCoreActEq : tensorToTensorValLogical (onnxShapeToCoreShape inShape) dIn hDIn
          (fun ch r col => actOp.eval
            (tensorValToTensorLogical dIn (liftOnnxToCoreTensorVal tvIn) (hLiftInSh ▸ hDIn) ch r col)) =
          liftOnnxToCoreTensorVal yOnnx := by
        have hFunEq : (fun ch r col => actOp.eval
            (tensorValToTensorLogical dIn (liftOnnxToCoreTensorVal tvIn) (hLiftInSh ▸ hDIn) ch r col)) =
            tensorValToTensorLogical dIn (liftOnnxToCoreTensorVal yOnnx) (hLiftYSh ▸ hDIn) := by
          funext ch r col
          dsimp only [tensorValToTensorLogical, liftOnnxToCoreTensorVal, yOnnx]
          exact (hAgreeCore _ (hInNN _)).symm
        rw [hFunEq]
        exact tensorToTensorValLogical_tensorValToTensorLogical
          (onnxShapeToCoreShape inShape) dIn hDIn (liftOnnxToCoreTensorVal yOnnx) hLiftYSh
      have hLut := evalCoreLutVal_any actSpec actOp hAct (onnxShapeToCoreShape inShape) dIn hDIn
        (liftOnnxToCoreTensorVal tvIn) hLiftInSh
      rw [hCoreActEq] at hLut
      have hNd := evalSingleOutputNode_sem coreFp16QuantSem envCore coreNdDef
        [liftFp16Tensor (liftOnnxToCoreTensorVal tvIn)] nextVid _ (liftOnnxToCoreTensorVal yOnnx) rfl
        (by simp [coreNdDef, lookupAll, hCoreIn])
        (by simp [coreNdDef, coreFp16QuantSem, mkCoreSemantics, coreFp16QuantEvalCompute,
              unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor, hLut])
        (by simpa using hLiftYSh)
      simp only [evalNodes, hNd])

private theorem lowerRelu_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap} {nd : OnnxNode}
    {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisj : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Relu")
    (hStep : lowerRelu nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds
      deqEnv envOnnx envCore := by
  unfold lowerRelu at hStep
  obtain ⟨hArity, hS2⟩ := except_ite_throw_ok hStep
  obtain ⟨hAttrs, hS3⟩ := except_ite_throw_ok hS2
  obtain ⟨⟨⟩, hFresh, hS4⟩ := except_bind_ok hS3
  obtain ⟨hOutNonEmpty, hNotDup⟩ := checkOutFresh_ok hFresh
  obtain ⟨⟨inVid, inShape⟩, hInAct, hS5⟩ := except_bind_ok hS4
  cases hS5
  exact lowerLut_sim .relu .relu onnxFp16Relu inVid inShape rfl
    (fun _ => rfl) onnxFp16Relu_eq_neRelu isF16NaN_onnxFp16Relu (lookupActivation_ok hInAct) hNotDup
    (fun tvIn hOnnxIn => by
      unfold evalOnnxNode
      have hNotDupOnnx : (onnxValEnvLookup envOnnx nd.outputs[0]!).isSome = false := by
        rw [← hRel.1 nd.outputs[0]!]; exact hNotDup
      simp only [bind, Except.bind, hDomOk, hDisj, hDisjQ, hDisjD, hOp, hArity, hAttrs,
        hOutNonEmpty, hNotDupOnnx, Bool.false_eq_true, ↓reduceIte, hOnnxIn, pure, Except.pure])
    rfl hRel

private theorem lowerClip_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap} {nd : OnnxNode}
    {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisj : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Clip")
    (hStep : lowerClip inits nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds
      deqEnv envOnnx envCore := by
  unfold lowerClip at hStep
  obtain ⟨hArity, hS2⟩ := except_ite_throw_ok hStep
  obtain ⟨hAttrs, hS3⟩ := except_ite_throw_ok hS2
  obtain ⟨⟨⟩, hFresh, hS4⟩ := except_bind_ok hS3
  obtain ⟨hOutNonEmpty, hNotDup⟩ := checkOutFresh_ok hFresh
  obtain ⟨⟨inVid, inShape⟩, hInAct, hS5⟩ := except_bind_ok hS4
  cases hMin : lookupOnnxInitSpec inits nd.inputs[1]! with
  | none => simp [hMin] at hS5
  | some minSpec =>
    simp only [hMin] at hS5
    cases hMax : lookupOnnxInitSpec inits nd.inputs[2]! with
    | none => simp [hMax] at hS5
    | some maxSpec =>
      simp only [hMax] at hS5
      obtain ⟨hRank0, hS6⟩ := except_ite_throw_ok hS5
      obtain ⟨⟨actSpec, lo, hi⟩, hClipRes, hS7⟩ := except_bind_ok hS6
      cases hS7
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff] at hRank0
      obtain ⟨hMinEmpty, hMaxEmpty⟩ := hRank0
      obtain ⟨hLoN, hHiN, actOp, hActOp, hAgreeOnnx, hAgreeCore⟩ := resolveOnnxClip_props hClipRes
      have hOnnxMin := hInit nd.inputs[1]! minSpec hMin
      have hOnnxMax := hInit nd.inputs[2]! maxSpec hMax
      exact lowerLut_sim actSpec actOp (onnxFp16Clip lo hi) inVid inShape hActOp
        hAgreeOnnx hAgreeCore (fun u hU => isF16NaN_onnxFp16Clip lo hi u hLoN hHiN hU)
        (lookupActivation_ok hInAct) hNotDup
        (fun tvIn hOnnxIn => by
          unfold evalOnnxNode
          have hNotDupOnnx : (onnxValEnvLookup envOnnx nd.outputs[0]!).isSome = false := by
            rw [← hRel.1 nd.outputs[0]!]; exact hNotDup
          simp only [bind, Except.bind, hDomOk, hDisj, hDisjQ, hDisjD, hOp, hArity, hAttrs,
            hOutNonEmpty, hNotDupOnnx, Bool.false_eq_true, ↓reduceIte, hOnnxIn, hOnnxMin, hOnnxMax]
          split
          · simp only [hClipRes, pure, Except.pure]
          · rename_i hContra
            exact False.elim (hContra hMinEmpty hMaxEmpty))
        rfl hRel

private theorem lowerConv_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap} {nd : OnnxNode}
    {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisj : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok ())
    (hNotQuantW : (nd.inputs.size >= 2 && (onnxDeqWeightLookup deqEnv nd.inputs[1]!).isSome) = false)
    (hOp : nd.opType = "Conv")
    (hStep : lowerConv nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds
      deqEnv envOnnx envCore := by
  unfold lowerConv at hStep
  obtain ⟨hArity, hS2⟩ := except_ite_throw_ok hStep
  obtain ⟨⟨⟩, hFresh, hS3⟩ := except_bind_ok hS2
  obtain ⟨hOutNonEmpty, hNotDup⟩ := checkOutFresh_ok hFresh
  obtain ⟨⟨xVid, xShape⟩, hXAct, hS4⟩ := except_bind_ok hS3
  obtain ⟨⟨wVid, wShape⟩, hWConst, hS5⟩ := except_bind_ok hS4
  obtain ⟨bInfo?, hBRes, hS6⟩ := except_bind_ok hS5
  obtain ⟨attrs, hAttrs, hS7⟩ := except_bind_ok hS6
  obtain ⟨rc, hRc, hS8⟩ := except_bind_ok hS7
  cases hS8
  have hLuX := lookupActivation_ok hXAct
  have hLuW := lookupConstTensor_ok hWConst
  obtain ⟨tvB?, hBiasOnnx, hShBEq, hBiasCore⟩ := lookupOptionalConstInit_sim hRel hBRes
  obtain ⟨_, tvX, hOnnxX, hCoreX, hShX, _⟩ := hRel.2.1 nd.inputs[0]! xVid xShape false hLuX
  obtain ⟨_, tvW, hOnnxW, hCoreW, hShW, _⟩ := hRel.2.1 nd.inputs[1]! wVid wShape true hLuW
  simp only [Bool.false_eq_true, ↓reduceIte] at hCoreX
  simp only [↓reduceIte] at hCoreW
  have hXSh4D : ∃ c h w, xShape = [1, c, h, w] := by
    unfold resolveOnnxConv at hRc; split at hRc
    · exact ⟨_, _, _, rfl⟩
    · cases hRc
  have hXNoLift : onnxShapeToCoreShape xShape = xShape := by
    rcases hXSh4D with ⟨c, h, w, rfl⟩; rfl
  have hLiftX : liftOnnxToCoreTensorVal tvX = tvX :=
    liftOnnxToCoreTensorVal_eq_self tvX (by rw [hShX, hXNoLift])
  rw [hLiftX] at hCoreX
  have hRcO : resolveOnnxConv attrs tvX.shape tvW.shape (tvB?.map (·.shape)) = .ok rc := by
    rw [hShX, hShW, hShBEq]; exact hRc
  obtain ⟨hOutDimsSome, yOnnx, hEvalConv, hYOnnxSh, hYOnnxNN⟩ :=
    evalCoreConvVal_exists attrs tvX tvW tvB? rc hRcO
  obtain ⟨outD, hOutD⟩ := Option.isSome_iff_exists.mp hOutDimsSome
  have hOutNoLift : onnxShapeToCoreShape rc.outShape = rc.outShape :=
    onnxShapeToCoreShape_of_logicalToDims? hOutD
  have hLiftY : liftOnnxToCoreTensorVal yOnnx = yOnnx :=
    liftOnnxToCoreTensorVal_eq_self yOnnx (by rw [hYOnnxSh, hOutNoLift])
  let outName := nd.outputs[0]!
  have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
    rw [← hRel.1 outName]; exact hNotDup
  have hEvalConv2D : evalOnnxConv2D envOnnx nd = .ok ((outName, yOnnx) :: envOnnx) := by
    unfold evalOnnxConv2D
    simp only [bind, Except.bind, hArity, hOutNonEmpty,
      outName, hNotDupOnnx, Bool.false_eq_true, ↓reduceIte, hOnnxX, hOnnxW]
    rcases hBiasOnnx with ⟨hBN, rfl⟩ | ⟨bn, b, hBN, hLuB, rfl⟩
    · have hBN' : (if (nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty) = true then some nd.inputs[2]! else none) = none := hBN
      rw [hBN']; dsimp only; simp only [pure, Except.pure, hAttrs, hRcO, hEvalConv]
    · have hBN' : (if (nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty) = true then some nd.inputs[2]! else none) = some bn := hBN
      rw [hBN']; dsimp only; rw [hLuB]; dsimp only; simp only [pure, Except.pure, hAttrs, hRcO, hEvalConv]
  have hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
      .ok (((outName, yOnnx) :: envOnnx), int64Inits, deqEnv) := by
    unfold evalOnnxNode
    simp only [bind, Except.bind, pure, Except.pure, hDomOk, hDisj, hDisjQ, hDisjD, hOp,
      hOnnxX, hShX, hNotQuantW, hEvalConv2D, Bool.false_eq_true, ↓reduceIte]
    rcases hXSh4D with ⟨c, h, w, rfl⟩
    simp
  let coreNdDef : IRNode CoreOp := {
    name := if nd.name.isEmpty then outName else nd.name
    op := .conv rc.kh rc.kw rc.sy rc.sx rc.pads rc.groups bInfo?.isSome .none
    inputs := match bInfo? with
      | none => #[xVid, wVid]
      | some (bVid, _) => #[xVid, wVid, bVid]
    outputs := #[(nextVid, { shape := rc.outShape.toArray, dtype := .fp16 })]
  }
  have hEvalOnnxNd : evalNode onnxCoreQuantSem envCore coreNdDef =
      some (Env.set envCore nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
    rw [hLiftY]
    cases bInfo? with
    | none =>
      cases tvB? with
      | none =>
        exact evalSingleOutputNode_sem onnxCoreQuantSem envCore coreNdDef
          [liftFp16Tensor tvX, liftFp16Tensor tvW] nextVid _ yOnnx rfl
          (by simp [coreNdDef, lookupAll, hCoreX, hCoreW])
          (by simp [coreNdDef, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
                coreFp16QuantEvalCompute, unliftFp16Tensor_liftFp16Tensor,
                coreFp16EvalCompute, hEvalConv])
          (by simpa using hYOnnxSh)
      | some _ => simp at hBiasCore
    | some bp =>
      rcases bp with ⟨bVid, bSh⟩
      cases tvB? with
      | none => simp at hBiasCore
      | some tvB =>
        simp only [Option.map_some] at hBiasCore
        exact evalSingleOutputNode_sem onnxCoreQuantSem envCore coreNdDef
          [liftFp16Tensor tvX, liftFp16Tensor tvW, liftFp16Tensor tvB] nextVid _ yOnnx rfl
          (by simp [coreNdDef, lookupAll, hCoreX, hCoreW, hBiasCore.2])
          (by simp [coreNdDef, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
                coreFp16QuantEvalCompute, unliftFp16Tensor_liftFp16Tensor,
                coreFp16EvalCompute, hEvalConv])
          (by simpa using hYOnnxSh)
  have hEvalOnnxStep : evalNodes onnxCoreQuantSem envCore [coreNdDef] =
      some (Env.set envCore nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
    simp [evalNodes, hEvalOnnxNd]
  have hRes := lowerOnnxNodeResult_single (emitted := [coreNdDef]) (envMid := envCore)
    hRel (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ => rfl) hYOnnxSh
    (by rw [onnxShapeToDims?_of_logicalToDims? hOutD]; rfl) hNotDupOnnx
    hEvalNd hEvalOnnxStep
    (fun _ =>
      ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore [coreNdDef]
                (fun x hx a hOp => by simp only [List.mem_singleton] at hx; subst hx; cases hOp)]
          exact hEvalOnnxStep,
       hYOnnxNN⟩)
  cases bInfo? <;> exact hRes

private theorem lowerGlobalAveragePool_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap} {nd : OnnxNode}
    {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisj : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok ())
    (hOpGap : nd.opType = "GlobalAveragePool")
    (hStep : lowerGlobalAveragePool nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds
      deqEnv envOnnx envCore := by
  unfold lowerGlobalAveragePool at hStep
  obtain ⟨hArity, hS2⟩ := except_ite_throw_ok hStep
  obtain ⟨hAttrs, hS3⟩ := except_ite_throw_ok hS2
  obtain ⟨⟨⟩, hFresh, hS4⟩ := except_bind_ok hS3
  obtain ⟨hOutNonEmpty, hNotDup⟩ := checkOutFresh_ok hFresh
  obtain ⟨⟨inVid, inShape⟩, hInAct, hS5⟩ := except_bind_ok hS4
  obtain ⟨⟨c, h', w'⟩, hShOk, hS6⟩ := except_bind_ok hS5
  obtain ⟨hBounds, hS7⟩ := except_ite_throw_ok hS6
  have hBoundsProps : (0 < c ∧ c ≤ 65535) ∧ (0 < h' ∧ h' ≤ 65535) ∧ (0 < w' ∧ w' ≤ 65535) := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, Nat.not_lt] at hBounds
    omega
  have hLu' : lookupLowerMap mp nd.inputs[0]! = some (inVid, [1, c, h', w'], false) :=
    expectShape1CHW_ok hShOk ▸ lookupActivation_ok hInAct
  obtain ⟨hInLt, tvIn, hOnnxIn, hCoreIn, hShIn, _⟩ :=
    hRel.2.1 nd.inputs[0]! inVid [1, c, h', w'] false hLu'
  simp only [Bool.false_eq_true, ↓reduceIte] at hCoreIn
  have hLiftIn : liftOnnxToCoreTensorVal tvIn = tvIn :=
    liftOnnxToCoreTensorVal_eq_self tvIn (by rw [hShIn]; rfl)
  rw [hLiftIn] at hCoreIn
  obtain ⟨yOnnx, hEvalRed, hYOnnxSh, hYOnnxNN⟩ :=
    evalCoreReduceVal_meanHW_exists tvIn c h' w' hShIn
      hBoundsProps.1 hBoundsProps.2.1 hBoundsProps.2.2
  have hLiftY : liftOnnxToCoreTensorVal yOnnx = yOnnx :=
    liftOnnxToCoreTensorVal_eq_self yOnnx (by rw [hYOnnxSh]; rfl)
  let outName := nd.outputs[0]!
  let outShape : List Nat := [1, c, 1, 1]
  have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
    rw [← hRel.1 outName]; exact hNotDup
  have hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
      .ok (((outName, yOnnx) :: envOnnx), int64Inits, deqEnv) := by
    unfold evalOnnxNode
    simp only [bind, Except.bind, hDomOk, hDisj, hDisjQ, hDisjD, hOpGap, hArity, hAttrs,
      hOutNonEmpty, outName, hNotDupOnnx, Bool.false_eq_true, ↓reduceIte, hOnnxIn, hShIn,
      hBounds, hEvalRed, pure, Except.pure]
  have hOutD : (onnxShapeToDims? outShape).isSome = true := by
    simp [outShape, onnxShapeToDims?, logicalToDims?, hBoundsProps.1.1]
  by_cases hSplit : (c > maxMultiPassPeReduceChannels && (h' > 1 || w' > 512)) = true
  · simp only [hSplit, ↓reduceIte] at hS7
    cases hS7
    let baseName := if nd.name.isEmpty then outName else nd.name
    let splitRes := buildGapSplitChunks baseName inVid c h' w' 0 nextVid
    let nvMid := splitRes.1
    let chunkNodes := splitRes.2.1
    let redVids := splitRes.2.2
    let concatNode : IRNode CoreOp := {
      name := baseName
      op := .concat 1
      inputs := redVids.toArray
      outputs := #[(nvMid, { shape := outShape.toArray, dtype := .fp16 })]
    }
    obtain ⟨envMid, chunkYs, hNvLe, hNoLutChunks, hEvalChunks, hMidPresLo, hMidPresHi,
      hLookupRed, hChunkShapes, hChunkSum, hChunkConcat, hChunkNonEmpty⟩ :=
      buildGapSplitChunks_sim baseName inVid c h' w' 0 nextVid envCore tvIn yOnnx
        (Nat.zero_le _) hBoundsProps.1 hBoundsProps.2.1 hBoundsProps.2.2
        hInLt hCoreIn hShIn hEvalRed
    have hEvalConcat : evalConcat 1 (chunkYs.map liftFp16Tensor) = some (liftFp16Tensor yOnnx) :=
      evalConcat_cGap_liftFp16 chunkYs yOnnx c hBoundsProps.1.1
        (hChunkNonEmpty hBoundsProps.1.1) hYOnnxSh hChunkShapes
        (by simpa using hChunkSum) hChunkConcat
    have hEvalConcatNd : evalNode onnxCoreQuantSem envMid concatNode =
        some (Env.set envMid nvMid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
      rw [hLiftY]
      exact evalSingleOutputNode_sem onnxCoreQuantSem envMid concatNode (chunkYs.map liftFp16Tensor) nvMid _ yOnnx rfl
        (by simpa [concatNode] using hLookupRed)
        (by simp [concatNode, onnxCoreQuantSem, mkCoreSemantics, hEvalConcat])
        (by simpa using hYOnnxSh)
    have hEvalAllGap : evalNodes onnxCoreQuantSem envCore (chunkNodes ++ [concatNode]) =
        some (Env.set envMid nvMid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
      rw [evalNodes_append, hEvalChunks]
      simp only [Option.bind_some, evalNodes, hEvalConcatNd]
    have hNoLutAll : ∀ x ∈ chunkNodes ++ [concatNode], ∀ a, x.op ≠ .lut a := by
      intro x hx a hOp
      rcases List.mem_append.mp hx with hInCh | hInCc
      · exact hNoLutChunks x hInCh a hOp
      · simp only [List.mem_singleton] at hInCc; subst hInCc; cases hOp
    exact lowerOnnxNodeResult_single (emitted := chunkNodes ++ [concatNode]) (envMid := envMid)
      hRel hNvLe hMidPresLo hMidPresHi hYOnnxSh hOutD hNotDupOnnx
      hEvalNd hEvalAllGap
      (fun _ => ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore _ hNoLutAll]; exact hEvalAllGap, hYOnnxNN⟩)
  · have hSplitF : (c > maxMultiPassPeReduceChannels && (h' > 1 || w' > 512)) = false :=
      Bool.eq_false_iff.mpr hSplit
    simp only [hSplitF, Bool.false_eq_true, ↓reduceIte] at hS7
    cases hS7
    let coreNdDef : IRNode CoreOp := {
      name := if nd.name.isEmpty then outName else nd.name
      op := .reduce .mean #[2, 3] true 0
      inputs := #[inVid]
      outputs := #[(nextVid, { shape := outShape.toArray, dtype := .fp16 })]
    }
    have hEvalOnnxStep : evalNodes onnxCoreQuantSem envCore [coreNdDef] =
        some (Env.set envCore nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
      rw [hLiftY]
      have hNd := evalSingleOutputNode_sem onnxCoreQuantSem envCore coreNdDef [liftFp16Tensor tvIn] nextVid _ yOnnx rfl
        (by simp [coreNdDef, lookupAll, hCoreIn])
        (by simp [coreNdDef, outShape, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
              coreFp16QuantEvalCompute, unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor,
              coreFp16EvalCompute, hEvalRed])
        (by simpa [outShape] using hYOnnxSh)
      simp [evalNodes, hNd]
    exact lowerOnnxNodeResult_single (emitted := [coreNdDef]) (envMid := envCore)
      hRel (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ => rfl) hYOnnxSh hOutD hNotDupOnnx
      hEvalNd hEvalOnnxStep
      (fun _ =>
        ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore [coreNdDef]
                  (fun x hx a hOp => by simp only [List.mem_singleton] at hx; subst hx; cases hOp)]
            exact hEvalOnnxStep,
         hYOnnxNN⟩)

private theorem lowerPool_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap}
    {kind : PoolKind} {nd : OnnxNode}
    {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisj : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok ())
    (hOp : nd.opType = match kind with | .max => "MaxPool" | .avg => "AveragePool")
    (hStep : lowerPool kind nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds
      deqEnv envOnnx envCore := by
  let opName := match kind with | .max => "MaxPool" | .avg => "AveragePool"
  unfold lowerPool at hStep
  obtain ⟨hArity, hS2⟩ := except_ite_throw_ok hStep
  obtain ⟨⟨⟩, hFresh, hS3⟩ := except_bind_ok hS2
  obtain ⟨hOutNonEmpty, hNotDup⟩ := checkOutFresh_ok hFresh
  obtain ⟨⟨inVid, inShape⟩, hInAct, hS4⟩ := except_bind_ok hS3
  obtain ⟨⟨c, h', w'⟩, hShOk, hS5⟩ := except_bind_ok hS4
  obtain ⟨attrs, hAttrs, hS6⟩ := except_bind_ok hS5
  obtain ⟨resolved, hResOnnx, hS7⟩ := except_bind_ok hS6
  obtain ⟨⟨backend, gh, gw⟩, hResBack, hS8⟩ := except_bind_ok hS7
  obtain ⟨hGuardOr, hS9⟩ := except_ite_throw_ok hS8
  cases hS9
  have hInShEq : inShape = [1, c, h', w'] := expectShape1CHW_ok hShOk
  subst hInShEq
  obtain ⟨hCPos, hHPos, hWPos, backend0, gh0, gw0, hRes0, hOutSh0, hGhPos, hGwPos, hOutDimsSome⟩ :=
    resolveOnnxPool_props hResOnnx
  have hBackEq : (backend, gh, gw) = (backend0, gh0, gw0) :=
    Except.ok.inj (hResBack.symm.trans hRes0)
  rcases Prod.mk.inj hBackEq with ⟨rfl, hGhwEq⟩
  rcases Prod.mk.inj hGhwEq with ⟨rfl, rfl⟩
  have hGuard : poolBackendGuardOk kind { c := c, h := h', w := w' }
      resolved.kh resolved.kw resolved.excludePad backend gh gw = true := by
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hGuardOr
    exact hGuardOr.2
  have hLu' : lookupLowerMap mp nd.inputs[0]! = some (inVid, [1, c, h', w'], false) :=
    lookupActivation_ok hInAct
  obtain ⟨_, tvIn, hOnnxIn, hCoreIn, hShIn, _⟩ :=
    hRel.2.1 nd.inputs[0]! inVid [1, c, h', w'] false hLu'
  simp only [Bool.false_eq_true, ↓reduceIte] at hCoreIn
  have hLiftIn : liftOnnxToCoreTensorVal tvIn = tvIn :=
    liftOnnxToCoreTensorVal_eq_self tvIn (by rw [hShIn]; rfl)
  rw [hLiftIn] at hCoreIn
  obtain ⟨yOnnx, hEvalPool, hYOnnxSh, hYOnnxNN⟩ :=
    evalCorePoolVal_exists kind resolved.kh resolved.kw resolved.sh resolved.sw resolved.pad
      resolved.excludePad tvIn c h' w' backend gh gw hShIn
      ⟨hCPos, hHPos, hWPos⟩ ⟨hGhPos, hGwPos⟩ hResBack hGuard
  have hLiftY : liftOnnxToCoreTensorVal yOnnx = yOnnx :=
    liftOnnxToCoreTensorVal_eq_self yOnnx (by rw [hYOnnxSh]; rfl)
  let outName := nd.outputs[0]!
  have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
    rw [← hRel.1 outName]; exact hNotDup
  have hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
      .ok (((outName, yOnnx) :: envOnnx), int64Inits, deqEnv) := by
    unfold evalOnnxNode
    cases kind <;> (
      dsimp only [opName] at hOp hAttrs hResOnnx
      simp only [bind, Except.bind, hDomOk, hDisj, hDisjQ, hDisjD, hOp,
        Bool.false_eq_true, ↓reduceIte]
      unfold evalOnnxPool
      simp only [bind, Except.bind, hArity, hOutNonEmpty, outName, hNotDupOnnx,
        Bool.false_eq_true, ↓reduceIte, hOnnxIn, hShIn, hAttrs, hResOnnx, hOutSh0,
        hEvalPool, pure, Except.pure])
  let coreNdDef : IRNode CoreOp := {
    name := if nd.name.isEmpty then outName else nd.name
    op := .pool kind resolved.kh resolved.kw resolved.sh resolved.sw resolved.pad resolved.excludePad
    inputs := #[inVid]
    outputs := #[(nextVid, { shape := resolved.outShape.toArray, dtype := .fp16 })]
  }
  have hEvalOnnxStep : evalNodes onnxCoreQuantSem envCore [coreNdDef] =
      some (Env.set envCore nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
    rw [hLiftY]
    have hNd := evalSingleOutputNode_sem onnxCoreQuantSem envCore coreNdDef [liftFp16Tensor tvIn] nextVid _ yOnnx rfl
      (by simp [coreNdDef, lookupAll, hCoreIn])
      (by simp [coreNdDef, hOutSh0, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
            coreFp16QuantEvalCompute, unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor,
            coreFp16EvalCompute, hEvalPool])
      (by simpa [hOutSh0] using hYOnnxSh)
    simp [evalNodes, hNd]
  have hOutDimsOnnx : (onnxShapeToDims? resolved.outShape).isSome = true := by
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hOutDimsSome
    rw [onnxShapeToDims?_of_logicalToDims? hd]; rfl
  exact lowerOnnxNodeResult_single (emitted := [coreNdDef]) (envMid := envCore)
    hRel (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ => rfl)
    (hYOnnxSh.trans hOutSh0.symm) hOutDimsOnnx hNotDupOnnx
    hEvalNd hEvalOnnxStep
    (fun _ =>
      ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore [coreNdDef]
                (fun x hx a hOp => by simp only [List.mem_singleton] at hx; subst hx; cases hOp)]
          exact hEvalOnnxStep,
       hYOnnxNN⟩)

private theorem lowerFlatten_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap} {nd : OnnxNode}
    {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisj : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok ())
    (hOpFlat : nd.opType = "Flatten")
    (hStep : lowerFlatten nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds
      deqEnv envOnnx envCore := by
  unfold lowerFlatten at hStep
  obtain ⟨hArity, hS2⟩ := except_ite_throw_ok hStep
  obtain ⟨axis, hAxis, hS3⟩ := except_bind_ok hS2
  obtain ⟨⟨⟩, hFresh, hS4⟩ := except_bind_ok hS3
  obtain ⟨hOutNonEmpty, hNotDup⟩ := checkOutFresh_ok hFresh
  obtain ⟨⟨inVid, inShape⟩, hInAct, hS5⟩ := except_bind_ok hS4
  obtain ⟨c, hShOk, hS6⟩ := except_bind_ok hS5
  obtain ⟨hBounds, hS7⟩ := except_ite_throw_ok hS6
  obtain ⟨hAxisOk, hS8⟩ := except_ite_throw_ok hS7
  cases hS8
  have hCPos : 0 < c := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hBounds
    omega
  have hLu' : lookupLowerMap mp nd.inputs[0]! = some (inVid, [1, c, 1, 1], false) :=
    expectShape1C11_ok hShOk ▸ lookupActivation_ok hInAct
  obtain ⟨_, tvIn, hOnnxIn, hCoreIn, hShIn, _⟩ :=
    hRel.2.1 nd.inputs[0]! inVid [1, c, 1, 1] false hLu'
  simp only [Bool.false_eq_true, ↓reduceIte] at hCoreIn
  have hLiftIn : liftOnnxToCoreTensorVal tvIn = tvIn :=
    liftOnnxToCoreTensorVal_eq_self tvIn (by rw [hShIn]; rfl)
  rw [hLiftIn] at hCoreIn
  obtain ⟨yOnnx, hEvalResh, hYOnnxSh, hYOnnxElem⟩ :=
    evalReshape_flatten_exists tvIn c hShIn hCPos
  have hLiftY : liftOnnxToCoreTensorVal yOnnx = yOnnx :=
    liftOnnxToCoreTensorVal_eq_self yOnnx (by rw [hYOnnxSh]; simp [onnxShapeToCoreShape])
  let outName := nd.outputs[0]!
  let outShape : List Nat := [1, c]
  have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
    rw [← hRel.1 outName]; exact hNotDup
  have hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
      .ok (((outName, yOnnx) :: envOnnx), int64Inits, deqEnv) := by
    unfold evalOnnxNode
    simp only [bind, Except.bind, hDomOk, hDisj, hDisjQ, hDisjD, hOpFlat, hArity, hAxis,
      hOutNonEmpty, outName, hNotDupOnnx, Bool.false_eq_true, ↓reduceIte, hOnnxIn, hShIn,
      hBounds, hAxisOk, hEvalResh, pure, Except.pure]
  let coreNdDef : IRNode CoreOp := {
    name := if nd.name.isEmpty then outName else nd.name
    op := .reshape #[1, c]
    inputs := #[inVid]
    outputs := #[(nextVid, { shape := outShape.toArray, dtype := .fp16 })]
  }
  have hEvalOnnxStep : evalNodes onnxCoreQuantSem envCore [coreNdDef] =
      some (Env.set envCore nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
    rw [hLiftY]
    have hNd := evalSingleOutputNode_sem onnxCoreQuantSem envCore coreNdDef [liftFp16Tensor tvIn] nextVid _ yOnnx rfl
      (by simp [coreNdDef, lookupAll, hCoreIn])
      (by simp [coreNdDef, onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor #[1, c] tvIn yOnnx hEvalResh])
      (by simpa [outShape] using hYOnnxSh)
    simp [evalNodes, hNd]
  have hOutD : (onnxShapeToDims? outShape).isSome = true := by
    simp [outShape, onnxShapeToDims?, logicalToDims?, hCPos]
  exact lowerOnnxNodeResult_single (emitted := [coreNdDef]) (envMid := envCore)
    hRel (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ => rfl) hYOnnxSh hOutD hNotDupOnnx
    hEvalNd hEvalOnnxStep
    (fun hNN => by
      have hInNN := allNonNaN_val hNN hLu' hOnnxIn
      refine ⟨by
                rw [evalNodes_onnx_eq_core_of_no_lut envCore [coreNdDef]
                  (fun x hx a hOp => by simp only [List.mem_singleton] at hx; subst hx; cases hOp)]
                exact hEvalOnnxStep,
              fun idx => ?_⟩
      obtain ⟨idx', hIdxEq⟩ := hYOnnxElem idx
      rw [hIdxEq]; exact hInNN idx')

private theorem lowerGemm_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap} {nd : OnnxNode}
    {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisj : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok ())
    (hNotQuantW : (nd.inputs.size >= 2 && (onnxDeqWeightLookup deqEnv nd.inputs[1]!).isSome) = false)
    (hOpGemm : nd.opType = "Gemm")
    (hStep : lowerGemm inits nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds
      deqEnv envOnnx envCore := by
  unfold lowerGemm at hStep
  obtain ⟨hArity, hS2⟩ := except_ite_throw_ok hStep
  cases hMode : parseOnnxGemmMode nd.attributes.toList with
  | error _ => simp [hMode] at hS2
  | ok mode =>
    cases mode with
    | staticMatVec =>
      simp only [hMode] at hS2
      have hAttrs : parseOnnxGemmAttrs nd.attributes.toList = .ok () :=
        parseOnnxGemmAttrs_of_parseOnnxGemmMode_staticMatVec hMode
      obtain ⟨⟨⟩, hFresh, hS4⟩ := except_bind_ok hS2
      obtain ⟨hOutNonEmpty, hNotDup⟩ := checkOutFresh_ok hFresh
      obtain ⟨⟨aVid, aShape⟩, hAAct, hS5⟩ := except_bind_ok hS4
      cases hInitB : lookupOnnxInitSpec inits nd.inputs[1]! with
      | none => simp [hInitB] at hS5
      | some bSpec =>
        simp only [hInitB] at hS5
        obtain ⟨cInfo?, hCRes, hS6⟩ := except_bind_ok hS5
        obtain ⟨cin, hAShOk, hS7⟩ := except_bind_ok hS6
        obtain ⟨⟨cout, cinB⟩, hBShOk, hS8⟩ := except_bind_ok hS7
        obtain ⟨hCinNe, hS9⟩ := except_ite_throw_ok hS8
        obtain ⟨hBounds, hS10⟩ := except_ite_throw_ok hS9
        obtain ⟨⟨⟩, hBiasChk, hS11⟩ := except_bind_ok hS10
        cases hS11
        have hASh : aShape = [1, cin] := expectShape1C_ok hAShOk
        have hBSh : bSpec.shape = [cout, cinB] := expectShape2D_ok hBShOk
        obtain ⟨tvC?, hBiasOnnx, hShCEq, hBiasCore⟩ := lookupOptionalConstInit_sim hRel hCRes
        have hCinEq : cinB = cin := by simpa [bne_eq_false_iff_eq] using hCinNe
        have hDimsPos : 0 < cin ∧ 0 < cout := by
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, Nat.not_lt] at hBounds
          omega
        have hCShapeOk := checkGemmBiasShape_ok hBiasChk
        have hCValShapeOk : ∀ b, tvC? = some b → b.shape = [cout] := by
          intro b hb; have hm := hShCEq; rw [hb, Option.map_some] at hm
          cases hc : cInfo? with
          | none => rw [hc] at hm; cases hm
          | some c => rw [hc, Option.map_some, Option.some.injEq] at hm; exact hm.trans (hCShapeOk c hc)
        have hLuA' : lookupLowerMap mp nd.inputs[0]! = some (aVid, [1, cin], false) :=
          hASh ▸ lookupActivation_ok hAAct
        obtain ⟨hALt, tvA, hOnnxA, hCoreA, hShA, _⟩ :=
          hRel.2.1 nd.inputs[0]! aVid [1, cin] false hLuA'
        simp only [Bool.false_eq_true, ↓reduceIte] at hCoreA
        have hLiftA : liftOnnxToCoreTensorVal tvA = tvA :=
          liftOnnxToCoreTensorVal_eq_self tvA (by rw [hShA]; simp [onnxShapeToCoreShape])
        rw [hLiftA] at hCoreA
        have hOnnxB := hInit nd.inputs[1]! bSpec hInitB
        let outName := nd.outputs[0]!
        let w4D : TensorVal UInt16 := {
          shape := [cout, cin, 1, 1]
          data := fun idx => (f16BytesToWords bSpec.fp16Bytes).getD idx.val 0x0000
        }
        have hProd4D : shapeProd [cout, cin, 1, 1] = shapeProd bSpec.shape := by
          rw [hBSh, hCinEq]; simp [shapeProd]
        let spec4D : OnnxInitSpec := {
          name := if nd.name.isEmpty then s!"{outName}_w4d" else s!"{nd.name}_w4d"
          shape := [cout, cin, 1, 1]
          fp16Bytes := bSpec.fp16Bytes
          posDims := by
            simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq, Bool.and_eq_true]
            exact ⟨hDimsPos.2, hDimsPos.1, Nat.zero_lt_one, Nat.zero_lt_one⟩
          bytesSize := by rw [hProd4D]; exact bSpec.bytesSize
        }
        obtain ⟨hOutDimsSome, yOnnx, hEvalConv, hYOnnxSh, hYOnnxNN⟩ :=
          evalCoreConvVal_exists_gemm tvA w4D tvC? cin cout hShA rfl hCValShapeOk hDimsPos.1 hDimsPos.2
        have hLiftY : liftOnnxToCoreTensorVal yOnnx = yOnnx :=
          liftOnnxToCoreTensorVal_eq_self yOnnx (by rw [hYOnnxSh]; simp [onnxShapeToCoreShape])
        have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
          rw [← hRel.1 outName]; exact hNotDup
        have hEvalGemm1 : evalOnnxGemm envOnnx nd = .ok ((outName, yOnnx) :: envOnnx) := by
          unfold evalOnnxGemm
          simp only [bind, Except.bind, hArity, hAttrs, hOutNonEmpty,
            outName, hNotDupOnnx, Bool.false_eq_true, ↓reduceIte, hOnnxA, hOnnxB]
          rcases hBiasOnnx with ⟨hCN, hTvNone⟩ | ⟨cn, cVal, hCN, hLuC, hTvSome⟩
          · have hCN' : (if (nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty) = true then some nd.inputs[2]! else none) = none := hCN
            rw [hCN']; dsimp only [pure, Except.pure, bind, Except.bind]; subst hTvNone
            split
            · rename_i cin_o cout_o cinB_o hAShO hBShO
              have hA2 : [1, cin_o] = [1, cin] := hAShO.symm.trans hShA
              have hCinO : cin_o = cin := by injection hA2 with _ hA3; injection hA3
              have hB2 : [cout_o, cinB_o] = [cout, cinB] := hBShO.symm.trans hBSh
              have hCoutO : cout_o = cout := by injection hB2
              have hCinBO : cinB_o = cinB := by injection hB2 with _ hB3; injection hB3
              rcases hCinO.symm with rfl; rcases hCoutO.symm with rfl; rcases hCinBO.symm with rfl
              simp only [hCinNe, hBounds, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
              change (match evalCoreConvVal 1 1 1 1 #[0, 0, 0, 0] 1 .none tvA w4D none { shape := #[1, cout], dtype := .fp16 } with
                | some [y] => Except.ok ((outName, y) :: envOnnx) | _ => throw _) = _
              rw [hEvalConv]
            · rename_i hContra; exact False.elim (hContra cin cout cinB hShA hBSh)
          · have hCN' : (if (nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty) = true then some nd.inputs[2]! else none) = some cn := hCN
            rw [hCN']; dsimp only; rw [hLuC]; dsimp only [pure, Except.pure, bind, Except.bind]; subst hTvSome
            have hCValNe : (cVal.shape != [cout]) = false := by rw [hCValShapeOk cVal rfl]; simp
            split
            · rename_i cin_o cout_o cinB_o hAShO hBShO
              have hA2 : [1, cin_o] = [1, cin] := hAShO.symm.trans hShA
              have hCinO : cin_o = cin := by injection hA2 with _ hA3; injection hA3
              have hB2 : [cout_o, cinB_o] = [cout, cinB] := hBShO.symm.trans hBSh
              have hCoutO : cout_o = cout := by injection hB2
              have hCinBO : cinB_o = cinB := by injection hB2 with _ hB3; injection hB3
              rcases hCinO.symm with rfl; rcases hCoutO.symm with rfl; rcases hCinBO.symm with rfl
              simp only [hCinNe, hBounds, hCValNe, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
              change (match evalCoreConvVal 1 1 1 1 #[0, 0, 0, 0] 1 .none tvA w4D (some cVal) { shape := #[1, cout], dtype := .fp16 } with
                | some [y] => Except.ok ((outName, y) :: envOnnx) | _ => throw _) = _
              rw [hEvalConv]
            · rename_i hContra; exact False.elim (hContra cin cout cinB hShA hBSh)
        have hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
            .ok (((outName, yOnnx) :: envOnnx), int64Inits, deqEnv) := by
          unfold evalOnnxNode
          simp only [bind, Except.bind, pure, Except.pure, hDomOk, hDisj, hDisjQ, hDisjD, hOpGemm,
            hNotQuantW, hEvalGemm1, Bool.false_eq_true, ↓reduceIte]
        let w4DNodeDef : IRNode CoreOp := {
          name := if nd.name.isEmpty then s!"{outName}_w4d" else s!"{nd.name}_w4d"
          op := .const (.fp16 bSpec.fp16Bytes)
          inputs := #[]
          outputs := #[(nextVid, { shape := #[cout, cin, 1, 1], dtype := .fp16 })]
        }
        let convNodeDef : IRNode CoreOp := {
          name := if nd.name.isEmpty then outName else nd.name
          op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 cInfo?.isSome .none
          inputs := match cInfo? with
            | none => #[aVid, nextVid]
            | some (cVid, _) => #[aVid, nextVid, cVid]
          outputs := #[(nextVid + 1, { shape := #[1, cout], dtype := .fp16 })]
        }
        let envMid := Env.set envCore nextVid (liftFp16Tensor w4D)
        have hEvalW4D : evalNode onnxCoreQuantSem envCore w4DNodeDef = some envMid :=
          evalSingleOutputNode_sem onnxCoreQuantSem envCore w4DNodeDef [] nextVid _ w4D rfl rfl
            (by simp [w4DNodeDef, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
                  coreFp16QuantEvalCompute, unliftFp16Tensors?, evalCoreConstVal_initSpec spec4D, spec4D, w4D])
            rfl
        have hCoreA1 : envMid aVid = some (liftFp16Tensor tvA) := by
          simp only [envMid, Env.set]
          have hNe : (aVid == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hALt)
          rw [hNe]; exact hCoreA
        have hCoreW1 : envMid nextVid = some (liftFp16Tensor w4D) := by simp [envMid, Env.set]
        have hEvalConvNd : evalNode onnxCoreQuantSem envMid convNodeDef =
            some (Env.set envMid (nextVid + 1) (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
          rw [hLiftY]
          cases cInfo? with
          | none =>
            cases tvC? with
            | none =>
              exact evalSingleOutputNode_sem onnxCoreQuantSem envMid convNodeDef
                [liftFp16Tensor tvA, liftFp16Tensor w4D] (nextVid + 1) _ yOnnx rfl
                (by simp [convNodeDef, lookupAll, hCoreA1, hCoreW1])
                (by simp [convNodeDef, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
                      coreFp16QuantEvalCompute, unliftFp16Tensor_liftFp16Tensor,
                      coreFp16EvalCompute, hEvalConv])
                (by simpa using hYOnnxSh)
            | some _ => cases hBiasCore
          | some cp =>
            rcases cp with ⟨cVid, cSh⟩
            cases tvC? with
            | none => cases hBiasCore
            | some tvC =>
              have hCoreC1 : envMid cVid = some (liftFp16Tensor tvC) := by
                simp only [envMid, Env.set]
                have hNe : (cVid == nextVid) = false := beq_false_of_ne (Nat.ne_of_lt hBiasCore.1)
                rw [hNe]; exact hBiasCore.2
              exact evalSingleOutputNode_sem onnxCoreQuantSem envMid convNodeDef
                [liftFp16Tensor tvA, liftFp16Tensor w4D, liftFp16Tensor tvC] (nextVid + 1) _ yOnnx rfl
                (by simp [convNodeDef, lookupAll, hCoreA1, hCoreW1, hCoreC1])
                (by simp [convNodeDef, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
                      coreFp16QuantEvalCompute, unliftFp16Tensor_liftFp16Tensor,
                      coreFp16EvalCompute, hEvalConv])
                (by simpa using hYOnnxSh)
        have hEvalGemm : evalNodes onnxCoreQuantSem envCore [w4DNodeDef, convNodeDef] =
            some (Env.set envMid (nextVid + 1) (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
          simp [evalNodes, hEvalW4D, hEvalConvNd]
        have hMidLo : ∀ v, v < nextVid → envMid v = envCore v := fun v hv => by
          simp only [envMid, Env.set]
          have hNe : (v == nextVid) = false := beq_false_of_ne (by omega); simp [hNe]
        have hMidHi : ∀ v, nextVid + 1 ≤ v → envMid v = envCore v := fun v hv => by
          simp only [envMid, Env.set]
          have hNe : (v == nextVid) = false := beq_false_of_ne (by omega); simp [hNe]
        have hOutDimsOnnx : (onnxShapeToDims? [1, cout]).isSome = true := by
          obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hOutDimsSome
          rw [onnxShapeToDims?_of_logicalToDims? hd]; rfl
        have hRes := lowerOnnxNodeResult_single (emitted := [w4DNodeDef, convNodeDef]) (envMid := envMid)
          hRel (Nat.le_succ _) hMidLo hMidHi hYOnnxSh hOutDimsOnnx hNotDupOnnx
          hEvalNd hEvalGemm
          (fun _ =>
            ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore [w4DNodeDef, convNodeDef]
                      (fun x hx a hOp => by
                        rcases List.mem_cons.mp hx with rfl | hM1
                        · cases hOp
                        · simp only [List.mem_singleton] at hM1; subst hM1; cases hOp)]
                exact hEvalGemm,
             hYOnnxNN⟩)
        cases cInfo? <;> exact hRes
    | dynamicMatMul scaleBits =>
      simp only [hMode] at hS2
      obtain ⟨e, hAttrs⟩ := parseOnnxGemmAttrs_err_of_parseOnnxGemmMode_dynamicMatMul hMode
      obtain ⟨hNoC, hS3⟩ := except_ite_throw_ok hS2
      obtain ⟨⟨⟩, hFresh, hS4⟩ := except_bind_ok hS3
      obtain ⟨hOutNonEmpty, hNotDup⟩ := checkOutFresh_ok hFresh
      obtain ⟨⟨aVid, aShape⟩, hAAct, hS5⟩ := except_bind_ok hS4
      obtain ⟨⟨bVid, bShape⟩, hBAct, hS6⟩ := except_bind_ok hS5
      cases hASh : aShape with
      | nil => simp [hASh] at hS6
      | cons m rA1 =>
        cases rA1 with
        | nil => simp [hASh] at hS6
        | cons k rA2 =>
          cases rA2 with
          | cons _ _ => simp [hASh] at hS6
          | nil =>
            cases hBSh : bShape with
            | nil => simp [hASh, hBSh] at hS6
            | cons kB rB1 =>
              cases rB1 with
              | nil => simp [hASh, hBSh] at hS6
              | cons n rB2 =>
                cases rB2 with
                | cons _ _ => simp [hASh, hBSh] at hS6
                | nil =>
                  simp only [hASh, hBSh] at hS6
                  split at hS6
                  · cases hS6
                  · rename_i hGuardNeg
                    cases hS6
                    have hGuard : (k == kB && decide (2 ≤ m) && decide (m ≤ 2048) &&
                        decide (2 ≤ k) && decide (k ≤ 32768) && decide (1 ≤ n) && decide (n ≤ 65535)) = true := by
                      cases hG : (k == kB && decide (2 ≤ m) && decide (m ≤ 2048) &&
                          decide (2 ≤ k) && decide (k ≤ 32768) && decide (1 ≤ n) && decide (n ≤ 65535))
                      · simp [hG] at hGuardNeg
                      · rfl
                    have hGuardProps : k = kB ∧ 2 ≤ m ∧ m ≤ 2048 ∧ 2 ≤ k ∧ k ≤ 32768 ∧ 1 ≤ n ∧ n ≤ 65535 := by
                      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hGuard
                      exact ⟨hGuard.1.1.1.1.1.1, hGuard.1.1.1.1.1.2, hGuard.1.1.1.1.2,
                        hGuard.1.1.1.2, hGuard.1.1.2, hGuard.1.2, hGuard.2⟩
                    rcases hGuardProps with ⟨hKeq, hMGe, hMLe, hKGe, hKLe, hNGe, hNLe⟩
                    subst hKeq
                    obtain ⟨hFin, hNz⟩ := parseOnnxGemmMode_dynamicMatMul_scale_ok hMode
                    have hLuA' : lookupLowerMap mp nd.inputs[0]! = some (aVid, [m, k], false) :=
                      hASh ▸ lookupActivation_ok hAAct
                    have hLuB' : lookupLowerMap mp nd.inputs[1]! = some (bVid, [k, n], false) :=
                      hBSh ▸ lookupActivation_ok hBAct
                    obtain ⟨_, tvA, hOnnxA, hCoreA, hShA, _⟩ :=
                      hRel.2.1 nd.inputs[0]! aVid [m, k] false hLuA'
                    obtain ⟨_, tvB, hOnnxB, hCoreB, hShB, _⟩ :=
                      hRel.2.1 nd.inputs[1]! bVid [k, n] false hLuB'
                    simp only [Bool.false_eq_true, ↓reduceIte] at hCoreA hCoreB
                    have hCoreShA : onnxShapeToCoreShape [m, k] = [1, m, k] := by
                      unfold onnxShapeToCoreShape
                      simp [show m ≥ 2 by omega, show k ≥ 1 by omega]
                    have hCoreShB : onnxShapeToCoreShape [k, n] = [1, k, n] := by
                      unfold onnxShapeToCoreShape
                      simp [show k ≥ 2 by omega, show n ≥ 1 by omega]
                    have hCoreShY : onnxShapeToCoreShape [m, n] = [1, m, n] := by
                      unfold onnxShapeToCoreShape
                      simp [show m ≥ 2 by omega, show n ≥ 1 by omega]
                    let a3O : TensorVal UInt16 := liftOnnxToCoreTensorVal tvA
                    let b3O : TensorVal UInt16 := liftOnnxToCoreTensorVal tvB
                    have hShA3O : a3O.shape = [1, m, k] := by
                      simp [a3O, liftOnnxToCoreTensorVal, hShA, hCoreShA]
                    have hShB3O : b3O.shape = [1, k, n] := by
                      simp [b3O, liftOnnxToCoreTensorVal, hShB, hCoreShB]
                    obtain ⟨y3O, hEvalMm, hY3OSh, hY3ONN⟩ :=
                      evalCoreMatmulVal_exists_2d scaleBits a3O b3O m k n hShA3O hShB3O
                        ⟨hMGe, hMLe⟩ ⟨hKGe, hKLe⟩ ⟨hNGe, hNLe⟩ hFin hNz
                    have hProdY : shapeProd [m, n] = shapeProd y3O.shape := by
                      rw [hY3OSh]; simp [shapeProd]
                    let yOnnx : TensorVal UInt16 := {
                      shape := [m, n]
                      data := fun idx => y3O.data ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt hProdY⟩
                    }
                    have hYOnnxNN : ∀ idx, isF16NaN (yOnnx.data idx) = false :=
                      fun idx => hY3ONN _
                    have hTvMkEq : ∀ {s1 s2 : List Nat} (hs : s1 = s2)
                        (d1 : Fin (shapeProd s1) → UInt16) (d2 : Fin (shapeProd s2) → UInt16),
                        (∀ i : Fin (shapeProd s1), d1 i = d2 ⟨i.val, hs ▸ i.isLt⟩) →
                        (⟨s1, d1⟩ : TensorVal UInt16) = ⟨s2, d2⟩ := by
                      intro s1 s2 hs d1 d2 hd
                      subst hs; congr 1; funext i; exact hd i
                    have hLiftY : y3O = liftOnnxToCoreTensorVal yOnnx := by
                      cases y3O with
                      | mk sh3 d3 =>
                        dsimp only at hY3OSh
                        subst hY3OSh
                        dsimp only [liftOnnxToCoreTensorVal, yOnnx]
                        have hShEq : ([1, m, n] : List Nat) = onnxShapeToCoreShape [m, n] := hCoreShY.symm
                        exact hTvMkEq hShEq _ _ (fun _ => rfl)
                    let outName := nd.outputs[0]!
                    have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
                      rw [← hRel.1 outName]; exact hNotDup
                    have hEvalGemm2 : evalOnnxGemm envOnnx nd = .ok ((outName, yOnnx) :: envOnnx) := by
                      unfold evalOnnxGemm
                      simp only [hArity, hAttrs, hMode, hNoC,
                        hOutNonEmpty, outName, hNotDupOnnx, Bool.false_eq_true, ↓reduceIte,
                        hOnnxA, hOnnxB]
                      split
                      · rename_i m_o k_o kB_o n_o hAO hBO
                        have hA2 : [m_o, k_o] = [m, k] := hAO.symm.trans hShA
                        have hB2 : [kB_o, n_o] = [k, n] := hBO.symm.trans hShB
                        have hmEq : m_o = m := by injection hA2
                        have hkEq : k_o = k := by injection hA2 with _ hA3; injection hA3
                        have hkBEq : kB_o = k := by injection hB2
                        have hnEq : n_o = n := by injection hB2 with _ hB3; injection hB3
                        rcases hmEq.symm with rfl; rcases hkEq.symm with rfl; rcases hkBEq.symm with rfl; rcases hnEq.symm with rfl
                        simp only [hGuard, ↓reduceDIte]
                        have hA3Eq : ∀ (hP : ∀ idx : Fin (shapeProd [1, m, k]), idx.val < shapeProd tvA.shape),
                            (⟨[1, m, k], fun idx => tvA.data ⟨idx.val, hP idx⟩⟩ : TensorVal UInt16) = a3O := by
                          intro hP
                          dsimp only [a3O, liftOnnxToCoreTensorVal]
                          have hEq : ([1, m, k] : List Nat) = onnxShapeToCoreShape tvA.shape := by
                            rw [hShA, hCoreShA]
                          exact hTvMkEq hEq _ _ (fun _ => rfl)
                        have hB3Eq : ∀ (hP : ∀ idx : Fin (shapeProd [1, k, n]), idx.val < shapeProd tvB.shape),
                            (⟨[1, k, n], fun idx => tvB.data ⟨idx.val, hP idx⟩⟩ : TensorVal UInt16) = b3O := by
                          intro hP
                          dsimp only [b3O, liftOnnxToCoreTensorVal]
                          have hEq : ([1, k, n] : List Nat) = onnxShapeToCoreShape tvB.shape := by
                            rw [hShB, hCoreShB]
                          exact hTvMkEq hEq _ _ (fun _ => rfl)
                        rw [hA3Eq, hB3Eq, hEvalMm]
                        simp only [hY3OSh, ↓reduceDIte, pure, Except.pure]
                        rfl
                      · rename_i hContra
                        exact False.elim (hContra m k k n hShA hShB)
                    have hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
                        .ok (((outName, yOnnx) :: envOnnx), int64Inits, deqEnv) := by
                      unfold evalOnnxNode
                      simp only [bind, Except.bind, pure, Except.pure, hDomOk, hDisj, hDisjQ, hDisjD,
                        hOpGemm, hNotQuantW, hEvalGemm2, Bool.false_eq_true, ↓reduceIte]
                    let coreNdDef : IRNode CoreOp := {
                      name := if nd.name.isEmpty then outName else nd.name
                      op := .matmul false false scaleBits
                      inputs := #[aVid, bVid]
                      outputs := #[(nextVid, { shape := #[1, m, n], dtype := .fp16 })]
                    }
                    have hEvalOnnxStep : evalNodes onnxCoreQuantSem envCore [coreNdDef] =
                        some (Env.set envCore nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
                      rw [← hLiftY]
                      have hNd := evalSingleOutputNode_sem onnxCoreQuantSem envCore coreNdDef
                        [liftFp16Tensor a3O, liftFp16Tensor b3O] nextVid _ y3O rfl
                        (by simp [coreNdDef, lookupAll, a3O, b3O, hCoreA, hCoreB])
                        (by simp [coreNdDef, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
                              coreFp16QuantEvalCompute, unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor,
                              coreFp16EvalCompute, hEvalMm])
                        (by simpa using hY3OSh)
                      simp [evalNodes, hNd]
                    have hOutDimsOnnx : (onnxShapeToDims? [m, n]).isSome = true := by
                      rw [onnxShapeToDims?_eq_logicalToDims?_core, hCoreShY]
                      unfold logicalToDims?
                      simp [show m > 0 by omega, show n > 0 by omega]
                    exact lowerOnnxNodeResult_single (emitted := [coreNdDef]) (envMid := envCore)
                      (outShape := [m, n]) hRel (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ => rfl)
                      rfl hOutDimsOnnx hNotDupOnnx hEvalNd hEvalOnnxStep
                      (fun _ =>
                        ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore [coreNdDef]
                                  (fun x hx a hOp => by simp only [List.mem_singleton] at hx; subst hx; cases hOp)]
                            exact hEvalOnnxStep,
                         hYOnnxNN⟩)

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

private theorem lowerHardSigmoid_sim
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

private theorem lowerHardSwish_sim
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

theorem lowerOnnxNodes_sim
    (opset : Int) (inits : List OnnxInitSpec) (int64Inits int64Inits' : OnnxInt64InitMap)
    (quantInits : OnnxQuantInitMap) (nodes : List OnnxNode)
    (nextVid nextVid' : Nat) (mp mp' : OnnxLowerMap)
    (deqMp deqMp' : OnnxDeqLowerMap)
    (acc coreNodes : List (IRNode CoreOp))
    (envOnnx : OnnxValEnv) (deqEnv : OnnxDeqWeightMap) (envCore : Env CoreQuantScalar)
    (hLower : lowerOnnxNodes opset inits int64Inits quantInits nextVid mp deqMp nodes acc =
      .ok (nextVid', mp', int64Inits', deqMp', coreNodes))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hDeqRel : DeqEnvRel nextVid deqMp deqEnv envCore)
    (hInit : InitEnvMatch inits envOnnx) :
    LowerNodesQuantSimResult opset inits int64Inits int64Inits' quantInits nodes
      nextVid' mp mp' deqMp' acc coreNodes envOnnx deqEnv envCore := by
  induction nodes generalizing int64Inits nextVid mp deqMp acc envOnnx deqEnv envCore with
  | nil =>
    unfold lowerOnnxNodes at hLower
    cases hLower
    exact ⟨envOnnx, deqEnv, envCore, [], by simp, rfl, rfl, hRel, hDeqRel, fun h => ⟨rfl, h⟩⟩
  | cons nd rest ih =>
    unfold lowerOnnxNodes at hLower
    obtain ⟨⟨nv1, mp1, int64Inits1, deqMp1, coreNds⟩, hStep, hTail⟩ := except_bind_ok hLower
    have hStepUnf := hStep
    unfold lowerOnnxNode at hStepUnf
    obtain ⟨hDomOk, hS0⟩ := except_ite_throw_ok hStepUnf
    obtain ⟨⟨⟩, hDisj, hS0q⟩ := except_bind_ok hS0
    obtain ⟨⟨⟩, hDisjQ, hS0d⟩ := except_bind_ok hS0q
    obtain ⟨⟨⟩, hDisjD, hS1⟩ := except_bind_ok hS0d
    have hDisjDeq := checkOutputsDisjointFromDeq_of_lower hDeqRel hDisjD
    cases hOp : nd.opType with
    | _ =>
      rw [hOp] at hS1
      split at hS1
      · rename_i hStr
        exact lowerCastQuantToInt64_sim hDomOk hDisj hDisjQ hDisjD (hOp.trans hStr)
          hS1 hTail hRel hDeqRel hInit ih
      · rename_i hStr
        exact lowerGatherPal_sim hDomOk hDisj hDisjQ hDisjD (hOp.trans hStr)
          hS1 hTail hRel hDeqRel hInit ih
      · rename_i hStr
        obtain ⟨⟨nv1', mp1', deqMp1', coreNds'⟩, hL, hPure⟩ := except_bind_ok hS1
        cases hPure
        exact lowerDequantizeLinear_sim hDomOk hDisj hDisjQ hDisjD (hOp.trans hStr)
          hL hTail hRel hDeqRel hInit ih
      · rename_i hStr
        by_cases hQ : (nd.inputs.size >= 2 && (lookupDeqLowerMap deqMp nd.inputs[1]!).isSome) = true
        · simp only [hQ, ↓reduceIte] at hS1
          obtain ⟨⟨nv1', mp1', coreNds'⟩, hL, hPure⟩ := except_bind_ok hS1
          cases hPure
          by_cases hIs3D : ∃ wEntry, lookupDeqLowerMap deqMp nd.inputs[1]! = some wEntry ∧ wEntry.shape.length = 3
          · exact lowerConvQuant1D_sim hDomOk hDisj hDisjQ hDisjD (hOp.trans hStr) hQ hIs3D
              hL hTail hRel hDeqRel hInit ih
          · exact lowerConvQuant_sim hDomOk hDisj hDisjQ hDisjD (hOp.trans hStr) hQ
              (fun wEntry hLu h3 => hIs3D ⟨wEntry, hLu, h3⟩)
              hL hTail hRel hDeqRel hInit ih
        · have hQF : (nd.inputs.size >= 2 && (lookupDeqLowerMap deqMp nd.inputs[1]!).isSome) = false :=
            Bool.eq_false_iff.mpr hQ
          have hQFOnnx : (nd.inputs.size >= 2 && (onnxDeqWeightLookup deqEnv nd.inputs[1]!).isSome) = false := by
            rw [← hDeqRel.1]; exact hQF
          simp only [hQF, Bool.false_eq_true, ↓reduceIte] at hS1
          split at hS1
          · split at hS1
            · obtain ⟨⟨nv1', mp1', coreNds'⟩, hL, hPure⟩ := except_bind_ok hS1
              cases hPure
              exact lowerNodesQuantSim_of_step
                (lowerConv1D_sim hDomOk hDisj hDisjQ hDisjD (hOp.trans hStr) hQF hL hRel hDeqRel hInit)
                hDeqRel hInit hTail ih
            · obtain ⟨⟨nv1', mp1', coreNds'⟩, hL, hPure⟩ := except_bind_ok hS1
              cases hPure
              exact lowerNodesQuantSim_of_step
                (lowerConv_sim hDomOk hDisj hDisjQ hDisjDeq hQFOnnx (hOp.trans hStr) hL hRel)
                hDeqRel hInit hTail ih
          · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hS1
            obtain ⟨⟨nv1', mp1', coreNds'⟩, hL, hPure⟩ := except_bind_ok hS1
            cases hPure
            exact lowerNodesQuantSim_of_step
              (lowerConv_sim hDomOk hDisj hDisjQ hDisjDeq hQFOnnx (hOp.trans hStr) hL hRel)
              hDeqRel hInit hTail ih
      · rename_i hStr
        by_cases hQ : (nd.inputs.size >= 2 && (lookupDeqLowerMap deqMp nd.inputs[1]!).isSome) = true
        · simp only [hQ, ↓reduceIte] at hS1
          obtain ⟨⟨nv1', mp1', coreNds'⟩, hL, hPure⟩ := except_bind_ok hS1
          cases hPure
          exact lowerGemmQuant_sim hDomOk hDisj hDisjQ hDisjD (hOp.trans hStr) hQ
            hL hTail hRel hDeqRel hInit ih
        · have hQF : (nd.inputs.size >= 2 && (lookupDeqLowerMap deqMp nd.inputs[1]!).isSome) = false :=
            Bool.eq_false_iff.mpr hQ
          have hQFOnnx : (nd.inputs.size >= 2 && (onnxDeqWeightLookup deqEnv nd.inputs[1]!).isSome) = false := by
            rw [← hDeqRel.1]; exact hQF
          simp only [hQF, Bool.false_eq_true, ↓reduceIte] at hS1
          obtain ⟨⟨nv1', mp1', coreNds'⟩, hL, hPure⟩ := except_bind_ok hS1
          cases hPure
          exact lowerNodesQuantSim_of_step
            (lowerGemm_sim hDomOk hDisj hDisjQ hDisjDeq hQFOnnx (hOp.trans hStr) hL hRel hInit)
            hDeqRel hInit hTail ih
      · rename_i hStr
        obtain ⟨⟨nv1', mp1', coreNds'⟩, hL, hPure⟩ := except_bind_ok hS1
        cases hPure
        exact lowerNodesQuantSim_of_step
          (lowerSplit_sim hDomOk hDisj hDisjQ hDisjD (hOp.trans hStr) hL hRel hDeqRel)
          hDeqRel hInit hTail ih
      · dsimp only at hS1
        have finishStep {k : Except String (Nat × OnnxLowerMap × List (IRNode CoreOp))}
            (hBind : (k >>= fun p => pure (p.1, p.2.1, int64Inits, deqMp, p.2.2)) =
              .ok (nv1, mp1, int64Inits1, deqMp1, coreNds))
            (hSim : k = .ok (nv1, mp1, coreNds) →
              LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds
                deqEnv envOnnx envCore) :
            LowerNodesQuantSimResult opset inits int64Inits int64Inits' quantInits (nd :: rest)
              nextVid' mp mp' deqMp' acc coreNodes envOnnx deqEnv envCore := by
          obtain ⟨⟨nv1', mp1', coreNds'⟩, hL, hPure⟩ := except_bind_ok hBind
          cases hPure
          exact lowerNodesQuantSim_of_step (hSim hL) hDeqRel hInit hTail ih
        split at hS1
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerRelu_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerClip_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel hInit)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerSigmoid_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerTanh_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerHardSigmoid_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerHardSwish_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerGelu_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerReciprocal_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerSqrt_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerNeg_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerOnnxPeBinary_sim (Or.inl rfl)
            (fun env' hEv => by unfold evalOnnxNode; simp [bind, Except.bind, pure, Except.pure, hDomOk, hDisj, hDisjQ, hDisjDeq, hOp, hStr, hEv])
            hL hRel hInit)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerOnnxPeBinary_sim (Or.inr (Or.inl rfl))
            (fun env' hEv => by unfold evalOnnxNode; simp [bind, Except.bind, pure, Except.pure, hDomOk, hDisj, hDisjQ, hDisjDeq, hOp, hStr, hEv])
            hL hRel hInit)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerOnnxPeBinary_sim (Or.inr (Or.inr (Or.inl rfl)))
            (fun env' hEv => by unfold evalOnnxNode; simp [bind, Except.bind, pure, Except.pure, hDomOk, hDisj, hDisjQ, hDisjDeq, hOp, hStr, hEv])
            hL hRel hInit)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerOnnxPeBinary_sim (Or.inr (Or.inr (Or.inr rfl)))
            (fun env' hEv => by unfold evalOnnxNode; simp [bind, Except.bind, pure, Except.pure, hDomOk, hDisj, hDisjQ, hDisjDeq, hOp, hStr, hEv])
            hL hRel hInit)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerGlobalAveragePool_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerReduceMean_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerSoftmax_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerLayerNorm_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel hInit)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerRmsNorm_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel hInit)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerGroupNorm_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel hInit)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerBatchNorm_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel hInit)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerPool_sim (kind := .max) hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerPool_sim (kind := .avg) hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerFlatten_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerConcat_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel hInit)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerReshape_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerTranspose_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerSlice_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerUnsqueeze_sim hDomOk hDisj hDisjQ hDisjD (hOp.trans hStr) hL hRel hDeqRel)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerSqueeze_sim hDomOk hDisj hDisjQ hDisjD (hOp.trans hStr) hL hRel hDeqRel)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerPad_sim hDomOk hDisj hDisjQ hDisjD (hOp.trans hStr) hL hRel hDeqRel hInit)
        · rename_i hStr; exact finishStep hS1 (fun hL => lowerMatMul_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel hInit)
        · cases hS1

theorem resolveOnnxOutputs_sim
    (vis : List OnnxValueInfo) (outVids : List ValueId)
    (nextVid : Nat) (mp : OnnxLowerMap)
    (envOnnx : OnnxValEnv) (envCore : Env CoreQuantScalar)
    (hRes : resolveOnnxOutputs mp vis = .ok outVids)
    (hRel : LowerEnvRel nextVid mp envOnnx envCore) :
    ∃ (ysCore : List (TensorVal UInt16)) (outSurfs : List (Machine.Surface UInt16)),
      lookupAll envCore outVids = some (ysCore.map liftFp16Tensor) ∧
      collectOnnxOutputs envOnnx vis = .ok outSurfs ∧
      ∃ hLen : outSurfs.length = ysCore.length,
        ∀ (i : Nat) (hi : i < ysCore.length),
          ∃ (d : TensorDims) (hsh : logicalToDims? ysCore[i].shape = some d),
            outSurfs[i]'(hLen.symm ▸ hi) = surfaceOf d (tensorValToTensorLogical d ysCore[i] hsh) := by
  induction vis generalizing outVids with
  | nil =>
    unfold resolveOnnxOutputs at hRes
    cases hRes
    exact ⟨[], [], rfl, rfl, rfl, fun i hi => by cases hi⟩
  | cons vi rest ih =>
    unfold resolveOnnxOutputs at hRes
    cases hLu : lookupLowerMap mp vi.name with
    | none => simp [hLu] at hRes
    | some p =>
      rcases p with ⟨outVid, outShape, outIsC⟩
      simp only [hLu] at hRes
      obtain ⟨hNotC, hRes0⟩ := except_ite_throw_ok hRes
      obtain ⟨⟨⟩, hChk, hRes1⟩ := except_bind_ok hRes0
      obtain ⟨tailVids, hRest, hPure⟩ := except_bind_ok hRes1
      cases hPure
      obtain ⟨_, tv, hOnnx, hCore, hTvSh, hDimsFn⟩ := hRel.2.1 vi.name outVid outShape outIsC hLu
      have hDimsSome : (onnxShapeToDims? outShape).isSome = true := hDimsFn hNotC
      obtain ⟨d, hDOnnx⟩ := Option.isSome_iff_exists.mp hDimsSome
      have hDCore : logicalToDims? (onnxShapeToCoreShape tv.shape) = some d := by
        rw [hTvSh]; exact (onnxShapeToDims?_eq_logicalToDims?_core outShape).symm.trans hDOnnx
      have hCore' : envCore outVid = some (liftFp16Tensor (liftOnnxToCoreTensorVal tv)) := by
        simpa [hNotC] using hCore
      obtain ⟨ysTail, surfsTail, hEvTail, hColTail, hLenTail, hAtTail⟩ := ih tailVids hRest
      have hDCore' : logicalToDims? (liftOnnxToCoreTensorVal tv).shape = some d := hDCore
      refine ⟨liftOnnxToCoreTensorVal tv :: ysTail,
        surfaceOf d (tensorValToTensorLogical d (liftOnnxToCoreTensorVal tv) hDCore') :: surfsTail,
        ?_, ?_, by simp [hLenTail], fun i hi => ?_⟩
      · unfold lookupAll
        rw [hCore', hEvTail]; rfl
      · unfold collectOnnxOutputs
        have hChk' : checkOnnxOutputInfo vi tv.shape = .ok () := hTvSh.symm ▸ hChk
        simp only [bind, Except.bind, hOnnx, hChk']
        split
        · rename_i d2 hLog
          have hEqD : d2 = d := by
            have h1 : onnxShapeToDims? tv.shape = some d2 := onnxShapeToDims?_of_logicalToDims? hLog
            have h2 : onnxShapeToDims? tv.shape = some d := hTvSh.symm ▸ hDOnnx
            exact Option.some.inj (h1.symm.trans h2)
          subst hEqD
          have hLiftSelf : liftOnnxToCoreTensorVal tv = tv := liftOnnxToCoreTensorVal_of_logicalToDims hLog
          have hTenEq : tensorValToTensorLogical d2 tv hLog =
              tensorValToTensorLogical d2 (liftOnnxToCoreTensorVal tv) hDCore' := by
            have hCong : ∀ (t1 t2 : TensorVal UInt16)
                (h1 : logicalToDims? t1.shape = some d2) (h2 : logicalToDims? t2.shape = some d2),
                t1 = t2 → tensorValToTensorLogical d2 t1 h1 = tensorValToTensorLogical d2 t2 h2 := by
              intro t1 t2 h1 h2 hEq; subst hEq; rfl
            exact hCong tv (liftOnnxToCoreTensorVal tv) hLog hDCore' hLiftSelf.symm
          simp only [hColTail, pure, Except.pure, hTenEq]
        · rename_i hLog
          split
          · rename_i d2 hCore2
            have hEqD : d2 = d := Option.some.inj (hCore2.symm.trans hDCore)
            subst hEqD
            simp only [hColTail, pure, Except.pure]
            rfl
          · rename_i hNone
            rw [hDCore] at hNone; cases hNone
      · cases i with
        | zero => exact ⟨d, hDCore', rfl⟩
        | succ i' => exact hAtTail i' (Nat.lt_of_succ_lt_succ hi)

theorem unliftFp16Tensors_map_liftFp16Tensor (ys : List (TensorVal UInt16)) :
    unliftFp16Tensors? (ys.map liftFp16Tensor) = some ys := by
  induction ys with
  | nil => rfl
  | cons y rest ih =>
    rw [List.map_cons]
    unfold unliftFp16Tensors?
    rw [unliftFp16Tensor_liftFp16Tensor, ih]

theorem registerOnnxInputs_inputs_list
    (specs : List OnnxInputSpec) (nextVid : Nat) (mp : OnnxLowerMap)
    (acc : List (ValueId × String × TensorType)) :
    (registerOnnxInputs specs nextVid mp acc).2.2 =
      acc.reverse ++ specs.zipIdx.map (fun p =>
        (nextVid + p.2, p.1.name, { shape := (onnxShapeToCoreShape p.1.shape).toArray, dtype := .fp16 })) := by
  induction specs generalizing nextVid mp acc with
  | nil => simp [registerOnnxInputs]
  | cons s rest ih =>
    unfold registerOnnxInputs
    rw [ih]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.zipIdx_cons,
      List.map_cons, Nat.add_zero]
    congr 1; congr 1
    rw [List.zipIdx_succ, List.map_map]
    apply List.map_congr_left
    intro p _
    simp only [Function.comp_apply]
    have : nextVid + 1 + p.2 = nextVid + (p.2 + 1) := by omega
    rw [this]

theorem inputShapesMatch_of_specs
    (specs : List OnnxInputSpec) (envCore : Env CoreQuantScalar) (base : Nat)
    (hAt : ∀ (i : Fin specs.length),
      ∃ tv : TensorVal UInt16,
        envCore (base + i.val) = some (liftFp16Tensor tv) ∧
        tv.shape = onnxShapeToCoreShape (specs[i]'i.isLt).shape) :
    inputShapesMatch envCore (specs.zipIdx.map fun p =>
      (base + p.2, p.1.name, ({ shape := (onnxShapeToCoreShape p.1.shape).toArray, dtype := .fp16 } : TensorType))) = true := by
  induction specs generalizing base with
  | nil => rfl
  | cons s rest ih =>
    obtain ⟨tv0, hEnv0, hSh0⟩ := hAt ⟨0, Nat.zero_lt_succ _⟩
    rw [Nat.add_zero] at hEnv0
    have hSh0' : tv0.shape = onnxShapeToCoreShape s.shape := hSh0
    simp only [List.zipIdx_cons, List.map_cons, Nat.add_zero]
    unfold inputShapesMatch
    rw [hEnv0]
    simp only [liftFp16Tensor, hSh0', beq_self_eq_true, Bool.true_and]
    rw [List.zipIdx_succ, List.map_map]
    have hMap : (rest.zipIdx.map ((fun p : OnnxInputSpec × Nat =>
        (base + p.2, p.1.name, ({ shape := (onnxShapeToCoreShape p.1.shape).toArray, dtype := .fp16 } : TensorType))) ∘
        fun p => (p.1, p.2 + 1))) =
        rest.zipIdx.map (fun p =>
          ((base + 1) + p.2, p.1.name, ({ shape := (onnxShapeToCoreShape p.1.shape).toArray, dtype := .fp16 } : TensorType))) := by
      apply List.map_congr_left; intro p _; simp only [Function.comp_apply]
      have : base + (p.2 + 1) = (base + 1) + p.2 := by omega
      rw [this]
    rw [hMap]
    exact ih (base + 1) fun i => by
      obtain ⟨tvk, hEk, hSk⟩ := hAt ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      refine ⟨tvk, ?_, hSk⟩
      have : (base + 1) + i.val = base + (i.val + 1) := by omega
      rw [this]; exact hEk

theorem coreInputSurfacesLogicalList_eq
    (specs : List OnnxInputSpec) (surfs : List (Machine.Surface UInt16))
    (env : Env UInt16) (base : Nat)
    (hLen : surfs.length = specs.length)
    (hAt : ∀ (i : Fin specs.length),
      ∃ t : Tensor UInt16 (specs[i]'i.isLt).dims,
        surfs[i.val]'(hLen.symm ▸ i.isLt) = surfaceOf (specs[i]'i.isLt).dims t ∧
        env (base + i.val) = some (tensorToTensorValLogical (onnxShapeToCoreShape (specs[i]'i.isLt).shape)
          (specs[i]'i.isLt).dims
          ((onnxShapeToDims?_eq_logicalToDims?_core (specs[i]'i.isLt).shape).symm.trans (specs[i]'i.isLt).shapeValid)
          t)) :
    coreInputSurfacesLogicalList
      (specs.zipIdx.map fun p => ({ id := base + p.2, dims := p.1.dims } : DagAneInput))
      (specs.map (fun s => onnxShapeToCoreShape s.shape))
      env = some surfs := by
  induction specs generalizing surfs base with
  | nil =>
    cases surfs with
    | cons _ _ => simp at hLen
    | nil => rfl
  | cons s rest ih =>
    cases surfs with
    | nil => simp at hLen
    | cons surf srest =>
      have hCore0 : logicalToDims? (onnxShapeToCoreShape s.shape) = some s.dims :=
        (onnxShapeToDims?_eq_logicalToDims?_core s.shape).symm.trans s.shapeValid
      obtain ⟨t0, hSurf0, hEnv0⟩ := hAt ⟨0, Nat.zero_lt_succ _⟩
      dsimp only [List.getElem_cons_zero] at hSurf0 hEnv0
      rw [Nat.add_zero] at hEnv0
      simp only [List.zipIdx_cons, List.map_cons, Nat.add_zero]
      unfold coreInputSurfacesLogicalList
      have hHead : coreInputSurfaceLogical? { id := base, dims := s.dims } (onnxShapeToCoreShape s.shape) env = some surf := by
        unfold coreInputSurfaceLogical?
        have hEnv0' : env base = some (tensorToTensorValLogical (onnxShapeToCoreShape s.shape) s.dims hCore0 t0) := hEnv0
        rw [hEnv0']
        simp only [tensorToTensorValLogical, hCore0, ↓reduceDIte]
        have hT0 : tensorValToTensorLogical s.dims
            (tensorToTensorValLogical (onnxShapeToCoreShape s.shape) s.dims hCore0 t0) hCore0 = t0 :=
          tensorValToTensorLogical_tensorToTensorValLogical (onnxShapeToCoreShape s.shape) s.dims hCore0 t0
        change some (surfaceOf s.dims
          (tensorValToTensorLogical s.dims (tensorToTensorValLogical (onnxShapeToCoreShape s.shape) s.dims hCore0 t0) hCore0)) = some surf
        have hSurf0' : surf = surfaceOf s.dims t0 := hSurf0
        rw [hT0, hSurf0']
      rw [hHead]
      rw [List.zipIdx_succ, List.map_map]
      have hMapEq : (rest.zipIdx.map ((fun p : OnnxInputSpec × Nat => ({ id := base + p.2, dims := p.1.dims } : DagAneInput)) ∘
          fun p => (p.1, p.2 + 1))) =
          rest.zipIdx.map (fun p => ({ id := (base + 1) + p.2, dims := p.1.dims } : DagAneInput)) := by
        apply List.map_congr_left
        intro p _
        simp only [Function.comp_apply]
        have : base + (p.2 + 1) = (base + 1) + p.2 := by omega
        rw [this]
      rw [hMapEq]
      have hRest := ih srest (base + 1) (by simpa using hLen) (fun i => by
        obtain ⟨tk, hSk, hEk⟩ := hAt ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
        refine ⟨tk, hSk, ?_⟩
        have : (base + 1) + i.val = base + (i.val + 1) := by omega
        rw [this]; exact hEk)
      rw [hRest]

theorem extractDagInputsLogical_of_specs (specs : List OnnxInputSpec) (base : Nat) :
    extractDagInputsLogical (specs.zipIdx.map fun p =>
      (base + p.2, p.1.name, ({ shape := (onnxShapeToCoreShape p.1.shape).toArray, dtype := .fp16 } : TensorType))) =
      some (specs.zipIdx.map fun p => ({ id := base + p.2, dims := p.1.dims } : DagAneInput),
        specs.map (fun s => onnxShapeToCoreShape s.shape)) := by
  induction specs generalizing base with
  | nil => rfl
  | cons s rest ih =>
    have hCore0 : logicalToDims? (onnxShapeToCoreShape s.shape) = some s.dims :=
      (onnxShapeToDims?_eq_logicalToDims?_core s.shape).symm.trans s.shapeValid
    simp only [List.zipIdx_cons, List.map_cons, Nat.add_zero]
    unfold extractDagInputsLogical
    simp only [hCore0]
    rw [List.zipIdx_succ, List.map_map]
    have hMap1 : (rest.zipIdx.map ((fun p : OnnxInputSpec × Nat =>
        (base + p.2, p.1.name, ({ shape := (onnxShapeToCoreShape p.1.shape).toArray, dtype := .fp16 } : TensorType))) ∘
        fun p => (p.1, p.2 + 1))) =
        rest.zipIdx.map (fun p =>
          ((base + 1) + p.2, p.1.name, ({ shape := (onnxShapeToCoreShape p.1.shape).toArray, dtype := .fp16 } : TensorType))) := by
      apply List.map_congr_left; intro p _; simp only [Function.comp_apply]
      have : base + (p.2 + 1) = (base + 1) + p.2 := by omega
      rw [this]
    rw [hMap1, ih (base + 1)]
    have hNotAny : ((rest.zipIdx.map fun p => ({ id := base + 1 + p.2, dims := p.1.dims } : DagAneInput)).any
        fun inp => inp.id == base) = false := by
      rw [List.any_eq_false]
      intro inp hMem
      rw [List.mem_map] at hMem
      rcases hMem with ⟨p, _, rfl⟩
      simp only [beq_iff_eq]
      exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self base) (Nat.le_add_right _ _))
    have hFp : (DType.fp16 != DType.fp16) = false := rfl
    rw [hFp]
    dsimp only
    rw [hNotAny]
    simp only [Bool.false_eq_true, ↓reduceIte, List.map_map]
    congr 1; congr 1; congr 1
    apply List.map_congr_left; intro p _; simp only [Function.comp_apply]
    have : (base + 1) + p.2 = base + (p.2 + 1) := by omega
    rw [this]

-- ============================================================================
-- Single-Node Simulation Wrapper (`lowerOnnxNode_step_sim`)
-- ============================================================================

private theorem bindOutputs_preserves_lt {α : Type} (bound : Nat)
    (env : Env α) (outs : List (ValueId × TensorType)) (vals : List (TensorVal α))
    (hGe : ∀ out ∈ outs, bound ≤ out.1) :
    ∀ v, v < bound → bindOutputs env outs vals v = env v := by
  induction outs generalizing env vals with
  | nil => intro _ _; rfl
  | cons o rest ih =>
    cases vals with
    | nil => intro _ _; rfl
    | cons t ts =>
      intro v hv
      rcases o with ⟨vid, ty⟩
      unfold bindOutputs
      rw [ih (Env.set env vid t) ts (fun x hx => hGe x (List.mem_cons_of_mem _ hx)) v hv]
      have hB : bound ≤ vid := hGe (vid, ty) List.mem_cons_self
      simp only [Env.set, beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hv hB)),
        Bool.false_eq_true, ↓reduceIte]

private theorem evalNodes_preserves_lt_of_outputs_ge {Op α : Type}
    (sem : OpSemantics Op α) (bound : Nat) (env env' : Env α) (nds : List (IRNode Op))
    (hEv : evalNodes sem env nds = some env')
    (hOutGe : ∀ n ∈ nds, ∀ out ∈ n.outputs.toList, bound ≤ out.1) :
    ∀ v, v < bound → env' v = env v := by
  induction nds generalizing env with
  | nil =>
    cases hEv; intro _ _; rfl
  | cons nd rest ih =>
    unfold evalNodes at hEv
    cases hNd : evalNode sem env nd with
    | none => simp [hNd] at hEv
    | some env1 =>
      simp only [hNd] at hEv
      intro v hv
      rw [ih env1 hEv (fun n hn => hOutGe n (List.mem_cons_of_mem _ hn)) v hv]
      unfold evalNode at hNd
      cases hIns : lookupAll env nd.inputs.toList with
      | none => simp [hIns] at hNd
      | some inVals =>
        simp only [hIns] at hNd
        cases hOp : sem.evalOp nd.op inVals (nd.outputs.toList.map Prod.snd) with
        | none => simp [hOp] at hNd
        | some outVals =>
          simp only [hOp] at hNd
          split at hNd
          · cases hNd
            exact bindOutputs_preserves_lt bound env nd.outputs.toList outVals
              (hOutGe nd List.mem_cons_self) v hv
          · cases hNd

private theorem emitDeqWeightNodes_outputs_ge (baseName : String) (nextVid cout cin kh kw : Nat)
    (qSpec : Quant.QuantWeightSpec) :
    ∀ n ∈ emitDeqWeightNodes baseName nextVid cout cin kh kw qSpec,
      ∀ out ∈ n.outputs.toList, nextVid ≤ out.1 := by
  intro n hn out hout
  unfold emitDeqWeightNodes at hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl <;> simp only [List.mem_singleton] at hout <;>
    subst hout <;> omega

private theorem lowerCastQuantToInt64_ge {opset : Int} {int64Inits int64Inits1 : OnnxInt64InitMap}
    {quantInits : OnnxQuantInitMap} {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {deqMp deqMp1 : OnnxDeqLowerMap} {coreNds : List (IRNode CoreOp)} {nd : OnnxNode}
    (h : lowerCastQuantToInt64 opset int64Inits quantInits nextVid mp deqMp nd =
      .ok (nv1, mp1, int64Inits1, deqMp1, coreNds)) :
    nextVid ≤ nv1 ∧ ∀ n ∈ coreNds, ∀ out ∈ n.outputs.toList, nextVid ≤ out.1 := by
  unfold lowerCastQuantToInt64 at h
  obtain ⟨_, h1⟩ := except_ite_throw_ok h
  obtain ⟨_, _, h2⟩ := except_bind_ok h1
  obtain ⟨_, _, h3⟩ := except_bind_ok h2
  obtain ⟨_, h4⟩ := except_ite_throw_ok h3
  cases hQ : onnxQuantInitLookup quantInits nd.inputs[0]! with
  | none => simp [hQ] at h4
  | some qInit =>
    simp only [hQ] at h4
    obtain ⟨_, h5⟩ := except_ite_throw_ok h4
    obtain ⟨_, h6⟩ := except_ite_throw_ok h5
    cases h6
    exact ⟨Nat.le_refl _, fun _ hm => by cases hm⟩

private theorem lowerGatherPal_ge {inits : List OnnxInitSpec} {int64Inits int64Inits1 : OnnxInt64InitMap}
    {quantInits : OnnxQuantInitMap} {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {deqMp deqMp1 : OnnxDeqLowerMap} {coreNds : List (IRNode CoreOp)} {nd : OnnxNode}
    (h : lowerGatherPal inits int64Inits quantInits nextVid mp deqMp nd =
      .ok (nv1, mp1, int64Inits1, deqMp1, coreNds)) :
    nextVid ≤ nv1 ∧ ∀ n ∈ coreNds, ∀ out ∈ n.outputs.toList, nextVid ≤ out.1 := by
  unfold lowerGatherPal at h
  obtain ⟨_, h1⟩ := except_ite_throw_ok h
  obtain ⟨_, _, h2⟩ := except_bind_ok h1
  obtain ⟨_, _, h3⟩ := except_bind_ok h2
  obtain ⟨_, h4⟩ := except_ite_throw_ok h3
  cases hD : onnxFp16InitLookup inits nd.inputs[0]! with
  | none => simp [hD] at h4
  | some dataSpec =>
    simp only [hD] at h4
    obtain ⟨⟨numEntries, wBits⟩, _, h5⟩ := except_bind_ok h4
    obtain ⟨_, h6⟩ := except_ite_throw_ok h5
    obtain ⟨_, h7⟩ := except_ite_throw_ok h6
    cases hI : onnxInt64EnvLookup int64Inits nd.inputs[1]! with
    | none => simp [hI] at h7
    | some idxSpec =>
      simp only [hI] at h7
      obtain ⟨⟨cout, cin, kh, kw⟩, _, h8⟩ := except_bind_ok h7
      obtain ⟨_, h9⟩ := except_ite_throw_ok h8
      split at h9
      · cases h9
        exact ⟨by omega, emitDeqWeightNodes_outputs_ge _ nextVid cout cin kh kw _⟩
      · cases h9

private theorem lowerDequantizeLinear_ge {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {deqMp deqMp1 : OnnxDeqLowerMap} {coreNds : List (IRNode CoreOp)} {nd : OnnxNode}
    (h : lowerDequantizeLinear opset inits quantInits nextVid mp deqMp nd =
      .ok (nv1, mp1, deqMp1, coreNds)) :
    nextVid ≤ nv1 ∧ ∀ n ∈ coreNds, ∀ out ∈ n.outputs.toList, nextVid ≤ out.1 := by
  unfold lowerDequantizeLinear at h
  obtain ⟨_, h1⟩ := except_ite_prop_throw_ok h
  obtain ⟨_, h2⟩ := except_ite_throw_ok h1
  obtain ⟨_, _, h3⟩ := except_bind_ok h2
  obtain ⟨_, _, h4⟩ := except_bind_ok h3
  obtain ⟨_, h5⟩ := except_ite_throw_ok h4
  cases hX : onnxQuantInitLookup quantInits nd.inputs[0]! with
  | none => simp [hX] at h5
  | some xSpec =>
    simp only [hX] at h5
    obtain ⟨_, h6⟩ := except_ite_throw_ok h5
    obtain ⟨⟨cout, cin, kh, kw⟩, _, h7⟩ := except_bind_ok h6
    obtain ⟨_, h8⟩ := except_ite_throw_ok h7
    cases hS : onnxFp16InitLookup inits nd.inputs[1]! with
    | none => simp [hS] at h8
    | some scaleSpec =>
      simp only [hS] at h8
      obtain ⟨_, _, h9⟩ := except_bind_ok h8
      obtain ⟨⟨_, _⟩, _, h10⟩ := except_bind_ok h9
      obtain ⟨_, _, h11⟩ := except_bind_ok h10
      split at h11
      · cases h11
        exact ⟨by omega, emitDeqWeightNodes_outputs_ge _ nextVid cout cin kh kw _⟩
      · cases h11

private theorem lowerConvQuant_ge {inits : List OnnxInitSpec} {nextVid nv1 : Nat}
    {mp mp1 : OnnxLowerMap} {deqMp : OnnxDeqLowerMap} {coreNds : List (IRNode CoreOp)} {nd : OnnxNode}
    (h : lowerConvQuant inits nextVid mp deqMp nd = .ok (nv1, mp1, coreNds)) :
    nextVid ≤ nv1 ∧ ∀ n ∈ coreNds, ∀ out ∈ n.outputs.toList, nextVid ≤ out.1 := by
  unfold lowerConvQuant at h
  obtain ⟨_, h1⟩ := except_ite_throw_ok h
  obtain ⟨_, _, h2⟩ := except_bind_ok h1
  obtain ⟨_, h3⟩ := except_ite_throw_ok h2
  obtain ⟨⟨_, xShape⟩, _, h4⟩ := except_bind_ok h3
  cases hW : lookupDeqLowerMap deqMp nd.inputs[1]! with
  | none => simp [hW] at h4
  | some wEntry =>
    simp only [hW] at h4
    split at h4
    · obtain ⟨_, h5⟩ := except_ite_throw_ok h4
      obtain ⟨⟨_, _⟩, _, h6⟩ := except_bind_ok h5
      obtain ⟨_, _, h7⟩ := except_bind_ok h6
      obtain ⟨_, _, h8⟩ := except_bind_ok h7
      obtain ⟨_, h9⟩ := except_ite_throw_ok h8
      obtain ⟨_, h10⟩ := except_ite_throw_ok h9
      obtain ⟨_, h11⟩ := except_ite_throw_ok h10
      cases h11
      refine ⟨by omega, fun n hn out hout => ?_⟩
      simp only [List.mem_singleton] at hn; subst hn
      simp only [List.mem_singleton] at hout; subst hout; omega
    · split at h4
      · obtain ⟨_, h5⟩ := except_ite_throw_ok h4
        obtain ⟨⟨_, _⟩, _, h6⟩ := except_bind_ok h5
        obtain ⟨_, _, h7⟩ := except_bind_ok h6
        obtain ⟨_, _, h8⟩ := except_bind_ok h7
        obtain ⟨_, h9⟩ := except_ite_throw_ok h8
        obtain ⟨_, h10⟩ := except_ite_throw_ok h9
        obtain ⟨_, h11⟩ := except_ite_throw_ok h10
        obtain ⟨_, h12⟩ := except_ite_throw_ok h11
        cases h12
        refine ⟨by omega, fun n hn out hout => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl | rfl <;>
          simp only [List.mem_singleton] at hout <;> subst hout <;> omega
      · cases h4
    · cases h4

private theorem lowerGemmQuant_ge {inits : List OnnxInitSpec} {nextVid nv1 : Nat}
    {mp mp1 : OnnxLowerMap} {deqMp : OnnxDeqLowerMap} {coreNds : List (IRNode CoreOp)} {nd : OnnxNode}
    (h : lowerGemmQuant inits nextVid mp deqMp nd = .ok (nv1, mp1, coreNds)) :
    nextVid ≤ nv1 ∧ ∀ n ∈ coreNds, ∀ out ∈ n.outputs.toList, nextVid ≤ out.1 := by
  unfold lowerGemmQuant at h
  obtain ⟨_, h1⟩ := except_ite_throw_ok h
  obtain ⟨_, _, h2⟩ := except_bind_ok h1
  obtain ⟨_, _, h3⟩ := except_bind_ok h2
  obtain ⟨_, h4⟩ := except_ite_throw_ok h3
  obtain ⟨⟨_, _⟩, _, h5⟩ := except_bind_ok h4
  cases hW : lookupDeqLowerMap deqMp nd.inputs[1]! with
  | none => simp [hW] at h5
  | some wEntry =>
    simp only [hW] at h5
    obtain ⟨⟨_, _⟩, _, h6⟩ := except_bind_ok h5
    obtain ⟨_, _, h7⟩ := except_bind_ok h6
    obtain ⟨⟨_, _⟩, _, h8⟩ := except_bind_ok h7
    obtain ⟨_, h9⟩ := except_ite_throw_ok h8
    obtain ⟨_, h10⟩ := except_ite_throw_ok h9
    obtain ⟨_, _, h11⟩ := except_bind_ok h10
    obtain ⟨_, h12⟩ := except_ite_throw_ok h11
    cases h12
    refine ⟨by omega, fun n hn out hout => ?_⟩
    simp only [List.mem_singleton] at hn; subst hn
    simp only [List.mem_singleton] at hout; subst hout; omega

/-- Single-node simulation of `lowerOnnxNode`, exposing `nextVid ≤ nv1` and preservation of all
    existing CoreIR bindings `< nextVid` so `SimExtended` can compose legacy lowering with
    deferred symbolic views. -/
theorem lowerOnnxNode_step_sim
    (opset : Int) (inits : List OnnxInitSpec) (int64Inits int64Inits1 : OnnxInt64InitMap)
    (quantInits : OnnxQuantInitMap) (nd : OnnxNode)
    (nextVid nv1 : Nat) (mp mp1 : OnnxLowerMap)
    (deqMp deqMp1 : OnnxDeqLowerMap) (coreNds : List (IRNode CoreOp))
    (envOnnx : OnnxValEnv) (deqEnv : OnnxDeqWeightMap) (envCore : Env CoreQuantScalar)
    (hStep : lowerOnnxNode opset inits int64Inits quantInits nextVid mp deqMp nd =
      .ok (nv1, mp1, int64Inits1, deqMp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hDeqRel : DeqEnvRel nextVid deqMp deqEnv envCore)
    (hInit : InitEnvMatch inits envOnnx) :
    ∃ (envOnnx1 : OnnxValEnv) (deqEnv1 : OnnxDeqWeightMap) (envCore1 : Env CoreQuantScalar),
      nextVid ≤ nv1 ∧
      (∀ v, v < nextVid → envCore1 v = envCore v) ∧
      evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
        .ok (envOnnx1, int64Inits1, deqEnv1) ∧
      evalNodes onnxCoreQuantSem envCore coreNds = some envCore1 ∧
      LowerEnvRel nv1 mp1 envOnnx1 envCore1 ∧
      DeqEnvRel nv1 deqMp1 deqEnv1 envCore1 ∧
      (AllNonNaN mp envOnnx →
        evalNodes coreFp16QuantSem envCore coreNds = some envCore1 ∧
        AllNonNaN mp1 envOnnx1) := by
  have stepOfNodesSim
      (hLe : nextVid ≤ nv1)
      (hOutGe : ∀ n ∈ coreNds, ∀ out ∈ n.outputs.toList, nextVid ≤ out.1) :
      ∃ (envOnnx1 : OnnxValEnv) (deqEnv1 : OnnxDeqWeightMap) (envCore1 : Env CoreQuantScalar),
        nextVid ≤ nv1 ∧
        (∀ v, v < nextVid → envCore1 v = envCore v) ∧
        evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
          .ok (envOnnx1, int64Inits1, deqEnv1) ∧
        evalNodes onnxCoreQuantSem envCore coreNds = some envCore1 ∧
        LowerEnvRel nv1 mp1 envOnnx1 envCore1 ∧
        DeqEnvRel nv1 deqMp1 deqEnv1 envCore1 ∧
        (AllNonNaN mp envOnnx →
          evalNodes coreFp16QuantSem envCore coreNds = some envCore1 ∧
          AllNonNaN mp1 envOnnx1) := by
    have hNodes1 : lowerOnnxNodes opset inits int64Inits quantInits nextVid mp deqMp [nd] [] =
        .ok (nv1, mp1, int64Inits1, deqMp1, coreNds) := by
      unfold lowerOnnxNodes
      simp only [bind, Except.bind, hStep]
      unfold lowerOnnxNodes
      simp only [List.append_nil, List.reverse_reverse]
    obtain ⟨envOnnx1, deqEnv1, envCore1, newNodes, hEqNds, hEvOnnx, hEvCore, hRel1, hDeq1, hNN⟩ :=
      lowerOnnxNodes_sim opset inits int64Inits int64Inits1 quantInits [nd] nextVid nv1 mp mp1
        deqMp deqMp1 [] coreNds envOnnx deqEnv envCore hNodes1 hRel hDeqRel hInit
    simp only [List.reverse_nil, List.nil_append] at hEqNds
    subst hEqNds
    have hEvNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
        .ok (envOnnx1, int64Inits1, deqEnv1) := by
      unfold evalOnnxNodes at hEvOnnx
      obtain ⟨⟨e1, i1, d1⟩, hNd, hTail⟩ := except_bind_ok hEvOnnx
      cases hTail; exact hNd
    exact ⟨envOnnx1, deqEnv1, envCore1, hLe,
      evalNodes_preserves_lt_of_outputs_ge onnxCoreQuantSem nextVid envCore envCore1 coreNds hEvCore hOutGe,
      hEvNd, hEvCore, hRel1, hDeq1, hNN⟩
  have stepOfSingle
      (hI64 : int64Inits1 = int64Inits) (hDeqEq : deqMp1 = deqMp)
      (hRes : LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds
        deqEnv envOnnx envCore) :
      ∃ (envOnnx1 : OnnxValEnv) (deqEnv1 : OnnxDeqWeightMap) (envCore1 : Env CoreQuantScalar),
        nextVid ≤ nv1 ∧
        (∀ v, v < nextVid → envCore1 v = envCore v) ∧
        evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
          .ok (envOnnx1, int64Inits1, deqEnv1) ∧
        evalNodes onnxCoreQuantSem envCore coreNds = some envCore1 ∧
        LowerEnvRel nv1 mp1 envOnnx1 envCore1 ∧
        DeqEnvRel nv1 deqMp1 deqEnv1 envCore1 ∧
        (AllNonNaN mp envOnnx →
          evalNodes coreFp16QuantSem envCore coreNds = some envCore1 ∧
          AllNonNaN mp1 envOnnx1) := by
    subst hI64; subst hDeqEq
    obtain ⟨envOnnx1, envCore1, hLe, hPres, _, hEvOnnx, hEvCore, hRel1, hNN⟩ := hRes
    exact ⟨envOnnx1, deqEnv, envCore1, hLe, hPres, hEvOnnx, hEvCore, hRel1,
      DeqEnvRel.mono hDeqRel hLe hPres, hNN⟩
  have hStepUnf := hStep
  unfold lowerOnnxNode at hStepUnf
  obtain ⟨hDomOk, hS0⟩ := except_ite_throw_ok hStepUnf
  obtain ⟨⟨⟩, hDisj, hS0q⟩ := except_bind_ok hS0
  obtain ⟨⟨⟩, hDisjQ, hS0d⟩ := except_bind_ok hS0q
  obtain ⟨⟨⟩, hDisjD, hS1⟩ := except_bind_ok hS0d
  have hDisjDeq := checkOutputsDisjointFromDeq_of_lower hDeqRel hDisjD
  cases hOp : nd.opType with
  | _ =>
    rw [hOp] at hS1
    split at hS1
    · obtain ⟨hLe, hOutGe⟩ := lowerCastQuantToInt64_ge hS1
      exact stepOfNodesSim hLe hOutGe
    · obtain ⟨hLe, hOutGe⟩ := lowerGatherPal_ge hS1
      exact stepOfNodesSim hLe hOutGe
    · obtain ⟨⟨nv1', mp1', deqMp1', coreNds'⟩, hL, hPure⟩ := except_bind_ok hS1
      cases hPure
      obtain ⟨hLe, hOutGe⟩ := lowerDequantizeLinear_ge hL
      exact stepOfNodesSim hLe hOutGe
    · rename_i hStr
      by_cases hQ : (nd.inputs.size >= 2 && (lookupDeqLowerMap deqMp nd.inputs[1]!).isSome) = true
      · simp only [hQ, ↓reduceIte] at hS1
        obtain ⟨⟨nv1', mp1', coreNds'⟩, hL, hPure⟩ := except_bind_ok hS1
        cases hPure
        obtain ⟨hLe, hOutGe⟩ := lowerConvQuant_ge hL
        exact stepOfNodesSim hLe hOutGe
      · have hQF : (nd.inputs.size >= 2 && (lookupDeqLowerMap deqMp nd.inputs[1]!).isSome) = false :=
          Bool.eq_false_iff.mpr hQ
        have hQFOnnx : (nd.inputs.size >= 2 && (onnxDeqWeightLookup deqEnv nd.inputs[1]!).isSome) = false := by
          rw [← hDeqRel.1]; exact hQF
        simp only [hQF, Bool.false_eq_true, ↓reduceIte] at hS1
        split at hS1
        · split at hS1
          · obtain ⟨⟨nv1', mp1', coreNds'⟩, hL, hPure⟩ := except_bind_ok hS1
            cases hPure
            exact stepOfSingle rfl rfl
              (lowerConv1D_sim hDomOk hDisj hDisjQ hDisjD (hOp.trans hStr) hQF hL hRel hDeqRel hInit)
          · obtain ⟨⟨nv1', mp1', coreNds'⟩, hL, hPure⟩ := except_bind_ok hS1
            cases hPure
            exact stepOfSingle rfl rfl
              (lowerConv_sim hDomOk hDisj hDisjQ hDisjDeq hQFOnnx (hOp.trans hStr) hL hRel)
        · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hS1
          obtain ⟨⟨nv1', mp1', coreNds'⟩, hL, hPure⟩ := except_bind_ok hS1
          cases hPure
          exact stepOfSingle rfl rfl
            (lowerConv_sim hDomOk hDisj hDisjQ hDisjDeq hQFOnnx (hOp.trans hStr) hL hRel)
    · rename_i hStr
      by_cases hQ : (nd.inputs.size >= 2 && (lookupDeqLowerMap deqMp nd.inputs[1]!).isSome) = true
      · simp only [hQ, ↓reduceIte] at hS1
        obtain ⟨⟨nv1', mp1', coreNds'⟩, hL, hPure⟩ := except_bind_ok hS1
        cases hPure
        obtain ⟨hLe, hOutGe⟩ := lowerGemmQuant_ge hL
        exact stepOfNodesSim hLe hOutGe
      · have hQF : (nd.inputs.size >= 2 && (lookupDeqLowerMap deqMp nd.inputs[1]!).isSome) = false :=
          Bool.eq_false_iff.mpr hQ
        have hQFOnnx : (nd.inputs.size >= 2 && (onnxDeqWeightLookup deqEnv nd.inputs[1]!).isSome) = false := by
          rw [← hDeqRel.1]; exact hQF
        simp only [hQF, Bool.false_eq_true, ↓reduceIte] at hS1
        obtain ⟨⟨nv1', mp1', coreNds'⟩, hL, hPure⟩ := except_bind_ok hS1
        cases hPure
        exact stepOfSingle rfl rfl
          (lowerGemm_sim hDomOk hDisj hDisjQ hDisjDeq hQFOnnx (hOp.trans hStr) hL hRel hInit)
    · rename_i hStr
      obtain ⟨⟨nv1', mp1', coreNds'⟩, hL, hPure⟩ := except_bind_ok hS1
      cases hPure
      exact stepOfSingle rfl rfl
        (lowerSplit_sim hDomOk hDisj hDisjQ hDisjD (hOp.trans hStr) hL hRel hDeqRel)
    · dsimp only at hS1
      have finishStep {k : Except String (Nat × OnnxLowerMap × List (IRNode CoreOp))}
          (hBind : (k >>= fun p => pure (p.1, p.2.1, int64Inits, deqMp, p.2.2)) =
            .ok (nv1, mp1, int64Inits1, deqMp1, coreNds))
          (hSim : k = .ok (nv1, mp1, coreNds) →
            LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds
              deqEnv envOnnx envCore) :
          ∃ (envOnnx1 : OnnxValEnv) (deqEnv1 : OnnxDeqWeightMap) (envCore1 : Env CoreQuantScalar),
            nextVid ≤ nv1 ∧
            (∀ v, v < nextVid → envCore1 v = envCore v) ∧
            evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
              .ok (envOnnx1, int64Inits1, deqEnv1) ∧
            evalNodes onnxCoreQuantSem envCore coreNds = some envCore1 ∧
            LowerEnvRel nv1 mp1 envOnnx1 envCore1 ∧
            DeqEnvRel nv1 deqMp1 deqEnv1 envCore1 ∧
            (AllNonNaN mp envOnnx →
              evalNodes coreFp16QuantSem envCore coreNds = some envCore1 ∧
              AllNonNaN mp1 envOnnx1) := by
        obtain ⟨⟨nv1', mp1', coreNds'⟩, hL, hPure⟩ := except_bind_ok hBind
        cases hPure
        exact stepOfSingle rfl rfl (hSim hL)
      split at hS1
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerRelu_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerClip_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel hInit)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerSigmoid_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerTanh_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerHardSigmoid_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerHardSwish_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerGelu_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerReciprocal_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerSqrt_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerNeg_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerOnnxPeBinary_sim (Or.inl rfl)
          (fun env' hEv => by unfold evalOnnxNode; simp [bind, Except.bind, pure, Except.pure, hDomOk, hDisj, hDisjQ, hDisjDeq, hOp, hStr, hEv])
          hL hRel hInit)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerOnnxPeBinary_sim (Or.inr (Or.inl rfl))
          (fun env' hEv => by unfold evalOnnxNode; simp [bind, Except.bind, pure, Except.pure, hDomOk, hDisj, hDisjQ, hDisjDeq, hOp, hStr, hEv])
          hL hRel hInit)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerOnnxPeBinary_sim (Or.inr (Or.inr (Or.inl rfl)))
          (fun env' hEv => by unfold evalOnnxNode; simp [bind, Except.bind, pure, Except.pure, hDomOk, hDisj, hDisjQ, hDisjDeq, hOp, hStr, hEv])
          hL hRel hInit)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerOnnxPeBinary_sim (Or.inr (Or.inr (Or.inr rfl)))
          (fun env' hEv => by unfold evalOnnxNode; simp [bind, Except.bind, pure, Except.pure, hDomOk, hDisj, hDisjQ, hDisjDeq, hOp, hStr, hEv])
          hL hRel hInit)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerGlobalAveragePool_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerReduceMean_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerSoftmax_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerLayerNorm_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel hInit)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerRmsNorm_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel hInit)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerGroupNorm_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel hInit)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerBatchNorm_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel hInit)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerPool_sim (kind := .max) hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerPool_sim (kind := .avg) hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerFlatten_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerConcat_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel hInit)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerReshape_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerTranspose_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerSlice_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerUnsqueeze_sim hDomOk hDisj hDisjQ hDisjD (hOp.trans hStr) hL hRel hDeqRel)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerSqueeze_sim hDomOk hDisj hDisjQ hDisjD (hOp.trans hStr) hL hRel hDeqRel)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerPad_sim hDomOk hDisj hDisjQ hDisjD (hOp.trans hStr) hL hRel hDeqRel hInit)
      · rename_i hStr; exact finishStep hS1 (fun hL => lowerMatMul_sim hDomOk hDisj hDisjQ hDisjDeq (hOp.trans hStr) hL hRel hInit)
      · cases hS1

end Vane.Proofs.E2E
