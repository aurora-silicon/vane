module

import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.Surface
public import Vane.Proofs.E2E.SimHelpers.LookupConcat
import Vane.Proofs.E2E.SimHelpers.ConcatReshape

public section

/-!
# ONNX → CoreIR Basic Per-Op Simulation Lemmas (`Vane.Proofs.E2E.Sim.BasicOps`)

Per-op simulation lemmas for LUT, `Relu`, `Clip`, `Conv`, and `GlobalAveragePool`, plus the shared optional-const-initializer helper. Split from `Vane.Proofs.E2E.Sim`.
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

theorem lookupOptionalConstInit_sim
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

theorem lowerRelu_sim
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

theorem lowerClip_sim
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

theorem lowerConv_sim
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

theorem lowerGlobalAveragePool_sim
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

end Vane.Proofs.E2E
