module

import all Vane.Frontend.Lower
import all Vane.Pe
import all Vane.Spec.CoreFp16Sem
import Vane.Proofs.ProofHelpers
public import Vane.Proofs.E2E.SimHelpers
import Vane.Proofs.E2E.SimNormActHelpers
import Vane.Proofs.E2E.SimTensorOpsHelpers

public section

/-!
# ONNX → CoreIR Normalization & Activation Per-Op Simulation Lemmas (`Vane.Proofs.E2E.SimNormAct`)

Per-op simulation lemmas for normalization, reduction, and activation operators built on
`CoreMacroState` and the primitive step lemmas in `Vane.Proofs.E2E.SimNormActHelpers`:
- `lowerSigmoid_sim` (`Sigmoid`, 4D / 3D / 2D)
- `lowerTanh_sim` (`Tanh`, opset ≥ 6, 4D / 3D / 2D)
- `lowerGelu_sim` (`Gelu`, opset ≥ 20, `approximate = "none"`)
- `lowerReciprocal_sim` (`Reciprocal`)
- `lowerSqrt_sim` (`Sqrt`)
- `lowerReduceMean_sim` (`ReduceMean`, opset `< 18` & `≥ 18`, `keepdims ∈ {0, 1}`,
  `noop_with_empty_axes ∈ {0, 1}`, unit batch axis elision, bridged reshape squeeze)
- `lowerSoftmax_sim` (`Softmax`, opset ≥ 13, 5-op CoreIR macro)
- `lowerLayerNorm_sim` (`LayerNormalization`, opset ≥ 17, 8/9-op CoreIR macro with FP16 initializer
  or runtime activation `Scale`/`B`)
- `lowerNeg_sim` (`Neg`, opset ≥ 6)
- `lowerRmsNorm_sim` (`RMSNormalization`, opset ≥ 23)
- `lowerGroupNorm_sim` (`GroupNormalization`, opset ≥ 21, 7-op normalization core + channel affine)
- `lowerBatchNorm_sim` (`BatchNormalization`, opset ≥ 9, compile-time fused scale + 3-op PE affine)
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
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- Small Shared Helpers
-- ============================================================================

private theorem evalReshape_self_pos {sh : List Nat} {tv : TensorVal UInt16}
    (hSh : tv.shape = sh) (hPos : sh.all (· > 0) = true) :
    evalReshape sh.toArray tv = some tv := by
  have hPosArr : (sh.toArray.all (· > 0)) = true := by
    rw [← Array.all_toList]; simpa using hPos
  unfold evalReshape
  simp only [List.toList_toArray, hSh, ↓reduceDIte, hPosArr, ↓reduceIte, Option.some.injEq]
  apply tensorVal_ext_u16
  · exact hSh.symm
  · intro i hi1 hi2; rfl

private theorem evalReshape_of_prod_pos {outSh : List Nat} {tv : TensorVal UInt16}
    (hProd : shapeProd tv.shape = shapeProd outSh) (hPos : outSh.all (· > 0) = true) :
    ∃ y : TensorVal UInt16,
      evalReshape outSh.toArray tv = some y ∧
      y.shape = outSh ∧
      (∀ i (h1 : i < shapeProd y.shape) (h2 : i < shapeProd tv.shape),
        y.data ⟨i, h1⟩ = tv.data ⟨i, h2⟩) ∧
      evalReshape (onnxShapeToCoreShape outSh).toArray (liftOnnxToCoreTensorVal tv) =
        some (liftOnnxToCoreTensorVal y) := by
  let y : TensorVal UInt16 := {
    shape := outSh
    data := fun idx => tv.data ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt hProd.symm⟩
  }
  have hPosArr : (outSh.toArray.all (· > 0)) = true := by
    rw [← Array.all_toList]; simpa using hPos
  have hRshOnnx : evalReshape outSh.toArray tv = some y := by
    unfold evalReshape
    simp only [List.toList_toArray, hProd, ↓reduceDIte, hPosArr, ↓reduceIte]
    rfl
  have hCorePos : (onnxShapeToCoreShape outSh).all (· > 0) = true := by
    unfold onnxShapeToCoreShape
    match hO : outSh with
    | [m, k] =>
      dsimp only
      split
      · rename_i hCond; simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; omega
      · simpa [hO] using hPos
    | [] => rfl
    | [_] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simpa [hO] using hPos
  have hCorePosArr : ((onnxShapeToCoreShape outSh).toArray.all (· > 0)) = true := by
    rw [← Array.all_toList]; simpa using hCorePos
  have hCoreProd : shapeProd (liftOnnxToCoreTensorVal tv).shape =
      shapeProd (onnxShapeToCoreShape outSh) := by
    rw [liftOnnxToCoreTensorVal_shape, shapeProd_onnxShapeToCoreShape,
      shapeProd_onnxShapeToCoreShape, hProd]
  have hRshCore : evalReshape (onnxShapeToCoreShape outSh).toArray (liftOnnxToCoreTensorVal tv) =
      some (liftOnnxToCoreTensorVal y) := by
    unfold evalReshape
    simp only [List.toList_toArray, hCoreProd, ↓reduceDIte, hCorePosArr, ↓reduceIte, Option.some.injEq]
    apply tensorVal_ext_u16
    · simp [liftOnnxToCoreTensorVal, y]
    · intro i hi1 hi2
      have hiTv : i < shapeProd tv.shape := by
        dsimp only at hi1
        rw [shapeProd_onnxShapeToCoreShape] at hi1
        exact Nat.lt_of_lt_of_eq hi1 hProd.symm
      have hiY : i < shapeProd y.shape := by
        rw [liftOnnxToCoreTensorVal_shape, shapeProd_onnxShapeToCoreShape] at hi2; exact hi2
      have hiLC : i < shapeProd (liftOnnxToCoreTensorVal tv).shape := by
        rw [liftOnnxToCoreTensorVal_shape, shapeProd_onnxShapeToCoreShape]; exact hiTv
      dsimp only
      rw [liftOnnxToCoreTensorVal_data tv i hiLC hiTv, liftOnnxToCoreTensorVal_data y i hi2 hiY]
  exact ⟨y, hRshOnnx, rfl, fun _ _ _ => rfl, hRshCore⟩

private theorem finishReshapeBridged_single
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode}
    {baseNextVid curNextVid nvFinal outVid : Nat}
    {mp : OnnxLowerMap} {emitted rshNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore envCur : Env CoreQuantScalar}
    {baseName outName : String} {srcVid : ValueId}
    {srcCoreSh outShape : List Nat} {yKeep yOnnx : TensorVal UInt16}
    (st : CoreMacroState baseNextVid mp envOnnx envCore curNextVid envCur emitted)
    (hRel : LowerEnvRel baseNextVid mp envOnnx envCore)
    (hSrcLt : srcVid < curNextVid)
    (hSrcEnv : envCur srcVid = some (liftFp16Tensor (liftOnnxToCoreTensorVal yKeep)))
    (hSrcSh : (liftOnnxToCoreTensorVal yKeep).shape = srcCoreSh)
    (hEmit : emitReshapeBridged baseName srcVid srcCoreSh (onnxShapeToCoreShape outShape) curNextVid =
      (nvFinal, outVid, rshNds))
    (hRshCore : evalReshape (onnxShapeToCoreShape outShape).toArray (liftOnnxToCoreTensorVal yKeep) =
      some (liftOnnxToCoreTensorVal yOnnx))
    (hYSh : yOnnx.shape = outShape)
    (hOutDims : (onnxShapeToDims? outShape).isSome = true)
    (hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false)
    (hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
      .ok (((outName, yOnnx) :: envOnnx), int64Inits, deqEnv))
    (hYNN : AllNonNaN mp envOnnx → ∀ idx, isF16NaN (yOnnx.data idx) = false) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd baseNextVid nvFinal mp
      ((outName, outVid, outShape, false) :: mp) (emitted ++ rshNds) deqEnv envOnnx envCore := by
  obtain ⟨envMid, hNvFinal, hLeOut, hNoLut, hEvalOnnxRsh, hLowRsh, hHighRsh⟩ :=
    emitReshapeBridged_sim hEmit hSrcLt hSrcEnv hSrcSh hRshCore
  rw [hNvFinal]
  exact lowerOnnxNodeResult_single hRel (Nat.le_trans st.hLe hLeOut)
    (fun v hv => (hLowRsh v (Nat.lt_of_lt_of_le hv st.hLe)).trans (st.hFrameLow v hv))
    (fun v hv => (hHighRsh v hv).trans
      ((st.hFrameHigh v (Nat.le_trans hLeOut hv)).trans
        (hRel.2.2 v (Nat.le_trans st.hLe (Nat.le_trans hLeOut hv))).symm))
    hYSh hOutDims hNotDupOnnx hEvalNd
    (by rw [evalNodes_append, st.hOnnx]; exact hEvalOnnxRsh)
    (fun hNN =>
      ⟨by rw [evalNodes_append, st.hCoreNN hNN]; dsimp only [Option.bind_some]; rw [evalNodes_onnx_eq_core_of_no_lut _ _ hNoLut]; exact hEvalOnnxRsh,
       hYNN hNN⟩)

-- ============================================================================
-- 1–5. Unshifted General-LUT Ops (`Sigmoid`, `Tanh`, `Gelu`, `Reciprocal`, `Sqrt`)
-- ============================================================================

private theorem lowerUnshiftedLutOp_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap}
    {opName : String} {lspec : Lut.LutSpec}
    {nd : OnnxNode}
    {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hStep : lowerUnshiftedLutOp opName lspec nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hEvalOf : ∀ (xOnnx yOnnx : TensorVal UInt16),
      nd.outputs[0]!.isEmpty = false →
      (onnxValEnvLookup envOnnx nd.outputs[0]!).isSome = false →
      onnxValEnvLookup envOnnx nd.inputs[0]! = some xOnnx →
      evalOnnxCoreLutTensor opName (.lut lspec) xOnnx = .ok yOnnx →
      evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
        .ok (((nd.outputs[0]!, yOnnx) :: envOnnx), int64Inits, deqEnv)) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds deqEnv envOnnx envCore := by
  unfold lowerUnshiftedLutOp at hStep
  obtain ⟨⟨⟩, hFresh, hStep⟩ := except_bind_ok hStep
  obtain ⟨⟨inVid, inShape⟩, hIn, hStep⟩ := except_bind_ok hStep
  obtain ⟨coreSh, hVal, hStep⟩ := except_bind_ok hStep
  obtain ⟨⟨⟩, hLut, hPure⟩ := except_bind_ok hStep
  cases hPure
  obtain ⟨hOutNe, hNotDup⟩ := checkOutFresh_ok hFresh
  have hLu := lookupActivation_ok hIn
  obtain ⟨_, xOnnx, hOnnxIn, hCoreIn, hXSh, _⟩ := hRel.2.1 nd.inputs[0]! inVid inShape false hLu
  simp only [Bool.false_eq_true, ↓reduceIte] at hCoreIn
  have hNotDupOnnx : (onnxValEnvLookup envOnnx nd.outputs[0]!).isSome = false := by
    rw [← hRel.1]; exact hNotDup
  let nodeName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
  obtain ⟨yOnnx, hEvalLut, hYSh, hYNN, hNdOnnx, hNdCore⟩ :=
    evalOnnxCoreLutTensor_step (nodeName := nodeName) (outVid := nextVid) hVal hLut hXSh hCoreIn
  exact (CoreMacroState.init hRel).finishSingle hRel hYSh (validateCoreLutShape_dimsSome hVal) hNotDupOnnx
    (hEvalOf xOnnx yOnnx hOutNe hNotDupOnnx hOnnxIn hEvalLut) _ hNdOnnx (fun _ => hNdCore) (fun _ => hYNN)

theorem lowerSigmoid_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode}
    {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Sigmoid")
    (hStep : lowerSigmoid nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds deqEnv envOnnx envCore := by
  unfold lowerSigmoid at hStep
  obtain ⟨hArity, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨hAttrs, hStep⟩ := except_ite_throw_ok hStep
  exact lowerUnshiftedLutOp_sim hStep hRel
    (fun xOnnx yOnnx hOutNe hNotDupOnnx hOnnxIn hEvalLut => by
      unfold evalOnnxNode
      simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ, hDisjD, hOp]
      unfold evalOnnxSigmoid
      simp only [hArity, hAttrs, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
        hOutNe, hNotDupOnnx, hOnnxIn, pure, Except.pure]
      cases hAct : validateOnnxActShape "Sigmoid" xOnnx.shape with
      | error e =>
        simp only [hEvalLut]
      | ok d =>
        have hLog : logicalToDims? xOnnx.shape = some d := (validateOnnxActShape_ok hAct).1
        unfold evalOnnxCoreLutTensor at hEvalLut
        rw [hLog] at hEvalLut
        obtain ⟨⟨⟩, _, hEvalLut⟩ := except_bind_ok hEvalLut
        dsimp only at hEvalLut
        cases hEv : evalCoreLutVal (.lut .sigmoid) xOnnx { shape := xOnnx.shape.toArray, dtype := .fp16 } with
        | none => rw [hEv] at hEvalLut; cases hEvalLut
        | some ys =>
          cases ys with
          | nil => rw [hEv] at hEvalLut; cases hEvalLut
          | cons y rest =>
            cases rest with
            | cons _ _ => rw [hEv] at hEvalLut; cases hEvalLut
            | nil =>
              rw [hEv] at hEvalLut
              cases hEvalLut
              rfl)

theorem lowerTanh_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode}
    {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Tanh")
    (hStep : lowerTanh opset nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds deqEnv envOnnx envCore := by
  unfold lowerTanh at hStep
  obtain ⟨hOpset, hStep⟩ := except_ite_prop_throw_ok hStep
  obtain ⟨hArity, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨hAttrs, hStep⟩ := except_ite_throw_ok hStep
  exact lowerUnshiftedLutOp_sim hStep hRel
    (fun xOnnx yOnnx hOutNe hNotDupOnnx hOnnxIn hEvalLut => by
      unfold evalOnnxNode
      simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ, hDisjD, hOp]
      unfold evalOnnxTanh
      simp only [hOpset, hArity, hAttrs, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
        hOutNe, hNotDupOnnx, hOnnxIn, hEvalLut, pure, Except.pure])

theorem lowerGelu_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode}
    {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Gelu")
    (hStep : lowerGelu opset nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds deqEnv envOnnx envCore := by
  unfold lowerGelu at hStep
  obtain ⟨hOpset, hStep⟩ := except_ite_prop_throw_ok hStep
  obtain ⟨hArity, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨⟨⟩, hAttrs, hStep⟩ := except_bind_ok hStep
  exact lowerUnshiftedLutOp_sim hStep hRel
    (fun xOnnx yOnnx hOutNe hNotDupOnnx hOnnxIn hEvalLut => by
      unfold evalOnnxNode
      simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ, hDisjD, hOp]
      unfold evalOnnxGelu
      simp only [hOpset, hArity, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hAttrs,
        hOutNe, hNotDupOnnx, hOnnxIn, hEvalLut, pure, Except.pure])

theorem lowerReciprocal_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode}
    {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Reciprocal")
    (hStep : lowerReciprocal nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds deqEnv envOnnx envCore := by
  unfold lowerReciprocal at hStep
  obtain ⟨hArity, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨hAttrs, hStep⟩ := except_ite_throw_ok hStep
  exact lowerUnshiftedLutOp_sim hStep hRel
    (fun xOnnx yOnnx hOutNe hNotDupOnnx hOnnxIn hEvalLut => by
      unfold evalOnnxNode
      simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ, hDisjD, hOp]
      unfold evalOnnxReciprocal
      simp only [hArity, hAttrs, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
        hOutNe, hNotDupOnnx, hOnnxIn, hEvalLut, pure, Except.pure])

theorem lowerSqrt_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode}
    {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Sqrt")
    (hStep : lowerSqrt nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds deqEnv envOnnx envCore := by
  unfold lowerSqrt at hStep
  obtain ⟨hArity, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨hAttrs, hStep⟩ := except_ite_throw_ok hStep
  exact lowerUnshiftedLutOp_sim hStep hRel
    (fun xOnnx yOnnx hOutNe hNotDupOnnx hOnnxIn hEvalLut => by
      unfold evalOnnxNode
      simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ, hDisjD, hOp]
      unfold evalOnnxSqrt
      simp only [hArity, hAttrs, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
        hOutNe, hNotDupOnnx, hOnnxIn, hEvalLut, pure, Except.pure])

-- ============================================================================
-- 4. ReduceMean (opset < 18 & ≥ 18)
-- ============================================================================

private theorem all_pos_of_onnxShapeToDims?_isSome {sh : List Nat}
    (h : (onnxShapeToDims? sh).isSome = true) : sh.all (· > 0) = true := by
  rw [onnxShapeToDims?_eq_logicalToDims?_core] at h
  obtain ⟨d, hD⟩ := Option.isSome_iff_exists.mp h
  have hCore := logicalToDims?_all_pos hD
  unfold onnxShapeToCoreShape at hCore
  match sh with
  | [m, k] =>
    dsimp only at hCore
    split at hCore
    · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; omega
    · exact hCore
  | [] | [_] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
    exact hCore

private theorem shape_2d_ge2_of_onnxDims_not_logical {sh : List Nat}
    (hOnnx : (onnxShapeToDims? sh).isSome = true)
    (hLog : logicalToDims? sh = none) :
    ∃ m k, sh = [m, k] ∧ m ≥ 2 := by
  rw [onnxShapeToDims?_eq_logicalToDims?_core] at hOnnx
  match sh with
  | [m, k] =>
    unfold onnxShapeToCoreShape at hOnnx
    dsimp only at hOnnx
    split at hOnnx
    · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨m, k, rfl, hc.1⟩
    · rw [hLog] at hOnnx; cases hOnnx
  | [] | [_] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
    unfold onnxShapeToCoreShape at hOnnx
    dsimp only at hOnnx
    rw [hLog] at hOnnx; cases hOnnx

theorem lowerReduceMean_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode}
    {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok ())
    (hOp : nd.opType = "ReduceMean")
    (hStep : lowerReduceMean opset int64Inits nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds deqEnv envOnnx envCore := by
  unfold lowerReduceMean at hStep
  obtain ⟨hOpset, hStep⟩ := except_ite_prop_throw_ok hStep
  obtain ⟨hOutSzNe, hStep⟩ := except_ite_throw_ok hStep
  have hOutSz : nd.outputs.size = 1 := by
    simp only [bne_eq_false_iff_eq] at hOutSzNe; exact hOutSzNe
  have hInArity :
      (opset < 18 → (nd.inputs.size != 1) = false) ∧
      (¬ opset < 18 → (nd.inputs.size != 1 && nd.inputs.size != 2) = false) ∧
      ∃ attrs, parseOnnxReduceMeanAttrsAux opset {} nd.attributes.toList = .ok attrs ∧
      ∃ inVid inShape, lookupActivation "ReduceMean" mp nd.inputs[0]! = .ok (inVid, inShape) ∧
      checkOutFresh "ReduceMean" mp nd.outputs[0]! = .ok () ∧
      ∃ rawAxes : Array Int,
        (opset < 18 → rawAxes = attrs.axes?.getD #[]) ∧
        (¬ opset < 18 →
          if (nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty) = true then
            ∃ axesSpec, onnxInt64EnvLookup int64Inits nd.inputs[1]! = some axesSpec ∧
              (axesSpec.shape.length != 1) = false ∧ rawAxes = axesSpec.values
          else rawAxes = #[]) ∧
      lowerReduceMeanBody nextVid mp (if nd.name.isEmpty then nd.outputs[0]! else nd.name)
        nd.outputs[0]! inVid inShape attrs rawAxes = .ok (nv1, mp1, coreNds) := by
    by_cases hLt18 : opset < 18
    · simp only [hLt18, ↓reduceIte] at hStep
      obtain ⟨h1, hStep⟩ := except_ite_throw_ok hStep
      obtain ⟨attrs, hAttrs, hStep⟩ := except_bind_ok hStep
      obtain ⟨⟨⟩, hFresh, hStep⟩ := except_bind_ok hStep
      obtain ⟨⟨inVid, inShape⟩, hIn, hStep⟩ := except_bind_ok hStep
      exact ⟨fun _ => h1, fun h => (h hLt18).elim, attrs, hAttrs, inVid, inShape, hIn, hFresh,
        attrs.axes?.getD #[], fun _ => rfl, fun h => (h hLt18).elim, hStep⟩
    · simp only [hLt18, ↓reduceIte] at hStep
      obtain ⟨h12, hStep⟩ := except_ite_throw_ok hStep
      obtain ⟨attrs, hAttrs, hStep⟩ := except_bind_ok hStep
      obtain ⟨⟨⟩, hFresh, hStep⟩ := except_bind_ok hStep
      obtain ⟨⟨inVid, inShape⟩, hIn, hStep⟩ := except_bind_ok hStep
      by_cases h2 : (nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty) = true
      · simp only [h2, ↓reduceIte] at hStep
        cases hLuAx : onnxInt64EnvLookup int64Inits nd.inputs[1]! with
        | none => rw [hLuAx] at hStep; cases hStep
        | some spec =>
          rw [hLuAx] at hStep; dsimp only at hStep
          obtain ⟨h1D, hStep⟩ := except_ite_throw_ok hStep
          exact ⟨fun h => (hLt18 h).elim, fun _ => h12, attrs, hAttrs, inVid, inShape, hIn, hFresh,
            spec.values, fun h => (hLt18 h).elim,
            fun _ => by simp only [h2, ↓reduceIte]; exact ⟨spec, rfl, h1D, rfl⟩, hStep⟩
      · have h2F : (nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty) = false := Bool.eq_false_iff.mpr h2
        simp only [h2F, Bool.false_eq_true, ↓reduceIte] at hStep
        exact ⟨fun h => (hLt18 h).elim, fun _ => h12, attrs, hAttrs, inVid, inShape, hIn, hFresh,
          #[], fun h => (hLt18 h).elim,
          fun _ => by simp only [h2F, Bool.false_eq_true, ↓reduceIte], hStep⟩
  rcases hInArity with ⟨hArityLt18, hArityGe18, attrs, hAttrs, inVid, inShape, hIn, hFresh,
    rawAxes, hRawLt18, hRawGe18, hBody⟩
  obtain ⟨hOutNe, hNotDup⟩ := checkOutFresh_ok hFresh
  have hLu := lookupActivation_ok hIn
  obtain ⟨hInLt, xOnnx, hOnnxIn, hCoreIn, hXSh, hInDimsFn⟩ :=
    hRel.2.1 nd.inputs[0]! inVid inShape false hLu
  simp only [Bool.false_eq_true, ↓reduceIte] at hCoreIn
  have hInDimsSome : (onnxShapeToDims? inShape).isSome = true := hInDimsFn rfl
  have hNotDupOnnx : (onnxValEnvLookup envOnnx nd.outputs[0]!).isSome = false := by
    rw [← hRel.1]; exact hNotDup
  have hNotInt64 : (onnxInt64EnvLookup int64Inits nd.outputs[0]!).isSome = false :=
    checkOutputsDisjoint_single hOutSz hOutNe hDisjI64
  have hEvalReduceMeanEq : evalOnnxReduceMean opset int64Inits envOnnx nd =
      (if rawAxes.isEmpty && attrs.noopWithEmptyAxes == 1 then
        pure ((nd.outputs[0]!, xOnnx) :: envOnnx)
      else do
        let rank := xOnnx.shape.length
        let sortedAxes : List Nat ←
          if rawAxes.isEmpty then pure (List.range rank)
          else normalizeSortUniqueAxesAux "ReduceMean" rank [] rawAxes.toList
        if sortedAxes.isEmpty then
          throw s!"evalOnnxNode: ReduceMean resolved empty reduction axes for rank {rank}"
        let coreAxes :=
          if xOnnx.shape.getD 0 0 == 1 then sortedAxes.filter (· != 0) else sortedAxes
        let yKeep ←
          if coreAxes.isEmpty then pure xOnnx
          else evalOnnxCoreReduceTensor "ReduceMean" .mean coreAxes.toArray 0 xOnnx
        if attrs.keepdims == 1 then
          pure ((nd.outputs[0]!, yKeep) :: envOnnx)
        else
          let squeezedSh := dropAxesFromShapeAux 0 sortedAxes xOnnx.shape
          match evalReshape squeezedSh.toArray yKeep with
          | some y => pure ((nd.outputs[0]!, y) :: envOnnx)
          | none =>
            throw s!"evalOnnxNode: ReduceMean keepdims=0 reshape failed {yKeep.shape} -> {squeezedSh}") := by
    unfold evalOnnxReduceMean
    simp only [hOpset, hOutSzNe, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
    by_cases hLt18 : opset < 18
    · have h1 := hArityLt18 hLt18
      have hR := hRawLt18 hLt18
      simp only [hLt18, ↓reduceIte, h1, Bool.false_eq_true, hAttrs, hOutNe, hNotDupOnnx,
        hNotInt64, Bool.or_self, hOnnxIn, hR]; rfl
    · have h12 := hArityGe18 hLt18
      have hRG := hRawGe18 hLt18
      simp only [hLt18, ↓reduceIte, h12, Bool.false_eq_true, hAttrs, hOutNe, hNotDupOnnx,
        hNotInt64, Bool.or_self, hOnnxIn]
      by_cases h2 : (nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty) = true
      · simp only [h2, ↓reduceIte] at hRG ⊢
        rcases hRG with ⟨spec, hLuAx, h1D, hReq⟩
        simp only [hLuAx, h1D, Bool.false_eq_true, ↓reduceIte, hReq]; rfl
      · have h2F : (nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty) = false := Bool.eq_false_iff.mpr h2
        simp only [h2F, Bool.false_eq_true, ↓reduceIte] at hRG ⊢
        simp only [hRG]; rfl
  have hLiftReduceMean : ∀ env1, evalOnnxReduceMean opset int64Inits envOnnx nd = .ok env1 →
      evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd = .ok (env1, int64Inits, deqEnv) := by
    intro env1 hRM
    unfold evalOnnxNode
    simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ, hDisjD,
      hOp, hRM, pure, Except.pure]
  let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
  let coreInSh := onnxShapeToCoreShape inShape
  have hLiftXSh : (liftOnnxToCoreTensorVal xOnnx).shape = coreInSh := by
    rw [liftOnnxToCoreTensorVal_shape, hXSh]
  have hIdReshapeNd : ∀ (hPosCore : coreInSh.all (· > 0) = true),
      evalNode onnxCoreQuantSem envCore {
        name := baseName
        op := .reshape coreInSh.toArray
        inputs := #[inVid]
        outputs := #[(nextVid, { shape := coreInSh.toArray, dtype := .fp16 })]
      } = some (Env.set envCore nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal xOnnx))) := by
    intro hPosCore
    have hRsh := evalReshape_self_pos hLiftXSh hPosCore
    exact evalSingleOutputNode_sem onnxCoreQuantSem envCore {
      name := baseName
      op := .reshape coreInSh.toArray
      inputs := #[inVid]
      outputs := #[(nextVid, { shape := coreInSh.toArray, dtype := .fp16 })]
    } [liftFp16Tensor (liftOnnxToCoreTensorVal xOnnx)] nextVid
      { shape := coreInSh.toArray, dtype := .fp16 } (liftOnnxToCoreTensorVal xOnnx) rfl
      (by simp [lookupAll, hCoreIn])
      (by simp [onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hRsh])
      (by simpa using hLiftXSh)
  unfold lowerReduceMeanBody at hBody
  dsimp only at hBody
  by_cases hNoop : (rawAxes.isEmpty && attrs.noopWithEmptyAxes == 1) = true
  · simp only [hNoop, ↓reduceIte] at hBody
    obtain ⟨hPosF, hPure⟩ := except_ite_throw_ok hBody
    cases hPure
    have hPosCore : coreInSh.all (· > 0) = true := by
      revert hPosF; cases coreInSh.all (· > 0) <;> decide
    have hNdOnnx := hIdReshapeNd hPosCore
    have hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
        .ok (((nd.outputs[0]!, xOnnx) :: envOnnx), int64Inits, deqEnv) :=
      hLiftReduceMean _ (by rw [hEvalReduceMeanEq]; simp only [hNoop, ↓reduceIte, pure, Except.pure])
    exact (CoreMacroState.init hRel).finishSingle hRel hXSh hInDimsSome hNotDupOnnx hEvalNd _ hNdOnnx
      (fun _ => by rw [evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)]; exact hNdOnnx)
      (fun hNN => allNonNaN_val hNN hLu hOnnxIn)
  · have hNoopF : (rawAxes.isEmpty && attrs.noopWithEmptyAxes == 1) = false := Bool.eq_false_iff.mpr hNoop
    simp only [hNoopF, Bool.false_eq_true, ↓reduceIte] at hBody
    have hSortExtract : ∃ sortedAxes : List Nat,
        (rawAxes.isEmpty = true → sortedAxes = List.range inShape.length) ∧
        (rawAxes.isEmpty = false →
          normalizeSortUniqueAxesAux "ReduceMean" inShape.length [] rawAxes.toList = .ok sortedAxes) ∧
        lowerReduceMeanAfterSort nextVid mp baseName nd.outputs[0]! inVid inShape coreInSh
          attrs.keepdims sortedAxes = .ok (nv1, mp1, coreNds) := by
      cases hRE : rawAxes.isEmpty with
      | true =>
        simp only [hRE, ↓reduceIte] at hBody
        exact ⟨List.range inShape.length, fun _ => rfl, (fun h => by cases h), hBody⟩
      | false =>
        simp only [hRE, Bool.false_eq_true, ↓reduceIte] at hBody
        obtain ⟨sa, hSA, hBody⟩ := except_bind_ok hBody
        exact ⟨sa, (fun h => by cases h), fun _ => hSA, hBody⟩
    rcases hSortExtract with ⟨sortedAxes, hSortT, hSortF, hBody⟩
    unfold lowerReduceMeanAfterSort at hBody
    obtain ⟨hSortNe, hBody⟩ := except_ite_throw_ok hBody
    let coreAxes := if inShape.getD 0 0 == 1 then sortedAxes.filter (· != 0) else sortedAxes
    have hEvalAfterSort : evalOnnxReduceMean opset int64Inits envOnnx nd =
        (do
          let yKeep ←
            if coreAxes.isEmpty then pure xOnnx
            else evalOnnxCoreReduceTensor "ReduceMean" .mean coreAxes.toArray 0 xOnnx
          if attrs.keepdims == 1 then
            pure ((nd.outputs[0]!, yKeep) :: envOnnx)
          else
            let squeezedSh := dropAxesFromShapeAux 0 sortedAxes inShape
            match evalReshape squeezedSh.toArray yKeep with
            | some y => pure ((nd.outputs[0]!, y) :: envOnnx)
            | none =>
              throw s!"evalOnnxNode: ReduceMean keepdims=0 reshape failed {yKeep.shape} -> {squeezedSh}") := by
      rw [hEvalReduceMeanEq]
      simp only [hNoopF, Bool.false_eq_true, ↓reduceIte, hXSh]
      cases hRE : rawAxes.isEmpty with
      | true =>
        have hEq := hSortT hRE
        simp only [↓reduceIte, bind, Except.bind, pure, Except.pure, ← hEq, hSortNe,
          Bool.false_eq_true, coreAxes]
      | false =>
        have hSA := hSortF hRE
        simp only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hSA, hSortNe, coreAxes]
    by_cases hCoreEmpty : coreAxes.isEmpty = true
    · simp only [coreAxes, hCoreEmpty, ↓reduceIte] at hBody
      by_cases hKeep : (attrs.keepdims == 1) = true
      · simp only [hKeep, ↓reduceIte] at hBody
        obtain ⟨hPosF, hPure⟩ := except_ite_throw_ok hBody
        cases hPure
        have hPosCore : coreInSh.all (· > 0) = true := by
          revert hPosF; cases coreInSh.all (· > 0) <;> decide
        have hNdOnnx := hIdReshapeNd hPosCore
        have hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
            .ok (((nd.outputs[0]!, xOnnx) :: envOnnx), int64Inits, deqEnv) :=
          hLiftReduceMean _ (by rw [hEvalAfterSort]; simp only [hCoreEmpty, ↓reduceIte, bind, Except.bind, pure, Except.pure, hKeep])
        exact (CoreMacroState.init hRel).finishSingle hRel hXSh hInDimsSome hNotDupOnnx hEvalNd _ hNdOnnx
          (fun _ => by rw [evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)]; exact hNdOnnx)
          (fun hNN => allNonNaN_val hNN hLu hOnnxIn)
      · have hKeepF : (attrs.keepdims == 1) = false := Bool.eq_false_iff.mpr hKeep
        simp only [hKeepF, Bool.false_eq_true, ↓reduceIte] at hBody
        split at hBody
        · cases hBody
        · rename_i hCondF
          have hCondFalse : (((onnxShapeToDims? (dropAxesFromShapeAux 0 sortedAxes inShape)).isNone ||
              !(dropAxesFromShapeAux 0 sortedAxes inShape).all (· > 0)) ||
              !coreInSh.all (· > 0) ||
              shapeProd (dropAxesFromShapeAux 0 sortedAxes inShape) != shapeProd inShape) = false :=
            Bool.eq_false_iff.mpr hCondF
          simp only [Bool.or_eq_false_iff, Bool.not_eq_false', bne_eq_false_iff_eq] at hCondFalse
          rcases hCondFalse with ⟨⟨⟨hDimsNotNone, hSqPosT⟩, _⟩, hProdEq⟩
          have hSqDims : (onnxShapeToDims? (dropAxesFromShapeAux 0 sortedAxes inShape)).isSome = true := by
            cases h : onnxShapeToDims? (dropAxesFromShapeAux 0 sortedAxes inShape) with
            | none => rw [h] at hDimsNotNone; cases hDimsNotNone
            | some _ => rfl
          cases hEmit : emitReshapeBridged baseName inVid coreInSh
              (onnxShapeToCoreShape (dropAxesFromShapeAux 0 sortedAxes inShape)) nextVid with
          | mk nvR pairR =>
            rcases pairR with ⟨outVid, rshNds⟩
            rw [hEmit] at hBody; cases hBody
            obtain ⟨ySq, hRshOnnx, hYSqSh, hYSqData, hRshCore⟩ :=
              evalReshape_of_prod_pos (tv := xOnnx) (by rw [hXSh, hProdEq]) hSqPosT
            have hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
                .ok (((nd.outputs[0]!, ySq) :: envOnnx), int64Inits, deqEnv) :=
              hLiftReduceMean _ (by rw [hEvalAfterSort]; simp only [hCoreEmpty, ↓reduceIte, bind, Except.bind, pure, Except.pure, hKeepF, Bool.false_eq_true, hRshOnnx])
            exact finishReshapeBridged_single (CoreMacroState.init hRel) hRel hInLt hCoreIn hLiftXSh
              hEmit hRshCore hYSqSh hSqDims hNotDupOnnx hEvalNd
              (fun hNN idx => by
                have hXNN := allNonNaN_val hNN hLu hOnnxIn
                have hiX : idx.val < shapeProd xOnnx.shape := by
                  have hi := idx.isLt
                  have hp : shapeProd ySq.shape = shapeProd xOnnx.shape := by rw [hYSqSh, hXSh, hProdEq]
                  exact Nat.lt_of_lt_of_eq hi hp
                rw [hYSqData idx.val idx.isLt hiX]
                exact hXNN ⟨idx.val, hiX⟩)
    · have hCoreNeEmpty : coreAxes.isEmpty = false := Bool.eq_false_iff.mpr hCoreEmpty
      simp only [coreAxes, hCoreNeEmpty, Bool.false_eq_true, ↓reduceIte] at hBody
      obtain ⟨⟨redOnnxSh, redCoreSh, emitAxes⟩, hRes, hBody⟩ := except_bind_ok hBody
      let redName := if attrs.keepdims == 1 then baseName else s!"{baseName}_red"
      obtain ⟨yKeep, hEvalRed, hYKeepSh, hYKeepNN, hRedNdOnnx⟩ :=
        evalOnnxCoreReduceTensor_step (nodeName := redName) (outVid := nextVid)
          (Or.inl rfl) hRes hXSh hCoreIn
      have hPosIn : inShape.all (· > 0) = true := all_pos_of_onnxShapeToDims?_isSome hInDimsSome
      obtain ⟨_, hRedCoreEq, hLogCase, h2DCase⟩ := resolveCoreReduceStep_props hRes hPosIn
      have hRedDims : (onnxShapeToDims? redOnnxSh).isSome = true := by
        cases hLogIn : logicalToDims? inShape with
        | some dIn =>
          have hLogR := hLogCase (by simp [hLogIn])
          obtain ⟨dR, hDR⟩ := Option.isSome_iff_exists.mp hLogR
          rw [onnxShapeToDims?_eq_logicalToDims?_core, onnxShapeToCoreShape_eq_self_of_logicalToDims hDR, hDR]
          rfl
        | none =>
          obtain ⟨a, b, hI, ha2⟩ := shape_2d_ge2_of_onnxDims_not_logical hInDimsSome hLogIn
          have hReq := h2DCase a b hI ha2
          rw [onnxShapeToDims?_eq_logicalToDims?_core, hReq]
          have h1 : (decide (a ≥ 2) && decide (1 ≥ 1)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
          have haPos : decide (a > 0) = true := by simp only [decide_eq_true_eq]; omega
          simp only [onnxShapeToCoreShape, h1, ↓reduceIte, logicalToDims?, haPos]
          rfl
      by_cases hKeep : (attrs.keepdims == 1) = true
      · simp only [hKeep, ↓reduceIte] at hBody
        cases hBody
        have hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
            .ok (((nd.outputs[0]!, yKeep) :: envOnnx), int64Inits, deqEnv) :=
          hLiftReduceMean _ (by rw [hEvalAfterSort]; simp only [hCoreNeEmpty, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, coreAxes, hEvalRed, hKeep, pure, Except.pure])
        exact (CoreMacroState.init hRel).finishSingle hRel hYKeepSh hRedDims hNotDupOnnx hEvalNd _
          (by simpa [redName, hKeep] using hRedNdOnnx)
          (fun _ => by
            rw [evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)]
            simpa [redName, hKeep] using hRedNdOnnx)
          (fun _ => hYKeepNN)
      · have hKeepF : (attrs.keepdims == 1) = false := Bool.eq_false_iff.mpr hKeep
        simp only [hKeepF, Bool.false_eq_true, ↓reduceIte] at hBody
        split at hBody
        · cases hBody
        · rename_i hCondF
          have hCondFalse : (((onnxShapeToDims? (dropAxesFromShapeAux 0 sortedAxes inShape)).isNone ||
              !(dropAxesFromShapeAux 0 sortedAxes inShape).all (· > 0)) ||
              !redCoreSh.all (· > 0) ||
              shapeProd (dropAxesFromShapeAux 0 sortedAxes inShape) != shapeProd redOnnxSh) = false :=
            Bool.eq_false_iff.mpr hCondF
          simp only [Bool.or_eq_false_iff, Bool.not_eq_false', bne_eq_false_iff_eq] at hCondFalse
          rcases hCondFalse with ⟨⟨⟨hDimsNotNone, hSqPosT⟩, _⟩, hProdEq⟩
          have hSqDims : (onnxShapeToDims? (dropAxesFromShapeAux 0 sortedAxes inShape)).isSome = true := by
            cases h : onnxShapeToDims? (dropAxesFromShapeAux 0 sortedAxes inShape) with
            | none => rw [h] at hDimsNotNone; cases hDimsNotNone
            | some _ => rfl
          cases hEmit : emitReshapeBridged baseName nextVid redCoreSh
              (onnxShapeToCoreShape (dropAxesFromShapeAux 0 sortedAxes inShape)) (nextVid + 1) with
          | mk nvR pairR =>
            rcases pairR with ⟨outVid, rshNds⟩
            rw [hEmit] at hBody; cases hBody
            obtain ⟨ySq, hRshOnnx, hYSqSh, hYSqData, hRshCore⟩ :=
              evalReshape_of_prod_pos (tv := yKeep) (by rw [hYKeepSh, hProdEq]) hSqPosT
            have hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
                .ok (((nd.outputs[0]!, ySq) :: envOnnx), int64Inits, deqEnv) :=
              hLiftReduceMean _ (by rw [hEvalAfterSort]; simp only [hCoreNeEmpty, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, coreAxes, hEvalRed, hKeepF, hRshOnnx, pure, Except.pure])
            have st1 := (CoreMacroState.init hRel).stepNoLut
              { name := redName, op := .reduce .mean emitAxes true 0,
                inputs := #[inVid], outputs := #[(nextVid, { shape := redCoreSh.toArray, dtype := .fp16 })] }
              (liftFp16Tensor (liftOnnxToCoreTensorVal yKeep))
              (fun _ h => by cases h) hRedNdOnnx
            exact finishReshapeBridged_single st1 hRel (Nat.lt_succ_self nextVid)
              (by simp [Env.set]) (by rw [liftOnnxToCoreTensorVal_shape, hYKeepSh, hRedCoreEq])
              hEmit hRshCore hYSqSh hSqDims hNotDupOnnx hEvalNd
              (fun _ idx => by
                have hiK : idx.val < shapeProd yKeep.shape := by
                  have hp : shapeProd ySq.shape = shapeProd yKeep.shape := by rw [hYSqSh, hYKeepSh, hProdEq]
                  exact Nat.lt_of_lt_of_eq idx.isLt hp
                rw [hYSqData idx.val idx.isLt hiK]
                exact hYKeepNN ⟨idx.val, hiK⟩)

-- ============================================================================
-- 5. Softmax (opset ≥ 13, 5-op CoreIR macro)
-- ============================================================================

theorem lowerSoftmax_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode}
    {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Softmax")
    (hStep : lowerSoftmax opset nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds deqEnv envOnnx envCore := by
  unfold lowerSoftmax at hStep
  obtain ⟨hOpset, hStep⟩ := except_ite_prop_throw_ok hStep
  obtain ⟨hArity, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨rawAxis, hAxis, hStep⟩ := except_bind_ok hStep
  obtain ⟨⟨⟩, hFresh, hStep⟩ := except_bind_ok hStep
  obtain ⟨⟨inVid, inShape⟩, hIn, hStep⟩ := except_bind_ok hStep
  obtain ⟨hAxBounds, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨coreSh, hVal, hStep⟩ := except_bind_ok hStep
  obtain ⟨⟨redOnnxSh, redCoreSh, emitAxes⟩, hResMax, hStep⟩ := except_bind_ok hStep
  obtain ⟨⟨redOnnxSh2, redCoreSh2, emitAxes2⟩, hResInv, hStep⟩ := except_bind_ok hStep
  obtain ⟨⟨⟩, hExpLut, hStep⟩ := except_bind_ok hStep
  obtain ⟨⟨⟩, hBinChk, hPure⟩ := except_bind_ok hStep
  cases hPure
  obtain ⟨hOutNe, hNotDup⟩ := checkOutFresh_ok hFresh
  have hLu := lookupActivation_ok hIn
  obtain ⟨hInLt, xOnnx, hOnnxIn, hCoreIn, hXSh, _⟩ := hRel.2.1 nd.inputs[0]! inVid inShape false hLu
  simp only [Bool.false_eq_true, ↓reduceIte] at hCoreIn
  have hNotDupOnnx : (onnxValEnvLookup envOnnx nd.outputs[0]!).isSome = false := by
    rw [← hRel.1]; exact hNotDup
  have hPosIn := validateCoreLutShape_all_pos hVal
  obtain ⟨hBcastRed, hRedCoreEq, hRedShapeCase, hRed2DCase⟩ :=
    resolveCoreReduceStep_props hResMax hPosIn
  -- Show `resolveCoreReduceStep` returns identical `(redOnnxSh, redCoreSh, emitAxes)` for `.max` and `.invSum`.
  have hResInvEq : redOnnxSh2 = redOnnxSh ∧ redCoreSh2 = redCoreSh ∧ emitAxes2 = emitAxes := by
    unfold resolveCoreReduceStep at hResMax hResInv
    dsimp only at hResMax hResInv
    cases hL : logicalToDims? inShape with
    | some d =>
      rw [hL] at hResMax hResInv
      obtain ⟨⟨⟩, _, hResMax⟩ := except_bind_ok hResMax
      obtain ⟨⟨⟩, _, hResInv⟩ := except_bind_ok hResInv
      cases hLO : logicalToDims? (onnxReduceKeepDimsShape inShape #[(if rawAxis < 0 then rawAxis + (inShape.length : Int) else rawAxis).toNat]) with
      | none => rw [hLO] at hResMax; cases hResMax
      | some outD =>
        rw [hLO] at hResMax hResInv
        cases hPA : parseCoreReduceAxesLogical? inShape.length #[(if rawAxis < 0 then rawAxis + (inShape.length : Int) else rawAxis).toNat] with
        | none => rw [hPA] at hResMax; cases hResMax
        | some tri =>
          rcases tri with ⟨rc, rh, rw_⟩
          rw [hPA] at hResMax hResInv
          obtain ⟨_, hResMax⟩ := except_ite_throw_ok hResMax
          obtain ⟨_, hResMax⟩ := except_ite_throw_ok hResMax
          obtain ⟨_, hResInv⟩ := except_ite_throw_ok hResInv
          obtain ⟨_, hResInv⟩ := except_ite_throw_ok hResInv
          by_cases hPe : (rw_ || d.w == 1) = true
          · simp only [hPe, ↓reduceIte] at hResMax hResInv
            cases hResMax; cases hResInv; exact ⟨rfl, rfl, rfl⟩
          · have hPeF : (rw_ || d.w == 1) = false := Bool.eq_false_iff.mpr hPe
            simp only [hPeF, Bool.false_eq_true, ↓reduceIte] at hResMax hResInv
            by_cases hCh : (rc && !rh && !rw_ && decide (d.w > 1)) = true
            · simp only [hCh, ↓reduceIte] at hResMax hResInv
              cases hResMax
              obtain ⟨⟨⟩, _, hP⟩ := except_bind_ok hResInv
              cases hP; exact ⟨rfl, rfl, rfl⟩
            · have hChF : (rc && !rh && !rw_ && decide (d.w > 1)) = false := Bool.eq_false_iff.mpr hCh
              simp only [hChF, Bool.false_eq_true, ↓reduceIte] at hResMax; cases hResMax
    | none =>
      rw [hL] at hResMax hResInv
      match hSh : inShape with
      | [m, k] =>
        dsimp only at hResMax hResInv
        generalize #[(if rawAxis < 0 then rawAxis + (([m, k] : List Nat).length : Int) else rawAxis).toNat] = axArr at hResMax hResInv
        split at hResMax
        · rename_i hc
          simp only [hc, ↓reduceIte] at hResInv
          cases hL3 : logicalToDims? [1, m, k] with
          | none => rw [hL3] at hResMax; cases hResMax
          | some d3 =>
            rw [hL3] at hResMax hResInv
            obtain ⟨⟨⟩, _, hP1⟩ := except_bind_ok hResMax
            obtain ⟨⟨⟩, _, hP2⟩ := except_bind_ok hResInv
            cases hP1; cases hP2; exact ⟨rfl, rfl, rfl⟩
        · cases hResMax
      | [] | [_] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
        dsimp only at hResMax; cases hResMax
  rcases hResInvEq with ⟨rfl, rfl, rfl⟩
  let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
  let ax := (if rawAxis < 0 then rawAxis + (inShape.length : Int) else rawAxis).toNat
  -- Step 1: reduce .max
  let st0 := CoreMacroState.init hRel
  obtain ⟨maxVal, hEvalMax, hMaxSh, _, hMaxNd⟩ :=
    evalOnnxCoreReduceTensor_step (nodeName := s!"{baseName}_max") (outVid := nextVid)
      (Or.inr (Or.inl rfl)) hResMax hXSh hCoreIn
  let env1 := Env.set envCore nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal maxVal))
  let st1 := st0.stepNoLut _ _ (fun _ h => by cases h) hMaxNd
  -- Step 2: sub x maxVal
  have hEnv1In : env1 inVid = some (liftFp16Tensor (liftOnnxToCoreTensorVal xOnnx)) := by
    dsimp only [env1]
    rw [st1.hFrameLow inVid hInLt]; exact hCoreIn
  have hEnv1Max : env1 nextVid = some (liftFp16Tensor (liftOnnxToCoreTensorVal maxVal)) := by
    simp [env1, Env.set]
  obtain ⟨diffVal, hEvalSub, hDiffSh, _, hSubNd⟩ :=
    evalOnnxCoreBinaryTensor_step_reduced (nodeName := s!"{baseName}_sub") (outVid := nextVid + 1)
      (Or.inr (Or.inl rfl)) hBcastRed hVal hRedCoreEq hRedShapeCase hRed2DCase hBinChk
      hXSh hMaxSh hEnv1In hEnv1Max
  let env2 := Env.set env1 (nextVid + 1) (liftFp16Tensor (liftOnnxToCoreTensorVal diffVal))
  let st2 := st1.stepNoLut _ _ (fun _ h => by cases h) hSubNd
  -- Step 3: lut .exp
  have hEnv2Diff : env2 (nextVid + 1) = some (liftFp16Tensor (liftOnnxToCoreTensorVal diffVal)) := by
    simp [env2, Env.set]
  obtain ⟨expVal, hEvalExp, hExpSh, _, hExpNdOnnx, hExpNdCore⟩ :=
    evalOnnxCoreLutTensor_step (nodeName := s!"{baseName}_exp") (outVid := nextVid + 2)
      hVal hExpLut hDiffSh hEnv2Diff
  let env3 := Env.set env2 (nextVid + 2) (liftFp16Tensor (liftOnnxToCoreTensorVal expVal))
  let st3 := st2.stepSingle _ _ hExpNdOnnx (fun _ => hExpNdCore)
  -- Step 4: reduce .invSum
  have hEnv3Exp : env3 (nextVid + 2) = some (liftFp16Tensor (liftOnnxToCoreTensorVal expVal)) := by
    simp [env3, Env.set]
  obtain ⟨invSumVal, hEvalInv, hInvSh, _, hInvNd⟩ :=
    evalOnnxCoreReduceTensor_step (nodeName := s!"{baseName}_invsum") (outVid := nextVid + 3)
      (Or.inr (Or.inr rfl)) hResInv hExpSh hEnv3Exp
  let env4 := Env.set env3 (nextVid + 3) (liftFp16Tensor (liftOnnxToCoreTensorVal invSumVal))
  let st4 := st3.stepNoLut _ _ (fun _ h => by cases h) hInvNd
  -- Step 5: mul expVal invSumVal
  have hEnv4Exp : env4 (nextVid + 2) = some (liftFp16Tensor (liftOnnxToCoreTensorVal expVal)) := by
    simp [env4, env3, Env.set, beq_false_of_ne (by omega : nextVid + 2 ≠ nextVid + 3)]
  have hEnv4Inv : env4 (nextVid + 3) = some (liftFp16Tensor (liftOnnxToCoreTensorVal invSumVal)) := by
    simp [env4, Env.set]
  obtain ⟨yOnnx, hEvalMul, hYSh, hYNN, hMulNd⟩ :=
    evalOnnxCoreBinaryTensor_step_reduced (nodeName := baseName) (outVid := nextVid + 4)
      (Or.inr (Or.inr rfl)) hBcastRed hVal hRedCoreEq hRedShapeCase hRed2DCase hBinChk
      hExpSh hInvSh hEnv4Exp hEnv4Inv
  have hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
      .ok (((nd.outputs[0]!, yOnnx) :: envOnnx), int64Inits, deqEnv) := by
    unfold evalOnnxNode
    simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ, hDisjD, hOp]
    unfold evalOnnxSoftmax
    simp only [hOpset, hArity, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hAxis,
      hOutNe, hNotDupOnnx, hOnnxIn, hXSh, hAxBounds, hEvalMax, hEvalSub, hEvalExp,
      hEvalInv, hEvalMul, pure, Except.pure]
  exact st4.finishSingle hRel hYSh (validateCoreLutShape_dimsSome hVal) hNotDupOnnx hEvalNd _ hMulNd
    (fun _ => by rw [evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)]; exact hMulNd)
    (fun _ => hYNN)

-- ============================================================================
-- 6. LayerNormalization (opset ≥ 17, 8/9-op CoreIR macro)
-- ============================================================================

theorem lowerLayerNorm_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode}
    {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok ())
    (hOp : nd.opType = "LayerNormalization")
    (hStep : lowerLayerNorm opset inits nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds deqEnv envOnnx envCore := by
  unfold lowerLayerNorm at hStep
  obtain ⟨hOpset, hStep⟩ := except_ite_prop_throw_ok hStep
  obtain ⟨hArity, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨attrs, hAttrs, hStep⟩ := except_bind_ok hStep
  obtain ⟨hEpsValid, hStep⟩ := except_ite_throw_ok hStep
  let epsBits := Float16.floatToF16CanonicalZero attrs.epsilon
  obtain ⟨hEpsFin, hStep⟩ := except_ite_throw_ok hStep
  let biasName? : Option String :=
    if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none
  obtain ⟨⟨⟩, hFresh, hStep⟩ := except_bind_ok hStep
  obtain ⟨⟨xVid, xShape⟩, hXIn, hStep⟩ := except_bind_ok hStep
  obtain ⟨⟨scaleVid, scaleShape, scaleIsConst⟩, hScaleIn, hStep⟩ := except_bind_ok hStep
  -- Extract optional bias lookup + axis/scale/bias checks in one clean split on `biasName?`
  have hBiasExtract :
      ∃ (biasInfo? : Option (String × ValueId × List Nat × Bool)),
        ((biasName? = none ∧ biasInfo? = none) ∨
         (∃ bName bVid bShape bIsConst,
           biasName? = some bName ∧
           biasInfo? = some (bName, bVid, bShape, bIsConst) ∧
           lookupLowerMap mp bName = some (bVid, bShape, bIsConst))) ∧
        (let rank := xShape.length
         let aNorm := if attrs.axis < 0 then attrs.axis + (rank : Int) else attrs.axis
         let ax := aNorm.toNat
         let normAxes := (List.range (rank - ax)).map (· + ax)
         let coreAxes := if xShape.getD 0 0 == 1 then normAxes.filter (· != 0) else normAxes
         (aNorm < 0 || aNorm >= (rank : Int)) = false ∧
         validOnnxLayerNormParamShape xShape scaleShape ax = true ∧
         (∀ bName bVid bShape bIsConst, biasInfo? = some (bName, bVid, bShape, bIsConst) →
           validOnnxLayerNormParamShape xShape bShape ax = true) ∧
         (do
           if coreAxes.isEmpty then
             throw s!"lowerOnnxToCore: LayerNormalization resolved empty reduction axes for X={xShape} axis={ax}"
           let coreSh ← validateCoreLutShape "LayerNormalization" xShape
           let (redOnnxSh, redCoreSh, emitAxes) ←
             resolveCoreReduceStep "LayerNormalization" .mean xShape coreAxes.toArray
           let _ ← validateCoreLutShape "LayerNormalization" redOnnxSh
           checkUnshiftedGeneralLut "LayerNormalization" (.rsqrt 0.0)
           checkCoreBinaryBroadcast "LayerNormalization" coreSh redCoreSh coreSh
           let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
           let (nvS, scaleUseVid, _, scalePrepNds) ←
             prepareLayerNormParam "LayerNormalization" s!"{baseName}_scale" inits nextVid nd.inputs[1]! scaleVid scaleShape scaleIsConst xShape coreSh
           let (nv2, biasUseVid?, biasPrepNds) ←
             match biasInfo? with
             | none => pure (nvS, none, [])
             | some (bName, bVid, bShape, bIsConst) =>
               let (nvB, bUseVid, _, bPrepNds) ←
                 prepareLayerNormParam "LayerNormalization" s!"{baseName}_bias" inits nvS bName bVid bShape bIsConst xShape coreSh
               pure (nvB, some bUseVid, bPrepNds)
           pure (emitLayerNormCoreNodes baseName nd.outputs[0]! mp nv2 xVid scaleUseVid biasUseVid?
             xShape coreSh redCoreSh emitAxes epsBits scalePrepNds biasPrepNds)) =
          .ok (nv1, mp1, coreNds)) := by
    cases hBN : biasName? with
    | none =>
      dsimp only [biasName?] at hBN
      rw [hBN] at hStep; dsimp only at hStep
      obtain ⟨_, hP, hStep⟩ := except_bind_ok hStep; cases hP
      obtain ⟨hAxB, hStep⟩ := except_ite_throw_ok hStep
      obtain ⟨hSVF, hStep⟩ := except_ite_throw_ok hStep
      have hSV : validOnnxLayerNormParamShape xShape scaleShape
          (if attrs.axis < 0 then attrs.axis + (xShape.length : Int) else attrs.axis).toNat = true := by
        revert hSVF; cases validOnnxLayerNormParamShape xShape scaleShape _ <;> decide
      exact ⟨none, Or.inl ⟨rfl, rfl⟩, hAxB, hSV, (fun _ _ _ _ h => by cases h), hStep⟩
    | some bName =>
      dsimp only [biasName?] at hBN
      rw [hBN] at hStep; dsimp only at hStep
      obtain ⟨⟨bVid, bShape, bIsConst⟩, hBLu, hStep⟩ := except_bind_ok hStep
      obtain ⟨_, hP, hStep⟩ := except_bind_ok hStep; cases hP
      obtain ⟨hAxB, hStep⟩ := except_ite_throw_ok hStep
      obtain ⟨hSVF, hStep⟩ := except_ite_throw_ok hStep
      obtain ⟨hBVF, hStep⟩ := except_ite_throw_ok hStep
      have hSV : validOnnxLayerNormParamShape xShape scaleShape
          (if attrs.axis < 0 then attrs.axis + (xShape.length : Int) else attrs.axis).toNat = true := by
        revert hSVF; cases validOnnxLayerNormParamShape xShape scaleShape _ <;> decide
      have hBV : validOnnxLayerNormParamShape xShape bShape
          (if attrs.axis < 0 then attrs.axis + (xShape.length : Int) else attrs.axis).toNat = true := by
        revert hBVF; cases validOnnxLayerNormParamShape xShape bShape _ <;> decide
      exact ⟨some (bName, bVid, bShape, bIsConst),
        Or.inr ⟨bName, bVid, bShape, bIsConst, rfl, rfl, lookupAnyTensor_ok hBLu⟩,
        hAxB, hSV, (fun _ _ _ _ h => by cases h; exact hBV), hStep⟩
  rcases hBiasExtract with ⟨biasInfo?, hBiasSplit, hAxBounds, hScaleValid, hBiasValidFn, hStep⟩
  let ax := (if attrs.axis < 0 then attrs.axis + (xShape.length : Int) else attrs.axis).toNat
  let normAxes := (List.range (xShape.length - ax)).map (· + ax)
  let coreAxes := if xShape.getD 0 0 == 1 then normAxes.filter (· != 0) else normAxes
  obtain ⟨hCoreAxNe, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨coreSh, hValX, hStep⟩ := except_bind_ok hStep
  obtain ⟨⟨redOnnxSh, redCoreSh, emitAxes⟩, hResMean, hStep⟩ := except_bind_ok hStep
  obtain ⟨redLutSh, hValRed, hStep⟩ := except_bind_ok hStep
  obtain ⟨⟨⟩, hRsqrtLut, hStep⟩ := except_bind_ok hStep
  obtain ⟨⟨⟩, hBinChk, hStep⟩ := except_bind_ok hStep
  let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
  obtain ⟨⟨nvS, scaleUseVid, scaleUseSh, scalePrepNds⟩, hScalePrep, hStep⟩ := except_bind_ok hStep
  have hBiasPrepExtract :
      ∃ (nv2 : Nat) (biasUseVid? : Option ValueId) (biasPrepNds : List (IRNode CoreOp)),
        ((biasInfo? = none ∧ nv2 = nvS ∧ biasUseVid? = none ∧ biasPrepNds = []) ∨
         (∃ bName bVid bShape bIsConst bUseVid bUseSh,
           biasInfo? = some (bName, bVid, bShape, bIsConst) ∧
           biasUseVid? = some bUseVid ∧
           prepareLayerNormParam "LayerNormalization" s!"{baseName}_bias" inits nvS bName bVid bShape bIsConst xShape coreSh =
             .ok (nv2, bUseVid, bUseSh, biasPrepNds))) ∧
        (pure (emitLayerNormCoreNodes baseName nd.outputs[0]! mp nv2 xVid scaleUseVid biasUseVid?
          xShape coreSh redCoreSh emitAxes epsBits scalePrepNds biasPrepNds) : Except String _) =
        Except.ok (nv1, mp1, coreNds) := by
    cases hBI : biasInfo? with
    | none =>
      rw [hBI] at hStep; dsimp only at hStep
      obtain ⟨_, hP, hStep⟩ := except_bind_ok hStep; cases hP
      exact ⟨nvS, none, [], Or.inl ⟨rfl, rfl, rfl, rfl⟩, hStep⟩
    | some q =>
      rcases q with ⟨bName, bVid, bShape, bIsConst⟩
      rw [hBI] at hStep; dsimp only at hStep
      obtain ⟨⟨nvB, bUseVid, bUseSh, bPrepNds⟩, hBP, hStep⟩ := except_bind_ok hStep
      obtain ⟨_, hP, hStep⟩ := except_bind_ok hStep; cases hP
      exact ⟨nvB, some bUseVid, bPrepNds, Or.inr ⟨bName, bVid, bShape, bIsConst, bUseVid, bUseSh, rfl, rfl, hBP⟩, hStep⟩
  rcases hBiasPrepExtract with ⟨nv2, biasUseVid?, biasPrepNds, hBiasPrepCases, hStep⟩
  unfold emitLayerNormCoreNodes at hStep
  -- Look up X, Scale, and optional B from `hRel`
  obtain ⟨hOutNe, hNotDup⟩ := checkOutFresh_ok hFresh
  have hXLu := lookupActivation_ok hXIn
  obtain ⟨hXLt, xOnnx, hXOnnx, hXCore, hXSh, _⟩ := hRel.2.1 nd.inputs[0]! xVid xShape false hXLu
  simp only [Bool.false_eq_true, ↓reduceIte] at hXCore
  have hScaleLu := lookupAnyTensor_ok hScaleIn
  obtain ⟨hScaleLt, scaleOnnx, hScaleOnnx, hScaleCore, hScaleSh, _⟩ :=
    hRel.2.1 nd.inputs[1]! scaleVid scaleShape scaleIsConst hScaleLu
  have hNotDupOnnx : (onnxValEnvLookup envOnnx nd.outputs[0]!).isSome = false := by
    rw [← hRel.1]; exact hNotDup
  have hPosX := validateCoreLutShape_all_pos hValX
  obtain ⟨hBcastRed, hRedCoreEq, hRedShapeCase, hRed2DCase⟩ :=
    resolveCoreReduceStep_props hResMean hPosX
  have hRedLutEq : redLutSh = redCoreSh := by
    rw [validateCoreLutShape_coreShape hValRed, hRedCoreEq]
  have hScaleBcast := onnxBroadcastShape?_of_validLayerNormParam hPosX hScaleValid
  -- Prepare Scale (advances CoreMacroState from `nextVid` to `nvS`)
  let st0 := CoreMacroState.init hRel
  obtain ⟨envS, scaleCoreVal, stS, _, _, hScaleUseLt, hEnvSScale, _, hScaleBin⟩ :=
    prepareLayerNormParam_sim st0 hScalePrep hValX hScaleLt hScaleOnnx hScaleCore hScaleSh hInit
  -- Prepare optional Bias (advances CoreMacroState from `nvS` to `nv2`)
  have hBiasReady :
      ∃ (env2 : Env CoreQuantScalar) (biasVal? : Option (TensorVal UInt16))
        (biasCoreVal? : Option (TensorVal UInt16)),
        CoreMacroState nextVid mp envOnnx envCore nv2 env2 (scalePrepNds ++ biasPrepNds) ∧
        nvS ≤ nv2 ∧
        env2 scaleUseVid = some (liftFp16Tensor scaleCoreVal) ∧
        (∀ b, biasVal? = some b → validOnnxLayerNormParamShape xShape b.shape ax = true) ∧
        ((biasName? = none ∧ biasVal? = none ∧ biasUseVid? = none) ∨
         (∃ bName b bUseVid bCoreVal,
            biasName? = some bName ∧ onnxValEnvLookup envOnnx bName = some b ∧
            biasVal? = some b ∧ biasUseVid? = some bUseVid ∧ biasCoreVal? = some bCoreVal ∧
            bUseVid < nv2 ∧
            env2 bUseVid = some (liftFp16Tensor bCoreVal) ∧
            ∀ (nodeName : String) (lhsVid outVid : ValueId)
              (envBin : Env CoreQuantScalar) (lhsOnnx : TensorVal UInt16),
              lhsOnnx.shape = xShape →
              envBin lhsVid = some (liftFp16Tensor (liftOnnxToCoreTensorVal lhsOnnx)) →
              envBin bUseVid = some (liftFp16Tensor bCoreVal) →
              ∃ yOnnx : TensorVal UInt16,
                evalOnnxCoreBinaryTensor "LayerNormalization" .add lhsOnnx b = .ok yOnnx ∧
                yOnnx.shape = xShape ∧
                (∀ idx, isF16NaN (yOnnx.data idx) = false) ∧
                evalNode onnxCoreQuantSem envBin {
                  name := nodeName
                  op := .elemBinary .add
                  inputs := #[lhsVid, bUseVid]
                  outputs := #[(outVid, { shape := coreSh.toArray, dtype := .fp16 })]
                } = some (Env.set envBin outVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))))) := by
    rcases hBiasSplit with ⟨hBN, hBI⟩ | ⟨bName, bVid, bShape, bIsConst, hBN, hBI, hBLu⟩
    · rcases hBiasPrepCases with ⟨_, rfl, rfl, rfl⟩ | ⟨_, _, _, _, _, _, hEq, _, _⟩
      · refine ⟨envS, none, none, by simpa using stS, Nat.le_refl _, hEnvSScale,
          (fun _ h => by cases h), Or.inl ⟨hBN, rfl, rfl⟩⟩
      · rw [hBI] at hEq; cases hEq
    · rcases hBiasPrepCases with ⟨hEq, _, _, _⟩ | ⟨bN', bV', bS', bC', bUseVid, bUseSh, hEq, rfl, hBPrep⟩
      · rw [hBI] at hEq; cases hEq
      · rw [hBI] at hEq; cases hEq
        obtain ⟨hBLt, bOnnx, hBOnnx, hBCore, hBSh, _⟩ := hRel.2.1 bName bVid bShape bIsConst hBLu
        have hBValid := hBiasValidFn bName bVid bShape bIsConst hBI
        have hBBcast := onnxBroadcastShape?_of_validLayerNormParam hPosX hBValid
        obtain ⟨envB, bCoreVal, stB, hNvSLeB, hLowB, hBUseLt, hEnvBB, _, hBBin⟩ :=
          prepareLayerNormParam_sim stS hBPrep hValX hBLt hBOnnx hBCore hBSh hInit
        have hEnvBScale : envB scaleUseVid = some (liftFp16Tensor scaleCoreVal) := by
          rw [hLowB scaleUseVid hScaleUseLt, hEnvSScale]
        refine ⟨envB, some bOnnx, some bCoreVal, by simpa using stB, hNvSLeB, hEnvBScale,
          (fun b hb => by cases hb; rwa [hBSh]),
          Or.inr ⟨bName, bOnnx, bUseVid, bCoreVal, hBN, hBOnnx, rfl, rfl, rfl, hBUseLt, hEnvBB,
            fun nodeName lhsVid outVid envBin lhsOnnx hLhsSh hEL hER =>
              hBBin .add (Or.inl rfl) nodeName lhsVid outVid envBin lhsOnnx hBBcast hLhsSh hEL hER⟩⟩
  rcases hBiasReady with ⟨env2, biasVal?, biasCoreVal?, st2, hNvSLe2, hEnv2Scale, hBiasValidOk, hBiasCases⟩
  -- Core 8 steps from `nv2` onward:
  -- Step 1: mean = reduce .mean x
  have hEnv2X : env2 xVid = some (liftFp16Tensor (liftOnnxToCoreTensorVal xOnnx)) := by
    rw [st2.hFrameLow xVid hXLt]; exact hXCore
  obtain ⟨meanVal, hEvalMean, hMeanSh, _, hMeanNd⟩ :=
    evalOnnxCoreReduceTensor_step (nodeName := s!"{baseName}_mean") (outVid := nv2)
      (Or.inl rfl) hResMean hXSh hEnv2X
  let env3 := Env.set env2 nv2 (liftFp16Tensor (liftOnnxToCoreTensorVal meanVal))
  let st3 := st2.stepNoLut _ _ (fun _ h => by cases h) hMeanNd
  -- Step 2: diff = sub x mean
  have hEnv3X : env3 xVid = some (liftFp16Tensor (liftOnnxToCoreTensorVal xOnnx)) := by
    dsimp only [env3]
    rw [st3.hFrameLow xVid hXLt]; exact hXCore
  have hEnv3Mean : env3 nv2 = some (liftFp16Tensor (liftOnnxToCoreTensorVal meanVal)) := by
    simp [env3, Env.set]
  obtain ⟨diffVal, hEvalSub, hDiffSh, _, hSubNd⟩ :=
    evalOnnxCoreBinaryTensor_step_reduced (nodeName := s!"{baseName}_sub") (outVid := nv2 + 1)
      (Or.inr (Or.inl rfl)) hBcastRed hValX hRedCoreEq hRedShapeCase hRed2DCase hBinChk
      hXSh hMeanSh hEnv3X hEnv3Mean
  let env4 := Env.set env3 (nv2 + 1) (liftFp16Tensor (liftOnnxToCoreTensorVal diffVal))
  let st4 := st3.stepNoLut _ _ (fun _ h => by cases h) hSubNd
  -- Step 3: sq = elemUnary .square diff
  have hEnv4Diff : env4 (nv2 + 1) = some (liftFp16Tensor (liftOnnxToCoreTensorVal diffVal)) := by
    simp [env4, Env.set]
  obtain ⟨sqVal, hEvalSq, hSqSh, hSqNd⟩ :=
    evalOnnxCoreUnaryTensor_step (uop := .square) (nodeName := s!"{baseName}_sq") (outVid := nv2 + 2)
      (dagOp := .peSquare) rfl hValX hDiffSh hEnv4Diff
  let env5 := Env.set env4 (nv2 + 2) (liftFp16Tensor (liftOnnxToCoreTensorVal sqVal))
  let st5 := st4.stepNoLut _ _ (fun _ h => by cases h) hSqNd
  -- Step 4: var = reduce .mean sq
  have hEnv5Sq : env5 (nv2 + 2) = some (liftFp16Tensor (liftOnnxToCoreTensorVal sqVal)) := by
    simp [env5, Env.set]
  obtain ⟨varVal, hEvalVar, hVarSh, _, hVarNd⟩ :=
    evalOnnxCoreReduceTensor_step (nodeName := s!"{baseName}_var") (outVid := nv2 + 3)
      (Or.inl rfl) hResMean hSqSh hEnv5Sq
  let env6 := Env.set env5 (nv2 + 3) (liftFp16Tensor (liftOnnxToCoreTensorVal varVal))
  let st6 := st5.stepNoLut _ _ (fun _ h => by cases h) hVarNd
  -- Step 5: varEps = elemUnary (.scalarAdd epsBits) var
  have hEnv6Var : env6 (nv2 + 3) = some (liftFp16Tensor (liftOnnxToCoreTensorVal varVal)) := by
    simp [env6, Env.set]
  obtain ⟨varEpsVal, hEvalEps, hVarEpsSh, hEpsNd⟩ :=
    evalOnnxCoreUnaryTensor_step (uop := .scalarAdd epsBits) (nodeName := s!"{baseName}_eps") (outVid := nv2 + 4)
      (dagOp := .peChain none (some epsBits) none) rfl (hRedLutEq ▸ hValRed) hVarSh hEnv6Var
  let env7 := Env.set env6 (nv2 + 4) (liftFp16Tensor (liftOnnxToCoreTensorVal varEpsVal))
  let st7 := st6.stepNoLut _ _ (fun _ h => by cases h) hEpsNd
  -- Step 6: invStd = lut (.lut (.rsqrt 0.0)) varEps
  have hEnv7VarEps : env7 (nv2 + 4) = some (liftFp16Tensor (liftOnnxToCoreTensorVal varEpsVal)) := by
    simp [env7, Env.set]
  obtain ⟨invStdVal, hEvalRsqrt, hInvStdSh, _, hRsqrtNdOnnx, hRsqrtNdCore⟩ :=
    evalOnnxCoreLutTensor_step (nodeName := s!"{baseName}_rsqrt") (outVid := nv2 + 5)
      (hRedLutEq ▸ hValRed) hRsqrtLut hVarEpsSh hEnv7VarEps
  let env8 := Env.set env7 (nv2 + 5) (liftFp16Tensor (liftOnnxToCoreTensorVal invStdVal))
  let st8 := st7.stepSingle _ _ hRsqrtNdOnnx (fun _ => hRsqrtNdCore)
  -- Step 7: norm = mul diff invStd
  have hEnv8Diff : env8 (nv2 + 1) = some (liftFp16Tensor (liftOnnxToCoreTensorVal diffVal)) := by
    simp [env8, env7, env6, env5, env4, Env.set,
      beq_false_of_ne (by omega : nv2 + 1 ≠ nv2 + 5),
      beq_false_of_ne (by omega : nv2 + 1 ≠ nv2 + 4),
      beq_false_of_ne (by omega : nv2 + 1 ≠ nv2 + 3),
      beq_false_of_ne (by omega : nv2 + 1 ≠ nv2 + 2)]
  have hEnv8InvStd : env8 (nv2 + 5) = some (liftFp16Tensor (liftOnnxToCoreTensorVal invStdVal)) := by
    simp [env8, Env.set]
  obtain ⟨normVal, hEvalNorm, hNormSh, _, hNormNd⟩ :=
    evalOnnxCoreBinaryTensor_step_reduced (nodeName := s!"{baseName}_norm") (outVid := nv2 + 6)
      (Or.inr (Or.inr rfl)) hBcastRed hValX hRedCoreEq hRedShapeCase hRed2DCase hBinChk
      hDiffSh hInvStdSh hEnv8Diff hEnv8InvStd
  let env9 := Env.set env8 (nv2 + 6) (liftFp16Tensor (liftOnnxToCoreTensorVal normVal))
  let st9 := st8.stepNoLut _ _ (fun _ h => by cases h) hNormNd
  -- Step 8: scaled = mul norm scale
  have hScaleUseLt2 : scaleUseVid < nv2 := Nat.lt_of_lt_of_le hScaleUseLt hNvSLe2
  have hEnv9Norm : env9 (nv2 + 6) = some (liftFp16Tensor (liftOnnxToCoreTensorVal normVal)) := by
    simp [env9, Env.set]
  have hEnv9Scale : env9 scaleUseVid = some (liftFp16Tensor scaleCoreVal) := by
    simp only [env9, env8, env7, env6, env5, env4, env3, Env.set,
      beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hScaleUseLt2 (Nat.le_add_right nv2 6))),
      beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hScaleUseLt2 (Nat.le_add_right nv2 5))),
      beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hScaleUseLt2 (Nat.le_add_right nv2 4))),
      beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hScaleUseLt2 (Nat.le_add_right nv2 3))),
      beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hScaleUseLt2 (Nat.le_add_right nv2 2))),
      beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hScaleUseLt2 (Nat.le_add_right nv2 1))),
      beq_false_of_ne (Nat.ne_of_lt hScaleUseLt2)]
    exact hEnv2Scale
  let scaleNodeName := if biasUseVid?.isNone then baseName else s!"{baseName}_scale"
  obtain ⟨scaledVal, hEvalScale, hScaledSh, hScaledNN, hScaleNd⟩ :=
    hScaleBin .mul (Or.inr (Or.inr rfl)) scaleNodeName (nv2 + 6) (nv2 + 7) env9 normVal
      hScaleBcast hNormSh hEnv9Norm hEnv9Scale
  rcases hBiasCases with ⟨hBN, hBValNone, hBUseNone⟩ |
      ⟨bName, bOnnx, bUseVid, bCoreVal, hBN, hBOnnx, hBValSome, hBUseSome, _, hBUseLt, hEnv2B, hBiasBin⟩
  · simp only [hBUseNone] at hStep
    cases hStep
    dsimp only [biasName?] at hBN
    have hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
        .ok (((nd.outputs[0]!, scaledVal) :: envOnnx), int64Inits, deqEnv) := by
      unfold evalOnnxNode
      simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ, hDisjD, hOp]
      unfold evalOnnxLayerNorm
      simp only [hOpset, hArity, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure,
        hAttrs, hEpsValid, hEpsFin, hOutNe, hNotDupOnnx, hXOnnx, hScaleOnnx, hBN,
        hXSh, hAxBounds, hScaleSh, hScaleValid, Bool.not_true, hCoreAxNe,
        hEvalMean, hEvalSub, hEvalSq, hEvalVar, epsBits, hEvalEps, hEvalRsqrt, hEvalNorm, hEvalScale]
    simpa [List.append_assoc, scaleNodeName, baseName, hBUseNone] using
      st9.finishSingle hRel hScaledSh (validateCoreLutShape_dimsSome hValX) hNotDupOnnx hEvalNd _ hScaleNd
        (fun _ => by rw [evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)]; exact hScaleNd)
        (fun _ => hScaledNN)
  · simp only [hBUseSome] at hStep
    cases hStep
    dsimp only [biasName?] at hBN
    let env10 := Env.set env9 (nv2 + 7) (liftFp16Tensor (liftOnnxToCoreTensorVal scaledVal))
    let st10 := st9.stepNoLut _ _ (fun _ h => by cases h) hScaleNd
    have hEnv10Scaled : env10 (nv2 + 7) =
        some (liftFp16Tensor (liftOnnxToCoreTensorVal scaledVal)) := by simp [env10, Env.set]
    have hEnv10Bias : env10 bUseVid = some (liftFp16Tensor bCoreVal) := by
      simp only [env10, env9, env8, env7, env6, env5, env4, env3, Env.set,
        beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hBUseLt (Nat.le_add_right nv2 7))),
        beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hBUseLt (Nat.le_add_right nv2 6))),
        beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hBUseLt (Nat.le_add_right nv2 5))),
        beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hBUseLt (Nat.le_add_right nv2 4))),
        beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hBUseLt (Nat.le_add_right nv2 3))),
        beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hBUseLt (Nat.le_add_right nv2 2))),
        beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hBUseLt (Nat.le_add_right nv2 1))),
        beq_false_of_ne (Nat.ne_of_lt hBUseLt)]
      exact hEnv2B
    obtain ⟨yOnnx, hEvalBias, hYSh, hYNN, hBiasNd⟩ :=
      hBiasBin baseName (nv2 + 7) (nv2 + 8) env10 scaledVal hScaledSh hEnv10Scaled hEnv10Bias
    have hBValid := hBiasValidOk bOnnx hBValSome
    dsimp only [ax] at hBValid
    have hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
        .ok (((nd.outputs[0]!, yOnnx) :: envOnnx), int64Inits, deqEnv) := by
      unfold evalOnnxNode
      simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ, hDisjD, hOp]
      unfold evalOnnxLayerNorm
      simp only [hOpset, hArity, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure,
        hAttrs, hEpsValid, hEpsFin, hOutNe, hNotDupOnnx, hXOnnx, hScaleOnnx, hBN, hBOnnx,
        hXSh, hAxBounds, hScaleSh, hScaleValid, hBValid, Bool.not_true, hCoreAxNe,
        hEvalMean, hEvalSub, hEvalSq, hEvalVar, epsBits, hEvalEps, hEvalRsqrt, hEvalNorm, hEvalScale,
        hEvalBias]
    simpa [List.append_assoc, scaleNodeName, baseName, hBUseSome] using
      st10.finishSingle hRel hYSh (validateCoreLutShape_dimsSome hValX) hNotDupOnnx hEvalNd _ hBiasNd
        (fun _ => by rw [evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)]; exact hBiasNd)
        (fun _ => hYNN)

/-- Simulation for ONNX `Neg` (opset ≥ 6, 1 input, 1 output, 0 attributes) lowered to a single
    CoreIR `.elemUnary .neg` node across 4D, 3D, 2D `[1, C]`, and lifted 2D `[M, K]`. -/
theorem lowerNeg_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode}
    {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Neg")
    (hStep : lowerNeg opset nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds deqEnv envOnnx envCore := by
  unfold lowerNeg at hStep
  obtain ⟨hOpset, hStep⟩ := except_ite_prop_throw_ok hStep
  obtain ⟨hArity, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨hAttrs, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨⟨⟩, hFresh, hStep⟩ := except_bind_ok hStep
  obtain ⟨⟨inVid, inShape⟩, hInAct, hStep⟩ := except_bind_ok hStep
  obtain ⟨coreSh, hVal, hStep⟩ := except_bind_ok hStep
  cases hStep
  obtain ⟨hOutNe, hNotDup⟩ := checkOutFresh_ok hFresh
  have hLu := lookupActivation_ok hInAct
  obtain ⟨_, xOnnx, hXOnnx, hXCore, hXSh, _⟩ := hRel.2.1 nd.inputs[0]! inVid inShape false hLu
  simp only [Bool.false_eq_true, ↓reduceIte] at hXCore
  have hNotDupOnnx : (onnxValEnvLookup envOnnx nd.outputs[0]!).isSome = false := by
    rw [← hRel.1]; exact hNotDup
  let nodeName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
  obtain ⟨yOnnx, hEvalNeg, hYSh, hNegNd⟩ :=
    evalOnnxCoreUnaryTensor_step (uop := .neg) (nodeName := nodeName) (outVid := nextVid)
      (dagOp := .peChain none none (some Float16.f16NegOne)) rfl hVal hXSh hXCore
  have hYNN : ∀ idx, isF16NaN (yOnnx.data idx) = false :=
    evalOnnxCoreUnaryTensor_nonNaN (dagOp := .peChain none none (some Float16.f16NegOne)) rfl rfl hEvalNeg
  have hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
      .ok (((nd.outputs[0]!, yOnnx) :: envOnnx), int64Inits, deqEnv) := by
    unfold evalOnnxNode
    simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ, hDisjD, hOp]
    unfold evalOnnxNeg
    simp only [hOpset, hArity, hAttrs, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
      pure, Except.pure, hOutNe, hNotDupOnnx, hXOnnx, hEvalNeg]
  let st0 := CoreMacroState.init hRel
  simpa [nodeName] using
    st0.finishSingle hRel hYSh (validateCoreLutShape_dimsSome hVal) hNotDupOnnx hEvalNd _ hNegNd
      (fun _ => by rw [evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)]; exact hNegNd)
      (fun _ => hYNN)

/-- Simulation for ONNX `RMSNormalization` (opset ≥ 23, 2 inputs `[X, Scale]`, 1 output `[Y]`,
    `axis`, `epsilon`, `stash_type = 1`) lowered to the exact 6-node CoreIR composition
    `square → reduce .mean → scalarAdd epsBits → lut (.rsqrt 0.0) → mul x → mul scale`. -/
theorem lowerRmsNorm_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode}
    {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok ())
    (hOp : nd.opType = "RMSNormalization")
    (hStep : lowerRmsNorm opset inits nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds deqEnv envOnnx envCore := by
  unfold lowerRmsNorm at hStep
  obtain ⟨hOpset, hStep⟩ := except_ite_prop_throw_ok hStep
  obtain ⟨hArity, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨attrs, hAttrs, hStep⟩ := except_bind_ok hStep
  obtain ⟨hEpsValid, hStep⟩ := except_ite_throw_ok hStep
  let epsBits := Float16.floatToF16CanonicalZero attrs.epsilon
  obtain ⟨hEpsFin, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨⟨⟩, hFresh, hStep⟩ := except_bind_ok hStep
  obtain ⟨⟨xVid, xShape⟩, hXIn, hStep⟩ := except_bind_ok hStep
  obtain ⟨⟨scaleVid, scaleShape, scaleIsConst⟩, hScaleIn, hStep⟩ := except_bind_ok hStep
  obtain ⟨hAxBounds, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨hScaleValidF, hStep⟩ := except_ite_throw_ok hStep
  let ax := (if attrs.axis < 0 then attrs.axis + (xShape.length : Int) else attrs.axis).toNat
  have hScaleValid : validOnnxLayerNormParamShape xShape scaleShape ax = true := by
    revert hScaleValidF; cases validOnnxLayerNormParamShape xShape scaleShape ax <;> decide
  obtain ⟨hCoreAxNe, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨coreSh, hValX, hStep⟩ := except_bind_ok hStep
  obtain ⟨⟨redOnnxSh, redCoreSh, emitAxes⟩, hResMean, hStep⟩ := except_bind_ok hStep
  obtain ⟨redLutSh, hValRed, hStep⟩ := except_bind_ok hStep
  obtain ⟨⟨⟩, hRsqrtLut, hStep⟩ := except_bind_ok hStep
  obtain ⟨⟨⟩, hBinChk, hStep⟩ := except_bind_ok hStep
  let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
  obtain ⟨⟨nvS, scaleUseVid, scaleUseSh, scalePrepNds⟩, hScalePrep, hStep⟩ := except_bind_ok hStep
  cases hStep
  obtain ⟨hOutNe, hNotDup⟩ := checkOutFresh_ok hFresh
  have hXLu := lookupActivation_ok hXIn
  obtain ⟨hXLt, xOnnx, hXOnnx, hXCore, hXSh, _⟩ := hRel.2.1 nd.inputs[0]! xVid xShape false hXLu
  simp only [Bool.false_eq_true, ↓reduceIte] at hXCore
  have hScaleLu := lookupAnyTensor_ok hScaleIn
  obtain ⟨hScaleLt, scaleOnnx, hScaleOnnx, hScaleCore, hScaleSh, _⟩ :=
    hRel.2.1 nd.inputs[1]! scaleVid scaleShape scaleIsConst hScaleLu
  have hNotDupOnnx : (onnxValEnvLookup envOnnx nd.outputs[0]!).isSome = false := by
    rw [← hRel.1]; exact hNotDup
  have hPosX := validateCoreLutShape_all_pos hValX
  obtain ⟨hBcastRed, hRedCoreEq, hRedShapeCase, hRed2DCase⟩ :=
    resolveCoreReduceStep_props hResMean hPosX
  have hRedLutEq : redLutSh = redCoreSh := by
    rw [validateCoreLutShape_coreShape hValRed, hRedCoreEq]
  have hScaleBcast := onnxBroadcastShape?_of_validLayerNormParam hPosX hScaleValid
  -- Prepare Scale (advances CoreMacroState from `nextVid` to `nvS`)
  let st0 := CoreMacroState.init hRel
  obtain ⟨envS, scaleCoreVal, stS, _, _, hScaleUseLt, hEnvSScale, _, hScaleBin⟩ :=
    prepareLayerNormParam_sim st0 hScalePrep hValX hScaleLt hScaleOnnx hScaleCore hScaleSh hInit
  -- Step 1: sq = elemUnary .square x
  have hEnvSX : envS xVid = some (liftFp16Tensor (liftOnnxToCoreTensorVal xOnnx)) := by
    rw [stS.hFrameLow xVid hXLt]; exact hXCore
  obtain ⟨sqVal, hEvalSq, hSqSh, hSqNd⟩ :=
    evalOnnxCoreUnaryTensor_step (uop := .square) (nodeName := s!"{baseName}_sq") (outVid := nvS)
      (dagOp := .peSquare) rfl hValX hXSh hEnvSX
  let env1 := Env.set envS nvS (liftFp16Tensor (liftOnnxToCoreTensorVal sqVal))
  let st1 := stS.stepNoLut _ _ (fun _ h => by cases h) hSqNd
  -- Step 2: meanSq = reduce .mean sq
  have hEnv1Sq : env1 nvS = some (liftFp16Tensor (liftOnnxToCoreTensorVal sqVal)) := by
    simp [env1, Env.set]
  obtain ⟨meanSqVal, hEvalMeanSq, hMeanSqSh, _, hMeanSqNd⟩ :=
    evalOnnxCoreReduceTensor_step (nodeName := s!"{baseName}_mean_sq") (outVid := nvS + 1)
      (Or.inl rfl) hResMean hSqSh hEnv1Sq
  let env2 := Env.set env1 (nvS + 1) (liftFp16Tensor (liftOnnxToCoreTensorVal meanSqVal))
  let st2 := st1.stepNoLut _ _ (fun _ h => by cases h) hMeanSqNd
  -- Step 3: meanSqEps = elemUnary (.scalarAdd epsBits) meanSq
  have hEnv2MeanSq : env2 (nvS + 1) = some (liftFp16Tensor (liftOnnxToCoreTensorVal meanSqVal)) := by
    simp [env2, Env.set]
  obtain ⟨meanSqEpsVal, hEvalEps, hMeanSqEpsSh, hEpsNd⟩ :=
    evalOnnxCoreUnaryTensor_step (uop := .scalarAdd epsBits) (nodeName := s!"{baseName}_eps") (outVid := nvS + 2)
      (dagOp := .peChain none (some epsBits) none) rfl (hRedLutEq ▸ hValRed) hMeanSqSh hEnv2MeanSq
  let env3 := Env.set env2 (nvS + 2) (liftFp16Tensor (liftOnnxToCoreTensorVal meanSqEpsVal))
  let st3 := st2.stepNoLut _ _ (fun _ h => by cases h) hEpsNd
  -- Step 4: invRms = lut (.lut (.rsqrt 0.0)) meanSqEps
  have hEnv3Eps : env3 (nvS + 2) = some (liftFp16Tensor (liftOnnxToCoreTensorVal meanSqEpsVal)) := by
    simp [env3, Env.set]
  obtain ⟨invRmsVal, hEvalRsqrt, hInvRmsSh, _, hRsqrtNdOnnx, hRsqrtNdCore⟩ :=
    evalOnnxCoreLutTensor_step (nodeName := s!"{baseName}_rsqrt") (outVid := nvS + 3)
      (hRedLutEq ▸ hValRed) hRsqrtLut hMeanSqEpsSh hEnv3Eps
  let env4 := Env.set env3 (nvS + 3) (liftFp16Tensor (liftOnnxToCoreTensorVal invRmsVal))
  let st4 := st3.stepSingle _ _ hRsqrtNdOnnx (fun _ => hRsqrtNdCore)
  -- Step 5: norm = mul x invRms
  have hEnv4X : env4 xVid = some (liftFp16Tensor (liftOnnxToCoreTensorVal xOnnx)) := by
    dsimp only [env4, env3, env2, env1]
    rw [st4.hFrameLow xVid hXLt]; exact hXCore
  have hEnv4InvRms : env4 (nvS + 3) = some (liftFp16Tensor (liftOnnxToCoreTensorVal invRmsVal)) := by
    simp [env4, Env.set]
  obtain ⟨normVal, hEvalNorm, hNormSh, _, hNormNd⟩ :=
    evalOnnxCoreBinaryTensor_step_reduced (nodeName := s!"{baseName}_norm") (outVid := nvS + 4)
      (Or.inr (Or.inr rfl)) hBcastRed hValX hRedCoreEq hRedShapeCase hRed2DCase hBinChk
      hXSh hInvRmsSh hEnv4X hEnv4InvRms
  let env5 := Env.set env4 (nvS + 4) (liftFp16Tensor (liftOnnxToCoreTensorVal normVal))
  let st5 := st4.stepNoLut _ _ (fun _ h => by cases h) hNormNd
  -- Step 6: y = mul norm scale
  have hEnv5Norm : env5 (nvS + 4) = some (liftFp16Tensor (liftOnnxToCoreTensorVal normVal)) := by
    simp [env5, Env.set]
  have hEnv5Scale : env5 scaleUseVid = some (liftFp16Tensor scaleCoreVal) := by
    simp only [env5, env4, env3, env2, env1, Env.set,
      beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hScaleUseLt (Nat.le_add_right nvS 4))),
      beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hScaleUseLt (Nat.le_add_right nvS 3))),
      beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hScaleUseLt (Nat.le_add_right nvS 2))),
      beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hScaleUseLt (Nat.le_add_right nvS 1))),
      beq_false_of_ne (Nat.ne_of_lt hScaleUseLt)]
    exact hEnvSScale
  obtain ⟨yVal, hEvalScale, hYSh, hYNN, hScaleNd⟩ :=
    hScaleBin .mul (Or.inr (Or.inr rfl)) baseName (nvS + 4) (nvS + 5) env5 normVal
      hScaleBcast hNormSh hEnv5Norm hEnv5Scale
  have hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
      .ok (((nd.outputs[0]!, yVal) :: envOnnx), int64Inits, deqEnv) := by
    unfold evalOnnxNode
    simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ, hDisjD, hOp]
    unfold evalOnnxRmsNorm
    simp only [hOpset, hArity, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure,
      hAttrs, hEpsValid, hEpsFin, hOutNe, hNotDupOnnx, hXOnnx, hScaleOnnx,
      hXSh, hAxBounds, hScaleSh, hScaleValidF, hCoreAxNe,
      hEvalSq, hEvalMeanSq, epsBits, hEvalEps, hEvalRsqrt, hEvalNorm, hEvalScale]
  simpa [List.append_assoc, baseName] using
    st5.finishSingle hRel hYSh (validateCoreLutShape_dimsSome hValX) hNotDupOnnx hEvalNd _ hScaleNd
      (fun _ => by rw [evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)]; exact hScaleNd)
      (fun _ => hYNN)

-- ============================================================================
-- 8. GroupNormalization (opset ≥ 21)
-- ============================================================================

private theorem validateTensorDims_of_bounds {c h w : Nat} (label : String)
    (hc : 0 < c ∧ c ≤ 65535) (hh : 0 < h ∧ h ≤ 65535) (hw : 0 < w ∧ w ≤ 65535) :
    validateTensorDims { c := c, h := h, w := w } label = .ok () := by
  unfold validateTensorDims
  have h1 : (c == 0 || c > 65535) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
  have h2 : (h == 0 || h > 65535) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
  have h3 : (w == 0 || w > 65535) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
  simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]

private theorem validateCoreLutShape_4d {c h w : Nat} (opName : String)
    (hc : 0 < c ∧ c ≤ 65535) (hh : 0 < h ∧ h ≤ 65535) (hw : 0 < w ∧ w ≤ 65535) :
    validateCoreLutShape opName [1, c, h, w] = .ok [1, c, h, w] := by
  unfold validateCoreLutShape
  have hLog : logicalToDims? [1, c, h, w] = some { c := c, h := h, w := w } := by
    unfold logicalToDims?; simp [hc.1, hh.1, hw.1]
  rw [hLog]
  simp only [bind, Except.bind, pure, Except.pure, validateTensorDims_of_bounds opName hc hh hw]

private theorem resolveCoreReduceStep_gn_all {c h w : Nat}
    (hc : 0 < c ∧ c ≤ 65535) (hh : 0 < h ∧ h ≤ 65535) (hw : 0 < w ∧ w ≤ 65535) :
    resolveCoreReduceStep "GroupNormalization" .mean [1, c, h, w] #[1, 2, 3] =
      .ok ([1, 1, 1, 1], [1, 1, 1, 1], #[1, 2, 3]) := by
  unfold resolveCoreReduceStep
  have hRed : onnxReduceKeepDimsShape [1, c, h, w] #[1, 2, 3] = [1, 1, 1, 1] := by
    unfold onnxReduceKeepDimsShape; rfl
  have hLogIn : logicalToDims? [1, c, h, w] = some { c := c, h := h, w := w } := by
    unfold logicalToDims?; simp [hc.1, hh.1, hw.1]
  have hLogOut : logicalToDims? [1, 1, 1, 1] = some { c := 1, h := 1, w := 1 } := by
    unfold logicalToDims?; simp
  have hParse : parseCoreReduceAxesLogical? 4 #[1, 2, 3] = some (true, true, true) := by decide
  rw [hRed, hLogIn]
  simp only [bind, Except.bind, pure, Except.pure,
    validateTensorDims_of_bounds "GroupNormalization" hc hh hw, hLogOut,
    List.length_cons, List.length_nil, hParse, expectedReduceLogicalShape?,
    bne_self_eq_false, Bool.or_false, Bool.true_or, ↓reduceIte,
    Bool.false_eq_true]

private theorem resolveCoreReduceStep_gn_hw {c h w : Nat}
    (hc : 0 < c ∧ c ≤ 65535) (hh : 0 < h ∧ h ≤ 65535) (hw : 0 < w ∧ w ≤ 65535) :
    resolveCoreReduceStep "GroupNormalization" .mean [1, c, h, w] #[2, 3] =
      .ok ([1, c, 1, 1], [1, c, 1, 1], #[2, 3]) := by
  unfold resolveCoreReduceStep
  have hRed : onnxReduceKeepDimsShape [1, c, h, w] #[2, 3] = [1, c, 1, 1] := by
    unfold onnxReduceKeepDimsShape; rfl
  have hLogIn : logicalToDims? [1, c, h, w] = some { c := c, h := h, w := w } := by
    unfold logicalToDims?; simp [hc.1, hh.1, hw.1]
  have hLogOut : logicalToDims? [1, c, 1, 1] = some { c := c, h := 1, w := 1 } := by
    unfold logicalToDims?; simp [hc.1]
  have hParse : parseCoreReduceAxesLogical? 4 #[2, 3] = some (false, true, true) := by decide
  rw [hRed, hLogIn]
  simp only [bind, Except.bind, pure, Except.pure,
    validateTensorDims_of_bounds "GroupNormalization" hc hh hw, hLogOut,
    List.length_cons, List.length_nil, hParse, expectedReduceLogicalShape?,
    bne_self_eq_false, Bool.or_false, Bool.true_or, ↓reduceIte,
    Bool.false_eq_true]

private theorem checkCoreBinaryBroadcast_4d_red {opName : String} {wc wh ww rc : Nat}
    (hc : 0 < wc) (hh : 0 < wh) (hw : 0 < ww) (hrc : rc = 1 ∨ rc = wc) :
    checkCoreBinaryBroadcast opName [1, wc, wh, ww] [1, rc, 1, 1] [1, wc, wh, ww] = .ok () := by
  unfold checkCoreBinaryBroadcast
  have hrcPos : 0 < rc := by rcases hrc with rfl | rfl <;> omega
  have hOut : logicalToDims? [1, wc, wh, ww] = some { c := wc, h := wh, w := ww } := by
    unfold logicalToDims?; simp [hc, hh, hw]
  have hL : alignToLogical? [1, wc, wh, ww] [1, wc, wh, ww] = some { c := wc, h := wh, w := ww } := by
    unfold alignToLogical?; simp; omega
  have hR : alignToLogical? [1, rc, 1, 1] [1, wc, wh, ww] = some { c := rc, h := 1, w := 1 } := by
    unfold alignToLogical?; simp; rcases hrc with rfl | rfl <;> omega
  have hBc : bcastCompatible { c := wc, h := wh, w := ww } { c := rc, h := 1, w := 1 }
      { c := wc, h := wh, w := ww } = true := by
    unfold bcastCompatible
    rcases hrc with rfl | rfl <;> simp <;> omega
  simp [hOut, hL, hR, hBc, pure, Except.pure]

private theorem checkCoreBinaryBroadcast_3d_param {opName : String} {c t : Nat} (hc : 0 < c) (ht : 0 < t) :
    checkCoreBinaryBroadcast opName [1, c, t] [1, c, 1] [1, c, t] = .ok () := by
  unfold checkCoreBinaryBroadcast
  have hOut : logicalToDims? [1, c, t] = some { c := c, h := 1, w := t } := by
    unfold logicalToDims?; simp [hc, ht]
  have hL : alignToLogical? [1, c, t] [1, c, t] = some { c := c, h := 1, w := t } := by
    unfold alignToLogical?; simp; omega
  have hR : alignToLogical? [1, c, 1] [1, c, t] = some { c := c, h := 1, w := 1 } := by
    unfold alignToLogical?; simp; omega
  have hBc : bcastCompatible { c := c, h := 1, w := t } { c := c, h := 1, w := 1 }
      { c := c, h := 1, w := t } = true := by
    unfold bcastCompatible; simp; omega
  simp [hOut, hL, hR, hBc, pure, Except.pure]

private theorem onnxBroadcastShape?_4d_red {wc wh ww rc : Nat}
    (hc : 0 < wc) (hh : 0 < wh) (hw : 0 < ww) (hrc : rc = 1 ∨ rc = wc) :
    onnxBroadcastShape? [1, wc, wh, ww] [1, rc, 1, 1] = some [1, wc, wh, ww] := by
  unfold onnxBroadcastShape?
  rcases hrc with rfl | rfl
  · simp [onnxBroadcastShapeAux, show wc ≠ 0 by omega, show wh ≠ 0 by omega, show ww ≠ 0 by omega]
    by_cases h1 : wc = 1 <;> by_cases h2 : wh = 1 <;> by_cases h3 : ww = 1 <;> simp [h1, h2, h3]
  · simp [onnxBroadcastShapeAux, show rc ≠ 0 by omega, show wh ≠ 0 by omega, show ww ≠ 0 by omega]
    by_cases h2 : wh = 1 <;> by_cases h3 : ww = 1 <;> simp [h2, h3]

private theorem onnxBroadcastShape?_3d_param {c t : Nat} (hc : 0 < c) (ht : 0 < t) :
    onnxBroadcastShape? [1, c, t] [1, c, 1] = some [1, c, t] := by
  unfold onnxBroadcastShape?
  simp [onnxBroadcastShapeAux, show c ≠ 0 by omega, show t ≠ 0 by omega]
  by_cases h2 : t = 1 <;> simp [h2]

private theorem evalOnnxCoreBinaryTensor_4d_or_3d_step
    {opName : String} {bop : ElemBinaryOp} (hBop : bop = .add ∨ bop = .sub ∨ bop = .mul)
    {nodeName : String} {lhsVid rhsVid outVid : ValueId}
    {envCur : Env CoreQuantScalar} {xVal pVal : TensorVal UInt16}
    {outSh pSh : List Nat}
    (hBcast : onnxBroadcastShape? outSh pSh = some outSh)
    (hChk : checkCoreBinaryBroadcast opName outSh pSh outSh = .ok ())
    (hXSh : xVal.shape = outSh) (hPSh : pVal.shape = pSh)
    (hEnvL : envCur lhsVid = some (liftFp16Tensor xVal))
    (hEnvR : envCur rhsVid = some (liftFp16Tensor pVal)) :
    ∃ yVal : TensorVal UInt16,
      evalOnnxCoreBinaryTensor opName bop xVal pVal = .ok yVal ∧
      yVal.shape = outSh ∧
      (∀ idx, isF16NaN (yVal.data idx) = false) ∧
      let binNd : IRNode CoreOp := {
        name := nodeName
        op := .elemBinary bop
        inputs := #[lhsVid, rhsVid]
        outputs := #[(outVid, { shape := outSh.toArray, dtype := .fp16 })]
      }
      evalNode onnxCoreQuantSem envCur binNd = some (Env.set envCur outVid (liftFp16Tensor yVal)) := by
  have hChk' : checkCoreBinaryBroadcast opName xVal.shape pVal.shape outSh = .ok () := by
    rw [hXSh, hPSh]; exact hChk
  obtain ⟨yVal, hEv, hYSh, hYNN⟩ :=
    evalCoreBinaryVal_of_check hBop hChk'
  refine ⟨yVal, ?_, hYSh, hYNN, ?_⟩
  · unfold evalOnnxCoreBinaryTensor
    rw [hXSh, hPSh, hBcast]
    simp only [pure, Except.pure, hEv]
  · exact evalSingleOutputNode_sem onnxCoreQuantSem envCur _ [liftFp16Tensor xVal, liftFp16Tensor pVal]
      outVid _ yVal rfl
      (by simp [lookupAll, hEnvL, hEnvR])
      (by simp [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
            coreFp16QuantEvalCompute, unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor,
            coreFp16EvalCompute, hEv])
      (by simpa using hYSh)

private theorem emitGroupNormCore7_sim
    {baseNextVid curNextVid : Nat}
    {mp : OnnxLowerMap} {emitted : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore envCur : Env CoreQuantScalar}
    {baseName : String} {inVid : ValueId}
    {wc wh ww rc : Nat} {axes : Array Nat} {epsBits : UInt16}
    {xWork : TensorVal UInt16}
    (st : CoreMacroState baseNextVid mp envOnnx envCore curNextVid envCur emitted)
    (hc : 0 < wc ∧ wc ≤ 65535) (hh : 0 < wh ∧ wh ≤ 65535) (hw : 0 < ww ∧ ww ≤ 65535)
    (hAxesCase : (rc = 1 ∧ axes = #[1, 2, 3]) ∨ (rc = wc ∧ axes = #[2, 3]))
    (hRsqrtLut : checkUnshiftedGeneralLut "GroupNormalization" (.rsqrt 0.0) = .ok ())
    (hInLt : inVid < curNextVid)
    (hInEnv : envCur inVid = some (liftFp16Tensor xWork))
    (hXSh : xWork.shape = [1, wc, wh, ww]) :
    let res := emitGroupNormCore7 baseName inVid [1, wc, wh, ww] [1, rc, 1, 1] axes epsBits curNextVid
    ∃ (muVal diffVal sqVal varVal varEpsVal invStdVal normVal : TensorVal UInt16)
      (envOut : Env CoreQuantScalar),
      evalOnnxCoreReduceTensor "GroupNormalization" .mean axes 0 xWork = .ok muVal ∧
      evalOnnxCoreBinaryTensor "GroupNormalization" .sub xWork muVal = .ok diffVal ∧
      evalOnnxCoreUnaryTensor "GroupNormalization" .square diffVal = .ok sqVal ∧
      evalOnnxCoreReduceTensor "GroupNormalization" .mean axes 0 sqVal = .ok varVal ∧
      evalOnnxCoreUnaryTensor "GroupNormalization" (.scalarAdd epsBits) varVal = .ok varEpsVal ∧
      evalOnnxCoreLutTensor "GroupNormalization" (.lut (.rsqrt 0.0)) varEpsVal = .ok invStdVal ∧
      evalOnnxCoreBinaryTensor "GroupNormalization" .mul diffVal invStdVal = .ok normVal ∧
      normVal.shape = [1, wc, wh, ww] ∧
      res.1 = curNextVid + 7 ∧
      res.2.1 = curNextVid + 6 ∧
      envOut (curNextVid + 6) = some (liftFp16Tensor normVal) ∧
      CoreMacroState baseNextVid mp envOnnx envCore (curNextVid + 7) envOut (emitted ++ res.2.2) := by
  dsimp only [emitGroupNormCore7]
  have hrcBounds : 0 < rc ∧ rc ≤ 65535 := by
    rcases hAxesCase with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact ⟨by decide, by decide⟩
    · exact hc
  have hrcDisj : rc = 1 ∨ rc = wc := by
    rcases hAxesCase with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact Or.inl h1
    · exact Or.inr h2
  have hValWork : validateCoreLutShape "GroupNormalization" [1, wc, wh, ww] = .ok [1, wc, wh, ww] :=
    validateCoreLutShape_4d "GroupNormalization" hc hh hw
  have hValRed : validateCoreLutShape "GroupNormalization" [1, rc, 1, 1] = .ok [1, rc, 1, 1] :=
    validateCoreLutShape_4d "GroupNormalization" hrcBounds ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
  have hResRed : resolveCoreReduceStep "GroupNormalization" .mean [1, wc, wh, ww] axes =
      .ok ([1, rc, 1, 1], [1, rc, 1, 1], axes) := by
    rcases hAxesCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact resolveCoreReduceStep_gn_all hc hh hw
    · exact resolveCoreReduceStep_gn_hw hc hh hw
  have hBcastRed : onnxBroadcastShape? [1, wc, wh, ww] [1, rc, 1, 1] = some [1, wc, wh, ww] :=
    onnxBroadcastShape?_4d_red hc.1 hh.1 hw.1 hrcDisj
  have hBinChk : checkCoreBinaryBroadcast "GroupNormalization" [1, wc, wh, ww] [1, rc, 1, 1] [1, wc, wh, ww] = .ok () :=
    checkCoreBinaryBroadcast_4d_red hc.1 hh.1 hw.1 hrcDisj
  have hLiftX : liftOnnxToCoreTensorVal xWork = xWork :=
    liftOnnxToCoreTensorVal_eq_self xWork (by rw [hXSh]; rfl)
  -- Step 1: mean
  obtain ⟨muVal, hEvalMean, hMuSh, _, hMeanNd⟩ :=
    evalOnnxCoreReduceTensor_step (nodeName := s!"{baseName}_mean") (outVid := curNextVid)
      (Or.inl rfl) hResRed hXSh (by rw [hLiftX]; exact hInEnv)
  have hLiftMu : liftOnnxToCoreTensorVal muVal = muVal :=
    liftOnnxToCoreTensorVal_eq_self muVal (by rw [hMuSh]; rfl)
  rw [hLiftMu] at hMeanNd
  let env1 := Env.set envCur curNextVid (liftFp16Tensor muVal)
  let st1 := st.stepNoLut _ _ (fun _ h => by cases h) hMeanNd
  -- Step 2: diff = sub xWork muVal
  have hEnv1X : env1 inVid = some (liftFp16Tensor xWork) := by
    simp [env1, Env.set, beq_false_of_ne (Nat.ne_of_lt hInLt), hInEnv]
  have hEnv1Mu : env1 curNextVid = some (liftFp16Tensor muVal) := by simp [env1, Env.set]
  obtain ⟨diffVal, hEvalSub, hDiffSh, _, hSubNd⟩ :=
    evalOnnxCoreBinaryTensor_4d_or_3d_step (Or.inr (Or.inl rfl)) (nodeName := s!"{baseName}_sub")
      (outVid := curNextVid + 1) hBcastRed hBinChk hXSh hMuSh hEnv1X hEnv1Mu
  let env2 := Env.set env1 (curNextVid + 1) (liftFp16Tensor diffVal)
  let st2 := st1.stepNoLut _ _ (fun _ h => by cases h) hSubNd
  -- Step 3: sq = square diffVal
  have hLiftDiff : liftOnnxToCoreTensorVal diffVal = diffVal :=
    liftOnnxToCoreTensorVal_eq_self diffVal (by rw [hDiffSh]; rfl)
  have hEnv2Diff : env2 (curNextVid + 1) = some (liftFp16Tensor (liftOnnxToCoreTensorVal diffVal)) := by
    rw [hLiftDiff]; simp [env2, Env.set]
  obtain ⟨sqVal, hEvalSq, hSqSh, hSqNd⟩ :=
    evalOnnxCoreUnaryTensor_step (uop := .square) (nodeName := s!"{baseName}_sq") (outVid := curNextVid + 2)
      (dagOp := .peSquare) rfl hValWork hDiffSh hEnv2Diff
  have hLiftSq : liftOnnxToCoreTensorVal sqVal = sqVal :=
    liftOnnxToCoreTensorVal_eq_self sqVal (by rw [hSqSh]; rfl)
  rw [hLiftSq] at hSqNd
  let env3 := Env.set env2 (curNextVid + 2) (liftFp16Tensor sqVal)
  let st3 := st2.stepNoLut _ _ (fun _ h => by cases h) hSqNd
  -- Step 4: var = mean sqVal
  have hEnv3Sq : env3 (curNextVid + 2) = some (liftFp16Tensor (liftOnnxToCoreTensorVal sqVal)) := by
    rw [hLiftSq]; simp [env3, Env.set]
  obtain ⟨varVal, hEvalVar, hVarSh, _, hVarNd⟩ :=
    evalOnnxCoreReduceTensor_step (nodeName := s!"{baseName}_var") (outVid := curNextVid + 3)
      (Or.inl rfl) hResRed hSqSh hEnv3Sq
  have hLiftVar : liftOnnxToCoreTensorVal varVal = varVal :=
    liftOnnxToCoreTensorVal_eq_self varVal (by rw [hVarSh]; rfl)
  rw [hLiftVar] at hVarNd
  let env4 := Env.set env3 (curNextVid + 3) (liftFp16Tensor varVal)
  let st4 := st3.stepNoLut _ _ (fun _ h => by cases h) hVarNd
  -- Step 5: varEps = scalarAdd epsBits varVal
  have hEnv4Var : env4 (curNextVid + 3) = some (liftFp16Tensor (liftOnnxToCoreTensorVal varVal)) := by
    rw [hLiftVar]; simp [env4, Env.set]
  obtain ⟨varEpsVal, hEvalEps, hVarEpsSh, hEpsNd⟩ :=
    evalOnnxCoreUnaryTensor_step (uop := .scalarAdd epsBits) (nodeName := s!"{baseName}_eps") (outVid := curNextVid + 4)
      (dagOp := .peChain none (some epsBits) none) rfl hValRed hVarSh hEnv4Var
  have hLiftEps : liftOnnxToCoreTensorVal varEpsVal = varEpsVal :=
    liftOnnxToCoreTensorVal_eq_self varEpsVal (by rw [hVarEpsSh]; rfl)
  rw [hLiftEps] at hEpsNd
  let env5 := Env.set env4 (curNextVid + 4) (liftFp16Tensor varEpsVal)
  let st5 := st4.stepNoLut _ _ (fun _ h => by cases h) hEpsNd
  -- Step 6: invStd = rsqrt varEpsVal
  have hEnv5Eps : env5 (curNextVid + 4) = some (liftFp16Tensor (liftOnnxToCoreTensorVal varEpsVal)) := by
    rw [hLiftEps]; simp [env5, Env.set]
  obtain ⟨invStdVal, hEvalRsqrt, hInvStdSh, _, hRsqrtOnnx, hRsqrtCore⟩ :=
    evalOnnxCoreLutTensor_step (nodeName := s!"{baseName}_rsqrt") (outVid := curNextVid + 5)
      hValRed hRsqrtLut hVarEpsSh hEnv5Eps
  have hLiftInv : liftOnnxToCoreTensorVal invStdVal = invStdVal :=
    liftOnnxToCoreTensorVal_eq_self invStdVal (by rw [hInvStdSh]; rfl)
  rw [hLiftInv] at hRsqrtOnnx hRsqrtCore
  let env6 := Env.set env5 (curNextVid + 5) (liftFp16Tensor invStdVal)
  let st6 := st5.stepSingle _ _ hRsqrtOnnx (fun _ => hRsqrtCore)
  -- Step 7: norm = mul diffVal invStdVal
  have hEnv6Diff : env6 (curNextVid + 1) = some (liftFp16Tensor diffVal) := by
    simp [env6, env5, env4, env3, env2, Env.set,
      beq_false_of_ne (by omega : curNextVid + 1 ≠ curNextVid + 5),
      beq_false_of_ne (by omega : curNextVid + 1 ≠ curNextVid + 4),
      beq_false_of_ne (by omega : curNextVid + 1 ≠ curNextVid + 3),
      beq_false_of_ne (by omega : curNextVid + 1 ≠ curNextVid + 2)]
  have hEnv6Inv : env6 (curNextVid + 5) = some (liftFp16Tensor invStdVal) := by
    simp [env6, Env.set]
  obtain ⟨normVal, hEvalNorm, hNormSh, _, hNormNd⟩ :=
    evalOnnxCoreBinaryTensor_4d_or_3d_step (Or.inr (Or.inr rfl)) (nodeName := s!"{baseName}_norm")
      (outVid := curNextVid + 6) hBcastRed hBinChk hDiffSh hInvStdSh hEnv6Diff hEnv6Inv
  let env7 := Env.set env6 (curNextVid + 6) (liftFp16Tensor normVal)
  let st7 := st6.stepNoLut _ _ (fun _ h => by cases h) hNormNd
  refine ⟨muVal, diffVal, sqVal, varVal, varEpsVal, invStdVal, normVal, env7,
    hEvalMean, hEvalSub, hEvalSq, hEvalVar, hEvalEps, hEvalRsqrt, hEvalNorm,
    hNormSh, rfl, rfl, by simp [env7, Env.set], ?_⟩
  simpa [List.append_assoc] using st7

private theorem evalReshape_const_param {spec : OnnxInitSpec} {c : Nat} {paramSh : List Nat}
    (hSpecSh : spec.shape = [c]) (hc : 0 < c)
    (hParamCase : paramSh = [1, c, 1] ∨ paramSh = [1, c, 1, 1]) :
    let raw : TensorVal UInt16 := {
      shape := spec.shape
      data := fun idx => (f16BytesToWords spec.fp16Bytes).getD idx.val 0x0000
    }
    let reshaped : TensorVal UInt16 := {
      shape := paramSh
      data := fun idx => (f16BytesToWords spec.fp16Bytes).getD idx.val 0x0000
    }
    evalReshape paramSh.toArray raw = some reshaped ∧
    paramSh.all (· > 0) = true ∧
    spec.fp16Bytes.size = 2 * shapeProd paramSh := by
  intro raw reshaped
  have hProd : shapeProd paramSh = shapeProd raw.shape := by
    rcases hParamCase with rfl | rfl <;> simp [raw, hSpecSh, shapeProd, Nat.one_mul, Nat.mul_one]
  have hPos : paramSh.all (· > 0) = true := by
    rcases hParamCase with rfl | rfl <;> simp [hc]
  have hPosArr : paramSh.toArray.all (· > 0) = true := by
    rw [← Array.all_toList]; simpa using hPos
  have hSz : spec.fp16Bytes.size = 2 * shapeProd paramSh := by
    have hB := spec.bytesSize
    rw [hProd]; exact hB
  refine ⟨?_, hPos, hSz⟩
  unfold evalReshape
  simp only [List.toList_toArray, hProd, ↓reduceDIte, hPosArr, ↓reduceIte, Option.some.injEq]
  apply tensorVal_ext_u16 rfl
  intro i _ _
  rfl

/-- Simulation for ONNX `GroupNormalization` (opset ≥ 21, 3 inputs `[X, scale, bias]`, 1 output)
    over 4D `[1, C, H, W]` or 3D `[1, C, T]` inputs with static 1D `[C]` FP16 `scale`/`bias`
    initializers lowered to the exact 7-op normalization core followed by channel-affine
    `mul scale → add bias`. -/
theorem lowerGroupNorm_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode}
    {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok ())
    (hOp : nd.opType = "GroupNormalization")
    (hStep : lowerGroupNorm opset inits nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds deqEnv envOnnx envCore := by
  unfold lowerGroupNorm at hStep
  obtain ⟨hOpset, hStep⟩ := except_ite_prop_throw_ok hStep
  obtain ⟨hArity, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨⟨attrs, epsBits⟩, hAttrs, hStep⟩ := except_bind_ok hStep
  obtain ⟨⟨⟩, hFresh, hStep⟩ := except_bind_ok hStep
  obtain ⟨⟨xVid, xShape⟩, hXIn, hStep⟩ := except_bind_ok hStep
  cases hScSpec : lookupOnnxInitSpec inits nd.inputs[1]! with
  | none => rw [hScSpec] at hStep; cases hStep
  | some scaleSpec =>
    rw [hScSpec] at hStep; dsimp only at hStep
    cases hBiSpec : lookupOnnxInitSpec inits nd.inputs[2]! with
    | none => rw [hBiSpec] at hStep; cases hStep
    | some biasSpec =>
      rw [hBiSpec] at hStep; dsimp only at hStep
      obtain ⟨⟨is3D, c, h, w⟩, hShapeRes, hStep⟩ := except_bind_ok hStep
      dsimp only at hStep
      obtain ⟨hScShNe, hStep⟩ := except_ite_throw_ok hStep
      obtain ⟨hBiShNe, hStep⟩ := except_ite_throw_ok hStep
      obtain ⟨hModNe, hStep⟩ := except_ite_throw_ok hStep
      obtain ⟨hGSizeZero, hStep⟩ := except_ite_throw_ok hStep
      obtain ⟨⟨⟩, hRsqrtLut, hStep⟩ := except_bind_ok hStep
      let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
      obtain ⟨⟨nvNorm, vNorm, normNds⟩, hNormBranch, hStep⟩ := except_bind_ok hStep
      dsimp only at hStep
      cases hStep
      have hShapeProps :
          (0 < c ∧ c ≤ 65535) ∧ (0 < h ∧ h ≤ 65535) ∧ (0 < w ∧ w ≤ 65535) ∧
          ((is3D = false ∧ xShape = [1, c, h, w]) ∨ (is3D = true ∧ h = 1 ∧ xShape = [1, c, w])) := by
        unfold resolveGroupNormInputShape at hShapeRes
        rcases hXShC : xShape with _ | ⟨b0, _ | ⟨c0, _ | ⟨d2, _ | ⟨d3, _ | _⟩⟩⟩⟩
        · simp [hXShC] at hShapeRes
        · simp [hXShC] at hShapeRes
        · simp [hXShC] at hShapeRes
        · cases b0 with
          | zero => simp [hXShC] at hShapeRes
          | succ b0' =>
            cases b0' with
            | succ _ => simp [hXShC] at hShapeRes
            | zero =>
              simp only [hXShC] at hShapeRes
              split at hShapeRes
              · cases hShapeRes
              · rename_i hBnd
                simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hShapeRes
                rcases hShapeRes with ⟨rfl, rfl, rfl, rfl⟩
                simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hBnd
                exact ⟨⟨by omega, by omega⟩, ⟨by decide, by decide⟩, ⟨by omega, by omega⟩,
                  Or.inr ⟨rfl, rfl, rfl⟩⟩
        · cases b0 with
          | zero => simp [hXShC] at hShapeRes
          | succ b0' =>
            cases b0' with
            | succ _ => simp [hXShC] at hShapeRes
            | zero =>
              simp only [hXShC] at hShapeRes
              split at hShapeRes
              · cases hShapeRes
              · rename_i hBnd
                simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hShapeRes
                rcases hShapeRes with ⟨rfl, rfl, rfl, rfl⟩
                simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hBnd
                exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
                  Or.inl ⟨rfl, rfl⟩⟩
        · simp [hXShC] at hShapeRes
      rcases hShapeProps with ⟨hcB, hhB, hwB, hShCase⟩
      have hScSh : scaleSpec.shape = [c] := by simpa [bne_eq_false_iff_eq] using hScShNe
      have hBiSh : biasSpec.shape = [c] := by simpa [bne_eq_false_iff_eq] using hBiShNe
      have hMod : c % attrs.numGroups = 0 := by simpa [bne_eq_false_iff_eq] using hModNe
      have hGSizePos : 0 < c / attrs.numGroups :=
        Nat.pos_of_ne_zero (by simpa [beq_eq_false_iff_ne] using hGSizeZero)
      obtain ⟨hOutNe, hNotDup⟩ := checkOutFresh_ok hFresh
      have hXLu := lookupActivation_ok hXIn
      obtain ⟨hXLt, xOnnx, hXOnnx, hXCore, hXSh, _⟩ := hRel.2.1 nd.inputs[0]! xVid xShape false hXLu
      simp only [Bool.false_eq_true, ↓reduceIte] at hXCore
      have hNotDupOnnx : (onnxValEnvLookup envOnnx nd.outputs[0]!).isSome = false := by
        rw [← hRel.1]; exact hNotDup
      have hScInitFp16 : onnxFp16InitLookup inits nd.inputs[1]! = some scaleSpec := by
        rw [onnxFp16InitLookup_eq_lookupOnnxInitSpec]; exact hScSpec
      have hBiInitFp16 : onnxFp16InitLookup inits nd.inputs[2]! = some biasSpec := by
        rw [onnxFp16InitLookup_eq_lookupOnnxInitSpec]; exact hBiSpec
      have hScOnnx := hInit nd.inputs[1]! scaleSpec hScSpec
      have hBiOnnx := hInit nd.inputs[2]! biasSpec hBiSpec
      have hGPos : 0 < attrs.numGroups := by
        cases hG : attrs.numGroups with
        | zero => rw [hG, Nat.mod_zero] at hMod; omega
        | succ _ => exact Nat.succ_pos _
      have hGLeC : attrs.numGroups ≤ c := by
        have hMul := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hMod)
        have h1 : attrs.numGroups * 1 ≤ attrs.numGroups * (c / attrs.numGroups) :=
          Nat.mul_le_mul_left attrs.numGroups hGSizePos
        omega
      have hGBounds : 0 < attrs.numGroups ∧ attrs.numGroups ≤ 65535 := ⟨hGPos, Nat.le_trans hGLeC hcB.2⟩
      have hLiftX : liftOnnxToCoreTensorVal xOnnx = xOnnx :=
        liftOnnxToCoreTensorVal_eq_self xOnnx (by
          rw [hXSh]; rcases hShCase with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
      rw [hLiftX] at hXCore
      have hOutDims : (onnxShapeToDims? xShape).isSome = true := by
        rcases hShCase with ⟨_, rfl⟩ | ⟨_, _, rfl⟩
        · simp [onnxShapeToDims?, logicalToDims?, hcB.1, hhB.1, hwB.1]
        · simp [onnxShapeToDims?, logicalToDims?, hcB.1, hwB.1]
      -- Construct x4 (4D lifted tensor matching evalOnnxGroupNorm)
      have hX4Exists :
          ∃ x4 : TensorVal UInt16,
            x4.shape = [1, c, h, w] ∧
            (is3D = false → x4 = xOnnx) ∧
            (is3D = true → evalReshape #[1, c, 1, w] xOnnx = some x4) ∧
            (∀ i (h1 : i < shapeProd x4.shape) (h2 : i < shapeProd xOnnx.shape),
              x4.data ⟨i, h1⟩ = xOnnx.data ⟨i, h2⟩) := by
        rcases hShCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact ⟨xOnnx, hXSh, fun _ => rfl, (fun hF => by cases hF), fun _ _ _ => rfl⟩
        · have hProd4 : shapeProd xOnnx.shape = shapeProd [1, c, 1, w] := by
            rw [hXSh]; simp [shapeProd, Nat.one_mul, Nat.mul_one]
          obtain ⟨x4, hRsh4, hX4Sh, hX4Dat, _⟩ :=
            evalReshape_of_prod_pos hProd4 (by simp [hcB.1, hwB.1])
          exact ⟨x4, hX4Sh, (fun hF => by cases hF), fun _ => hRsh4, hX4Dat⟩
      obtain ⟨x4, hX4Sh, hX4_4D, hX4_3D, hX4Dat⟩ := hX4Exists
      -- Execute normalization branch (g == 1 vs g > 1)
      let st0 := CoreMacroState.init hRel
      have hNormSim :
          ∃ (normVal : TensorVal UInt16) (envNorm : Env CoreQuantScalar),
            normVal.shape = xShape ∧
            vNorm < nvNorm ∧
            envNorm vNorm = some (liftFp16Tensor normVal) ∧
            CoreMacroState nextVid mp envOnnx envCore nvNorm envNorm normNds ∧
            ((attrs.numGroups = 1 ∧
              ∃ mu diff sq var varEps invStd norm4,
                evalOnnxCoreReduceTensor "GroupNormalization" .mean #[1, 2, 3] 0 x4 = .ok mu ∧
                evalOnnxCoreBinaryTensor "GroupNormalization" .sub x4 mu = .ok diff ∧
                evalOnnxCoreUnaryTensor "GroupNormalization" .square diff = .ok sq ∧
                evalOnnxCoreReduceTensor "GroupNormalization" .mean #[1, 2, 3] 0 sq = .ok var ∧
                evalOnnxCoreUnaryTensor "GroupNormalization" (.scalarAdd epsBits) var = .ok varEps ∧
                evalOnnxCoreLutTensor "GroupNormalization" (.lut (.rsqrt 0.0)) varEps = .ok invStd ∧
                evalOnnxCoreBinaryTensor "GroupNormalization" .mul diff invStd = .ok norm4 ∧
                (is3D = false → norm4 = normVal) ∧
                (is3D = true → evalReshape #[1, c, w] norm4 = some normVal)) ∨
             (attrs.numGroups ≠ 1 ∧
              let g := attrs.numGroups
              let gH := (c / g) * h
              ¬ (gH > 65535) ∧
              (!(g <= 384 || (gH == 1 && w <= 512))) = false ∧
              ∃ xG mu diff sq var varEps invStd normG,
                evalReshape #[1, g, gH, w] x4 = some xG ∧
                evalOnnxCoreReduceTensor "GroupNormalization" .mean #[2, 3] 0 xG = .ok mu ∧
                evalOnnxCoreBinaryTensor "GroupNormalization" .sub xG mu = .ok diff ∧
                evalOnnxCoreUnaryTensor "GroupNormalization" .square diff = .ok sq ∧
                evalOnnxCoreReduceTensor "GroupNormalization" .mean #[2, 3] 0 sq = .ok var ∧
                evalOnnxCoreUnaryTensor "GroupNormalization" (.scalarAdd epsBits) var = .ok varEps ∧
                evalOnnxCoreLutTensor "GroupNormalization" (.lut (.rsqrt 0.0)) varEps = .ok invStd ∧
                evalOnnxCoreBinaryTensor "GroupNormalization" .mul diff invStd = .ok normG ∧
                evalReshape xOnnx.shape.toArray normG = some normVal)) := by
        unfold emitGroupNormBranch at hNormBranch
        by_cases hG1 : attrs.numGroups = 1
        · have hG1B : (attrs.numGroups == 1) = true := beq_iff_eq.mpr hG1
          simp only [hG1B, ↓reduceIte] at hNormBranch
          rcases hShCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, pure, Except.pure,
              Except.ok.injEq, Prod.mk.injEq] at hNormBranch
            rcases hNormBranch with ⟨rfl, rfl, rfl⟩
            have hX4Eq : x4 = xOnnx := hX4_4D rfl
            subst hX4Eq
            obtain ⟨mu, diff, sq, var, varEps, invStd, norm4, envOut,
              hMu, hSub, hSq, hVar, hEps, hRsq, hNorm, hNormSh, hRes1, hRes2, hEnvOut, stOut⟩ :=
              emitGroupNormCore7_sim (baseName := baseName) (epsBits := epsBits)
                st0 hcB hhB hwB (Or.inl ⟨rfl, rfl⟩) hRsqrtLut hXLt hXCore hXSh
            refine ⟨norm4, envOut, hNormSh,
              by dsimp only [baseName] at hRes1 hRes2; rw [hRes1, hRes2]; exact Nat.lt_succ_self _,
              by dsimp only [baseName] at hRes2; rw [hRes2]; exact hEnvOut,
              by dsimp only [baseName] at hRes1 stOut; rw [hRes1]; simpa [baseName] using stOut,
              Or.inl ⟨hG1, mu, diff, sq, var, varEps, invStd, norm4,
                hMu, hSub, hSq, hVar, hEps, hRsq, hNorm, fun _ => rfl, fun hF => by cases hF⟩⟩
          · simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hNormBranch
            rcases hNormBranch with ⟨rfl, rfl, rfl⟩
            have hRsh4 := hX4_3D rfl
            have hLiftNd : evalNode onnxCoreQuantSem envCore {
                name := s!"{baseName}_x4d", op := .reshape #[1, c, 1, w],
                inputs := #[xVid], outputs := #[(nextVid, { shape := #[1, c, 1, w], dtype := .fp16 })]
              } = some (Env.set envCore nextVid (liftFp16Tensor x4)) :=
              evalSingleOutputNode_sem onnxCoreQuantSem envCore _ [liftFp16Tensor xOnnx] nextVid _ x4 rfl
                (by simp [lookupAll, hXCore])
                (by simp [onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hRsh4])
                (by simpa using hX4Sh)
            let env1 := Env.set envCore nextVid (liftFp16Tensor x4)
            let st1 := st0.stepNoLut _ _ (fun _ h => by cases h) hLiftNd
            obtain ⟨mu, diff, sq, var, varEps, invStd, norm4, envCore7,
              hMu, hSub, hSq, hVar, hEps, hRsq, hNorm, hNorm4Sh, hRes1, hRes2, hEnvCore7, stCore7⟩ :=
              emitGroupNormCore7_sim (baseName := baseName) (epsBits := epsBits)
                st1 hcB hhB hwB (Or.inl ⟨rfl, rfl⟩) hRsqrtLut
                (Nat.lt_succ_self nextVid) (by simp [Env.set]) hX4Sh
            have hProd3 : shapeProd norm4.shape = shapeProd [1, c, w] := by
              rw [hNorm4Sh]; simp [shapeProd, Nat.one_mul, Nat.mul_one]
            obtain ⟨n3, hRsh3, hN3Sh, _, _⟩ := evalReshape_of_prod_pos hProd3 (by simp [hcB.1, hwB.1])
            have hUnliftNd : evalNode onnxCoreQuantSem envCore7 {
                name := s!"{baseName}_unlift", op := .reshape #[1, c, w],
                inputs := #[nextVid + 1 + 6], outputs := #[(nextVid + 1 + 7, { shape := #[1, c, w], dtype := .fp16 })]
              } = some (Env.set envCore7 (nextVid + 1 + 7) (liftFp16Tensor n3)) :=
              evalSingleOutputNode_sem onnxCoreQuantSem envCore7 _ [liftFp16Tensor norm4] (nextVid + 1 + 7) _ n3 rfl
                (by simp [lookupAll, hEnvCore7])
                (by simp [onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hRsh3])
                (by simpa using hN3Sh)
            let envOut := Env.set envCore7 (nextVid + 1 + 7) (liftFp16Tensor n3)
            let stOut := stCore7.stepNoLut _ _ (fun _ h => by cases h) hUnliftNd
            refine ⟨n3, envOut, hN3Sh, Nat.lt_succ_self _,
              by dsimp only [baseName] at hRes1; rw [hRes1]; simp [envOut, Env.set], ?_,
              Or.inl ⟨hG1, mu, diff, sq, var, varEps, invStd, norm4,
                hMu, hSub, hSq, hVar, hEps, hRsq, hNorm, (fun hF => by cases hF), fun _ => hRsh3⟩⟩
            dsimp only [baseName] at hRes1 hRes2 stOut
            rw [hRes1, hRes2]
            simpa [List.append_assoc, baseName] using stOut
        · have hG1B : (attrs.numGroups == 1) = false := beq_false_of_ne hG1
          simp only [hG1B, Bool.false_eq_true, ↓reduceIte] at hNormBranch
          let g := attrs.numGroups
          let gH := (c / g) * h
          obtain ⟨hGHLe, hNormBranch⟩ := except_ite_prop_throw_ok hNormBranch
          obtain ⟨hG384, hNormBranch⟩ := except_ite_throw_ok hNormBranch
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hNormBranch
          rcases hNormBranch with ⟨rfl, rfl, rfl⟩
          have hGHBounds : 0 < gH ∧ gH ≤ 65535 := by
            refine ⟨Nat.mul_pos hGSizePos hhB.1, ?_⟩
            dsimp only [gH, g]; omega
          have hGProd : g * (c / g) = c := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hMod)
          have hProdG_x : shapeProd xOnnx.shape = shapeProd [1, g, gH, w] := by
            have hEq : shapeProd xOnnx.shape = c * h * w := by
              rw [hXSh]; rcases hShCase with ⟨_, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
                simp [shapeProd, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
            rw [hEq]
            simp only [shapeProd, gH, Nat.one_mul, Nat.mul_one]
            calc c * h * w = (g * (c / g)) * h * w := by rw [hGProd]
              _ = g * (c / g * h * w) := by simp [Nat.mul_assoc]
          have hProdG_x4 : shapeProd x4.shape = shapeProd [1, g, gH, w] := by
            rw [hX4Sh]
            simp only [shapeProd, gH, Nat.one_mul, Nat.mul_one]
            calc c * (h * w) = (g * (c / g)) * (h * w) := by rw [hGProd]
              _ = g * (c / g * h * w) := by simp [Nat.mul_assoc]
          obtain ⟨xG, hRshG, hXGSh, hXGDat, _⟩ :=
            evalReshape_of_prod_pos hProdG_x (by simp [g, hGPos, hGHBounds.1, hwB.1])
          have hRshG_x4 : evalReshape #[1, g, gH, w] x4 = some xG := by
            obtain ⟨xG', hRshG', hXG'Sh, hXG'Dat, _⟩ :=
              evalReshape_of_prod_pos hProdG_x4 (by simp [g, hGPos, hGHBounds.1, hwB.1])
            rw [hRshG']; congr 1
            apply tensorVal_ext_u16 (hXG'Sh.trans hXGSh.symm)
            intro i h1 h2
            have hi4 : i < shapeProd x4.shape := by
              rw [hXG'Sh] at h1; exact Nat.lt_of_lt_of_eq h1 hProdG_x4.symm
            have hiX : i < shapeProd xOnnx.shape := by
              rw [hXGSh] at h2; exact Nat.lt_of_lt_of_eq h2 hProdG_x.symm
            rw [hXG'Dat i h1 hi4, hX4Dat i hi4 hiX, ← hXGDat i h2 hiX]
          have hGrpNd : evalNode onnxCoreQuantSem envCore {
              name := s!"{baseName}_grp", op := .reshape #[1, g, gH, w],
              inputs := #[xVid], outputs := #[(nextVid, { shape := #[1, g, gH, w], dtype := .fp16 })]
            } = some (Env.set envCore nextVid (liftFp16Tensor xG)) :=
            evalSingleOutputNode_sem onnxCoreQuantSem envCore _ [liftFp16Tensor xOnnx] nextVid _ xG rfl
              (by simp [lookupAll, hXCore])
              (by simp [onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hRshG])
              (by simpa using hXGSh)
          let env1 := Env.set envCore nextVid (liftFp16Tensor xG)
          let st1 := st0.stepNoLut _ _ (fun _ h => by cases h) hGrpNd
          obtain ⟨mu, diff, sq, var, varEps, invStd, normG, envCore7,
            hMu, hSub, hSq, hVar, hEps, hRsq, hNorm, hNormGSh, hRes1, hRes2, hEnvCore7, stCore7⟩ :=
            emitGroupNormCore7_sim (baseName := baseName) (epsBits := epsBits)
              st1 hGBounds hGHBounds hwB (Or.inr ⟨rfl, rfl⟩) hRsqrtLut
              (Nat.lt_succ_self nextVid) (by simp [Env.set]) hXGSh
          have hProdUnG : shapeProd normG.shape = shapeProd xShape := by
            rw [hNormGSh, ← hXSh]; exact hProdG_x.symm
          have hPosXSh : xShape.all (· > 0) = true := by
            rcases hShCase with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [hcB.1, hhB.1, hwB.1]
          obtain ⟨normVal, hRshUnG, hNormValSh, _, _⟩ :=
            evalReshape_of_prod_pos hProdUnG hPosXSh
          have hUnGrpNd : evalNode onnxCoreQuantSem envCore7 {
              name := s!"{baseName}_ungrp", op := .reshape xShape.toArray,
              inputs := #[nextVid + 1 + 6], outputs := #[(nextVid + 1 + 7, { shape := xShape.toArray, dtype := .fp16 })]
            } = some (Env.set envCore7 (nextVid + 1 + 7) (liftFp16Tensor normVal)) :=
            evalSingleOutputNode_sem onnxCoreQuantSem envCore7 _ [liftFp16Tensor normG] (nextVid + 1 + 7) _ normVal rfl
              (by simp [lookupAll, hEnvCore7])
              (by simp [onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hRshUnG])
              (by simpa using hNormValSh)
          let envOut := Env.set envCore7 (nextVid + 1 + 7) (liftFp16Tensor normVal)
          let stOut := stCore7.stepNoLut _ _ (fun _ h => by cases h) hUnGrpNd
          refine ⟨normVal, envOut, hNormValSh, Nat.lt_succ_self _,
            by dsimp only [baseName] at hRes1; rw [hRes1]; simp [envOut, Env.set], ?_,
            Or.inr ⟨hG1, hGHLe, hG384, xG, mu, diff, sq, var, varEps, invStd, normG,
              hRshG_x4, hMu, hSub, hSq, hVar, hEps, hRsq, hNorm, hXSh.symm ▸ hRshUnG⟩⟩
          dsimp only [baseName] at hRes1 hRes2 stOut
          rw [hRes1, hRes2]
          simpa [List.append_assoc, baseName] using stOut
      obtain ⟨normVal, envNorm, hNormSh, hVNormLt, hEnvNormV, stNorm, hEvalNormBranch⟩ := hNormSim
      -- Emit scaleConst, biasConst, mul scale, add bias
      let paramSh : List Nat := if is3D then [1, c, 1] else [1, c, 1, 1]
      have hParamArr : (if is3D then #[1, c, 1] else #[1, c, 1, 1]) = paramSh.toArray := by
        cases is3D <;> rfl
      have hParamCase : paramSh = [1, c, 1] ∨ paramSh = [1, c, 1, 1] := by
        cases is3D
        · exact Or.inr rfl
        · exact Or.inl rfl
      obtain ⟨hScRsh, hScPos, hScSz⟩ := evalReshape_const_param hScSh hcB.1 hParamCase
      obtain ⟨hBiRsh, hBiPos, hBiSz⟩ := evalReshape_const_param hBiSh hcB.1 hParamCase
      let scaleConst : TensorVal UInt16 := {
        shape := paramSh
        data := fun idx => (f16BytesToWords scaleSpec.fp16Bytes).getD idx.val 0x0000
      }
      let biasConst : TensorVal UInt16 := {
        shape := paramSh
        data := fun idx => (f16BytesToWords biasSpec.fp16Bytes).getD idx.val 0x0000
      }
      have hScNd := evalCoreConstNode_sim envNorm s!"{baseName}_scale_c" scaleSpec.fp16Bytes
        paramSh nvNorm hScPos hScSz
      let envS1 := Env.set envNorm nvNorm (liftFp16Tensor scaleConst)
      let stS1 := stNorm.stepNoLut _ _ (fun _ h => by cases h) hScNd
      have hBiNd := evalCoreConstNode_sim envS1 s!"{baseName}_bias_c" biasSpec.fp16Bytes
        paramSh (nvNorm + 1) hBiPos hBiSz
      let envS2 := Env.set envS1 (nvNorm + 1) (liftFp16Tensor biasConst)
      let stS2 := stS1.stepNoLut _ _ (fun _ h => by cases h) hBiNd
      have hBcastParam : onnxBroadcastShape? xShape paramSh = some xShape := by
        rcases hShCase with ⟨rfl, rfl⟩ | ⟨rfl, _, rfl⟩
        · exact onnxBroadcastShape?_4d_red hcB.1 hhB.1 hwB.1 (Or.inr rfl)
        · exact onnxBroadcastShape?_3d_param hcB.1 hwB.1
      have hChkParam : checkCoreBinaryBroadcast "GroupNormalization" xShape paramSh xShape = .ok () := by
        rcases hShCase with ⟨rfl, rfl⟩ | ⟨rfl, _, rfl⟩
        · exact checkCoreBinaryBroadcast_4d_red hcB.1 hhB.1 hwB.1 (Or.inr rfl)
        · exact checkCoreBinaryBroadcast_3d_param hcB.1 hwB.1
      have hEnvS2Norm : envS2 vNorm = some (liftFp16Tensor normVal) := by
        simp [envS2, envS1, Env.set,
          beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hVNormLt (Nat.le_succ nvNorm))),
          beq_false_of_ne (Nat.ne_of_lt hVNormLt), hEnvNormV]
      have hEnvS2Scale : envS2 nvNorm = some (liftFp16Tensor scaleConst) := by
        simp [envS2, envS1, Env.set, beq_false_of_ne (by omega : nvNorm ≠ nvNorm + 1)]
      obtain ⟨scaledVal, hEvalScaled, hScaledSh, _, hScaleNd⟩ :=
        evalOnnxCoreBinaryTensor_4d_or_3d_step (Or.inr (Or.inr rfl)) (nodeName := s!"{baseName}_scale")
          (outVid := nvNorm + 2) hBcastParam hChkParam hNormSh rfl hEnvS2Norm hEnvS2Scale
      let envS3 := Env.set envS2 (nvNorm + 2) (liftFp16Tensor scaledVal)
      let stS3 := stS2.stepNoLut _ _ (fun _ h => by cases h) hScaleNd
      have hEnvS3Scaled : envS3 (nvNorm + 2) = some (liftFp16Tensor scaledVal) := by
        simp [envS3, Env.set]
      have hEnvS3Bias : envS3 (nvNorm + 1) = some (liftFp16Tensor biasConst) := by
        simp [envS3, envS2, Env.set, beq_false_of_ne (by omega : nvNorm + 1 ≠ nvNorm + 2)]
      obtain ⟨yVal, hEvalY, hYSh, hYNN, hBiasNd⟩ :=
        evalOnnxCoreBinaryTensor_4d_or_3d_step (Or.inl rfl) (nodeName := baseName)
          (outVid := nvNorm + 3) hBcastParam hChkParam hScaledSh rfl hEnvS3Scaled hEnvS3Bias
      have hLiftY : liftOnnxToCoreTensorVal yVal = yVal :=
        liftOnnxToCoreTensorVal_eq_self yVal (by
          rw [hYSh]; rcases hShCase with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
      have hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
          .ok (((nd.outputs[0]!, yVal) :: envOnnx), int64Inits, deqEnv) := by
        unfold evalOnnxNode
        simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ, hDisjD, hOp]
        unfold evalOnnxGroupNorm
        simp only [hOpset, hArity, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure,
          hAttrs, hOutNe, hNotDupOnnx, hXOnnx, hScInitFp16, Option.isNone_some, hScOnnx,
          hBiInitFp16, hBiOnnx]
        rcases hShCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · have hBnd4 : (c == 0 || h == 0 || w == 0 || c > 65535 || h > 65535 || w > 65535) = false := by
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
          simp only [hXSh, hBnd4, Bool.false_eq_true, ↓reduceIte, hScSh, hBiSh, bne_self_eq_false,
            hModNe, hGSizeZero]
          have hX4Eq : xOnnx = x4 := (hX4_4D rfl).symm
          have hScR : evalReshape #[1, c, 1, 1]
              { shape := scaleSpec.shape, data := fun idx => (f16BytesToWords scaleSpec.fp16Bytes).getD idx.val 0x0000 } =
              some scaleConst := hScRsh
          have hBiR : evalReshape #[1, c, 1, 1]
              { shape := biasSpec.shape, data := fun idx => (f16BytesToWords biasSpec.fp16Bytes).getD idx.val 0x0000 } =
              some biasConst := hBiRsh
          rcases hEvalNormBranch with
            ⟨hG1, mu, diff, sq, var, varEps, invStd, norm4, hMu, hSub, hSq, hVar, hEps, hRsq, hNorm, hEq4, _⟩ |
            ⟨hGNe1, hGHLe, hG384, xG, mu, diff, sq, var, varEps, invStd, normG,
              hRshG, hMu, hSub, hSq, hVar, hEps, hRsq, hNorm, hUnG⟩
          · have hG1B : (attrs.numGroups == 1) = true := beq_iff_eq.mpr hG1
            have hNorm4Eq : norm4 = normVal := hEq4 rfl
            rw [hX4Eq]
            simp only [hG1B, ↓reduceIte, hMu, hSub, hSq, hVar, hEps, hRsq,
              hNorm, hNorm4Eq, hScR, hBiR, hEvalScaled, hEvalY]
          · have hG1B : (attrs.numGroups == 1) = false := beq_false_of_ne hGNe1
            have hUnG' : evalReshape #[1, c, h, w] normG = some normVal := by rw [← hXSh]; exact hUnG
            have hRshG' : evalReshape #[1, attrs.numGroups, c / attrs.numGroups * h, w] xOnnx = some xG := by
              rw [hX4Eq]; exact hRshG
            simp only [hG1B, ↓reduceIte, Bool.false_eq_true, hGHLe, hG384, hRshG', hMu, hSub, hSq,
              hVar, hEps, hRsq, hNorm, hUnG', hScR, hBiR, hEvalScaled, hEvalY]
        · have hBnd3 : (c == 0 || w == 0 || c > 65535 || w > 65535) = false := by
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
          simp only [hXSh, hBnd3, Bool.false_eq_true, ↓reduceIte, hX4_3D rfl, hScSh, hBiSh,
            bne_self_eq_false, hModNe, hGSizeZero]
          have hScR : evalReshape #[1, c, 1]
              { shape := scaleSpec.shape, data := fun idx => (f16BytesToWords scaleSpec.fp16Bytes).getD idx.val 0x0000 } =
              some scaleConst := hScRsh
          have hBiR : evalReshape #[1, c, 1]
              { shape := biasSpec.shape, data := fun idx => (f16BytesToWords biasSpec.fp16Bytes).getD idx.val 0x0000 } =
              some biasConst := hBiRsh
          rcases hEvalNormBranch with
            ⟨hG1, mu, diff, sq, var, varEps, invStd, norm4, hMu, hSub, hSq, hVar, hEps, hRsq, hNorm, _, hUn3⟩ |
            ⟨hGNe1, hGHLe, hG384, xG, mu, diff, sq, var, varEps, invStd, normG,
              hRshG, hMu, hSub, hSq, hVar, hEps, hRsq, hNorm, hUnG⟩
          · have hG1B : (attrs.numGroups == 1) = true := beq_iff_eq.mpr hG1
            simp only [hG1B, ↓reduceIte, hMu, hSub, hSq, hVar, hEps, hRsq,
              hNorm, hUn3 rfl, hScR, hBiR, hEvalScaled, hEvalY]
          · have hG1B : (attrs.numGroups == 1) = false := beq_false_of_ne hGNe1
            have hUnG' : evalReshape #[1, c, w] normG = some normVal := by rw [← hXSh]; exact hUnG
            simp only [hG1B, ↓reduceIte, Bool.false_eq_true, hGHLe, hG384, hRshG, hMu, hSub, hSq,
              hVar, hEps, hRsq, hNorm, hUnG', hScR, hBiR, hEvalScaled, hEvalY]
      have hBiasNd' : evalNode onnxCoreQuantSem envS3 {
          name := baseName, op := .elemBinary .add,
          inputs := #[nvNorm + 2, nvNorm + 1],
          outputs := #[(nvNorm + 3, { shape := xShape.toArray, dtype := .fp16 })]
        } = some (Env.set envS3 (nvNorm + 3) (liftFp16Tensor (liftOnnxToCoreTensorVal yVal))) := by
        rw [hLiftY]; exact hBiasNd
      have hFin := stS3.finishSingle hRel hYSh hOutDims hNotDupOnnx hEvalNd _ hBiasNd'
        (fun _ => by rw [evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)]; exact hBiasNd')
        (fun _ => hYNN)
      simpa [List.append_assoc, hParamArr, baseName] using hFin

-- ============================================================================
-- 9. BatchNormalization (opset ≥ 9)
-- ============================================================================

/-- Simulation for ONNX `BatchNormalization` (opset ≥ 9, inference mode, 5 inputs
    `[X, scale, B, input_mean, input_var]`, 1 output `[Y]`) over 4D `[1, C, H, W]` or 3D
    `[1, C, T]` inputs with static 1D `[C]` FP16 parameter initializers lowered to compile-time
    `fusedScale = scale * rsqrt(var + eps)` plus 3 PE ops `(X - mean) * fusedScale + B`. -/
theorem lowerBatchNorm_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode}
    {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeq deqEnv nd.outputs.toList = .ok ())
    (hOp : nd.opType = "BatchNormalization")
    (hStep : lowerBatchNorm opset inits nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds deqEnv envOnnx envCore := by
  unfold lowerBatchNorm at hStep
  obtain ⟨hOpset, hStep⟩ := except_ite_prop_throw_ok hStep
  obtain ⟨hArity, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨⟨bnAttrs, epsBits⟩, hAttrs, hStep⟩ := except_bind_ok hStep
  obtain ⟨⟨⟩, hFresh, hStep⟩ := except_bind_ok hStep
  obtain ⟨⟨xVid, xShape⟩, hXIn, hStep⟩ := except_bind_ok hStep
  cases hScSpec : lookupOnnxInitSpec inits nd.inputs[1]! with
  | none => rw [hScSpec] at hStep; cases hStep
  | some scaleSpec =>
    rw [hScSpec] at hStep; dsimp only at hStep
    cases hBSpec : lookupOnnxInitSpec inits nd.inputs[2]! with
    | none => rw [hBSpec] at hStep; cases hStep
    | some bSpec =>
      rw [hBSpec] at hStep; dsimp only at hStep
      cases hMeanSpec : lookupOnnxInitSpec inits nd.inputs[3]! with
      | none => rw [hMeanSpec] at hStep; cases hStep
      | some meanSpec =>
        rw [hMeanSpec] at hStep; dsimp only at hStep
        cases hVarSpec : lookupOnnxInitSpec inits nd.inputs[4]! with
        | none => rw [hVarSpec] at hStep; cases hStep
        | some varSpec =>
          rw [hVarSpec] at hStep; dsimp only at hStep
          obtain ⟨⟨is3D, c, h, w⟩, hShapeRes, hStep⟩ := except_bind_ok hStep
          dsimp only at hStep
          obtain ⟨hScShNe, hStep⟩ := except_ite_throw_ok hStep
          obtain ⟨hBShNe, hStep⟩ := except_ite_throw_ok hStep
          obtain ⟨hMeanShNe, hStep⟩ := except_ite_throw_ok hStep
          obtain ⟨hVarShNe, hStep⟩ := except_ite_throw_ok hStep
          let paramSh : List Nat := if is3D then [1, c, 1] else [1, c, 1, 1]
          let scaleT : TensorVal UInt16 := {
            shape := paramSh
            data := fun idx => (f16BytesToWords scaleSpec.fp16Bytes).getD idx.val 0x0000
          }
          let varT : TensorVal UInt16 := {
            shape := paramSh
            data := fun idx => (f16BytesToWords varSpec.fp16Bytes).getD idx.val 0x0000
          }
          obtain ⟨varEps, hVarEps, hStep⟩ := except_bind_ok hStep
          obtain ⟨invStd, hInvStd, hStep⟩ := except_bind_ok hStep
          obtain ⟨fusedScale, hFusedScale, hStep⟩ := except_bind_ok hStep
          obtain ⟨hFusedShNe, hStep⟩ := except_ite_throw_ok hStep
          cases hStep
          change evalOnnxCoreUnaryTensor "BatchNormalization" (.scalarAdd epsBits) varT = .ok varEps at hVarEps
          change evalOnnxCoreBinaryTensor "BatchNormalization" .mul scaleT invStd = .ok fusedScale at hFusedScale
          obtain ⟨hcB, hhB, hwB, hShCase⟩ :=
            resolveShape1CHWOr1CT_ok (by unfold resolveBatchNormInputShape at hShapeRes; exact hShapeRes)
          have hScSh : scaleSpec.shape = [c] := by simpa [bne_eq_false_iff_eq] using hScShNe
          have hBSh : bSpec.shape = [c] := by simpa [bne_eq_false_iff_eq] using hBShNe
          have hMeanSh : meanSpec.shape = [c] := by simpa [bne_eq_false_iff_eq] using hMeanShNe
          have hVarSh : varSpec.shape = [c] := by simpa [bne_eq_false_iff_eq] using hVarShNe
          have hFusedSh : fusedScale.shape = paramSh := by simpa [bne_eq_false_iff_eq] using hFusedShNe
          obtain ⟨hOutNe, hNotDup⟩ := checkOutFresh_ok hFresh
          have hXLu := lookupActivation_ok hXIn
          obtain ⟨hXLt, xOnnx, hXOnnx, hXCore, hXSh, _⟩ := hRel.2.1 nd.inputs[0]! xVid xShape false hXLu
          simp only [Bool.false_eq_true, ↓reduceIte] at hXCore
          have hNotDupOnnx : (onnxValEnvLookup envOnnx nd.outputs[0]!).isSome = false := by
            rw [← hRel.1]; exact hNotDup
          have hScInitFp16 : onnxFp16InitLookup inits nd.inputs[1]! = some scaleSpec := by
            rw [onnxFp16InitLookup_eq_lookupOnnxInitSpec]; exact hScSpec
          have hBInitFp16 : onnxFp16InitLookup inits nd.inputs[2]! = some bSpec := by
            rw [onnxFp16InitLookup_eq_lookupOnnxInitSpec]; exact hBSpec
          have hMeanInitFp16 : onnxFp16InitLookup inits nd.inputs[3]! = some meanSpec := by
            rw [onnxFp16InitLookup_eq_lookupOnnxInitSpec]; exact hMeanSpec
          have hVarInitFp16 : onnxFp16InitLookup inits nd.inputs[4]! = some varSpec := by
            rw [onnxFp16InitLookup_eq_lookupOnnxInitSpec]; exact hVarSpec
          have hScOnnx := hInit nd.inputs[1]! scaleSpec hScSpec
          have hBOnnx := hInit nd.inputs[2]! bSpec hBSpec
          have hMeanOnnx := hInit nd.inputs[3]! meanSpec hMeanSpec
          have hVarOnnx := hInit nd.inputs[4]! varSpec hVarSpec
          have hLiftX : liftOnnxToCoreTensorVal xOnnx = xOnnx :=
            liftOnnxToCoreTensorVal_eq_self xOnnx (by
              rw [hXSh]; rcases hShCase with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
          rw [hLiftX] at hXCore
          have hOutDims : (onnxShapeToDims? xShape).isSome = true := by
            rcases hShCase with ⟨_, rfl⟩ | ⟨_, _, rfl⟩
            · simp [onnxShapeToDims?, logicalToDims?, hcB.1, hhB.1, hwB.1]
            · simp [onnxShapeToDims?, logicalToDims?, hcB.1, hwB.1]
          have hParamCase : paramSh = [1, c, 1] ∨ paramSh = [1, c, 1, 1] := by
            cases is3D
            · exact Or.inr rfl
            · exact Or.inl rfl
          obtain ⟨hScRsh, hParamPos, _⟩ := evalReshape_const_param hScSh hcB.1 hParamCase
          obtain ⟨hBRsh, _, hBSz⟩ := evalReshape_const_param hBSh hcB.1 hParamCase
          obtain ⟨hMeanRsh, _, hMeanSz⟩ := evalReshape_const_param hMeanSh hcB.1 hParamCase
          obtain ⟨hVarRsh, _, _⟩ := evalReshape_const_param hVarSh hcB.1 hParamCase
          let meanConst : TensorVal UInt16 := {
            shape := paramSh
            data := fun idx => (f16BytesToWords meanSpec.fp16Bytes).getD idx.val 0x0000
          }
          let biasConst : TensorVal UInt16 := {
            shape := paramSh
            data := fun idx => (f16BytesToWords bSpec.fp16Bytes).getD idx.val 0x0000
          }
          let fusedScaleWords : Array UInt16 :=
            Array.ofFn (n := shapeProd fusedScale.shape) fun i => fusedScale.data i
          let fusedScaleBytes : ByteArray := wordsToFp16Bytes fusedScaleWords
          have hFusedBytesSz : fusedScaleBytes.size = 2 * shapeProd paramSh := by
            simp [fusedScaleBytes, wordsToFp16Bytes_size, fusedScaleWords, hFusedSh]
          have hFusedConstEq :
              ({ shape := paramSh
                 data := fun idx => (f16BytesToWords fusedScaleBytes).getD idx.val 0x0000 } : TensorVal UInt16) =
                fusedScale := by
            apply tensorVal_ext_u16 hFusedSh.symm
            intro i h1 h2
            have hiW : i < fusedScaleWords.size := by simpa [fusedScaleWords] using h2
            dsimp only [fusedScaleBytes]
            rw [f16BytesToWords_wordsToFp16Bytes_getD fusedScaleWords i hiW]
            simp [fusedScaleWords]
          let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
          let st0 := CoreMacroState.init hRel
          -- Step 1: meanConst
          have hMeanNd := evalCoreConstNode_sim envCore s!"{baseName}_mean_c" meanSpec.fp16Bytes
            paramSh nextVid hParamPos hMeanSz
          let env1 := Env.set envCore nextVid (liftFp16Tensor meanConst)
          let st1 := st0.stepNoLut _ _ (fun _ h => by cases h) hMeanNd
          -- Step 2: fusedScaleConst
          have hScaleNd0 := evalCoreConstNode_sim env1 s!"{baseName}_scale_c" fusedScaleBytes
            paramSh (nextVid + 1) hParamPos hFusedBytesSz
          rw [hFusedConstEq] at hScaleNd0
          let env2 := Env.set env1 (nextVid + 1) (liftFp16Tensor fusedScale)
          let st2 := st1.stepNoLut _ _ (fun _ h => by cases h) hScaleNd0
          -- Step 3: biasConst
          have hBiasConstNd := evalCoreConstNode_sim env2 s!"{baseName}_bias_c" bSpec.fp16Bytes
            paramSh (nextVid + 2) hParamPos hBSz
          let env3 := Env.set env2 (nextVid + 2) (liftFp16Tensor biasConst)
          let st3 := st2.stepNoLut _ _ (fun _ h => by cases h) hBiasConstNd
          -- Broadcast helpers for 4D/3D
          have hBcastParam : onnxBroadcastShape? xShape paramSh = some xShape := by
            rcases hShCase with ⟨rfl, rfl⟩ | ⟨rfl, _, rfl⟩
            · exact onnxBroadcastShape?_4d_red hcB.1 hhB.1 hwB.1 (Or.inr rfl)
            · exact onnxBroadcastShape?_3d_param hcB.1 hwB.1
          have hChkParam : checkCoreBinaryBroadcast "BatchNormalization" xShape paramSh xShape = .ok () := by
            rcases hShCase with ⟨rfl, rfl⟩ | ⟨rfl, _, rfl⟩
            · exact checkCoreBinaryBroadcast_4d_red hcB.1 hhB.1 hwB.1 (Or.inr rfl)
            · exact checkCoreBinaryBroadcast_3d_param hcB.1 hwB.1
          -- Step 4: diff = x - mean
          have hEnv3X : env3 xVid = some (liftFp16Tensor xOnnx) := by
            simp [env3, env2, env1, Env.set,
              beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hXLt (Nat.le_add_right _ 2))),
              beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hXLt (Nat.le_add_right _ 1))),
              beq_false_of_ne (Nat.ne_of_lt hXLt), hXCore]
          have hEnv3Mean : env3 nextVid = some (liftFp16Tensor meanConst) := by
            simp [env3, env2, env1, Env.set,
              beq_false_of_ne (by omega : nextVid ≠ nextVid + 2),
              beq_false_of_ne (by omega : nextVid ≠ nextVid + 1)]
          obtain ⟨diffVal, hEvalSub, hDiffSh, _, hSubNd⟩ :=
            evalOnnxCoreBinaryTensor_4d_or_3d_step (opName := "BatchNormalization")
              (Or.inr (Or.inl rfl)) (nodeName := s!"{baseName}_sub") (outVid := nextVid + 3)
              hBcastParam hChkParam hXSh rfl hEnv3X hEnv3Mean
          let env4 := Env.set env3 (nextVid + 3) (liftFp16Tensor diffVal)
          let st4 := st3.stepNoLut _ _ (fun _ h => by cases h) hSubNd
          -- Step 5: scaled = diff * fusedScale
          have hEnv4Diff : env4 (nextVid + 3) = some (liftFp16Tensor diffVal) := by
            simp [env4, Env.set]
          have hEnv4Scale : env4 (nextVid + 1) = some (liftFp16Tensor fusedScale) := by
            simp [env4, env3, env2, Env.set,
              beq_false_of_ne (by omega : nextVid + 1 ≠ nextVid + 3),
              beq_false_of_ne (by omega : nextVid + 1 ≠ nextVid + 2)]
          obtain ⟨scaledVal, hEvalMul, hScaledSh, _, hMulNd⟩ :=
            evalOnnxCoreBinaryTensor_4d_or_3d_step (opName := "BatchNormalization")
              (Or.inr (Or.inr rfl)) (nodeName := s!"{baseName}_mul") (outVid := nextVid + 4)
              hBcastParam hChkParam hDiffSh hFusedSh hEnv4Diff hEnv4Scale
          let env5 := Env.set env4 (nextVid + 4) (liftFp16Tensor scaledVal)
          let st5 := st4.stepNoLut _ _ (fun _ h => by cases h) hMulNd
          -- Step 6: y = scaled + B
          have hEnv5Scaled : env5 (nextVid + 4) = some (liftFp16Tensor scaledVal) := by
            simp [env5, Env.set]
          have hEnv5Bias : env5 (nextVid + 2) = some (liftFp16Tensor biasConst) := by
            simp [env5, env4, env3, Env.set,
              beq_false_of_ne (by omega : nextVid + 2 ≠ nextVid + 4),
              beq_false_of_ne (by omega : nextVid + 2 ≠ nextVid + 3)]
          obtain ⟨yVal, hEvalAdd, hYSh, hYNN, hAddNd⟩ :=
            evalOnnxCoreBinaryTensor_4d_or_3d_step (opName := "BatchNormalization")
              (Or.inl rfl) (nodeName := baseName) (outVid := nextVid + 5)
              hBcastParam hChkParam hScaledSh rfl hEnv5Scaled hEnv5Bias
          have hLiftY : liftOnnxToCoreTensorVal yVal = yVal :=
            liftOnnxToCoreTensorVal_eq_self yVal (by
              rw [hYSh]; rcases hShCase with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
          have hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
              .ok (((nd.outputs[0]!, yVal) :: envOnnx), int64Inits, deqEnv) := by
            unfold evalOnnxNode
            simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ, hDisjD, hOp]
            unfold evalOnnxBatchNorm
            simp only [hOpset, hArity, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure,
              hAttrs, hOutNe, hNotDupOnnx, hXOnnx, hScInitFp16, hBInitFp16, hMeanInitFp16, hVarInitFp16,
              Option.isNone_some, hScOnnx, hBOnnx, hMeanOnnx, hVarOnnx]
            rcases hShCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
            · have hBnd4 : (c == 0 || h == 0 || w == 0 || c > 65535 || h > 65535 || w > 65535) = false := by
                simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
              simp only [hXSh, hBnd4, Bool.false_eq_true, ↓reduceIte, hScSh, hBSh, hMeanSh, hVarSh,
                bne_self_eq_false]
              have hScR : evalReshape #[1, c, 1, 1]
                  { shape := scaleSpec.shape, data := fun idx => (f16BytesToWords scaleSpec.fp16Bytes).getD idx.val 0x0000 } =
                  some scaleT := hScRsh
              have hBR : evalReshape #[1, c, 1, 1]
                  { shape := bSpec.shape, data := fun idx => (f16BytesToWords bSpec.fp16Bytes).getD idx.val 0x0000 } =
                  some biasConst := hBRsh
              have hMeanR : evalReshape #[1, c, 1, 1]
                  { shape := meanSpec.shape, data := fun idx => (f16BytesToWords meanSpec.fp16Bytes).getD idx.val 0x0000 } =
                  some meanConst := hMeanRsh
              have hVarR : evalReshape #[1, c, 1, 1]
                  { shape := varSpec.shape, data := fun idx => (f16BytesToWords varSpec.fp16Bytes).getD idx.val 0x0000 } =
                  some varT := hVarRsh
              simp only [hScR, hBR, hMeanR, hVarR, hVarEps, hInvStd, hFusedScale, hEvalSub, hEvalMul, hEvalAdd]
            · have hBnd3 : (c == 0 || w == 0 || c > 65535 || w > 65535) = false := by
                simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
              simp only [hXSh, hBnd3, Bool.false_eq_true, ↓reduceIte, hScSh, hBSh, hMeanSh, hVarSh,
                bne_self_eq_false]
              have hScR : evalReshape #[1, c, 1]
                  { shape := scaleSpec.shape, data := fun idx => (f16BytesToWords scaleSpec.fp16Bytes).getD idx.val 0x0000 } =
                  some scaleT := hScRsh
              have hBR : evalReshape #[1, c, 1]
                  { shape := bSpec.shape, data := fun idx => (f16BytesToWords bSpec.fp16Bytes).getD idx.val 0x0000 } =
                  some biasConst := hBRsh
              have hMeanR : evalReshape #[1, c, 1]
                  { shape := meanSpec.shape, data := fun idx => (f16BytesToWords meanSpec.fp16Bytes).getD idx.val 0x0000 } =
                  some meanConst := hMeanRsh
              have hVarR : evalReshape #[1, c, 1]
                  { shape := varSpec.shape, data := fun idx => (f16BytesToWords varSpec.fp16Bytes).getD idx.val 0x0000 } =
                  some varT := hVarRsh
              simp only [hScR, hBR, hMeanR, hVarR, hVarEps, hInvStd, hFusedScale, hEvalSub, hEvalMul, hEvalAdd]
          have hAddNd' : evalNode onnxCoreQuantSem env5 {
              name := baseName, op := .elemBinary .add,
              inputs := #[nextVid + 4, nextVid + 2],
              outputs := #[(nextVid + 5, { shape := xShape.toArray, dtype := .fp16 })]
            } = some (Env.set env5 (nextVid + 5) (liftFp16Tensor (liftOnnxToCoreTensorVal yVal))) := by
            rw [hLiftY]; exact hAddNd
          have hFin := st5.finishSingleNoLut hRel hYSh hOutDims hNotDupOnnx hEvalNd _
            (fun _ h => by cases h) hAddNd' (fun _ => hYNN)
          simpa [List.append_assoc, baseName, paramSh, fusedScaleWords, fusedScaleBytes] using hFin

end Vane.Proofs.E2E
