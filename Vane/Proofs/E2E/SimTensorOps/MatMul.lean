module

import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimTensorOpsHelpers
public import Vane.Proofs.E2E.SimHelpers.LookupConcat
import Vane.Proofs.E2E.SimHelpers

public section

/-!
# ONNX → CoreIR `lowerMatMul_sim` (`Vane.Proofs.E2E.SimTensorOps.MatMul`)

`lowerMatMul_sim` (2D, 3D, 3D×2D broadcast, 4D, 4D×2D broadcast over activation/const operands) and its single/direct/broadcast helpers. Split from `Vane.Proofs.E2E.SimTensorOps`.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Pool
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 6. `lowerMatMul_sim`
-- ============================================================================

private theorem validateCoreMatMulShapes_ok
    {aCoreSh bCoreSh outCoreSh aShape bShape outErrSh : List Nat}
    {rankTag : String} {isBcast : Bool}
    (h : validateCoreMatMulShapes aCoreSh bCoreSh outCoreSh aShape bShape rankTag isBcast outErrSh = .ok ()) :
    ∃ aD bD outD,
      logicalToDims? aCoreSh = some aD ∧
      logicalToDims? bCoreSh = some bD ∧
      logicalToDims? outCoreSh = some outD ∧
      (parseCoreMatmulModeLogical? false false 0x3c00 aCoreSh bCoreSh outCoreSh aD bD outD).isSome = true := by
  unfold validateCoreMatMulShapes at h
  cases hAD : logicalToDims? aCoreSh with
  | none => simp [hAD] at h
  | some aD =>
    simp only [hAD] at h
    cases hBD : logicalToDims? bCoreSh with
    | none => simp [hBD] at h
    | some bD =>
      simp only [hBD] at h
      cases hOutD : logicalToDims? outCoreSh with
      | none => simp [hOutD] at h
      | some outD =>
        simp only [hOutD] at h
        obtain ⟨hModeNone, _⟩ := except_ite_throw_ok h
        refine ⟨aD, bD, outD, rfl, rfl, rfl, ?_⟩
        cases hM : parseCoreMatmulModeLogical? false false 0x3c00 aCoreSh bCoreSh outCoreSh aD bD outD with
        | none => rw [hM] at hModeNone; cases hModeNone
        | some _ => rfl

private theorem lowerMatMulSingle_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode}
    {nextVid nv1 nv2 : Nat} {mp : OnnxLowerMap}
    {aNds bNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore env1 env2 : Env CoreQuantScalar}
    {aUse bUse : ValueId} {tvAOut tvBOut yOnnx : TensorVal UInt16}
    {outSh : List Nat} {outD : TensorDims}
    (hOutD : logicalToDims? outSh = some outD)
    (hLe1 : nextVid ≤ nv1) (hLe2 : nv1 ≤ nv2) (hAUseLt : aUse < nv1)
    (hNoLutA : ∀ x ∈ aNds, ∀ a, x.op ≠ .lut a)
    (hNoLutB : ∀ x ∈ bNds, ∀ a, x.op ≠ .lut a)
    (hEvalA : evalNodes onnxCoreQuantSem envCore aNds = some env1)
    (hEvalB : evalNodes onnxCoreQuantSem env1 bNds = some env2)
    (hEnv1A : env1 aUse = some (liftFp16Tensor tvAOut))
    (hEnv2B : env2 bUse = some (liftFp16Tensor tvBOut))
    (hFrLo1 : ∀ v, v < nextVid → env1 v = envCore v)
    (hFrHi1 : ∀ v, nv1 ≤ v → env1 v = envCore v)
    (hFrLo2 : ∀ v, v < nv1 → env2 v = env1 v)
    (hFrHi2 : ∀ v, nv2 ≤ v → env2 v = env1 v)
    (hEvalMm : evalCoreMatmulVal false false 0x3c00 tvAOut tvBOut { shape := outSh.toArray, dtype := .fp16 } = some [yOnnx])
    (hYSh : yOnnx.shape = outSh)
    (hYNN : ∀ idx, isF16NaN (yOnnx.data idx) = false)
    (hNotDupOnnx : (onnxValEnvLookup envOnnx nd.outputs[0]!).isSome = false)
    (hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
      .ok (((nd.outputs[0]!, yOnnx) :: envOnnx), int64Inits, deqEnv))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid (nv2 + 1) mp
      ((nd.outputs[0]!, nv2, outSh, false) :: mp)
      (aNds ++ bNds ++ [({
          name := if nd.name.isEmpty then nd.outputs[0]! else nd.name
          op := .matmul false false 0x3c00
          inputs := #[aUse, bUse]
          outputs := #[(nv2, { shape := outSh.toArray, dtype := .fp16 })]
        } : IRNode CoreOp)]) deqEnv envOnnx envCore := by
  have hEnv2A : env2 aUse = some (liftFp16Tensor tvAOut) := by rw [hFrLo2 aUse hAUseLt]; exact hEnv1A
  have hLiftY : liftOnnxToCoreTensorVal yOnnx = yOnnx :=
    liftOnnxToCoreTensorVal_of_logicalToDims (hYSh.symm ▸ hOutD)
  let outName := nd.outputs[0]!
  let mmNode : IRNode CoreOp := {
    name := if nd.name.isEmpty then outName else nd.name
    op := .matmul false false 0x3c00
    inputs := #[aUse, bUse]
    outputs := #[(nv2, { shape := outSh.toArray, dtype := .fp16 })]
  }
  have hNdMm : evalNode onnxCoreQuantSem env2 mmNode =
      some (Env.set env2 nv2 (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
    rw [hLiftY]
    exact evalSingleOutputNode_sem onnxCoreQuantSem env2 mmNode
      [liftFp16Tensor tvAOut, liftFp16Tensor tvBOut] nv2 _ yOnnx rfl
      (by simp [mmNode, lookupAll, hEnv2A, hEnv2B])
      (by simp [mmNode, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
            coreFp16QuantEvalCompute, unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor,
            coreFp16EvalCompute, hEvalMm])
      (by simpa using hYSh)
  let st2 := (CoreMacroState.init hRel).appendNoLut hLe1 hNoLutA hEvalA hFrLo1 hFrHi1
    |>.appendNoLut hLe2 hNoLutB hEvalB hFrLo2 hFrHi2
  simpa [List.append_assoc, mmNode, outName] using
    st2.finishSingleNoLut hRel hYSh (by rw [onnxShapeToDims?_of_logicalToDims? hOutD]; rfl)
      hNotDupOnnx hEvalNd mmNode (fun _ h => by cases h) hNdMm (fun _ => hYNN)

private theorem lowerMatMulDirect_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode}
    {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    {aVid bVid : ValueId} {aShape bShape outSh : List Nat} {aIsC bIsC : Bool}
    {rankTag : String} {tvA tvB : TensorVal UInt16}
    (hCore : lowerMatMulCore inits nextVid mp
      (if nd.name.isEmpty then nd.outputs[0]! else nd.name) nd.outputs[0]! nd.inputs[0]! nd.inputs[1]!
      aVid bVid aShape bShape aShape bShape outSh outSh aIsC bIsC none none rankTag = .ok (nv1, mp1, coreNds))
    (hALt : aVid < nextVid) (hBLt : bVid < nextVid)
    (hOnnxA : onnxValEnvLookup envOnnx nd.inputs[0]! = some tvA)
    (hOnnxB : onnxValEnvLookup envOnnx nd.inputs[1]! = some tvB)
    (hCoreA : envCore aVid = some (liftFp16Tensor (if aIsC then tvA else liftOnnxToCoreTensorVal tvA)))
    (hCoreB : envCore bVid = some (liftFp16Tensor (if bIsC then tvB else liftOnnxToCoreTensorVal tvB)))
    (hShA : tvA.shape = aShape) (hShB : tvB.shape = bShape)
    (hNotDupOnnx : (onnxValEnvLookup envOnnx nd.outputs[0]!).isSome = false)
    (hEvalOfMm : ∀ yOnnx,
      evalCoreMatmulVal false false 0x3c00 tvA tvB { shape := outSh.toArray, dtype := .fp16 } = some [yOnnx] →
      evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
        .ok (((nd.outputs[0]!, yOnnx) :: envOnnx), int64Inits, deqEnv))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds deqEnv envOnnx envCore := by
  unfold lowerMatMulCore at hCore
  obtain ⟨⟨⟩, hVal, hS1⟩ := except_bind_ok hCore
  obtain ⟨aD, bD, outD, hAD, hBD, hOutD, hMode⟩ := validateCoreMatMulShapes_ok hVal
  obtain ⟨⟨nvA, aUse, aNds⟩, hPrepA, hS2⟩ := except_bind_ok hS1
  obtain ⟨⟨nvB, bUse, bNds⟩, hPrepB, hS3⟩ := except_bind_ok hS2
  cases hS3
  obtain ⟨env1, tvAOut, hLe1, hAUseLt, hNoLutA, hEvalA, hEnv1A, hAShOut, hAData, hFrLo1, hFrHi1⟩ :=
    prepareMatMulOperand_sim hPrepA hALt hOnnxA hCoreA hShA rfl (logicalToDims?_all_pos hAD) hInit
  have hTvAEq : tvAOut = tvA :=
    tensorVal_ext_u16 (hAShOut.trans hShA.symm) (fun i h1 h2 => hAData i h1 h2)
  rw [hTvAEq] at hEnv1A
  have hCoreB1 : env1 bVid = some (liftFp16Tensor (if bIsC then tvB else liftOnnxToCoreTensorVal tvB)) := by
    rw [hFrLo1 bVid hBLt]; exact hCoreB
  obtain ⟨env2, tvBOut, hLe2, _, hNoLutB, hEvalB, hEnv2B, hBShOut, hBData, hFrLo2, hFrHi2⟩ :=
    prepareMatMulOperand_sim hPrepB (Nat.lt_of_lt_of_le hBLt hLe1) hOnnxB hCoreB1 hShB rfl
      (logicalToDims?_all_pos hBD) hInit
  have hTvBEq : tvBOut = tvB :=
    tensorVal_ext_u16 (hBShOut.trans hShB.symm) (fun i h1 h2 => hBData i h1 h2)
  rw [hTvBEq] at hEnv2B
  obtain ⟨yOnnx, hEvalMm, hYSh, hYNN⟩ :=
    evalCoreMatmulVal_exists_of_parse 0x3c00 tvA tvB outSh aD bD outD
      (hShA.symm ▸ hAD) (hShB.symm ▸ hBD) hOutD (by rw [hShA, hShB]; exact hMode)
  exact lowerMatMulSingle_sim hOutD hLe1 hLe2 hAUseLt hNoLutA hNoLutB hEvalA hEvalB
    hEnv1A hEnv2B hFrLo1 hFrHi1 hFrLo2 hFrHi2 hEvalMm hYSh hYNN hNotDupOnnx
    (hEvalOfMm yOnnx hEvalMm) hRel

private theorem lowerMatMulBcast2D_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode}
    {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    {aVid bVid : ValueId} {aShape outSh : List Nat} {aIsC bIsC is4D : Bool}
    {hA k n : Nat} {rankTag : String} {tvA tvB : TensorVal UInt16}
    (hCore : lowerMatMulCore inits nextVid mp
      (if nd.name.isEmpty then nd.outputs[0]! else nd.name) nd.outputs[0]! nd.inputs[0]! nd.inputs[1]!
      aVid bVid aShape [k, n] aShape (if is4D then [1, hA, k, n] else [hA, k, n]) outSh outSh
      aIsC bIsC (some (is4D, hA, k, n)) none rankTag = .ok (nv1, mp1, coreNds))
    (hALt : aVid < nextVid) (hBLt : bVid < nextVid)
    (hOnnxA : onnxValEnvLookup envOnnx nd.inputs[0]! = some tvA)
    (hOnnxB : onnxValEnvLookup envOnnx nd.inputs[1]! = some tvB)
    (hCoreA : envCore aVid = some (liftFp16Tensor (if aIsC then tvA else liftOnnxToCoreTensorVal tvA)))
    (hCoreB : envCore bVid = some (liftFp16Tensor (if bIsC then tvB else liftOnnxToCoreTensorVal tvB)))
    (hShA : tvA.shape = aShape) (hShB : tvB.shape = [k, n])
    (hNotDupOnnx : (onnxValEnvLookup envOnnx nd.outputs[0]!).isSome = false)
    (hEvalOfMm : ∀ (hPosKN : 0 < k * n) yOnnx,
      evalCoreMatmulVal false false 0x3c00 tvA (broadcastMatMulRhs2D is4D hA k n tvB hShB hPosKN)
        { shape := outSh.toArray, dtype := .fp16 } = some [yOnnx] →
      evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
        .ok (((nd.outputs[0]!, yOnnx) :: envOnnx), int64Inits, deqEnv))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds deqEnv envOnnx envCore := by
  unfold lowerMatMulCore at hCore
  obtain ⟨⟨⟩, hVal, hS1⟩ := except_bind_ok hCore
  obtain ⟨aD, bD, outD, hAD, hBD, hOutD, hMode⟩ := validateCoreMatMulShapes_ok hVal
  obtain ⟨⟨nvA, aUse, aNds⟩, hPrepA, hS2⟩ := except_bind_ok hS1
  obtain ⟨⟨nvB, bUse, bNds⟩, hPrepB, hS3⟩ := except_bind_ok hS2
  cases hS3
  have hPosB := logicalToDims?_all_pos hBD
  have hPos3 : 0 < hA ∧ 0 < k ∧ 0 < n := by
    cases is4D <;> simp at hPosB
    · exact ⟨hPosB.1, hPosB.2.1, hPosB.2.2⟩
    · exact ⟨hPosB.1, hPosB.2.1, hPosB.2.2⟩
  obtain ⟨env1, tvAOut, hLe1, hAUseLt, hNoLutA, hEvalA, hEnv1A, hAShOut, hAData, hFrLo1, hFrHi1⟩ :=
    prepareMatMulOperand_sim hPrepA hALt hOnnxA hCoreA hShA rfl (logicalToDims?_all_pos hAD) hInit
  have hTvAEq : tvAOut = tvA :=
    tensorVal_ext_u16 (hAShOut.trans hShA.symm) (fun i h1 h2 => hAData i h1 h2)
  rw [hTvAEq] at hEnv1A
  have hCoreB1 : env1 bVid = some (liftFp16Tensor (if bIsC then tvB else liftOnnxToCoreTensorVal tvB)) := by
    rw [hFrLo1 bVid hBLt]; exact hCoreB
  obtain ⟨env2, hLe2, _, hNoLutB, hEvalB, hEnv2B, hFrLo2, hFrHi2⟩ :=
    prepareMatMulBroadcastRhs2D_sim hPrepB hPos3.1 hPos3.2.1 hPos3.2.2
      (Nat.lt_of_lt_of_le hBLt hLe1) hOnnxB hCoreB1 hShB hInit
  have hPosKN : 0 < k * n := Nat.mul_pos hPos3.2.1 hPos3.2.2
  let bCast := broadcastMatMulRhs2D is4D hA k n tvB hShB hPosKN
  have hBCastSh : bCast.shape = (if is4D then [1, hA, k, n] else [hA, k, n]) := rfl
  obtain ⟨yOnnx, hEvalMm, hYSh, hYNN⟩ :=
    evalCoreMatmulVal_exists_of_parse 0x3c00 tvA bCast outSh aD bD outD
      (hShA.symm ▸ hAD) (hBCastSh.symm ▸ hBD) hOutD (by rw [hShA, hBCastSh]; exact hMode)
  exact lowerMatMulSingle_sim hOutD hLe1 hLe2 hAUseLt hNoLutA hNoLutB hEvalA hEvalB
    hEnv1A hEnv2B hFrLo1 hFrHi1 hFrLo2 hFrHi2 hEvalMm hYSh hYNN hNotDupOnnx
    (hEvalOfMm hPosKN yOnnx hEvalMm) hRel

theorem lowerMatMul_sim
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
    (hOpMm : nd.opType = "MatMul")
    (hStep : lowerMatMul inits nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds deqEnv envOnnx envCore := by
  unfold lowerMatMul at hStep
  obtain ⟨hArity, hS1⟩ := except_ite_throw_ok hStep
  obtain ⟨hAttrs, hS2⟩ := except_ite_throw_ok hS1
  obtain ⟨⟨⟩, hFresh, hS3⟩ := except_bind_ok hS2
  obtain ⟨hOutNonEmpty, hNotDup⟩ := checkOutFresh_ok hFresh
  obtain ⟨⟨aVid, aShape, aIsC⟩, hAAny, hS4⟩ := except_bind_ok hS3
  obtain ⟨⟨bVid, bShape, bIsC⟩, hBAny, hS5⟩ := except_bind_ok hS4
  have hLuA := lookupAnyTensor_ok hAAny
  have hLuB := lookupAnyTensor_ok hBAny
  obtain ⟨hALt, tvA, hOnnxA, hCoreA, hShA, _⟩ := hRel.2.1 nd.inputs[0]! aVid aShape aIsC hLuA
  obtain ⟨hBLt, tvB, hOnnxB, hCoreB, hShB, _⟩ := hRel.2.1 nd.inputs[1]! bVid bShape bIsC hLuB
  let outName := nd.outputs[0]!
  have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
    rw [← hRel.1 outName]; exact hNotDup
  have hEvalWrap : ∀ yOnnx, evalOnnxMatMul envOnnx nd = .ok ((outName, yOnnx) :: envOnnx) →
      evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
        .ok (((outName, yOnnx) :: envOnnx), int64Inits, deqEnv) := by
    intro y h
    unfold evalOnnxNode
    simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ, hDisjD,
      hOpMm, h, pure, Except.pure]
  cases hA : aShape with
  | nil => rw [hA] at hS5; cases hS5
  | cons a0 rA1 =>
    cases rA1 with
    | nil => rw [hA] at hS5; cases hS5
    | cons a1 rA2 =>
      cases rA2 with
      | nil =>
        -- Case 1: 2D `[m, k] × [k, n]`
        cases hB : bShape with
        | nil => rw [hA, hB] at hS5; cases hS5
        | cons b0 rB1 =>
          cases rB1 with
          | nil => rw [hA, hB] at hS5; cases hS5
          | cons b1 rB2 =>
            cases rB2 with
            | cons _ _ => rw [hA, hB] at hS5; cases hS5
            | nil =>
              rw [hA] at hShA; rw [hB] at hShB; rw [hA, hB] at hS5
              obtain ⟨hKNe, hS6⟩ := except_ite_throw_ok hS5
              have hKeq : a1 = b0 := by simpa [bne_eq_false_iff_eq] using hKNe
              subst hKeq
              unfold lowerMatMulCore at hS6
              obtain ⟨⟨⟩, hVal, hS7⟩ := except_bind_ok hS6
              obtain ⟨aD, bD, outD, hAD, hBD, hOutD, hMode⟩ := validateCoreMatMulShapes_ok hVal
              obtain ⟨⟨nvA, aUse, aNds⟩, hPrepA, hS8⟩ := except_bind_ok hS7
              obtain ⟨⟨nvB, bUse, bNds⟩, hPrepB, hS9⟩ := except_bind_ok hS8
              have hPosA := logicalToDims?_all_pos hAD
              have hPosB := logicalToDims?_all_pos hBD
              have hPosOut := logicalToDims?_all_pos hOutD
              obtain ⟨env1, tvAOut, hLe1, hAUseLt, hNoLutA, hEvalA, hEnv1A, hAShOut, hAData, hFrLo1, hFrHi1⟩ :=
                prepareMatMulOperand_sim hPrepA hALt hOnnxA hCoreA hShA (by simp [shapeProd]) hPosA hInit
              have hCoreB1 : env1 bVid = some (liftFp16Tensor (if bIsC then tvB else liftOnnxToCoreTensorVal tvB)) := by
                rw [hFrLo1 bVid hBLt]; exact hCoreB
              obtain ⟨env2, tvBOut, hLe2, hBUseLt, hNoLutB, hEvalB, hEnv2B, hBShOut, hBData, hFrLo2, hFrHi2⟩ :=
                prepareMatMulOperand_sim hPrepB (Nat.lt_of_lt_of_le hBLt hLe1) hOnnxB hCoreB1 hShB
                  (by simp [shapeProd]) hPosB hInit
              obtain ⟨y3, hEvalMm, hY3Sh, hY3NN⟩ :=
                evalCoreMatmulVal_exists_of_parse 0x3c00 tvAOut tvBOut [1, a0, b1] aD bD outD
                  (hAShOut.symm ▸ hAD) (hBShOut.symm ▸ hBD) hOutD (by rw [hAShOut, hBShOut]; exact hMode)
              have hProdY : shapeProd [a0, b1] = shapeProd y3.shape := by rw [hY3Sh]; simp [shapeProd]
              let yOnnx : TensorVal UInt16 := {
                shape := [a0, b1]
                data := fun idx => y3.data ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt hProdY⟩
              }
              have hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
                  .ok (((outName, yOnnx) :: envOnnx), int64Inits, deqEnv) := by
                apply hEvalWrap
                unfold evalOnnxMatMul
                simp only [bind, Except.bind, hArity, hAttrs, outName, hOutNonEmpty, hNotDupOnnx,
                  Bool.false_eq_true, ↓reduceIte, hOnnxA, hOnnxB]
                split
                · rename_i m_o k_o kB_o n_o hAO hBO
                  have hA2 := hAO.symm.trans hShA
                  have hB2 := hBO.symm.trans hShB
                  rcases List.cons.inj hA2 with ⟨rfl, hA3⟩; rcases List.cons.inj hA3 with ⟨rfl, _⟩
                  rcases List.cons.inj hB2 with ⟨rfl, hB3⟩; rcases List.cons.inj hB3 with ⟨rfl, _⟩
                  simp only [↓reduceDIte]
                  have hAEq : ∀ (hP : ∀ idx : Fin (shapeProd [1, m_o, kB_o]), idx.val < shapeProd tvA.shape),
                      (⟨[1, m_o, kB_o], fun idx => tvA.data ⟨idx.val, hP idx⟩⟩ : TensorVal UInt16) = tvAOut := fun hP =>
                    tensorVal_ext_u16 hAShOut.symm (fun i h1 h2 => (hAData i h2 (hP ⟨i, h1⟩)).symm)
                  have hBEq : ∀ (hP : ∀ idx : Fin (shapeProd [1, kB_o, n_o]), idx.val < shapeProd tvB.shape),
                      (⟨[1, kB_o, n_o], fun idx => tvB.data ⟨idx.val, hP idx⟩⟩ : TensorVal UInt16) = tvBOut := fun hP =>
                    tensorVal_ext_u16 hBShOut.symm (fun i h1 h2 => (hBData i h2 (hP ⟨i, h1⟩)).symm)
                  rw [hAEq, hBEq, hEvalMm]; dsimp only; rw [dite_eq_left hY3Sh]; rfl
                · rename_i h1 m k h2 kB n hAO _; rw [hShA] at hAO; cases hAO
                · rename_i h1 m k kB n hAO _; rw [hShA] at hAO; cases hAO
                · rename_i h1 m k h2 kB n hAO _; rw [hShA] at hAO; cases hAO
                · rename_i h1 m k kB n hAO _; rw [hShA] at hAO; cases hAO
                · rename_i hC1 hC2 hC3 hC4 hC5; exact absurd hShB (hC1 _ _ _ _ hShA)
              have hEnv2A : env2 aUse = some (liftFp16Tensor tvAOut) := by rw [hFrLo2 aUse hAUseLt]; exact hEnv1A
              let baseName := if nd.name.isEmpty then outName else nd.name
              let mmNode : IRNode CoreOp := {
                name := if a0 == 1 then s!"{baseName}_mm" else baseName
                op := .matmul false false 0x3c00
                inputs := #[aUse, bUse]
                outputs := #[(nvB, { shape := #[1, a0, b1], dtype := .fp16 })]
              }
              have hNdMm : evalNode onnxCoreQuantSem env2 mmNode = some (Env.set env2 nvB (liftFp16Tensor y3)) :=
                evalSingleOutputNode_sem onnxCoreQuantSem env2 mmNode
                  [liftFp16Tensor tvAOut, liftFp16Tensor tvBOut] nvB _ y3 rfl
                  (by simp [mmNode, lookupAll, hEnv2A, hEnv2B])
                  (by simp [mmNode, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
                        coreFp16QuantEvalCompute, unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor,
                        coreFp16EvalCompute, hEvalMm])
                  (by simpa using hY3Sh)
              have hPosOut2 : 0 < a0 ∧ 0 < b1 := by simp at hPosOut; exact hPosOut
              by_cases hM1 : (a0 == 1) = true
              · simp only [hM1, ↓reduceIte, Option.isSome_some] at hS9
                have hA01 : a0 = 1 := beq_iff_eq.mp hM1
                subst hA01
                cases hEmit : emitReshapeBridged baseName nvB [1, 1, b1] [1, b1] (nvB + 1) with
                | mk nvR pairR =>
                  cases pairR with
                  | mk outVidR rshNds =>
                    rw [show (if nd.name.isEmpty then outName else nd.name) = baseName from rfl, hEmit] at hS9
                    dsimp only at hS9
                    cases hS9
                    have hEvalRsh : evalReshape #[1, b1] y3 = some (liftOnnxToCoreTensorVal yOnnx) := by
                      unfold evalReshape
                      have hPr : shapeProd (#[1, b1] : Array Nat).toList = shapeProd y3.shape := by
                        rw [hY3Sh]; simp [shapeProd]
                      have hPA : (#[1, b1] : Array Nat).all (· > 0) = true := by
                        rw [Array.all_eq_true]; intro i hi; have : i < 2 := hi
                        match i with | 0 => simp | 1 => simp [hPosOut2.2]
                      rw [dite_eq_left hPr, ite_eq_left hPA]
                      apply congrArg some
                      apply tensorVal_ext_u16 (by simp [liftOnnxToCoreTensorVal_shape, yOnnx, onnxShapeToCoreShape])
                      intro i h1 h2; rfl
                    let env3 := Env.set env2 nvB (liftFp16Tensor y3)
                    obtain ⟨env4, hNvEq, hLeOut, hNoLutRsh, hEvalRshNds, hFrLoRsh, hFrHiRsh⟩ :=
                      emitReshapeBridged_sim (envCore := env3) hEmit (by omega) (by simp [env3, Env.set]) hY3Sh hEvalRsh
                    have hEvalOnnxStep : evalNodes onnxCoreQuantSem envCore (aNds ++ bNds ++ [mmNode] ++ rshNds) =
                        some (Env.set env4 outVidR (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
                      rw [evalNodes_append, evalNodes_append, evalNodes_append, hEvalA]
                      simp only [Option.bind_some, hEvalB, evalNodes, hNdMm]
                      exact hEvalRshNds
                    have hNoLutAll : ∀ x ∈ aNds ++ bNds ++ [mmNode] ++ rshNds, ∀ a, x.op ≠ .lut a := by
                      intro x hx a hOp
                      rcases List.mem_append.mp hx with hABM | hR
                      · rcases List.mem_append.mp hABM with hAB | hM
                        · rcases List.mem_append.mp hAB with h1 | h2
                          · exact hNoLutA x h1 a hOp
                          · exact hNoLutB x h2 a hOp
                        · rcases List.mem_singleton.mp hM with rfl; cases hOp
                      · exact hNoLutRsh x hR a hOp
                    have hOutDimsOnnx : (onnxShapeToDims? [1, b1]).isSome = true := by
                      simp [onnxShapeToDims?, logicalToDims?, hPosOut2.2]
                    rw [hNvEq]
                    exact lowerOnnxNodeResult_single (emitted := aNds ++ bNds ++ [mmNode] ++ rshNds) (envMid := env4) (nvMid := outVidR)
                      hRel (by omega)
                      (fun v hv => by
                        rw [hFrLoRsh v (by omega)]
                        simp only [env3, Env.set, beq_false_of_ne (by omega : v ≠ nvB)]
                        exact (hFrLo2 v (Nat.lt_of_lt_of_le hv hLe1)).trans (hFrLo1 v hv))
                      (fun v hv => by
                        rw [hFrHiRsh v hv]
                        simp only [env3, Env.set, beq_false_of_ne (by omega : v ≠ nvB)]
                        exact (hFrHi2 v (by omega)).trans (hFrHi1 v (by omega)))
                      rfl hOutDimsOnnx hNotDupOnnx hEvalNd hEvalOnnxStep
                      (fun _ => ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore _ hNoLutAll]; exact hEvalOnnxStep,
                        fun idx => hY3NN _⟩)
              · have hM1F : (a0 == 1) = false := Bool.eq_false_iff.mpr hM1
                simp only [hM1F, Bool.false_eq_true, ↓reduceIte, Option.isSome_none] at hS9
                cases hS9
                have hA0Ge2 : 2 ≤ a0 := by have := beq_eq_false_iff_ne.mp hM1F; omega
                have hCoreShY : onnxShapeToCoreShape [a0, b1] = [1, a0, b1] := by
                  simp [onnxShapeToCoreShape, hA0Ge2, show 1 ≤ b1 by omega]
                have hY3Eq : y3 = liftOnnxToCoreTensorVal yOnnx := by
                  apply tensorVal_ext_u16
                  · rw [liftOnnxToCoreTensorVal_shape]; exact hY3Sh.trans hCoreShY.symm
                  · intro i h1 h2; rfl
                have hOutDimsOnnx : (onnxShapeToDims? [a0, b1]).isSome = true := by
                  rw [onnxShapeToDims?_eq_logicalToDims?_core, hCoreShY, hOutD]; rfl
                let st2 := (CoreMacroState.init hRel).appendNoLut hLe1 hNoLutA hEvalA hFrLo1 hFrHi1
                  |>.appendNoLut hLe2 hNoLutB hEvalB hFrLo2 hFrHi2
                simpa [List.append_assoc, hM1F, outName, baseName, mmNode] using
                  st2.finishSingleNoLut hRel rfl hOutDimsOnnx hNotDupOnnx hEvalNd mmNode
                    (fun _ h => by cases h) (by rwa [← hY3Eq]) (fun _ _ => hY3NN _)
      | cons a2 rA3 =>
        cases rA3 with
        | nil =>
          -- 3D LHS `[a0, a1, a2]`
          cases hB : bShape with
          | nil => rw [hA, hB] at hS5; cases hS5
          | cons b0 rB1 =>
            cases rB1 with
            | nil => rw [hA, hB] at hS5; cases hS5
            | cons b1 rB2 =>
              cases rB2 with
              | nil =>
                -- Case 3: 3D × 2D broadcast `[hA, m, k] × [k, n]`
                rw [hA] at hShA; rw [hB] at hShB; rw [hA, hB] at hS5
                obtain ⟨hGuard, hS6⟩ := except_ite_throw_ok hS5
                simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne] at hGuard
                obtain ⟨⟨hKeq, _⟩, _⟩ := hGuard
                subst hKeq
                exact lowerMatMulBcast2D_sim (is4D := false) (hA := a0) (k := a2) (n := b1)
                  hS6 hALt hBLt hOnnxA hOnnxB hCoreA hCoreB hShA hShB hNotDupOnnx
                  (fun hP yOnnx hEvalMm => by
                    apply hEvalWrap; unfold evalOnnxMatMul
                    simp only [bind, Except.bind, hArity, hAttrs, outName, hOutNonEmpty, hNotDupOnnx,
                      Bool.false_eq_true, ↓reduceIte, hOnnxA, hOnnxB]
                    split
                    · rename_i m k kB n hAO _; rw [hShA] at hAO; cases hAO
                    · rename_i h1 m k h2 kB n _ hBO; rw [hShB] at hBO; cases hBO
                    · rename_i hA' m' k' kB' n' hAO hBO
                      have hA2 := hAO.symm.trans hShA; have hB2 := hBO.symm.trans hShB
                      rcases List.cons.inj hA2 with ⟨rfl, hA3⟩; rcases List.cons.inj hA3 with ⟨rfl, hA4⟩
                      rcases List.cons.inj hA4 with ⟨rfl, _⟩
                      rcases List.cons.inj hB2 with ⟨rfl, hB3⟩; rcases List.cons.inj hB3 with ⟨rfl, _⟩
                      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hP, ↓reduceDIte]
                      change (match evalCoreMatmulVal false false 0x3c00 tvA
                          (broadcastMatMulRhs2D false hA' kB' n' tvB hShB hP)
                          { shape := #[hA', m', n'], dtype := .fp16 } with
                        | some [y] => pure ((outName, y) :: envOnnx) | _ => _) = _
                      rw [hEvalMm]; rfl
                    · rename_i h1 m k h2 kB n hAO _; rw [hShA] at hAO; cases hAO
                    · rename_i h1 m k kB n hAO _; rw [hShA] at hAO; cases hAO
                    · rename_i hC1 hC2 hC3 hC4 hC5; exact absurd hShB (hC3 _ _ _ _ _ hShA))
                  hRel hInit
              | cons b2 rB3 =>
                cases rB3 with
                | cons _ _ => rw [hA, hB] at hS5; cases hS5
                | nil =>
                  -- Case 2: 3D × 3D `[hA, m, k] × [hA, k, n]`
                  rw [hA] at hShA; rw [hB] at hShB; rw [hA, hB] at hS5
                  obtain ⟨hNe, hS6⟩ := except_ite_throw_ok hS5
                  simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hNe
                  obtain ⟨rfl, rfl⟩ := hNe
                  exact lowerMatMulDirect_sim hS6 hALt hBLt hOnnxA hOnnxB hCoreA hCoreB hShA hShB hNotDupOnnx
                    (fun yOnnx hEvalMm => by
                      apply hEvalWrap; unfold evalOnnxMatMul
                      simp only [bind, Except.bind, hArity, hAttrs, outName, hOutNonEmpty, hNotDupOnnx,
                        Bool.false_eq_true, ↓reduceIte, hOnnxA, hOnnxB]
                      split
                      · rename_i m k kB n hAO _; rw [hShA] at hAO; cases hAO
                      · rename_i hA' m' k' hB' kB' n' hAO hBO
                        have hA2 := hAO.symm.trans hShA; have hB2 := hBO.symm.trans hShB
                        rcases List.cons.inj hA2 with ⟨rfl, hA3⟩; rcases List.cons.inj hA3 with ⟨rfl, hA4⟩
                        rcases List.cons.inj hA4 with ⟨rfl, _⟩
                        rcases List.cons.inj hB2 with ⟨rfl, hB3⟩; rcases List.cons.inj hB3 with ⟨rfl, hB4⟩
                        rcases List.cons.inj hB4 with ⟨rfl, _⟩
                        simp only [bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                        rw [hEvalMm]; rfl
                      · rename_i h1 m k kB n _ hBO; rw [hShB] at hBO; cases hBO
                      · rename_i h1 m k h2 kB n hAO _; rw [hShA] at hAO; cases hAO
                      · rename_i h1 m k kB n hAO _; rw [hShA] at hAO; cases hAO
                      · rename_i hC1 hC2 hC3 hC4 hC5; exact absurd hShB (hC2 _ _ _ _ _ _ hShA))
                    hRel hInit
        | cons a3 rA4 =>
          cases rA4 with
          | cons _ _ => rw [hA] at hS5; cases hS5
          | nil =>
            -- 4D LHS `[a0, a1, a2, a3]`
            cases hA0 : a0 with
            | zero => rw [hA, hA0] at hS5; cases hS5
            | succ a0' =>
              cases a0' with
              | succ _ => rw [hA, hA0] at hS5; cases hS5
              | zero =>
                cases hB : bShape with
                | nil => rw [hA, hA0, hB] at hS5; simp only [Nat.zero_add] at hS5; cases hS5
                | cons b0 rB1 =>
                  cases rB1 with
                  | nil => rw [hA, hA0, hB] at hS5; simp only [Nat.zero_add] at hS5; cases hS5
                  | cons b1 rB2 =>
                    cases rB2 with
                    | nil =>
                      -- Case 5: 4D × 2D broadcast `[1, hA, m, k] × [k, n]`
                      rw [hA, hA0] at hShA; rw [hB] at hShB; rw [hA, hA0, hB] at hS5
                      simp only [Nat.zero_add] at hS5 hShA
                      obtain ⟨hGuard, hS6⟩ := except_ite_throw_ok hS5
                      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne] at hGuard
                      obtain ⟨⟨hKeq, _⟩, _⟩ := hGuard
                      subst hKeq
                      exact lowerMatMulBcast2D_sim (is4D := true) (hA := a1) (k := a3) (n := b1)
                        hS6 hALt hBLt hOnnxA hOnnxB hCoreA hCoreB hShA hShB hNotDupOnnx
                        (fun hP yOnnx hEvalMm => by
                          apply hEvalWrap; unfold evalOnnxMatMul
                          simp only [bind, Except.bind, hArity, hAttrs, outName, hOutNonEmpty, hNotDupOnnx,
                            Bool.false_eq_true, ↓reduceIte, hOnnxA, hOnnxB]
                          split
                          · rename_i m k kB n hAO _; rw [hShA] at hAO; cases hAO
                          · rename_i h1 m k h2 kB n hAO _; rw [hShA] at hAO; cases hAO
                          · rename_i h1 m k kB n hAO _; rw [hShA] at hAO; cases hAO
                          · rename_i h1 m k h2 kB n _ hBO; rw [hShB] at hBO; cases hBO
                          · rename_i hA' m' k' kB' n' hAO hBO
                            have hA2 := hAO.symm.trans hShA; have hB2 := hBO.symm.trans hShB
                            rcases List.cons.inj hA2 with ⟨_, hA3⟩; rcases List.cons.inj hA3 with ⟨rfl, hA4⟩
                            rcases List.cons.inj hA4 with ⟨rfl, hA5⟩; rcases List.cons.inj hA5 with ⟨rfl, _⟩
                            rcases List.cons.inj hB2 with ⟨rfl, hB3⟩; rcases List.cons.inj hB3 with ⟨rfl, _⟩
                            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hP, ↓reduceDIte]
                            change (match evalCoreMatmulVal false false 0x3c00 tvA
                                (broadcastMatMulRhs2D true hA' kB' n' tvB hShB hP)
                                { shape := #[1, hA', m', n'], dtype := .fp16 } with
                              | some [y] => pure ((outName, y) :: envOnnx) | _ => _) = _
                            rw [hEvalMm]; rfl
                          · rename_i hC1 hC2 hC3 hC4 hC5; exact absurd hShB (hC5 _ _ _ _ _ hShA))
                        hRel hInit
                    | cons b2 rB3 =>
                      cases rB3 with
                      | nil => rw [hA, hA0, hB] at hS5; simp only [Nat.zero_add] at hS5; cases hS5
                      | cons b3 rB4 =>
                        cases rB4 with
                        | cons _ _ => rw [hA, hA0, hB] at hS5; simp only [Nat.zero_add] at hS5; cases hS5
                        | nil =>
                          cases hB0 : b0 with
                          | zero => rw [hA, hA0, hB, hB0] at hS5; simp only [Nat.zero_add] at hS5; cases hS5
                          | succ b0' =>
                            cases b0' with
                            | succ _ => rw [hA, hA0, hB, hB0] at hS5; simp only [Nat.zero_add] at hS5; cases hS5
                            | zero =>
                              -- Case 4: 4D × 4D `[1, hA, m, k] × [1, hA, k, n]`
                              rw [hA, hA0] at hShA; rw [hB, hB0] at hShB; rw [hA, hA0, hB, hB0] at hS5
                              simp only [Nat.zero_add] at hS5 hShA hShB
                              obtain ⟨hNe, hS6⟩ := except_ite_throw_ok hS5
                              simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hNe
                              obtain ⟨rfl, rfl⟩ := hNe
                              exact lowerMatMulDirect_sim hS6 hALt hBLt hOnnxA hOnnxB hCoreA hCoreB hShA hShB hNotDupOnnx
                                (fun yOnnx hEvalMm => by
                                  apply hEvalWrap; unfold evalOnnxMatMul
                                  simp only [bind, Except.bind, hArity, hAttrs, outName, hOutNonEmpty, hNotDupOnnx,
                                    Bool.false_eq_true, ↓reduceIte, hOnnxA, hOnnxB]
                                  split
                                  · rename_i m k kB n hAO _; rw [hShA] at hAO; cases hAO
                                  · rename_i h1 m k h2 kB n hAO _; rw [hShA] at hAO; cases hAO
                                  · rename_i h1 m k kB n hAO _; rw [hShA] at hAO; cases hAO
                                  · rename_i hA' m' k' hB' kB' n' hAO hBO
                                    have hA2 := hAO.symm.trans hShA; have hB2 := hBO.symm.trans hShB
                                    rcases List.cons.inj hA2 with ⟨_, hA3⟩; rcases List.cons.inj hA3 with ⟨rfl, hA4⟩
                                    rcases List.cons.inj hA4 with ⟨rfl, hA5⟩; rcases List.cons.inj hA5 with ⟨rfl, _⟩
                                    rcases List.cons.inj hB2 with ⟨_, hB3⟩; rcases List.cons.inj hB3 with ⟨rfl, hB4⟩
                                    rcases List.cons.inj hB4 with ⟨rfl, hB5⟩; rcases List.cons.inj hB5 with ⟨rfl, _⟩
                                    simp only [bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                                    rw [hEvalMm]; rfl
                                  · rename_i h1 m k kB n _ hBO; rw [hShB] at hBO; cases hBO
                                  · rename_i hC1 hC2 hC3 hC4 _; exact absurd hShB (hC4 _ _ _ _ _ _ hShA))
                                hRel hInit

end Vane.Proofs.E2E
