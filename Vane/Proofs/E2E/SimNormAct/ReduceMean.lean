module

import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimNormActHelpers
import Vane.Proofs.E2E.SimTensorOpsHelpers.Bridged
import Vane.Proofs.E2E.SimTensorOpsHelpers.Concat2D
import Vane.Proofs.E2E.SimTensorOpsHelpers.Const
public import Vane.Proofs.E2E.SimHelpers.LookupConcat

public section

/-!
# NormAct ReduceMean (`Vane.Proofs.E2E.SimNormAct.ReduceMean`)

Reshape helpers and `lowerReduceMean_sim`. Split from `Vane.Proofs.E2E.SimNormAct`.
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


theorem evalReshape_of_prod_pos {outSh : List Nat} {tv : TensorVal UInt16}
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

end Vane.Proofs.E2E
