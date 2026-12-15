module

public import Vane.Proofs.E2E.SimHelpersM73
import all Vane.Frontend.Lower
import all Vane.Spec.CoreFp16Sem
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.Surface

public section

/-!
# M7.3 ONNX → CoreIR Per-Op Simulation Lemmas (`Vane.Proofs.E2E.SimM73`)

Per-op simulation lemmas for M7.3 operators built on `CoreMacroState` and the M7.3 primitive step
lemmas in `Vane.Proofs.E2E.SimHelpersM73`:
- `lowerGelu_sim` (`Gelu`, opset ≥ 20, `approximate = "none"`)
- `lowerReciprocal_sim` (`Reciprocal`)
- `lowerSqrt_sim` (`Sqrt`)
- `lowerReduceMean_sim` (`ReduceMean`, opset `< 18` & `≥ 18`, `keepdims ∈ {0, 1}`,
  `noop_with_empty_axes ∈ {0, 1}`, unit batch axis elision, bridged reshape squeeze)
- `lowerSoftmax_sim` (`Softmax`, opset ≥ 13, 5-op CoreIR macro)
- `lowerLayerNorm_sim` (`LayerNormalization`, opset ≥ 17, 8/9-op CoreIR macro with FP16 initializer
  or runtime activation `Scale`/`B`)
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

private theorem checkOutputsDisjoint_single {int64Inits : OnnxInt64InitMap}
    {outs : Array String} (hSz : outs.size = 1) (hOutNe : outs[0]!.isEmpty = false)
    (hDisj : checkOutputsDisjointFromInt64 int64Inits outs.toList = .ok ()) :
    (onnxInt64EnvLookup int64Inits outs[0]!).isSome = false := by
  have hList : outs.toList = [outs[0]!] := by
    cases outs with
    | mk l =>
      dsimp only [Array.size, Array.toList] at hSz ⊢
      match l with
      | [a] => rfl
      | [] | _ :: _ :: _ => simp at hSz
  rw [hList] at hDisj
  unfold checkOutputsDisjointFromInt64 at hDisj
  obtain ⟨hNot, _⟩ := except_ite_throw_ok hDisj
  simp [hOutNe] at hNot
  simp [hNot]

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

private theorem finishReshapeBridged_ext
    {opset : Int} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode} {rest : List OnnxNode}
    {baseNextVid curNextVid nvFinal outVid nextVid' : Nat}
    {mp mp' : OnnxLowerMap} {acc coreNodes emitted rshNds : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore envCur : Env CoreQuantScalar}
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
    (hEvalNd : evalOnnxNodeExtended opset int64Inits envOnnx nd = .ok ((outName, yOnnx) :: envOnnx))
    (hYNN : AllNonNaN mp envOnnx → ∀ idx, isF16NaN (yOnnx.data idx) = false)
    (ih : ∀ (envCore1 : Env CoreQuantScalar),
      LowerEnvRel nvFinal ((outName, outVid, outShape, false) :: mp) ((outName, yOnnx) :: envOnnx) envCore1 →
      LowerNodesSimResult opset int64Inits rest nextVid'
        ((outName, outVid, outShape, false) :: mp) mp'
        ((emitted ++ rshNds).reverse ++ acc) coreNodes ((outName, yOnnx) :: envOnnx) envCore1) :
    LowerNodesSimResult opset int64Inits (nd :: rest) nextVid' mp mp' acc coreNodes envOnnx envCore := by
  obtain ⟨envMid, hNvFinal, hLeOut, hNoLut, hEvalOnnxRsh, hLowRsh, hHighRsh⟩ :=
    emitReshapeBridged_sim hEmit hSrcLt hSrcEnv hSrcSh hRshCore
  have hEvalCoreRsh : evalNodes coreFp16QuantSem envCur rshNds =
      some (Env.set envMid outVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
    rw [evalNodes_onnx_eq_core_of_no_lut _ _ hNoLut]; exact hEvalOnnxRsh
  have hStepOnnx : evalNodes onnxCoreQuantSem envCore (emitted ++ rshNds) =
      some (Env.set envMid outVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
    rw [evalNodes_append, st.hOnnx]; exact hEvalOnnxRsh
  have hStepNN : AllNonNaN mp envOnnx →
      evalNodes coreFp16QuantSem envCore (emitted ++ rshNds) =
        some (Env.set envMid outVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) ∧
      ∀ idx, isF16NaN (yOnnx.data idx) = false := fun hNN =>
    ⟨by rw [evalNodes_append, st.hCoreNN hNN]; exact hEvalCoreRsh, hYNN hNN⟩
  have hRel' : LowerEnvRel nvFinal ((outName, outVid, outShape, false) :: mp)
      ((outName, yOnnx) :: envOnnx)
      (Env.set envMid outVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
    rw [hNvFinal]
    exact lowerEnvRel_step_mid (outName := outName) (yOnnx := yOnnx) false
      hRel (Nat.le_trans st.hLe hLeOut)
      (fun v hv => (hLowRsh v (Nat.lt_of_lt_of_le hv st.hLe)).trans (st.hFrameLow v hv))
      (fun v hv => (hHighRsh v hv).trans
        ((st.hFrameHigh v (Nat.le_trans hLeOut hv)).trans
          (hRel.2.2 v (Nat.le_trans st.hLe (Nat.le_trans hLeOut hv))).symm))
      hYSh (fun _ => hOutDims)
  exact lowerOnnxNodes_sim_compose_ext (emitted := emitted ++ rshNds) (envMid := envMid)
    hEvalNd hStepOnnx hStepNN (ih _ hRel')

-- ============================================================================
-- 1. Gelu (opset ≥ 20)
-- ============================================================================

theorem lowerGelu_sim
    {opset : Int} {inits : List OnnxInitSpec} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode} {rest : List OnnxNode}
    {nextVid nv1 nextVid' : Nat} {mp mp1 mp' : OnnxLowerMap}
    {acc coreNds coreNodes : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisj : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Gelu")
    (hStep : lowerGelu opset nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hTail : lowerOnnxNodes opset inits int64Inits nv1 mp1 rest (coreNds.reverse ++ acc) = .ok (nextVid', mp', coreNodes))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx)
    (ih : ∀ nextVid mp acc envOnnx envCore,
      lowerOnnxNodes opset inits int64Inits nextVid mp rest acc = .ok (nextVid', mp', coreNodes) →
      LowerEnvRel nextVid mp envOnnx envCore →
      InitEnvMatch inits envOnnx →
      LowerNodesSimResult opset int64Inits rest nextVid' mp mp' acc coreNodes envOnnx envCore) :
    LowerNodesSimResult opset int64Inits (nd :: rest) nextVid' mp mp' acc coreNodes envOnnx envCore := by
  unfold lowerGelu at hStep
  obtain ⟨hOpset, hStep⟩ := except_ite_prop_throw_ok hStep
  obtain ⟨hArity, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨⟨⟩, hAttrs, hStep⟩ := except_bind_ok hStep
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
  have hEvalNd : evalOnnxNodeExtended opset int64Inits envOnnx nd =
      .ok ((nd.outputs[0]!, yOnnx) :: envOnnx) := by
    unfold evalOnnxNodeExtended
    simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisj, hOp]
    unfold evalOnnxGelu
    simp only [hOpset, hArity, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hAttrs,
      hOutNe, hNotDupOnnx, hOnnxIn, hEvalLut, pure, Except.pure]
  exact (CoreMacroState.init hRel).finishSingle hRel hYSh (validateCoreLutShape_dimsSome hVal)
    hEvalNd _ hNdOnnx (fun _ => hNdCore) (fun _ => hYNN)
    (fun hRel1 => ih _ _ _ _ _ (by simpa [nodeName] using hTail) hRel1
      (initEnvMatch_cons hInit hNotDupOnnx))

-- ============================================================================
-- 2. Reciprocal
-- ============================================================================

theorem lowerReciprocal_sim
    {opset : Int} {inits : List OnnxInitSpec} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode} {rest : List OnnxNode}
    {nextVid nv1 nextVid' : Nat} {mp mp1 mp' : OnnxLowerMap}
    {acc coreNds coreNodes : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisj : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Reciprocal")
    (hStep : lowerReciprocal nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hTail : lowerOnnxNodes opset inits int64Inits nv1 mp1 rest (coreNds.reverse ++ acc) = .ok (nextVid', mp', coreNodes))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx)
    (ih : ∀ nextVid mp acc envOnnx envCore,
      lowerOnnxNodes opset inits int64Inits nextVid mp rest acc = .ok (nextVid', mp', coreNodes) →
      LowerEnvRel nextVid mp envOnnx envCore →
      InitEnvMatch inits envOnnx →
      LowerNodesSimResult opset int64Inits rest nextVid' mp mp' acc coreNodes envOnnx envCore) :
    LowerNodesSimResult opset int64Inits (nd :: rest) nextVid' mp mp' acc coreNodes envOnnx envCore := by
  unfold lowerReciprocal at hStep
  obtain ⟨hArity, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨hAttrs, hStep⟩ := except_ite_throw_ok hStep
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
  have hEvalNd : evalOnnxNodeExtended opset int64Inits envOnnx nd =
      .ok ((nd.outputs[0]!, yOnnx) :: envOnnx) := by
    unfold evalOnnxNodeExtended
    simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisj, hOp]
    unfold evalOnnxReciprocal
    simp only [hArity, hAttrs, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
      hOutNe, hNotDupOnnx, hOnnxIn, hEvalLut, pure, Except.pure]
  exact (CoreMacroState.init hRel).finishSingle hRel hYSh (validateCoreLutShape_dimsSome hVal)
    hEvalNd _ hNdOnnx (fun _ => hNdCore) (fun _ => hYNN)
    (fun hRel1 => ih _ _ _ _ _ (by simpa [nodeName] using hTail) hRel1
      (initEnvMatch_cons hInit hNotDupOnnx))

-- ============================================================================
-- 3. Sqrt
-- ============================================================================

theorem lowerSqrt_sim
    {opset : Int} {inits : List OnnxInitSpec} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode} {rest : List OnnxNode}
    {nextVid nv1 nextVid' : Nat} {mp mp1 mp' : OnnxLowerMap}
    {acc coreNds coreNodes : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisj : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Sqrt")
    (hStep : lowerSqrt nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hTail : lowerOnnxNodes opset inits int64Inits nv1 mp1 rest (coreNds.reverse ++ acc) = .ok (nextVid', mp', coreNodes))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx)
    (ih : ∀ nextVid mp acc envOnnx envCore,
      lowerOnnxNodes opset inits int64Inits nextVid mp rest acc = .ok (nextVid', mp', coreNodes) →
      LowerEnvRel nextVid mp envOnnx envCore →
      InitEnvMatch inits envOnnx →
      LowerNodesSimResult opset int64Inits rest nextVid' mp mp' acc coreNodes envOnnx envCore) :
    LowerNodesSimResult opset int64Inits (nd :: rest) nextVid' mp mp' acc coreNodes envOnnx envCore := by
  unfold lowerSqrt at hStep
  obtain ⟨hArity, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨hAttrs, hStep⟩ := except_ite_throw_ok hStep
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
  have hEvalNd : evalOnnxNodeExtended opset int64Inits envOnnx nd =
      .ok ((nd.outputs[0]!, yOnnx) :: envOnnx) := by
    unfold evalOnnxNodeExtended
    simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisj, hOp]
    unfold evalOnnxSqrt
    simp only [hArity, hAttrs, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
      hOutNe, hNotDupOnnx, hOnnxIn, hEvalLut, pure, Except.pure]
  exact (CoreMacroState.init hRel).finishSingle hRel hYSh (validateCoreLutShape_dimsSome hVal)
    hEvalNd _ hNdOnnx (fun _ => hNdCore) (fun _ => hYNN)
    (fun hRel1 => ih _ _ _ _ _ (by simpa [nodeName] using hTail) hRel1
      (initEnvMatch_cons hInit hNotDupOnnx))

-- ============================================================================
-- 4. ReduceMean (opset < 18 & ≥ 18)
-- ============================================================================

private theorem all_pos_of_logicalToDims? {sh : List Nat} {d : TensorDims}
    (h : logicalToDims? sh = some d) : sh.all (· > 0) = true := by
  unfold logicalToDims? at h
  split at h <;> (try cases h)
  · split at h <;> (try cases h)
    rename_i hp; simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; omega
  · split at h <;> (try cases h)
    rename_i hp; simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; omega
  · split at h <;> (try cases h)
    rename_i hp
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; omega

private theorem all_pos_of_onnxShapeToDims?_isSome {sh : List Nat}
    (h : (onnxShapeToDims? sh).isSome = true) : sh.all (· > 0) = true := by
  rw [onnxShapeToDims?_eq_logicalToDims?_core] at h
  obtain ⟨d, hD⟩ := Option.isSome_iff_exists.mp h
  have hCore := all_pos_of_logicalToDims? hD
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
    {opset : Int} {inits : List OnnxInitSpec} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode} {rest : List OnnxNode}
    {nextVid nv1 nextVid' : Nat} {mp mp1 mp' : OnnxLowerMap}
    {acc coreNds coreNodes : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisj : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hOp : nd.opType = "ReduceMean")
    (hStep : lowerReduceMean opset int64Inits nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hTail : lowerOnnxNodes opset inits int64Inits nv1 mp1 rest (coreNds.reverse ++ acc) = .ok (nextVid', mp', coreNodes))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx)
    (ih : ∀ nextVid mp acc envOnnx envCore,
      lowerOnnxNodes opset inits int64Inits nextVid mp rest acc = .ok (nextVid', mp', coreNodes) →
      LowerEnvRel nextVid mp envOnnx envCore →
      InitEnvMatch inits envOnnx →
      LowerNodesSimResult opset int64Inits rest nextVid' mp mp' acc coreNodes envOnnx envCore) :
    LowerNodesSimResult opset int64Inits (nd :: rest) nextVid' mp mp' acc coreNodes envOnnx envCore := by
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
      (let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
       let coreInSh := onnxShapeToCoreShape inShape
       if rawAxes.isEmpty && attrs.noopWithEmptyAxes == 1 then
         do
           if !coreInSh.all (· > 0) then
             throw s!"lowerOnnxToCore: ReduceMean invalid input shape {inShape}"
           let outVid := nextVid
           let idNode : IRNode CoreOp := {
             name := baseName
             op := .reshape coreInSh.toArray
             inputs := #[inVid]
             outputs := #[(outVid, { shape := coreInSh.toArray, dtype := .fp16 })]
           }
           pure (nextVid + 1, (nd.outputs[0]!, outVid, inShape, false) :: mp, [idNode])
       else
         do
           let rank := inShape.length
           let sortedAxes : List Nat ←
             if rawAxes.isEmpty then pure (List.range rank)
             else normalizeSortUniqueAxesAux "ReduceMean" rank [] rawAxes.toList
           if sortedAxes.isEmpty then
             throw s!"lowerOnnxToCore: ReduceMean resolved empty reduction axes for rank {rank}"
           let coreAxes :=
             if inShape.getD 0 0 == 1 then sortedAxes.filter (· != 0) else sortedAxes
           if coreAxes.isEmpty then
             if attrs.keepdims == 1 then
               do
                 if !coreInSh.all (· > 0) then
                   throw s!"lowerOnnxToCore: ReduceMean invalid input shape {inShape}"
                 let outVid := nextVid
                 let idNode : IRNode CoreOp := {
                   name := baseName
                   op := .reshape coreInSh.toArray
                   inputs := #[inVid]
                   outputs := #[(outVid, { shape := coreInSh.toArray, dtype := .fp16 })]
                 }
                 pure (nextVid + 1, (nd.outputs[0]!, outVid, inShape, false) :: mp, [idNode])
             else
               let squeezedSh := dropAxesFromShapeAux 0 sortedAxes inShape
               if (onnxShapeToDims? squeezedSh).isNone || !squeezedSh.all (· > 0) ||
                  !coreInSh.all (· > 0) || shapeProd squeezedSh != shapeProd inShape then
                 throw s!"lowerOnnxToCore: ReduceMean keepdims=0 unsupported output shape {squeezedSh} from {inShape}"
               else
                 let outCoreSh := onnxShapeToCoreShape squeezedSh
                 let (nv1', outVid, rshNds) := emitReshapeBridged baseName inVid coreInSh outCoreSh nextVid
                 pure (nv1', (nd.outputs[0]!, outVid, squeezedSh, false) :: mp, rshNds)
           else
             do
               let (redOnnxSh, redCoreSh, emitAxes) ←
                 resolveCoreReduceStep "ReduceMean" .mean inShape coreAxes.toArray
               let redVid := nextVid
               let redNode : IRNode CoreOp := {
                 name := if attrs.keepdims == 1 then baseName else s!"{baseName}_red"
                 op := .reduce .mean emitAxes true 0
                 inputs := #[inVid]
                 outputs := #[(redVid, { shape := redCoreSh.toArray, dtype := .fp16 })]
               }
               if attrs.keepdims == 1 then
                 pure (nextVid + 1, (nd.outputs[0]!, redVid, redOnnxSh, false) :: mp, [redNode])
               else
                 let squeezedSh := dropAxesFromShapeAux 0 sortedAxes inShape
                 if (onnxShapeToDims? squeezedSh).isNone || !squeezedSh.all (· > 0) ||
                    !redCoreSh.all (· > 0) || shapeProd squeezedSh != shapeProd redOnnxSh then
                   throw s!"lowerOnnxToCore: ReduceMean keepdims=0 unsupported output shape {squeezedSh} from {redOnnxSh}"
                 else
                   let outCoreSh := onnxShapeToCoreShape squeezedSh
                   let (nv2, outVid, rshNds) := emitReshapeBridged baseName redVid redCoreSh outCoreSh (nextVid + 1)
                   pure (nv2, (nd.outputs[0]!, outVid, squeezedSh, false) :: mp, redNode :: rshNds)) =
      .ok (nv1, mp1, coreNds) := by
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
    checkOutputsDisjoint_single hOutSz hOutNe hDisj
  have hEvalReduceMeanEq : evalOnnxNodeExtended opset int64Inits envOnnx nd =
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
    unfold evalOnnxNodeExtended
    simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisj, hOp]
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
  by_cases hNoop : (rawAxes.isEmpty && attrs.noopWithEmptyAxes == 1) = true
  · simp only [hNoop, ↓reduceIte] at hBody
    obtain ⟨hPosF, hPure⟩ := except_ite_throw_ok hBody
    cases hPure
    have hPosCore : coreInSh.all (· > 0) = true := by
      revert hPosF; cases coreInSh.all (· > 0) <;> decide
    have hNdOnnx := hIdReshapeNd hPosCore
    have hEvalNd : evalOnnxNodeExtended opset int64Inits envOnnx nd =
        .ok ((nd.outputs[0]!, xOnnx) :: envOnnx) := by
      rw [hEvalReduceMeanEq]
      simp only [hNoop, ↓reduceIte, pure, Except.pure]
    exact (CoreMacroState.init hRel).finishSingle hRel hXSh hInDimsSome hEvalNd _ hNdOnnx
      (fun _ => by rw [evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)]; exact hNdOnnx)
      (fun hNN => allNonNaN_val hNN hLu hOnnxIn)
      (fun hRel1 => ih _ _ _ _ _ (by simpa [baseName, coreInSh] using hTail) hRel1
        (initEnvMatch_cons hInit hNotDupOnnx))
  · have hNoopF : (rawAxes.isEmpty && attrs.noopWithEmptyAxes == 1) = false := Bool.eq_false_iff.mpr hNoop
    simp only [hNoopF, Bool.false_eq_true, ↓reduceIte] at hBody
    have hSortExtract : ∃ sortedAxes : List Nat,
        (rawAxes.isEmpty = true → sortedAxes = List.range inShape.length) ∧
        (rawAxes.isEmpty = false →
          normalizeSortUniqueAxesAux "ReduceMean" inShape.length [] rawAxes.toList = .ok sortedAxes) ∧
        (do
          if sortedAxes.isEmpty then
            throw s!"lowerOnnxToCore: ReduceMean resolved empty reduction axes for rank {inShape.length}"
          let coreAxes :=
            if inShape.getD 0 0 == 1 then sortedAxes.filter (· != 0) else sortedAxes
          if coreAxes.isEmpty then
            if attrs.keepdims == 1 then
              if !coreInSh.all (· > 0) then
                throw s!"lowerOnnxToCore: ReduceMean invalid input shape {inShape}"
              let outVid := nextVid
              let idNode : IRNode CoreOp := {
                name := baseName
                op := .reshape coreInSh.toArray
                inputs := #[inVid]
                outputs := #[(outVid, { shape := coreInSh.toArray, dtype := .fp16 })]
              }
              pure (nextVid + 1, (nd.outputs[0]!, outVid, inShape, false) :: mp, [idNode])
            else
              let squeezedSh := dropAxesFromShapeAux 0 sortedAxes inShape
              if (onnxShapeToDims? squeezedSh).isNone || !squeezedSh.all (· > 0) ||
                 !coreInSh.all (· > 0) || shapeProd squeezedSh != shapeProd inShape then
                throw s!"lowerOnnxToCore: ReduceMean keepdims=0 unsupported output shape {squeezedSh} from {inShape}"
              let outCoreSh := onnxShapeToCoreShape squeezedSh
              let (nv1', outVid, rshNds) := emitReshapeBridged baseName inVid coreInSh outCoreSh nextVid
              pure (nv1', (nd.outputs[0]!, outVid, squeezedSh, false) :: mp, rshNds)
          else
            let (redOnnxSh, redCoreSh, emitAxes) ←
              resolveCoreReduceStep "ReduceMean" .mean inShape coreAxes.toArray
            let redVid := nextVid
            let redNode : IRNode CoreOp := {
              name := if attrs.keepdims == 1 then baseName else s!"{baseName}_red"
              op := .reduce .mean emitAxes true 0
              inputs := #[inVid]
              outputs := #[(redVid, { shape := redCoreSh.toArray, dtype := .fp16 })]
            }
            if attrs.keepdims == 1 then
              pure (nextVid + 1, (nd.outputs[0]!, redVid, redOnnxSh, false) :: mp, [redNode])
            else
              let squeezedSh := dropAxesFromShapeAux 0 sortedAxes inShape
              if (onnxShapeToDims? squeezedSh).isNone || !squeezedSh.all (· > 0) ||
                 !redCoreSh.all (· > 0) || shapeProd squeezedSh != shapeProd redOnnxSh then
                throw s!"lowerOnnxToCore: ReduceMean keepdims=0 unsupported output shape {squeezedSh} from {redOnnxSh}"
              let outCoreSh := onnxShapeToCoreShape squeezedSh
              let (nv2, outVid, rshNds) := emitReshapeBridged baseName redVid redCoreSh outCoreSh (nextVid + 1)
              pure (nv2, (nd.outputs[0]!, outVid, squeezedSh, false) :: mp, redNode :: rshNds)) =
        .ok (nv1, mp1, coreNds) := by
      cases hRE : rawAxes.isEmpty with
      | true =>
        simp only [hRE, ↓reduceIte] at hBody
        exact ⟨List.range inShape.length, fun _ => rfl, (fun h => by cases h), hBody⟩
      | false =>
        simp only [hRE, Bool.false_eq_true, ↓reduceIte] at hBody
        obtain ⟨sa, hSA, hBody⟩ := except_bind_ok hBody
        exact ⟨sa, (fun h => by cases h), fun _ => hSA, hBody⟩
    rcases hSortExtract with ⟨sortedAxes, hSortT, hSortF, hBody⟩
    obtain ⟨hSortNe, hBody⟩ := except_ite_throw_ok hBody
    let coreAxes := if inShape.getD 0 0 == 1 then sortedAxes.filter (· != 0) else sortedAxes
    have hEvalAfterSort : evalOnnxNodeExtended opset int64Inits envOnnx nd =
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
        have hEvalNd : evalOnnxNodeExtended opset int64Inits envOnnx nd =
            .ok ((nd.outputs[0]!, xOnnx) :: envOnnx) := by
          rw [hEvalAfterSort]
          simp only [hCoreEmpty, ↓reduceIte, bind, Except.bind, pure, Except.pure, hKeep]
        exact (CoreMacroState.init hRel).finishSingle hRel hXSh hInDimsSome hEvalNd _ hNdOnnx
          (fun _ => by rw [evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)]; exact hNdOnnx)
          (fun hNN => allNonNaN_val hNN hLu hOnnxIn)
          (fun hRel1 => ih _ _ _ _ _ (by simpa [baseName, coreInSh] using hTail) hRel1
            (initEnvMatch_cons hInit hNotDupOnnx))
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
            have hEvalNd : evalOnnxNodeExtended opset int64Inits envOnnx nd =
                .ok ((nd.outputs[0]!, ySq) :: envOnnx) := by
              rw [hEvalAfterSort]
              simp only [hCoreEmpty, ↓reduceIte, bind, Except.bind, pure, Except.pure,
                hKeepF, Bool.false_eq_true, hRshOnnx]
            exact finishReshapeBridged_ext (CoreMacroState.init hRel) hRel hInLt hCoreIn hLiftXSh
              hEmit hRshCore hYSqSh hSqDims hEvalNd
              (fun hNN idx => by
                have hXNN := allNonNaN_val hNN hLu hOnnxIn
                have hiX : idx.val < shapeProd xOnnx.shape := by
                  have hi := idx.isLt
                  have hp : shapeProd ySq.shape = shapeProd xOnnx.shape := by rw [hYSqSh, hXSh, hProdEq]
                  exact Nat.lt_of_lt_of_eq hi hp
                rw [hYSqData idx.val idx.isLt hiX]
                exact hXNN ⟨idx.val, hiX⟩)
              (fun envC1 hRel1 => ih _ _ _ _ envC1 (by simpa using hTail) hRel1
                (initEnvMatch_cons hInit hNotDupOnnx))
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
        have hEvalNd : evalOnnxNodeExtended opset int64Inits envOnnx nd =
            .ok ((nd.outputs[0]!, yKeep) :: envOnnx) := by
          rw [hEvalAfterSort]
          simp only [hCoreNeEmpty, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
            coreAxes, hEvalRed, hKeep, pure, Except.pure]
        exact (CoreMacroState.init hRel).finishSingle hRel hYKeepSh hRedDims hEvalNd _
          (by simpa [redName, hKeep] using hRedNdOnnx)
          (fun _ => by
            rw [evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)]
            simpa [redName, hKeep] using hRedNdOnnx)
          (fun _ => hYKeepNN)
          (fun hRel1 => ih _ _ _ _ _ (by simpa [redName, baseName, hKeep] using hTail) hRel1
            (initEnvMatch_cons hInit hNotDupOnnx))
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
            have hEvalNd : evalOnnxNodeExtended opset int64Inits envOnnx nd =
                .ok ((nd.outputs[0]!, ySq) :: envOnnx) := by
              rw [hEvalAfterSort]
              simp only [hCoreNeEmpty, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
                coreAxes, hEvalRed, hKeepF, hRshOnnx, pure, Except.pure]
            have st1 := (CoreMacroState.init hRel).stepNoLut
              { name := redName, op := .reduce .mean emitAxes true 0,
                inputs := #[inVid], outputs := #[(nextVid, { shape := redCoreSh.toArray, dtype := .fp16 })] }
              (liftFp16Tensor (liftOnnxToCoreTensorVal yKeep))
              (fun _ h => by cases h) hRedNdOnnx
            exact finishReshapeBridged_ext st1 hRel (Nat.lt_succ_self nextVid)
              (by simp [Env.set]) (by rw [liftOnnxToCoreTensorVal_shape, hYKeepSh, hRedCoreEq])
              hEmit hRshCore hYSqSh hSqDims hEvalNd
              (fun _ idx => by
                have hiK : idx.val < shapeProd yKeep.shape := by
                  have hp : shapeProd ySq.shape = shapeProd yKeep.shape := by rw [hYSqSh, hYKeepSh, hProdEq]
                  exact Nat.lt_of_lt_of_eq idx.isLt hp
                rw [hYSqData idx.val idx.isLt hiK]
                exact hYKeepNN ⟨idx.val, hiK⟩)
              (fun envC1 hRel1 => ih _ _ _ _ envC1
                (by simpa [redName, baseName, hKeepF] using hTail) hRel1
                (initEnvMatch_cons hInit hNotDupOnnx))

-- ============================================================================
-- 5. Softmax (opset ≥ 13, 5-op CoreIR macro)
-- ============================================================================

theorem lowerSoftmax_sim
    {opset : Int} {inits : List OnnxInitSpec} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode} {rest : List OnnxNode}
    {nextVid nv1 nextVid' : Nat} {mp mp1 mp' : OnnxLowerMap}
    {acc coreNds coreNodes : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisj : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Softmax")
    (hStep : lowerSoftmax opset nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hTail : lowerOnnxNodes opset inits int64Inits nv1 mp1 rest (coreNds.reverse ++ acc) = .ok (nextVid', mp', coreNodes))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx)
    (ih : ∀ nextVid mp acc envOnnx envCore,
      lowerOnnxNodes opset inits int64Inits nextVid mp rest acc = .ok (nextVid', mp', coreNodes) →
      LowerEnvRel nextVid mp envOnnx envCore →
      InitEnvMatch inits envOnnx →
      LowerNodesSimResult opset int64Inits rest nextVid' mp mp' acc coreNodes envOnnx envCore) :
    LowerNodesSimResult opset int64Inits (nd :: rest) nextVid' mp mp' acc coreNodes envOnnx envCore := by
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
  have hEvalNd : evalOnnxNodeExtended opset int64Inits envOnnx nd =
      .ok ((nd.outputs[0]!, yOnnx) :: envOnnx) := by
    unfold evalOnnxNodeExtended
    simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisj, hOp]
    unfold evalOnnxSoftmax
    simp only [hOpset, hArity, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hAxis,
      hOutNe, hNotDupOnnx, hOnnxIn, hXSh, hAxBounds, hEvalMax, hEvalSub, hEvalExp,
      hEvalInv, hEvalMul, pure, Except.pure]
  exact st4.finishSingle hRel hYSh (validateCoreLutShape_dimsSome hVal) hEvalNd _ hMulNd
    (fun _ => by rw [evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)]; exact hMulNd)
    (fun _ => hYNN)
    (fun hRel1 => ih _ _ _ _ _ (by simpa [baseName, List.append_assoc] using hTail) hRel1
      (initEnvMatch_cons hInit hNotDupOnnx))

-- ============================================================================
-- 6. LayerNormalization (opset ≥ 17, 8/9-op CoreIR macro)
-- ============================================================================

theorem lowerLayerNorm_sim
    {opset : Int} {inits : List OnnxInitSpec} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode} {rest : List OnnxNode}
    {nextVid nv1 nextVid' : Nat} {mp mp1 mp' : OnnxLowerMap}
    {acc coreNds coreNodes : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisj : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hOp : nd.opType = "LayerNormalization")
    (hStep : lowerLayerNorm opset inits nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hTail : lowerOnnxNodes opset inits int64Inits nv1 mp1 rest (coreNds.reverse ++ acc) = .ok (nextVid', mp', coreNodes))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx)
    (ih : ∀ nextVid mp acc envOnnx envCore,
      lowerOnnxNodes opset inits int64Inits nextVid mp rest acc = .ok (nextVid', mp', coreNodes) →
      LowerEnvRel nextVid mp envOnnx envCore →
      InitEnvMatch inits envOnnx →
      LowerNodesSimResult opset int64Inits rest nextVid' mp mp' acc coreNodes envOnnx envCore) :
    LowerNodesSimResult opset int64Inits (nd :: rest) nextVid' mp mp' acc coreNodes envOnnx envCore := by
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
             prepareLayerNormParam s!"{baseName}_scale" inits nextVid nd.inputs[1]! scaleVid scaleShape scaleIsConst xShape coreSh
           let (nv2, biasUseVid?, biasPrepNds) ←
             match biasInfo? with
             | none => pure (nvS, none, [])
             | some (bName, bVid, bShape, bIsConst) =>
               let (nvB, bUseVid, _, bPrepNds) ←
                 prepareLayerNormParam s!"{baseName}_bias" inits nvS bName bVid bShape bIsConst xShape coreSh
               pure (nvB, some bUseVid, bPrepNds)
           let coreTy : TensorType := { shape := coreSh.toArray, dtype := .fp16 }
           let redTy : TensorType := { shape := redCoreSh.toArray, dtype := .fp16 }
           let vMean := nv2
           let vDiff := nv2 + 1
           let vSq := nv2 + 2
           let vVar := nv2 + 3
           let vVarEps := nv2 + 4
           let vInvStd := nv2 + 5
           let vNorm := nv2 + 6
           let vScaled := nv2 + 7
           let meanNd : IRNode CoreOp := { name := s!"{baseName}_mean", op := .reduce .mean emitAxes true 0, inputs := #[xVid], outputs := #[(vMean, redTy)] }
           let subNd : IRNode CoreOp := { name := s!"{baseName}_sub", op := .elemBinary .sub, inputs := #[xVid, vMean], outputs := #[(vDiff, coreTy)] }
           let sqNd : IRNode CoreOp := { name := s!"{baseName}_sq", op := .elemUnary .square, inputs := #[vDiff], outputs := #[(vSq, coreTy)] }
           let varNd : IRNode CoreOp := { name := s!"{baseName}_var", op := .reduce .mean emitAxes true 0, inputs := #[vSq], outputs := #[(vVar, redTy)] }
           let epsNd : IRNode CoreOp := { name := s!"{baseName}_eps", op := .elemUnary (.scalarAdd epsBits), inputs := #[vVar], outputs := #[(vVarEps, redTy)] }
           let rsqrtNd : IRNode CoreOp := { name := s!"{baseName}_rsqrt", op := .lut (.lut (.rsqrt 0.0)), inputs := #[vVarEps], outputs := #[(vInvStd, redTy)] }
           let normNd : IRNode CoreOp := { name := s!"{baseName}_norm", op := .elemBinary .mul, inputs := #[vDiff, vInvStd], outputs := #[(vNorm, coreTy)] }
           let scaleNd : IRNode CoreOp := { name := if biasUseVid?.isNone then baseName else s!"{baseName}_scale", op := .elemBinary .mul, inputs := #[vNorm, scaleUseVid], outputs := #[(vScaled, coreTy)] }
           let baseNds : List (IRNode CoreOp) := scalePrepNds ++ biasPrepNds ++ [meanNd, subNd, sqNd, varNd, epsNd, rsqrtNd, normNd, scaleNd]
           match biasUseVid? with
           | none => pure (nv2 + 8, (nd.outputs[0]!, vScaled, xShape, false) :: mp, baseNds)
           | some bUseVid =>
             let vOut := nv2 + 8
             let biasNd : IRNode CoreOp := { name := baseName, op := .elemBinary .add, inputs := #[vScaled, bUseVid], outputs := #[(vOut, coreTy)] }
             pure (nv2 + 9, (nd.outputs[0]!, vOut, xShape, false) :: mp, baseNds ++ [biasNd])) =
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
           prepareLayerNormParam s!"{baseName}_bias" inits nvS bName bVid bShape bIsConst xShape coreSh =
             .ok (nv2, bUseVid, bUseSh, biasPrepNds))) ∧
        (let coreTy : TensorType := { shape := coreSh.toArray, dtype := .fp16 }
         let redTy : TensorType := { shape := redCoreSh.toArray, dtype := .fp16 }
         let vMean := nv2
         let vDiff := nv2 + 1
         let vSq := nv2 + 2
         let vVar := nv2 + 3
         let vVarEps := nv2 + 4
         let vInvStd := nv2 + 5
         let vNorm := nv2 + 6
         let vScaled := nv2 + 7
         let meanNd : IRNode CoreOp := { name := s!"{baseName}_mean", op := .reduce .mean emitAxes true 0, inputs := #[xVid], outputs := #[(vMean, redTy)] }
         let subNd : IRNode CoreOp := { name := s!"{baseName}_sub", op := .elemBinary .sub, inputs := #[xVid, vMean], outputs := #[(vDiff, coreTy)] }
         let sqNd : IRNode CoreOp := { name := s!"{baseName}_sq", op := .elemUnary .square, inputs := #[vDiff], outputs := #[(vSq, coreTy)] }
         let varNd : IRNode CoreOp := { name := s!"{baseName}_var", op := .reduce .mean emitAxes true 0, inputs := #[vSq], outputs := #[(vVar, redTy)] }
         let epsNd : IRNode CoreOp := { name := s!"{baseName}_eps", op := .elemUnary (.scalarAdd epsBits), inputs := #[vVar], outputs := #[(vVarEps, redTy)] }
         let rsqrtNd : IRNode CoreOp := { name := s!"{baseName}_rsqrt", op := .lut (.lut (.rsqrt 0.0)), inputs := #[vVarEps], outputs := #[(vInvStd, redTy)] }
         let normNd : IRNode CoreOp := { name := s!"{baseName}_norm", op := .elemBinary .mul, inputs := #[vDiff, vInvStd], outputs := #[(vNorm, coreTy)] }
         let scaleNd : IRNode CoreOp := { name := if biasUseVid?.isNone then baseName else s!"{baseName}_scale", op := .elemBinary .mul, inputs := #[vNorm, scaleUseVid], outputs := #[(vScaled, coreTy)] }
         let baseNds : List (IRNode CoreOp) := scalePrepNds ++ biasPrepNds ++ [meanNd, subNd, sqNd, varNd, epsNd, rsqrtNd, normNd, scaleNd]
         match biasUseVid? with
         | none => (pure (nv2 + 8, (nd.outputs[0]!, vScaled, xShape, false) :: mp, baseNds) : Except String _)
         | some bUseVid =>
           let vOut := nv2 + 8
           let biasNd : IRNode CoreOp := { name := baseName, op := .elemBinary .add, inputs := #[vScaled, bUseVid], outputs := #[(vOut, coreTy)] }
           pure (nv2 + 9, (nd.outputs[0]!, vOut, xShape, false) :: mp, baseNds ++ [biasNd])) =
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
    have hEvalNd : evalOnnxNodeExtended opset int64Inits envOnnx nd =
        .ok ((nd.outputs[0]!, scaledVal) :: envOnnx) := by
      unfold evalOnnxNodeExtended
      simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisj, hOp]
      unfold evalOnnxLayerNorm
      simp only [hOpset, hArity, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure,
        hAttrs, hEpsValid, hEpsFin, hOutNe, hNotDupOnnx, hXOnnx, hScaleOnnx, hBN,
        hXSh, hAxBounds, hScaleSh, hScaleValid, Bool.not_true, hCoreAxNe,
        hEvalMean, hEvalSub, hEvalSq, hEvalVar, epsBits, hEvalEps, hEvalRsqrt, hEvalNorm, hEvalScale]
    exact st9.finishSingle hRel hScaledSh (validateCoreLutShape_dimsSome hValX) hEvalNd _ hScaleNd
      (fun _ => by rw [evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)]; exact hScaleNd)
      (fun _ => hScaledNN)
      (fun hRel1 => ih _ _ _ _ _ (by
        simpa [List.append_assoc, scaleNodeName, baseName, hBUseNone] using hTail) hRel1
        (initEnvMatch_cons hInit hNotDupOnnx))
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
    have hEvalNd : evalOnnxNodeExtended opset int64Inits envOnnx nd =
        .ok ((nd.outputs[0]!, yOnnx) :: envOnnx) := by
      unfold evalOnnxNodeExtended
      simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisj, hOp]
      unfold evalOnnxLayerNorm
      simp only [hOpset, hArity, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure,
        hAttrs, hEpsValid, hEpsFin, hOutNe, hNotDupOnnx, hXOnnx, hScaleOnnx, hBN, hBOnnx,
        hXSh, hAxBounds, hScaleSh, hScaleValid, hBValid, Bool.not_true, hCoreAxNe,
        hEvalMean, hEvalSub, hEvalSq, hEvalVar, epsBits, hEvalEps, hEvalRsqrt, hEvalNorm, hEvalScale,
        hEvalBias]
    exact st10.finishSingle hRel hYSh (validateCoreLutShape_dimsSome hValX) hEvalNd _ hBiasNd
      (fun _ => by rw [evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)]; exact hBiasNd)
      (fun _ => hYNN)
      (fun hRel1 => ih _ _ _ _ _
        (by simpa [List.append_assoc, scaleNodeName, baseName, hBUseSome] using hTail) hRel1
        (initEnvMatch_cons hInit hNotDupOnnx))

end Vane.Proofs.E2E
