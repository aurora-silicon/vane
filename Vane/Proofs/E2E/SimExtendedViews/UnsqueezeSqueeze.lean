module

import Vane.Proofs.E2E.SimExtendedBase
import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimTensorOpsHelpers.Bridged
import Vane.Proofs.E2E.SimTensorOpsHelpers.Concat2D
import Vane.Proofs.E2E.SimTensorOpsHelpers.Const

import Vane.Proofs.E2E.SimExtendedViews.Helpers
public import Vane.Proofs.E2E.SimExtendedOps.Core

import Vane.Proofs.E2E.SimHelpers
import Vane.Proofs.E2E.SimExtendedHelpers
import Vane.Proofs.E2E.SimExtendedRuntime.State

public section

/-!
# Extended Views Unsqueeze / Squeeze (`Vane.Proofs.E2E.SimExtendedViews.UnsqueezeSqueeze`)

`lowerUnsqueezeExtended_sim` and `lowerSqueezeExtended_sim`. Split from `Vane.Proofs.E2E.SimExtendedViews`.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Proofs.ProofHelpers


-- ============================================================================
-- 6. `lowerUnsqueezeExtended_sim` & `lowerSqueezeExtended_sim`
-- ============================================================================

theorem lowerUnsqueezeExtended_sim
    {opset : Int} {st st' : LowerState} {nds : List (IRNode CoreOp)} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hNotI64 : (decide (nd.inputs.size ≥ 1) && (onnxInt64EnvLookup st.int64Inits nd.inputs[0]!).isSome) = false)
    (hOp : nd.opType = "Unsqueeze")
    (hStep : lowerUnsqueezeExtended opset st nd = .ok (st', nds))
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st st' nd nds evalSt envCore := by
  obtain ⟨hFreshEval, hOutProps⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  unfold lowerUnsqueezeExtended at hStep
  obtain ⟨axesVals, hAxes, h1⟩ := except_bind_ok hStep
  obtain ⟨hAxNe, h2⟩ := except_ite_throw_any h1
  obtain ⟨⟨inVid, inShape⟩, hInAct, h3⟩ := except_bind_ok h2
  obtain ⟨sortedAxes, hSort, h4⟩ := except_bind_ok h3
  have hOut1 : nd.outputs.size = 1 := by
    unfold extractOnnxUnsqueezeAxes at hAxes
    by_cases h13 : opset >= 13
    · simp only [h13, ↓reduceIte] at hAxes
      obtain ⟨hIO, _⟩ := except_ite_throw_any hAxes
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    · simp only [h13, ↓reduceIte] at hAxes
      obtain ⟨hIO, _⟩ := except_ite_throw_any hAxes
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hOutProp := hOutProps nd.outputs[0]! (array_toList_get0_mem hOut1)
  have hOutParts := isNameBoundInState_false_parts hOutProp.2
  have hNotI640 : (decide (nd.inputs.size ≥ 1) && (onnxInt64EnvLookup evalSt.int64Inits nd.inputs[0]!).isSome) = false := by
    rw [← hRel.int64InitsEq]; exact hNotI64
  have hLu := lookupActivation_ok hInAct
  obtain ⟨hInLt, tvIn, hOnnxIn, hCoreIn, hTvSh, hInDimsFn⟩ := hRel.mpValid nd.inputs[0]! inVid inShape false hLu
  simp only [Bool.false_eq_true, ↓reduceIte] at hCoreIn
  let outShape := insertUnitAxesAux 0 sortedAxes (inShape.length + axesVals.size) inShape
  have hSortProps := normalizeSortUniqueAxesAux_props "Unsqueeze" (inShape.length + axesVals.size) [] axesVals.toList
    List.nodup_nil (fun _ hm => by cases hm) hSort
  have hFiltAll : sortedAxes.filter (fun a => decide (0 ≤ a) && decide (a < 0 + (inShape.length + axesVals.size))) = sortedAxes := by
    rw [List.filter_eq_self]
    intro a ha
    have hLt := hSortProps.2.1 a ha
    simp [hLt]
  have hProdOut : shapeProd outShape = shapeProd inShape :=
    shapeProd_insertUnitAxesAux_v 0 sortedAxes (inShape.length + axesVals.size) inShape
      hSortProps.1 (by rw [hFiltAll, hSortProps.2.2]; simp; omega)
  have hInPos : inShape.all (· > 0) = true :=
    onnxShapeToDims?_all_pos (Option.isSome_iff_exists.mp (hInDimsFn rfl)).choose_spec
  have hOutPos : outShape.all (· > 0) = true := insertUnitAxesAux_all_pos 0 sortedAxes _ inShape hInPos
  let yOnnx : TensorVal UInt16 := { shape := outShape, data := fun idx => tvIn.data ⟨idx.val, by rw [hTvSh, ← hProdOut]; exact idx.isLt⟩ }
  have hEvROnnx : evalReshape outShape.toArray tvIn = some yOnnx := by
    unfold evalReshape
    have hP : shapeProd tvIn.shape = shapeProd outShape := by rw [hTvSh, hProdOut]
    have hPosA : outShape.toArray.all (· > 0) = true := by rw [← Array.all_toList]; exact hOutPos
    simp only [List.toList_toArray, hP, ↓reduceDIte, hPosA, ↓reduceIte]; rfl
  have hEvExt : evalOnnxNodeExtended opset evalSt nd = .ok { evalSt with env := (nd.outputs[0]!, yOnnx) :: evalSt.env } := by
    have hAxesE : extractOnnxUnsqueezeAxes opset evalSt.int64Inits nd = .ok axesVals := by
      rw [← hRel.int64InitsEq]; exact hAxes
    unfold evalOnnxNodeExtended evalOnnxUnsqueezeExtended
    simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
      hFreshEval, hOp, hNotI640, hAxesE, hAxNe, hOnnxIn, hTvSh, hSort]
    exact congrArg (fun o => match o with | some y => Except.ok { evalSt with env := (nd.outputs[0]!, y) :: evalSt.env } | none => throw s!"evalOnnxNode: Unsqueeze evaluation failed for {inShape} -> {outShape}") hEvROnnx
  by_cases hRk5 : (outShape.length == 5) = true
  · simp only [outShape] at hRk5
    simp only [hRk5, ↓reduceIte] at h4; cases h4
    have hSvNew := mkRank5ReshapeSymView_valid hEvROnnx hInLt (hInDimsFn rfl) hCoreIn
      (by rw [liftOnnxToCoreTensorVal_shape, hTvSh]) (by rw [hTvSh]) (fun _ _ _ => rfl)
    refine ⟨_, envCore, hEvExt, rfl, lowerStateRel_add_symView hRel hOutParts.1 hSvNew,
      fun hNN => ⟨rfl, ?_⟩⟩
    obtain ⟨tv0, hO0, hNN0⟩ := hNN.1 nd.inputs[0]! inVid inShape hLu
    have hEq : tv0 = tvIn := Option.some.inj (hO0.symm.trans hOnnxIn); subst hEq
    exact allNonNaNExt_add_symView hRel hOutParts.1 hNN (fun i => hNN0 _)
  · have hRkF := Bool.eq_false_iff.mpr hRk5
    simp only [outShape] at hRkF
    simp only [hRkF, Bool.false_eq_true, ↓reduceIte] at h4
    obtain ⟨hOutDimsN, h5⟩ := except_ite_throw_any h4
    have hOutDims : (onnxShapeToDims? outShape).isSome = true := by
      dsimp only [outShape]
      cases hD : onnxShapeToDims? (insertUnitAxesAux 0 sortedAxes (inShape.length + axesVals.size) inShape) with
      | none => simp [hD] at hOutDimsN
      | some _ => rfl
    have hEvRCore : evalReshape (onnxShapeToCoreShape outShape).toArray (liftOnnxToCoreTensorVal tvIn) =
        some (liftOnnxToCoreTensorVal yOnnx) := by
      unfold evalReshape
      have hP : shapeProd (liftOnnxToCoreTensorVal tvIn).shape = shapeProd (onnxShapeToCoreShape outShape) := by
        rw [liftOnnxToCoreTensorVal_shape, shapeProd_onnxShapeToCoreShape, shapeProd_onnxShapeToCoreShape, hTvSh, hProdOut]
      have hPosC : (onnxShapeToCoreShape outShape).toArray.all (· > 0) = true := by
        rw [← Array.all_toList]
        exact logicalToDims?_all_pos ((onnxShapeToDims?_eq_logicalToDims?_core outShape).symm.trans
          (Option.isSome_iff_exists.mp hOutDims).choose_spec)
      simp only [List.toList_toArray, hP, ↓reduceDIte, hPosC, ↓reduceIte, Option.some.injEq]
      apply tensorVal_ext_u16 (by simp [liftOnnxToCoreTensorVal, yOnnx])
      intro _ _ _; rfl
    let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
    cases hEm : emitReshapeBridged baseName inVid (onnxShapeToCoreShape inShape) (onnxShapeToCoreShape outShape) st.nextVid with
    | mk nv1 p1 =>
      rcases p1 with ⟨outVid, rNds⟩
      simp only [baseName, outShape] at hEm
      rw [hEm] at h5; cases h5
      obtain ⟨envMid, rfl, hGe, hNoL, hEvNds, hLo, hHi⟩ :=
        emitReshapeBridged_sim hEm hInLt hCoreIn (by rw [liftOnnxToCoreTensorVal_shape, hTvSh]) hEvRCore
      refine ⟨_, Env.set envMid outVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx)), hEvExt, hEvNds, ?_, fun hNN => ⟨?_, ?_⟩⟩
      · exact lowerStateRel_add_mp_act hRel hOutParts.1
          (Nat.le_trans hGe (Nat.le_succ _)) (Nat.lt_succ_self _)
          rfl hOutDims (Env.set_eq _ _ _)
          (fun v hv => by rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (Nat.lt_of_lt_of_le hv hGe)), hLo v hv])
          (fun v hv => by
            have hGt := Nat.lt_of_lt_of_le (Nat.lt_succ_self outVid) hv
            rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hGt), hHi v (Nat.le_of_lt hGt)]
            exact hRel.freshCore v (Nat.le_trans hGe (Nat.le_of_lt hGt)))
      · rw [evalNodes_onnx_eq_core_of_no_lut envCore rNds hNoL]; exact hEvNds
      · obtain ⟨tv0, hO0, hNN0⟩ := hNN.1 nd.inputs[0]! inVid inShape hLu
        have hEq : tv0 = tvIn := Option.some.inj (hO0.symm.trans hOnnxIn); subst hEq
        exact allNonNaNExt_add_mp_act hRel hOutParts.1 hNN (fun i => hNN0 _)


private theorem squeeze_shape_props {axesVals? : Option (Array Int)} {inShape outShape : List Nat}
    (hPos : inShape.all (· > 0) = true)
    (hComp : (match axesVals? with
      | some axesVals => do
        if axesVals.isEmpty then throw "lowerOnnxToCore: Squeeze axes must be non-empty"
        let sortedAxes ← normalizeSortUniqueAxesAux "Squeeze" inShape.length [] axesVals.toList
        if !sortedAxes.all (fun a => inShape.getD a 0 == 1) then
          throw s!"lowerOnnxToCore: Squeeze cannot squeeze non-unit axis in {inShape}"
        pure (dropAxesFromShapeAux 0 sortedAxes inShape)
      | none => pure (inShape.filter (· != 1))) = .ok outShape) :
    outShape.all (· > 0) = true ∧ shapeProd outShape = shapeProd inShape ∧
    (match axesVals? with
      | some axesVals => do
        if axesVals.isEmpty then throw "evalOnnxNode: Squeeze axes must be non-empty"
        let sortedAxes ← normalizeSortUniqueAxesAux "Squeeze" inShape.length [] axesVals.toList
        if !sortedAxes.all (fun a => inShape.getD a 0 == 1) then
          throw s!"evalOnnxNode: Squeeze cannot squeeze non-unit axis in shape {inShape} with axes {sortedAxes}"
        pure (dropAxesFromShapeAux 0 sortedAxes inShape)
      | none => pure (inShape.filter (· != 1))) = .ok outShape := by
  have hDropAux : ∀ (idx : Nat) (axes sh : List Nat),
      sh.all (· > 0) = true →
      (∀ a ∈ axes, idx ≤ a → sh.getD (a - idx) 0 = 1) →
      (dropAxesFromShapeAux idx axes sh).all (· > 0) = true ∧
      shapeProd (dropAxesFromShapeAux idx axes sh) = shapeProd sh := by
    intro idx axes sh
    induction sh generalizing idx with
    | nil => intro _ _; exact ⟨rfl, rfl⟩
    | cons d rest ih =>
      intro hP hO
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hP
      have hRestO : ∀ a ∈ axes, idx + 1 ≤ a → rest.getD (a - (idx + 1)) 0 = 1 := by
        intro a ha hGe
        have h1 := hO a ha (by omega)
        have hSub : a - idx = (a - (idx + 1)) + 1 := by omega
        rw [hSub, List.getD_cons_succ] at h1; exact h1
      obtain ⟨hRP, hRProd⟩ := ih (idx + 1) hP.2 hRestO
      unfold dropAxesFromShapeAux
      by_cases hC : axes.contains idx = true
      · simp only [hC, ↓reduceIte]
        have hD1 : d = 1 := by
          have := hO idx (List.elem_iff.mp hC) (Nat.le_refl _)
          simpa using this
        refine ⟨hRP, ?_⟩
        rw [hRProd, hD1]; simp [shapeProd]
      · simp only [Bool.eq_false_iff.mpr hC, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by simp [hP.1, hRP], by simp [shapeProd, hRProd]⟩
  have hFiltAux : ∀ sh : List Nat, sh.all (· > 0) = true →
      (sh.filter (· != 1)).all (· > 0) = true ∧ shapeProd (sh.filter (· != 1)) = shapeProd sh := by
    intro sh; induction sh with
    | nil => intro _; exact ⟨rfl, rfl⟩
    | cons d rest ih =>
      intro hP
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hP
      obtain ⟨hRP, hRProd⟩ := ih hP.2
      simp only [List.filter_cons]
      by_cases h1 : d = 1
      · subst h1; simp [shapeProd, hRP, hRProd]
      · have hNe : (d != 1) = true := by simp [bne, beq_false_of_ne h1]
        simp [hNe, hP.1, hRP, shapeProd, hRProd]
  cases axesVals? with
  | none =>
    cases hComp
    obtain ⟨h1, h2⟩ := hFiltAux inShape hPos
    exact ⟨h1, h2, rfl⟩
  | some axesVals =>
    dsimp only at hComp ⊢
    obtain ⟨hNe, h1⟩ := except_ite_throw_any hComp
    obtain ⟨sortedAxes, hSort, h2⟩ := except_bind_ok h1
    obtain ⟨hAll1, h3⟩ := except_ite_throw_any h2
    cases h3
    have hAll1T : sortedAxes.all (fun a => inShape.getD a 0 == 1) = true := by
      simpa [Bool.not_eq_false'] using hAll1
    obtain ⟨hP1, hP2⟩ := hDropAux 0 sortedAxes inShape hPos (fun a ha _ => by
      have := List.all_eq_true.mp hAll1T a ha
      simpa using this)
    refine ⟨hP1, hP2, ?_⟩
    simp only [bind, Except.bind, pure, Except.pure, hNe, Bool.false_eq_true, ↓reduceIte,
      hSort, hAll1T, Bool.not_true]


theorem lowerSqueezeExtended_sim
    {opset : Int} {st st' : LowerState} {nds : List (IRNode CoreOp)} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hNotI64 : (decide (nd.inputs.size ≥ 1) && (onnxInt64EnvLookup st.int64Inits nd.inputs[0]!).isSome) = false)
    (hOp : nd.opType = "Squeeze")
    (hStep : lowerSqueezeExtended opset st nd = .ok (st', nds))
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st st' nd nds evalSt envCore := by
  obtain ⟨hFreshEval, hOutProps⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  unfold lowerSqueezeExtended at hStep
  obtain ⟨axesVals?, hAxes, h1⟩ := except_bind_ok hStep
  have hOut1 : nd.outputs.size = 1 := by
    unfold extractOnnxSqueezeAxes at hAxes
    by_cases h13 : opset >= 13
    · simp only [h13, ↓reduceIte] at hAxes
      obtain ⟨hIO, _⟩ := except_ite_throw_any hAxes
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    · simp only [h13, ↓reduceIte] at hAxes
      obtain ⟨hIO, _⟩ := except_ite_throw_any hAxes
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hOutProp := hOutProps nd.outputs[0]! (array_toList_get0_mem hOut1)
  have hOutParts := isNameBoundInState_false_parts hOutProp.2
  have mkEvalSqueeze : ∀ (x y : TensorVal UInt16) (outShape : List Nat),
      onnxValEnvLookup evalSt.env nd.inputs[0]! = some x →
      (match axesVals? with
        | some axesVals => do
          if axesVals.isEmpty then throw "evalOnnxNode: Squeeze axes must be non-empty"
          let sortedAxes ← normalizeSortUniqueAxesAux "Squeeze" x.shape.length [] axesVals.toList
          if !sortedAxes.all (fun a => x.shape.getD a 0 == 1) then
            throw s!"evalOnnxNode: Squeeze cannot squeeze non-unit axis in shape {x.shape} with axes {sortedAxes}"
          pure (dropAxesFromShapeAux 0 sortedAxes x.shape)
        | none => pure (x.shape.filter (· != 1))) = .ok outShape →
      evalReshape outShape.toArray x = some y →
      evalOnnxNodeExtended opset evalSt nd = .ok { evalSt with env := (nd.outputs[0]!, y) :: evalSt.env } := by
    intro x y outShape hOnnxX hSqSpec hEvR
    have hNotI640 : (decide (nd.inputs.size ≥ 1) && (onnxInt64EnvLookup evalSt.int64Inits nd.inputs[0]!).isSome) = false := by
      rw [← hRel.int64InitsEq]; exact hNotI64
    have hAxesE : extractOnnxSqueezeAxes opset evalSt.int64Inits nd = .ok axesVals? := by
      rw [← hRel.int64InitsEq]; exact hAxes
    unfold evalOnnxNodeExtended evalOnnxSqueezeExtended
    simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
      hFreshEval, hOp, hNotI640, hAxesE, hOnnxX]
    cases axesVals? with
    | none =>
      simp only [pure, Except.pure, Except.ok.injEq] at hSqSpec; subst hSqSpec
      simp only [hEvR]
    | some axesVals =>
      dsimp only at hSqSpec ⊢
      obtain ⟨hEmp, hS1⟩ := except_ite_throw_any hSqSpec
      obtain ⟨sAx, hSAx, hS2⟩ := except_bind_ok hS1
      obtain ⟨hAll1, hS3⟩ := except_ite_throw_any hS2
      cases hS3
      simp only [hEmp, Bool.false_eq_true, ↓reduceIte, hSAx, hAll1, hEvR]
  have finishBridged : ∀ (baseVid : ValueId) (baseSh outShape : List Nat)
      (baseTv tvIn : TensorVal UInt16),
      onnxValEnvLookup evalSt.env nd.inputs[0]! = some tvIn →
      tvIn.shape.all (· > 0) = true →
      (match axesVals? with
        | some axesVals => do
          if axesVals.isEmpty then throw "lowerOnnxToCore: Squeeze axes must be non-empty"
          let sortedAxes ← normalizeSortUniqueAxesAux "Squeeze" tvIn.shape.length [] axesVals.toList
          if !sortedAxes.all (fun a => tvIn.shape.getD a 0 == 1) then
            throw s!"lowerOnnxToCore: Squeeze cannot squeeze non-unit axis in {tvIn.shape}"
          pure (dropAxesFromShapeAux 0 sortedAxes tvIn.shape)
        | none => pure (tvIn.shape.filter (· != 1))) = .ok outShape →
      (onnxShapeToDims? outShape).isSome = true →
      baseVid < st.nextVid →
      envCore baseVid = some (liftFp16Tensor baseTv) →
      baseTv.shape = onnxShapeToCoreShape baseSh →
      shapeProd tvIn.shape = shapeProd baseSh →
      (∀ i h1 h2, tvIn.data ⟨i, h1⟩ = baseTv.data ⟨i, h2⟩) →
      (let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
       let (nv1, outVid, rNds) :=
         emitReshapeBridged baseName baseVid (onnxShapeToCoreShape baseSh) (onnxShapeToCoreShape outShape) st.nextVid
       (Except.ok ({ st with nextVid := nv1, mp := (nd.outputs[0]!, outVid, outShape, false) :: st.mp }, rNds) :
         Except String (LowerState × List (IRNode CoreOp))) = .ok (st', nds)) →
      (AllNonNaNExt st evalSt → ∀ idx, isF16NaN (tvIn.data idx) = false) →
      LowerOnnxNodeExtResult opset st st' nd nds evalSt envCore := by
    intro baseVid baseSh outShape baseTv tvIn hOnnxIn hPosIn hComp hOutDims hBLt hBCore hBSh hProdIn hDataIn hEq hInNN
    obtain ⟨hOutPos, hProdOut, hSqSpec⟩ := squeeze_shape_props hPosIn hComp
    let yOnnx : TensorVal UInt16 := { shape := outShape, data := fun idx => tvIn.data ⟨idx.val, hProdOut ▸ idx.isLt⟩ }
    have hEvROnnx : evalReshape outShape.toArray tvIn = some yOnnx := by
      unfold evalReshape
      have hPosA : outShape.toArray.all (· > 0) = true := by rw [← Array.all_toList]; exact hOutPos
      simp only [List.toList_toArray, hProdOut.symm, ↓reduceDIte, hPosA, ↓reduceIte]; rfl
    have hEvRCore : evalReshape (onnxShapeToCoreShape outShape).toArray baseTv =
        some (liftOnnxToCoreTensorVal yOnnx) := by
      unfold evalReshape
      have hP : shapeProd baseTv.shape = shapeProd (onnxShapeToCoreShape outShape) := by
        rw [hBSh, shapeProd_onnxShapeToCoreShape, shapeProd_onnxShapeToCoreShape, ← hProdIn, hProdOut]
      have hPosC : (onnxShapeToCoreShape outShape).toArray.all (· > 0) = true := by
        rw [← Array.all_toList]
        exact logicalToDims?_all_pos ((onnxShapeToDims?_eq_logicalToDims?_core outShape).symm.trans
          (Option.isSome_iff_exists.mp hOutDims).choose_spec)
      simp only [List.toList_toArray, hP, ↓reduceDIte, hPosC, ↓reduceIte, Option.some.injEq]
      apply tensorVal_ext_u16 (by simp [liftOnnxToCoreTensorVal, yOnnx])
      intro i hi1 hi2
      dsimp only [liftOnnxToCoreTensorVal, yOnnx]
      exact (hDataIn i _ _).symm
    let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
    cases hEm : emitReshapeBridged baseName baseVid (onnxShapeToCoreShape baseSh) (onnxShapeToCoreShape outShape) st.nextVid with
    | mk nv1 p1 =>
      rcases p1 with ⟨outVid, rNds⟩
      dsimp only at hEq; rw [hEm] at hEq; cases hEq
      obtain ⟨envMid, rfl, hGe, hNoL, hEvNds, hLo, hHi⟩ :=
        emitReshapeBridged_sim hEm hBLt hBCore hBSh hEvRCore
      refine ⟨_, Env.set envMid outVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx)),
        mkEvalSqueeze tvIn yOnnx outShape hOnnxIn hSqSpec hEvROnnx, hEvNds, ?_, fun hNN => ⟨?_, ?_⟩⟩
      · exact lowerStateRel_add_mp_act hRel hOutParts.1
          (Nat.le_trans hGe (Nat.le_succ _)) (Nat.lt_succ_self _)
          rfl hOutDims (Env.set_eq _ _ _)
          (fun v hv => by rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (Nat.lt_of_lt_of_le hv hGe)), hLo v hv])
          (fun v hv => by
            have hGt := Nat.lt_of_lt_of_le (Nat.lt_succ_self outVid) hv
            rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hGt), hHi v (Nat.le_of_lt hGt)]
            exact hRel.freshCore v (Nat.le_trans hGe (Nat.le_of_lt hGt)))
      · rw [evalNodes_onnx_eq_core_of_no_lut envCore rNds hNoL]; exact hEvNds
      · exact allNonNaNExt_add_mp_act hRel hOutParts.1 hNN (fun i => hInNN hNN _)
  cases hSv : lookupSymView st.symViews nd.inputs[0]! with
  | some sv =>
    simp only [hSv] at h1
    obtain ⟨outShape, hComp, h2⟩ := except_bind_ok h1
    obtain ⟨tvSv, hOnnxSv, hSvValid, _⟩ := hRel.symValid nd.inputs[0]! sv hSv
    have hTvSvSh := hSvValid.1
    have hCompTv : _ = Except.ok outShape := hTvSvSh.symm ▸ hComp
    cases sv with
    | packedSliced baseVid baseSh s k h dh idx swapSH =>
      dsimp only at h2
      obtain ⟨hGuard, h3⟩ := except_ite_throw_any h2
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, Option.isNone_eq_false_iff] at hGuard
      obtain ⟨hOutEq, hOutDims⟩ := hGuard
      obtain ⟨⟨nv1, outVid, rNds⟩, hEm, hPure⟩ := except_bind_ok h3
      cases hPure
      rcases hSvValid with ⟨_, hs, hk, hh, hdh, hIdx, hBSh, hBLt, hBDims, baseTv, hBCore, hBShEq, hDataSv⟩
      have hPosSv : tvSv.shape.all (· > 0) = true := by
        rw [hTvSvSh]; cases swapSH <;> simp [OnnxSymView.shape, hs, hh, hdh]
      obtain ⟨hOutPos, hProdOut, hSqSpec⟩ := squeeze_shape_props hPosSv hCompTv
      have hBShCore : baseTv.shape = [1, s, k * h * dh] ∨ baseTv.shape = [1, 1, s, k * h * dh] := by
        rw [hBShEq]; rcases hBSh with rfl | rfl <;> simp [onnxShapeToCoreShape]
      obtain ⟨yCore, envCore', hLe, hOutLt, hNoL, hEvNds, hCoreOut, hLo, hHi, hYSh, hYData⟩ :=
        emitPackedRank5Collapse4D_sim hEm hs hk hh hdh hIdx hBShCore hBLt hBCore
      have hEvROnnx : evalReshape outShape.toArray tvSv = some yCore := by
        unfold evalReshape
        have hPosA : outShape.toArray.all (· > 0) = true := by rw [← Array.all_toList]; exact hOutPos
        simp only [List.toList_toArray, hProdOut.symm, ↓reduceDIte, hPosA, ↓reduceIte, Option.some.injEq]
        apply tensorVal_ext_u16 (hOutEq.trans hYSh.symm)
        intro i hi1 hi2
        have hILt4 : i < shapeProd (if swapSH then [1, h, s, dh] else [1, s, h, dh]) := hOutEq ▸ hi1
        have hCoords : ∃ si hi di, si < s ∧ hi < h ∧ di < dh ∧
            (if swapSH then (hi * s + si) * dh + di else (si * h + hi) * dh + di) = i := by
          cases swapSH with
          | true =>
            simp only [↓reduceIte, shapeProd, Nat.one_mul, Nat.mul_one] at hILt4
            have hsdh : 0 < s * dh := Nat.mul_pos hs hdh
            have hMod : i % (s * dh) < dh * s := by rw [Nat.mul_comm dh s]; exact Nat.mod_lt i hsdh
            have hTop : i < s * dh * h := by rw [Nat.mul_comm (s * dh) h]; exact hILt4
            refine ⟨(i % (s * dh)) / dh, i / (s * dh), (i % (s * dh)) % dh,
              Nat.div_lt_of_lt_mul hMod,
              Nat.div_lt_of_lt_mul hTop, Nat.mod_lt _ hdh, ?_⟩
            simp only [↓reduceIte]
            have h1 := Nat.div_add_mod i (s * dh); have h2 := Nat.div_add_mod (i % (s * dh)) dh
            rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (i / (s * dh)) (s * dh), Nat.mul_comm ((i % (s * dh)) / dh) dh]
            omega
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, shapeProd, Nat.one_mul, Nat.mul_one] at hILt4
            have hhdh : 0 < h * dh := Nat.mul_pos hh hdh
            have hMod : i % (h * dh) < dh * h := by rw [Nat.mul_comm dh h]; exact Nat.mod_lt i hhdh
            have hTop : i < h * dh * s := by rw [Nat.mul_comm (h * dh) s]; exact hILt4
            refine ⟨i / (h * dh), (i % (h * dh)) / dh, (i % (h * dh)) % dh,
              Nat.div_lt_of_lt_mul hTop,
              Nat.div_lt_of_lt_mul hMod, Nat.mod_lt _ hdh, ?_⟩
            simp only [Bool.false_eq_true, ↓reduceIte]
            have h1 := Nat.div_add_mod i (h * dh); have h2 := Nat.div_add_mod (i % (h * dh)) dh
            rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (i / (h * dh)) (h * dh), Nat.mul_comm ((i % (h * dh)) / dh) dh]
            omega
        obtain ⟨si, hi, di, hsi, hhi, hdi, hFlatEq⟩ := hCoords
        have hInLtB : ((si * k + idx) * h + hi) * dh + di < shapeProd baseTv.shape := by
          rcases hBShCore with hB | hB <;> rw [hB] <;> simp only [shapeProd, Nat.one_mul, Nat.mul_one] <;>
            (have h1' := Nat.mul_le_mul_right dh hhi; rw [Nat.succ_mul] at h1'
             have h2' := Nat.mul_le_mul_right (h * dh) hIdx; rw [Nat.succ_mul] at h2'
             have h3' := Nat.mul_le_mul_right (k * (h * dh)) hsi; rw [Nat.succ_mul] at h3'
             simp only [Nat.add_mul, Nat.mul_assoc] at h1' h2' h3' ⊢; omega)
        have h1Sv : (if swapSH then (hi * s + si) * dh + di else (si * h + hi) * dh + di) < shapeProd tvSv.shape :=
          hFlatEq.symm ▸ (hProdOut ▸ hi1)
        have h1Y : (if swapSH then (hi * s + si) * dh + di else (si * h + hi) * dh + di) < shapeProd yCore.shape :=
          hFlatEq.symm ▸ hi2
        have hFin2 : (⟨i, hi2⟩ : Fin (shapeProd yCore.shape)) = ⟨_, h1Y⟩ := Fin.ext hFlatEq.symm
        dsimp only
        rw [show (⟨i, _⟩ : Fin (shapeProd tvSv.shape)) = ⟨_, h1Sv⟩ from Fin.ext hFlatEq.symm, hFin2]
        rw [hDataSv si hi di hsi hhi hdi h1Sv hInLtB, hYData si hi di hsi hhi hdi h1Y hInLtB]
      have hLiftY : liftOnnxToCoreTensorVal yCore = yCore := by
        apply liftOnnxToCoreTensorVal_eq_self; rw [hYSh]; cases swapSH <;> rfl
      refine ⟨_, envCore', mkEvalSqueeze tvSv yCore outShape hOnnxSv hSqSpec hEvROnnx, hEvNds, ?_, fun hNN => ⟨?_, ?_⟩⟩
      · exact lowerStateRel_add_mp_act hRel hOutParts.1 hLe hOutLt (hYSh.trans hOutEq.symm)
          hOutDims (hLiftY.symm ▸ hCoreOut) hLo (fun v hv => (hHi v hv).trans (hRel.freshCore v (Nat.le_trans hLe hv)))
      · rw [evalNodes_onnx_eq_core_of_no_lut envCore rNds hNoL]; exact hEvNds
      · obtain ⟨tv0, hO0, hNN0⟩ := hNN.2 nd.inputs[0]! _ hSv
        have hEq : tv0 = tvSv := Option.some.inj (hO0.symm.trans hOnnxSv); subst hEq
        have hYNN : ∀ i, isF16NaN (yCore.data i) = false := by
          intro i
          unfold evalReshape at hEvROnnx
          have hPosA : outShape.toArray.all (· > 0) = true := by rw [← Array.all_toList]; exact hOutPos
          simp only [List.toList_toArray, hProdOut.symm, ↓reduceDIte, hPosA, ↓reduceIte, Option.some.injEq] at hEvROnnx
          cases hEvROnnx; exact hNN0 _
        exact allNonNaNExt_add_mp_act hRel hOutParts.1 hNN hYNN
    | flatView baseVid baseSh symSh =>
      rcases hSvValid with ⟨_, hProdS, hPosS, hBLt, _, baseTv, hBCore, hBShEq, hDataSv⟩
      obtain ⟨hOutDimsN, h3⟩ := except_ite_throw_any h2
      have hOutDims : (onnxShapeToDims? outShape).isSome = true := by
        cases hD : onnxShapeToDims? outShape with | none => simp [hD] at hOutDimsN | some _ => rfl
      exact finishBridged baseVid baseSh outShape baseTv tvSv hOnnxSv (hTvSvSh.symm ▸ hPosS) hCompTv hOutDims
        hBLt hBCore hBShEq (by rw [hTvSvSh]; exact hProdS) hDataSv h3 (fun hNN => by
          obtain ⟨tv0, hO0, hNN0⟩ := hNN.2 nd.inputs[0]! _ hSv
          have hEq : tv0 = tvSv := Option.some.inj (hO0.symm.trans hOnnxSv); subst hEq; exact hNN0)
    | packedReshape baseVid baseSh s k h dh =>
      rcases hSvValid with ⟨_, hs, hk, hh, hdh, hBSh, hBLt, _, baseTv, hBCore, hBShEq, hDataSv⟩
      obtain ⟨hOutDimsN, h3⟩ := except_ite_throw_any h2
      have hOutDims : (onnxShapeToDims? outShape).isSome = true := by
        cases hD : onnxShapeToDims? outShape with | none => simp [hD] at hOutDimsN | some _ => rfl
      have hPosS : tvSv.shape.all (· > 0) = true := by rw [hTvSvSh]; simp [OnnxSymView.shape, hs, hk, hh, hdh]
      have hProdIn : shapeProd tvSv.shape = shapeProd baseSh := by
        rw [hTvSvSh]; rcases hBSh with rfl | rfl <;> simp [OnnxSymView.shape, shapeProd, Nat.mul_assoc]
      exact finishBridged baseVid baseSh outShape baseTv tvSv hOnnxSv hPosS hCompTv hOutDims
        hBLt hBCore hBShEq hProdIn hDataSv h3 (fun hNN => by
          obtain ⟨tv0, hO0, hNN0⟩ := hNN.2 nd.inputs[0]! _ hSv
          have hEq : tv0 = tvSv := Option.some.inj (hO0.symm.trans hOnnxSv); subst hEq; exact hNN0)
    | packedPermuted _ _ _ _ _ _ _ _ => cases h2
  | none =>
    simp only [hSv] at h1
    obtain ⟨⟨inVid, inShape⟩, hInAct, h2⟩ := except_bind_ok h1
    obtain ⟨outShape, hComp, h3⟩ := except_bind_ok h2
    obtain ⟨hOutDimsN, h4⟩ := except_ite_throw_any h3
    have hOutDims : (onnxShapeToDims? outShape).isSome = true := by
      cases hD : onnxShapeToDims? outShape with | none => simp [hD] at hOutDimsN | some _ => rfl
    have hLu := lookupActivation_ok hInAct
    obtain ⟨hInLt, tvIn, hOnnxIn, hCoreIn, hTvSh, hInDimsFn⟩ := hRel.mpValid nd.inputs[0]! inVid inShape false hLu
    simp only [Bool.false_eq_true, ↓reduceIte] at hCoreIn
    have hPosIn : tvIn.shape.all (· > 0) = true := by
      rw [hTvSh]; exact onnxShapeToDims?_all_pos (Option.isSome_iff_exists.mp (hInDimsFn rfl)).choose_spec
    exact finishBridged inVid inShape outShape (liftOnnxToCoreTensorVal tvIn) tvIn hOnnxIn hPosIn
      (hTvSh.symm ▸ hComp) hOutDims hInLt hCoreIn (by rw [liftOnnxToCoreTensorVal_shape, hTvSh])
      (by rw [hTvSh]) (fun _ _ _ => rfl) h4 (fun hNN => by
        obtain ⟨tv0, hO0, hNN0⟩ := hNN.1 nd.inputs[0]! inVid inShape hLu
        have hEq : tv0 = tvIn := Option.some.inj (hO0.symm.trans hOnnxIn); subst hEq; exact hNN0)

end Vane.Proofs.E2E
