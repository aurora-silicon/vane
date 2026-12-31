module

import Vane.Proofs.E2E.SimExtendedBase
import Vane.Proofs.E2E.SimExtendedBase.LiftFinal
import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers

import Vane.Proofs.E2E.SimExtendedViews.Helpers
import Vane.Proofs.E2E.SimExtendedViews.BaseBridge
public import Vane.Proofs.E2E.SimExtendedOps.Core

import Vane.Proofs.E2E.SimExtendedHelpers
import Vane.Proofs.E2E.SimExtendedRuntime.State

public section

/-!
# Extended Views Reshape / Transpose (`Vane.Proofs.E2E.SimExtendedViews.ReshapeTranspose`)

`lowerReshapeExtended_sim` and `lowerTransposeExtended_sim`. Split from `Vane.Proofs.E2E.SimExtendedViews`.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Proofs.ProofHelpers


-- ============================================================================
-- 3. `lowerReshapeExtended_sim`
-- ============================================================================

theorem lowerReshapeExtended_sim
    {opset : Int} {st st' : LowerState} {nds : List (IRNode CoreOp)} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hNotI64 : (decide (nd.inputs.size ≥ 1) && (onnxInt64EnvLookup st.int64Inits nd.inputs[0]!).isSome) = false)
    (hOp : nd.opType = "Reshape")
    (hStep : lowerReshapeExtended opset st nd = .ok (st', nds))
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st st' nd nds evalSt envCore := by
  obtain ⟨hFreshEval, hOutProps⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  unfold lowerReshapeExtended at hStep
  obtain ⟨hOp5, h1⟩ := except_ite_prop_throw_any hStep
  obtain ⟨hIO, h2⟩ := except_ite_throw_any h1
  obtain ⟨allowZero, hAllowZ, h3⟩ := except_bind_ok h2
  have hOut1 : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hIn2 : nd.inputs.size = 2 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.1
  have hOutProp := hOutProps nd.outputs[0]! (array_toList_get0_mem hOut1)
  have hOutParts := isNameBoundInState_false_parts hOutProp.2
  have hNotI640 : (decide (nd.inputs.size ≥ 1) && (onnxInt64EnvLookup evalSt.int64Inits nd.inputs[0]!).isSome) = false := by
    rw [← hRel.int64InitsEq]; exact hNotI64
  cases hShSpec : onnxInt64EnvLookup st.int64Inits nd.inputs[1]! with
  | none => simp [hShSpec] at h3
  | some shapeSpec =>
    simp only [hShSpec] at h3
    obtain ⟨hSh1D, h4⟩ := except_ite_throw_any h3
    have hShSpecE : onnxInt64EnvLookup evalSt.int64Inits nd.inputs[1]! = some shapeSpec := by
      rw [← hRel.int64InitsEq]; exact hShSpec
    have mkEvalReshape : ∀ (x y : TensorVal UInt16) (outShape : List Nat),
        onnxValEnvLookup evalSt.env nd.inputs[0]! = some x →
        resolveOnnxReshapeShape allowZero x.shape shapeSpec.values = .ok outShape →
        evalReshape outShape.toArray x = some y →
        evalOnnxNodeExtended opset evalSt nd = .ok { evalSt with env := (nd.outputs[0]!, y) :: evalSt.env } := by
      intro x y outShape hOnnxX hResSh hEvR
      unfold evalOnnxNodeExtended
      simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
        hFreshEval, hOp, hNotI640]
      unfold evalOnnxReshape
      simp only [bind, Except.bind, pure, Except.pure, hOp5, hIO, hAllowZ, hOutProp.1,
        hOutParts.1, hOutParts.2.1, Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        hOnnxX, hShSpecE, hSh1D, hResSh, hEvR]
    -- Helper for emitting a flat bridged reshape from `(baseVid, baseSh)` to `outShape`
    have finishBridged : ∀ (baseVid : ValueId) (baseSh outShape : List Nat)
        (baseTv tvIn : TensorVal UInt16),
        onnxValEnvLookup evalSt.env nd.inputs[0]! = some tvIn →
        resolveOnnxReshapeShape allowZero tvIn.shape shapeSpec.values = .ok outShape →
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
        LowerOnnxNodeExtResult opset st st' nd nds evalSt envCore :=
      fun _ _ outShape _ tvIn hOnnxIn hResSh hOutDims hBLt hBCore hBSh hProdIn hDataIn hEq hInNN =>
        finishBridgedReshapeExt_sim hRel hOutParts.1
          (onnxShapeToDims?_all_pos (Option.isSome_iff_exists.mp hOutDims).choose_spec)
          (resolveOnnxReshapeShape_props hResSh).2.symm hOutDims hBLt hBCore hBSh hProdIn hDataIn
          (fun y hEv => mkEvalReshape tvIn y outShape hOnnxIn hResSh hEv) hEq hInNN
    cases hSv : lookupSymView st.symViews nd.inputs[0]! with
    | some sv =>
      simp only [hSv] at h4
      obtain ⟨outShape, hResSh, h5⟩ := except_bind_ok h4
      obtain ⟨tvSv, hOnnxSv, hSvValid, _⟩ := hRel.symValid nd.inputs[0]! sv hSv
      have hTvSvSh := hSvValid.1
      have hResShTv : resolveOnnxReshapeShape allowZero tvSv.shape shapeSpec.values = .ok outShape :=
        hTvSvSh.symm ▸ hResSh
      have hSvNN : AllNonNaNExt st evalSt → ∀ idx, isF16NaN (tvSv.data idx) = false := fun hNN => by
        obtain ⟨tv0, hO0, hNN0⟩ := hNN.2 nd.inputs[0]! _ hSv
        have hEq : tv0 = tvSv := Option.some.inj (hO0.symm.trans hOnnxSv); subst hEq; exact hNN0
      cases sv with
      | packedSliced baseVid baseSh s k h dh idx swapSH =>
        dsimp only at h5
        obtain ⟨hGuard, h6⟩ := except_ite_throw_any h5
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, Option.isNone_eq_false_iff] at hGuard
        obtain ⟨hOutEq, hOutDims⟩ := hGuard
        obtain ⟨⟨nv1, outVid, rNds⟩, hEm, hPure⟩ := except_bind_ok h6
        cases hPure
        rcases hSvValid with ⟨_, hs, hk, hh, hdh, hIdx, hBSh, hBLt, hBDims, baseTv, hBCore, hBShEq, hDataSv⟩
        have hBShCore : baseTv.shape = [1, s, k * h * dh] ∨ baseTv.shape = [1, 1, s, k * h * dh] := by
          rw [hBShEq]; rcases hBSh with rfl | rfl <;> simp [onnxShapeToCoreShape]
        obtain ⟨yCore, envCore', hLe, hOutLt, hNoL, hEvNds, hCoreOut, hLo, hHi, hYSh, hYData⟩ :=
          emitPackedRank5Collapse4D_sim hEm hs hk hh hdh hIdx hBShCore hBLt hBCore
        have hOutPos : outShape.all (· > 0) = true :=
          onnxShapeToDims?_all_pos (Option.isSome_iff_exists.mp hOutDims).choose_spec
        have hProdEq : shapeProd tvSv.shape = shapeProd outShape :=
          (resolveOnnxReshapeShape_props hResShTv).2.symm
        have hEvROnnx : evalReshape outShape.toArray tvSv = some yCore :=
          evalReshape_packedSliced_eq_core hs hh hdh hIdx hBShCore hOutEq hOutPos hProdEq hYSh hDataSv hYData
        have hLiftY : liftOnnxToCoreTensorVal yCore = yCore := by
          apply liftOnnxToCoreTensorVal_eq_self; rw [hYSh]; cases swapSH <;> rfl
        refine ⟨_, envCore', mkEvalReshape tvSv yCore outShape hOnnxSv hResShTv hEvROnnx, hEvNds, ?_, fun hNN => ⟨?_, ?_⟩⟩
        · exact lowerStateRel_add_mp_act hRel hOutParts.1 hLe hOutLt (hYSh.trans hOutEq.symm)
            hOutDims (hLiftY.symm ▸ hCoreOut) hLo (fun v hv => (hHi v hv).trans (hRel.freshCore v (Nat.le_trans hLe hv)))
        · rw [evalNodes_onnx_eq_core_of_no_lut envCore rNds hNoL]; exact hEvNds
        · have hYNN : ∀ i, isF16NaN (yCore.data i) = false := by
            intro i
            unfold evalReshape at hEvROnnx
            have hPosA : outShape.toArray.all (· > 0) = true := by rw [← Array.all_toList]; exact hOutPos
            simp only [List.toList_toArray, hProdEq, ↓reduceDIte, hPosA, ↓reduceIte, Option.some.injEq] at hEvROnnx
            cases hEvROnnx; exact hSvNN hNN _
          exact allNonNaNExt_add_mp_act hRel hOutParts.1 hNN hYNN
      | flatView baseVid baseSh symSh =>
        rcases hSvValid with ⟨_, hProdS, _, hBLt, hBDims, baseTv, hBCore, hBShEq, hDataSv⟩
        have hProdIn : shapeProd tvSv.shape = shapeProd baseSh := by rw [hTvSvSh]; exact hProdS
        by_cases hRk5 : (outShape.length == 5) = true
        · simp only [hRk5, ↓reduceIte] at h5; cases h5
          obtain ⟨hOutPos, hProdOut⟩ := resolveOnnxReshapeShape_props hResShTv
          exact finishRank5ReshapeSymView_sim hRel hOutParts.1 hOutPos hProdOut hBLt hBDims hBCore hBShEq
            hProdIn hDataSv (fun y hEv => mkEvalReshape tvSv y outShape hOnnxSv hResShTv hEv) hSvNN
        · have hRkF := Bool.eq_false_iff.mpr hRk5
          simp only [hRkF, Bool.false_eq_true, ↓reduceIte] at h5
          obtain ⟨hOutDimsN, h6⟩ := except_ite_throw_any h5
          have hOutDims : (onnxShapeToDims? outShape).isSome = true := by
            cases hD : onnxShapeToDims? outShape with | none => simp [hD] at hOutDimsN | some _ => rfl
          exact finishBridged baseVid baseSh outShape baseTv tvSv hOnnxSv hResShTv hOutDims hBLt hBCore hBShEq
            hProdIn hDataSv h6 hSvNN
      | packedReshape baseVid baseSh s k h dh =>
        rcases hSvValid with ⟨_, hs, hk, hh, hdh, hBSh, hBLt, hBDims, baseTv, hBCore, hBShEq, hDataSv⟩
        have hProdIn : shapeProd tvSv.shape = shapeProd baseSh := by
          rw [hTvSvSh]; rcases hBSh with rfl | rfl <;> simp [OnnxSymView.shape, shapeProd, Nat.mul_assoc]
        by_cases hRk5 : (outShape.length == 5) = true
        · simp only [hRk5, ↓reduceIte] at h5; cases h5
          obtain ⟨hOutPos, hProdOut⟩ := resolveOnnxReshapeShape_props hResShTv
          exact finishRank5ReshapeSymView_sim hRel hOutParts.1 hOutPos hProdOut hBLt hBDims hBCore hBShEq
            hProdIn hDataSv (fun y hEv => mkEvalReshape tvSv y outShape hOnnxSv hResShTv hEv) hSvNN
        · have hRkF := Bool.eq_false_iff.mpr hRk5
          simp only [hRkF, Bool.false_eq_true, ↓reduceIte] at h5
          obtain ⟨hOutDimsN, h6⟩ := except_ite_throw_any h5
          have hOutDims : (onnxShapeToDims? outShape).isSome = true := by
            cases hD : onnxShapeToDims? outShape with | none => simp [hD] at hOutDimsN | some _ => rfl
          exact finishBridged baseVid baseSh outShape baseTv tvSv hOnnxSv hResShTv hOutDims hBLt hBCore hBShEq
            hProdIn hDataSv h6 hSvNN
      | packedPermuted _ _ _ _ _ _ _ _ => cases h5
    | none =>
      simp only [hSv] at h4
      obtain ⟨⟨inVid, inShape⟩, hInAct, h5⟩ := except_bind_ok h4
      obtain ⟨outShape, hResSh, h6⟩ := except_bind_ok h5
      have hLu := lookupActivation_ok hInAct
      obtain ⟨hInLt, tvIn, hOnnxIn, hCoreIn, hTvSh, hInDimsFn⟩ := hRel.mpValid nd.inputs[0]! inVid inShape false hLu
      simp only [Bool.false_eq_true, ↓reduceIte] at hCoreIn
      have hResShTv : resolveOnnxReshapeShape allowZero tvIn.shape shapeSpec.values = .ok outShape :=
        hTvSh.symm ▸ hResSh
      have hDataIn : ∀ (i : Nat) (h1 : i < shapeProd tvIn.shape) (h2 : i < shapeProd (liftOnnxToCoreTensorVal tvIn).shape),
          tvIn.data ⟨i, h1⟩ = (liftOnnxToCoreTensorVal tvIn).data ⟨i, h2⟩ := fun _ _ _ => rfl
      have hInNN : AllNonNaNExt st evalSt → ∀ idx, isF16NaN (tvIn.data idx) = false := fun hNN => by
        obtain ⟨tv0, hO0, hNN0⟩ := hNN.1 nd.inputs[0]! inVid inShape hLu
        have hEq : tv0 = tvIn := Option.some.inj (hO0.symm.trans hOnnxIn); subst hEq; exact hNN0
      by_cases hRk5 : (outShape.length == 5) = true
      · simp only [hRk5, ↓reduceIte] at h6; cases h6
        obtain ⟨hOutPos, hProdOut⟩ := resolveOnnxReshapeShape_props hResShTv
        exact finishRank5ReshapeSymView_sim hRel hOutParts.1 hOutPos hProdOut hInLt (hInDimsFn rfl) hCoreIn
          (by rw [liftOnnxToCoreTensorVal_shape, hTvSh]) (by rw [hTvSh]) hDataIn
          (fun y hEv => mkEvalReshape tvIn y outShape hOnnxIn hResShTv hEv) hInNN
      · have hRkF := Bool.eq_false_iff.mpr hRk5
        simp only [hRkF, Bool.false_eq_true, ↓reduceIte] at h6
        obtain ⟨hOutDimsN, h7⟩ := except_ite_throw_any h6
        have hOutDims : (onnxShapeToDims? outShape).isSome = true := by
          cases hD : onnxShapeToDims? outShape with | none => simp [hD] at hOutDimsN | some _ => rfl
        exact finishBridged inVid inShape outShape (liftOnnxToCoreTensorVal tvIn) tvIn hOnnxIn hResShTv
          hOutDims hInLt hCoreIn (by rw [liftOnnxToCoreTensorVal_shape, hTvSh]) (by rw [hTvSh])
          hDataIn h7 hInNN


-- ============================================================================
-- 5. `lowerTransposeExtended_sim`
-- ============================================================================

theorem lowerTransposeExtended_sim
    {opset : Int} {st st' : LowerState} {nds : List (IRNode CoreOp)} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Transpose")
    (hStep : lowerTransposeExtended st nd = .ok (st', nds))
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st st' nd nds evalSt envCore := by
  obtain ⟨hFreshEval, hOutProps⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  unfold lowerTransposeExtended at hStep
  obtain ⟨hIO, h1⟩ := except_ite_throw_any hStep
  have hOut1 : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hOutProp := hOutProps nd.outputs[0]! (array_toList_get0_mem hOut1)
  have hOutParts := isNameBoundInState_false_parts hOutProp.2
  cases hSv : lookupSymView st.symViews nd.inputs[0]! with
  | some sv =>
    simp only [hSv] at h1
    obtain ⟨perm?, hPerm?, h2⟩ := except_bind_ok h1
    obtain ⟨perm, hPerm, h3⟩ := except_bind_ok h2
    obtain ⟨tvSv, hOnnxSv, hSvValid, _⟩ := hRel.symValid nd.inputs[0]! sv hSv
    have hPermTv : resolveOnnxTransposePerm tvSv.shape.length perm? = .ok perm := by
      rw [hSvValid.1]; exact hPerm
    cases sv with
    | packedReshape baseVid baseSh s k h dh =>
      dsimp only at h3
      have hBranch : ∃ (bf sw : Bool),
          ((bf = false ∧ sw = true ∧ perm = #[2, 0, 3, 1, 4]) ∨
           (bf = false ∧ sw = false ∧ perm = #[2, 0, 1, 3, 4]) ∨
           (bf = true ∧ sw = true ∧ perm = #[0, 2, 3, 1, 4]) ∨
           (bf = true ∧ sw = false ∧ perm = #[0, 2, 1, 3, 4])) ∧
          st' = { st with symViews := (nd.outputs[0]!, .packedPermuted baseVid baseSh s k h dh bf sw) :: st.symViews } ∧
          nds = [] := by
        by_cases h1p : (perm == #[2, 0, 3, 1, 4]) = true
        · simp only [h1p, ↓reduceIte] at h3; cases h3
          exact ⟨false, true, Or.inl ⟨rfl, rfl, beq_iff_eq.mp h1p⟩, rfl, rfl⟩
        · simp only [Bool.eq_false_iff.mpr h1p, Bool.false_eq_true, ↓reduceIte] at h3
          by_cases h2p : (perm == #[2, 0, 1, 3, 4]) = true
          · simp only [h2p, ↓reduceIte] at h3; cases h3
            exact ⟨false, false, Or.inr (Or.inl ⟨rfl, rfl, beq_iff_eq.mp h2p⟩), rfl, rfl⟩
          · simp only [Bool.eq_false_iff.mpr h2p, Bool.false_eq_true, ↓reduceIte] at h3
            by_cases h3p : (perm == #[0, 2, 3, 1, 4]) = true
            · simp only [h3p, ↓reduceIte] at h3; cases h3
              exact ⟨true, true, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, beq_iff_eq.mp h3p⟩)), rfl, rfl⟩
            · simp only [Bool.eq_false_iff.mpr h3p, Bool.false_eq_true, ↓reduceIte] at h3
              by_cases h4p : (perm == #[0, 2, 1, 3, 4]) = true
              · simp only [h4p, ↓reduceIte] at h3; cases h3
                exact ⟨true, false, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, beq_iff_eq.mp h4p⟩)), rfl, rfl⟩
              · simp only [Bool.eq_false_iff.mpr h4p, Bool.false_eq_true, ↓reduceIte] at h3; cases h3
      obtain ⟨bf, sw, hP, rfl, rfl⟩ := hBranch
      obtain ⟨tvOut, hEvTr, hValidOut, _, hOutNN⟩ := evalTranspose_packedReshape_valid hSvValid hP
      have hEvExt : evalOnnxNodeExtended opset evalSt nd = .ok { evalSt with env := (nd.outputs[0]!, tvOut) :: evalSt.env } := by
        have hDisjI := checkOutputsDisjointFromInt64_of_fresh evalSt.int64Inits nd.outputs.toList
          (fun nm hm => by rw [(isNameBoundInState_false_parts (hOutProps nm hm).2).2.1]; rfl)
        have hDisjQ := checkOutputsDisjointFromQuant_of_fresh evalSt.quantInits nd.outputs.toList
          (fun nm hm => by rw [(isNameBoundInState_false_parts (hOutProps nm hm).2).2.2.1]; rfl)
        have hDisjD := checkOutputsDisjointFromDeq_of_fresh evalSt.deqEnv nd.outputs.toList
          (fun nm hm => by rw [(isNameBoundInState_false_parts (hOutProps nm hm).2).2.2.2.2]; rfl)
        have hTrEv : evalOnnxTranspose evalSt.env nd = .ok ((nd.outputs[0]!, tvOut) :: evalSt.env) := by
          unfold evalOnnxTranspose
          simp only [bind, Except.bind, pure, Except.pure, hIO, Bool.false_eq_true, ↓reduceIte,
            hPerm?, hOutProp.1, hOutParts.1, Option.isSome_none, hOnnxSv, hPermTv, hEvTr]
        unfold evalOnnxNodeExtended evalOnnxNode
        simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
          hFreshEval, hOp, hDisjI, hDisjQ, hDisjD]
        rw [hTrEv]; rfl
      refine ⟨_, envCore, hEvExt, rfl, lowerStateRel_add_symView hRel hOutParts.1 hValidOut,
        fun hNN => ⟨rfl, ?_⟩⟩
      obtain ⟨tv0, hO0, hNN0⟩ := hNN.2 nd.inputs[0]! _ hSv
      have hEq : tv0 = tvSv := Option.some.inj (hO0.symm.trans hOnnxSv); subst hEq
      exact allNonNaNExt_add_symView hRel hOutParts.1 hNN (hOutNN hNN0)
    | packedPermuted _ _ _ _ _ _ _ _ => cases h3
    | packedSliced _ _ _ _ _ _ _ _ => cases h3
    | flatView _ _ _ => cases h3
  | none =>
    simp only [hSv] at h1
    obtain ⟨⟨nv1, mp1, nds1⟩, hTr, hPure⟩ := except_bind_ok h1
    cases hPure
    have hDisjI := checkOutputsDisjointFromInt64_of_fresh st.int64Inits nd.outputs.toList
      (fun nm hm => by rw [hRel.int64InitsEq, (isNameBoundInState_false_parts (hOutProps nm hm).2).2.1]; rfl)
    have hDisjQ := checkOutputsDisjointFromQuant_of_fresh st.quantInits nd.outputs.toList
      (fun nm hm => by rw [hRel.quantInitsEq, (isNameBoundInState_false_parts (hOutProps nm hm).2).2.2.1]; rfl)
    have hDisjD := checkOutputsDisjointFromDeqLower_of_fresh st.deqMp nd.outputs.toList
      (fun nm hm => by
        have := (isNameBoundInState_false_parts (hOutProps nm hm).2).2.2.2.2
        have hE := hRel.deqRel.1 nm; rw [this] at hE; exact hE)
    have hLegStep : lowerOnnxNode opset [] st.int64Inits st.quantInits st.nextVid st.mp st.deqMp nd =
        .ok (nv1, mp1, st.int64Inits, st.deqMp, nds1) := by
      unfold lowerOnnxNode
      simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
        hDisjI, hDisjQ, hDisjD, hOp]
      rw [hTr]; rfl
    exact liftBaseStep_sim hRel hFresh (fun _ _ hm => by cases hm) hLegStep (fun hEvSub => by
      have hExt : OnnxNodeEnvExtends [] evalSt.fp16Inits (restrictOnnxValEnv st.mp evalSt.env) evalSt.env nd.outputs.toList := by
        unfold OnnxNodeEnvExtends
        exact ⟨(fun _ _ h => by cases h),
          (fun nm tv h => by rw [onnxValEnvLookup_restrictOnnxValEnv] at h; split at h <;> first | exact h | cases h),
          (fun nm hm => by rw [(isNameBoundInState_false_parts (hOutProps nm hm).2).1]; rfl)⟩
      obtain ⟨added, hSubEq, hMem, hEvFull⟩ := evalOnnxNode_env_lift hExt hEvSub
      refine ⟨added, hSubEq, hMem, ?_⟩
      unfold evalOnnxNodeExtended
      rw [hRel.quantInitsEq, hRel.int64InitsEq] at hEvFull
      simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
        hFreshEval, hOp]
      change (evalOnnxNode opset evalSt.fp16Inits evalSt.quantInits evalSt.int64Inits evalSt.deqEnv evalSt.env nd >>= _) = _
      rw [hEvFull]; simp only [bind, Except.bind, hRel.int64InitsEq])

end Vane.Proofs.E2E
