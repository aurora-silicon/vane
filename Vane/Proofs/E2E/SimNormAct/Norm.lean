module

import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimNormActHelpers
public import Vane.Proofs.E2E.SimHelpers.LookupConcat

public section

/-!
# NormAct Softmax / LayerNorm / Neg / RMSNorm (`Vane.Proofs.E2E.SimNormAct.Norm`)

`lowerSoftmax_sim`, `lowerLayerNorm_sim`, `lowerNeg_sim`, and `lowerRmsNorm_sim`. Split from `Vane.Proofs.E2E.SimNormAct`.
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

end Vane.Proofs.E2E
