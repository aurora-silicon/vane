module

public import Vane.Proofs.E2E.SimNormActHelpers.ShapeSteps
public import Vane.Proofs.E2E.SimNormActHelpers.BroadcastBinary
import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers
public import Vane.Proofs.E2E.SimHelpers
import Vane.Proofs.E2E.SimTensorOpsHelpers.Bridged
import Vane.Proofs.E2E.SimTensorOpsHelpers.Concat2D
import Vane.Proofs.E2E.SimTensorOpsHelpers.Const

public section

/-!
# ONNX → CoreIR Normalization & Activation Macro Simulation Helpers (`Vane.Proofs.E2E.SimNormActHelpers`)

Provides reusable per-primitive step simulation lemmas for `evalOnnxCoreLutTensor`,
`evalOnnxCoreUnaryTensor`, `evalOnnxCoreReduceTensor`, `evalOnnxCoreBinaryTensor`, and
`prepareLayerNormParam` (covering 4D `[1, C, H, W]`, 3D `[H, M, K]`, 2D `[1, C]`, and lifted
2D `[M, K]` with `M ≥ 2`). `CoreMacroState` is provided by `Vane.Proofs.E2E.SimHelpers`.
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
open Vane.Proofs
open Vane.Proofs.ProofHelpers

/-- Simulation for `prepareLayerNormParam` (covering FP16 initializer parameters, same-rank
    runtime activations, bridged `[1, d]` runtime activations on 3D/4D `X`, and 2D `[M, K]`
    lifted parameters, parameterized by `opName` for `LayerNormalization` / `RMSNormalization`).
    Produces a CoreIR node sequence advancing `CoreMacroState` and a 1-step binary evaluation
    theorem matching `evalOnnxCoreBinaryTensor opName` bit-for-bit. -/
theorem prepareLayerNormParam_sim
    {opName baseName paramName : String} {inits : List OnnxInitSpec}
    {baseNextVid curNextVid nv1 : Nat}
    {paramVid pUseVid : ValueId} {paramShape pUseSh xShape coreSh : List Nat}
    {paramIsConst : Bool} {pNds emitted : List (IRNode CoreOp)}
    {mp : OnnxLowerMap} {envOnnx : OnnxValEnv}
    {envCore envCur : Env CoreQuantScalar} {pOnnx : TensorVal UInt16}
    (st : CoreMacroState baseNextVid mp envOnnx envCore curNextVid envCur emitted)
    (hPrep : prepareLayerNormParam opName baseName inits curNextVid paramName paramVid paramShape paramIsConst
      xShape coreSh = .ok (nv1, pUseVid, pUseSh, pNds))
    (hValX : validateCoreLutShape opName xShape = .ok coreSh)
    (hParamLt : paramVid < baseNextVid)
    (hParamOnnx : onnxValEnvLookup envOnnx paramName = some pOnnx)
    (hParamCore : envCore paramVid = some (liftFp16Tensor (if paramIsConst then pOnnx else liftOnnxToCoreTensorVal pOnnx)))
    (hParamSh : pOnnx.shape = paramShape)
    (hInit : InitEnvMatch inits envOnnx) :
    ∃ (envNext : Env CoreQuantScalar) (pCoreVal : TensorVal UInt16),
      CoreMacroState baseNextVid mp envOnnx envCore nv1 envNext (emitted ++ pNds) ∧
      curNextVid ≤ nv1 ∧
      (∀ v, v < curNextVid → envNext v = envCur v) ∧
      pUseVid < nv1 ∧
      envNext pUseVid = some (liftFp16Tensor pCoreVal) ∧
      pCoreVal.shape = pUseSh ∧
      (∀ (bop : ElemBinaryOp), bop = .add ∨ bop = .sub ∨ bop = .mul →
         ∀ (nodeName : String) (lhsVid outVid : ValueId)
         (envBin : Env CoreQuantScalar) (lhsOnnx : TensorVal UInt16),
        onnxBroadcastShape? xShape paramShape = some xShape →
        lhsOnnx.shape = xShape →
        envBin lhsVid = some (liftFp16Tensor (liftOnnxToCoreTensorVal lhsOnnx)) →
        envBin pUseVid = some (liftFp16Tensor pCoreVal) →
        ∃ yOnnx : TensorVal UInt16,
          evalOnnxCoreBinaryTensor opName bop lhsOnnx pOnnx = .ok yOnnx ∧
          yOnnx.shape = xShape ∧
          (∀ idx, isF16NaN (yOnnx.data idx) = false) ∧
          evalNode onnxCoreQuantSem envBin {
            name := nodeName
            op := .elemBinary bop
            inputs := #[lhsVid, pUseVid]
            outputs := #[(outVid, { shape := coreSh.toArray, dtype := .fp16 })]
          } = some (Env.set envBin outVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx)))) := by
  have hParamCur : envCur paramVid =
      some (liftFp16Tensor (if paramIsConst then pOnnx else liftOnnxToCoreTensorVal pOnnx)) := by
    rw [st.hFrameLow paramVid hParamLt, hParamCore]
  have hParamLtCur : paramVid < curNextVid := Nat.lt_of_lt_of_le hParamLt st.hLe
  have hMkBin : ∀ (bop : ElemBinaryOp) (nodeName : String) (lhsVid pV outVid : ValueId)
      (envBin : Env CoreQuantScalar) (xC pC yC : TensorVal UInt16),
      evalCoreBinaryVal bop xC pC { shape := coreSh.toArray, dtype := .fp16 } = some [yC] →
      yC.shape = coreSh →
      envBin lhsVid = some (liftFp16Tensor xC) →
      envBin pV = some (liftFp16Tensor pC) →
      evalNode onnxCoreQuantSem envBin {
        name := nodeName
        op := .elemBinary bop
        inputs := #[lhsVid, pV]
        outputs := #[(outVid, { shape := coreSh.toArray, dtype := .fp16 })]
      } = some (Env.set envBin outVid (liftFp16Tensor yC)) := by
    intro bop nodeName lhsVid pV outVid envBin xC pC yC hEv hYCSh hEL hER
    exact evalSingleOutputNode_sem onnxCoreQuantSem envBin {
      name := nodeName
      op := .elemBinary bop
      inputs := #[lhsVid, pV]
      outputs := #[(outVid, { shape := coreSh.toArray, dtype := .fp16 })]
    } [liftFp16Tensor xC, liftFp16Tensor pC] outVid { shape := coreSh.toArray, dtype := .fp16 } yC rfl
      (by simp [lookupAll, hEL, hER])
      (by simp [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
            coreFp16QuantEvalCompute, unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor,
            coreFp16EvalCompute, hEv])
      (by simpa using hYCSh)
  unfold prepareLayerNormParam at hPrep
  cases hLogX : logicalToDims? xShape with
  | some dX =>
    rw [hLogX] at hPrep
    have hCoreSelfX := onnxShapeToCoreShape_eq_self_of_logicalToDims hLogX
    have hCoreEqX : coreSh = xShape := by
      rw [validateCoreLutShape_coreShape hValX, hCoreSelfX]
    cases paramIsConst with
    | true =>
      simp only [↓reduceIte] at hPrep hParamCur
      obtain ⟨⟨⟩, hChk, hPure⟩ := except_bind_ok hPrep
      cases hPure
      refine ⟨envCur, pOnnx, by simpa using st, Nat.le_refl _, fun _ _ => rfl, hParamLtCur, hParamCur, hParamSh, ?_⟩
      intro bop hBop nodeName lhsVid outVid envBin lhsOnnx hBcast hLhsSh hEL hER
      have hLiftLhs : liftOnnxToCoreTensorVal lhsOnnx = lhsOnnx :=
        liftOnnxToCoreTensorVal_eq_self lhsOnnx (by rw [hLhsSh, hCoreSelfX])
      rw [hLiftLhs] at hEL
      obtain ⟨yCore, hEv, hYSh, hYNN⟩ :=
        evalCoreBinaryVal_of_check hBop (xCore := lhsOnnx) (zCore := pOnnx)
          (by rw [hLhsSh, hParamSh, ← hCoreEqX]; exact hChk)
      have hLiftY : liftOnnxToCoreTensorVal yCore = yCore :=
        liftOnnxToCoreTensorVal_eq_self yCore (by rw [hYSh, hCoreEqX, hCoreSelfX])
      refine ⟨yCore, ?_, hYSh.trans hCoreEqX, hYNN,
        by rw [hLiftY]; exact hMkBin bop nodeName lhsVid paramVid outVid envBin lhsOnnx pOnnx yCore hEv hYSh hEL hER⟩
      unfold evalOnnxCoreBinaryTensor
      rw [hLhsSh, hParamSh, hBcast, ← hCoreEqX]
      simp only [hEv, pure, Except.pure]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hPrep hParamCur
      by_cases hSameRank : ((onnxShapeToCoreShape paramShape).length == coreSh.length) = true
      · simp only [hSameRank, ↓reduceIte] at hPrep
        obtain ⟨⟨⟩, hChk, hPure⟩ := except_bind_ok hPrep
        cases hPure
        have hPCoreSh : (liftOnnxToCoreTensorVal pOnnx).shape = onnxShapeToCoreShape paramShape := by
          rw [liftOnnxToCoreTensorVal_shape, hParamSh]
        refine ⟨envCur, liftOnnxToCoreTensorVal pOnnx, by simpa using st, Nat.le_refl _, fun _ _ => rfl, hParamLtCur, hParamCur, hPCoreSh, ?_⟩
        intro bop hBop nodeName lhsVid outVid envBin lhsOnnx hBcast hLhsSh hEL hER
        have hLiftLhs : liftOnnxToCoreTensorVal lhsOnnx = lhsOnnx :=
          liftOnnxToCoreTensorVal_eq_self lhsOnnx (by rw [hLhsSh, hCoreSelfX])
        rw [hLiftLhs] at hEL
        obtain ⟨yCore, hEv, hYSh, hYNN⟩ :=
          evalCoreBinaryVal_of_check hBop (xCore := lhsOnnx) (zCore := liftOnnxToCoreTensorVal pOnnx)
            (by rw [hLhsSh, hPCoreSh, ← hCoreEqX]; exact hChk)
        have hAlignEq : alignToLogical? pOnnx.shape coreSh =
            alignToLogical? (liftOnnxToCoreTensorVal pOnnx).shape coreSh := by
          rw [hParamSh, hPCoreSh]
          match hP : paramShape with
          | [r, c] =>
            have hSR : (onnxShapeToCoreShape [r, c]).length = coreSh.length := beq_iff_eq.mp hSameRank
            dsimp only [onnxShapeToCoreShape] at hSR ⊢
            by_cases hr : (decide (r ≥ 2) && decide (c ≥ 1)) = true
            · simp only [hr, ↓reduceIte] at hSR ⊢
              have hCoreLen3 : coreSh.length = 3 := hSR.symm
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
              unfold alignToLogical?
              simp [hCoreLen3]
            · have hrF : (decide (r ≥ 2) && decide (c ≥ 1)) = false := Bool.eq_false_iff.mpr hr
              simp only [hrF, Bool.false_eq_true, ↓reduceIte]
          | [] | [_] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ => rfl
        have hLenOnnx : max lhsOnnx.shape.length pOnnx.shape.length = coreSh.length := by
          have hPShLe : pOnnx.shape.length ≤ coreSh.length := by
            have h1 : (onnxShapeToCoreShape paramShape).length = coreSh.length :=
              beq_iff_eq.mp hSameRank
            rw [hParamSh]
            unfold onnxShapeToCoreShape at h1
            split at h1
            · split at h1 <;> simp at h1 ⊢ <;> omega
            · simp at h1 ⊢; omega
          rw [hLhsSh, ← hCoreEqX]; omega
        have hLenCore : max lhsOnnx.shape.length (liftOnnxToCoreTensorVal pOnnx).shape.length = coreSh.length := by
          rw [hLhsSh, hPCoreSh, ← hCoreEqX, beq_iff_eq.mp hSameRank, Nat.max_self]
        have hEvOnnx : evalCoreBinaryVal bop lhsOnnx pOnnx { shape := coreSh.toArray, dtype := .fp16 } =
            some [yCore] := by
          rw [evalCoreBinaryVal_rhs_same_align (p2 := liftOnnxToCoreTensorVal pOnnx)
            (by simpa using hLenOnnx) (by simpa using hLenCore) (by simpa using hAlignEq)
            (by rw [hParamSh, hPCoreSh]; exact (shapeProd_onnxShapeToCoreShape paramShape).symm)
            (fun i hi1 hi2 => (liftOnnxToCoreTensorVal_data pOnnx i hi2 hi1).symm)]
          exact hEv
        have hLiftY : liftOnnxToCoreTensorVal yCore = yCore :=
          liftOnnxToCoreTensorVal_eq_self yCore (by rw [hYSh, hCoreEqX, hCoreSelfX])
        refine ⟨yCore, ?_, hYSh.trans hCoreEqX, hYNN,
          by rw [hLiftY]; exact hMkBin bop nodeName lhsVid paramVid outVid envBin lhsOnnx _ yCore hEv hYSh hEL hER⟩
        unfold evalOnnxCoreBinaryTensor
        rw [hLhsSh, hParamSh, hBcast, ← hCoreEqX]
        simp only [hEvOnnx, pure, Except.pure]
      · have hSameF : ((onnxShapeToCoreShape paramShape).length == coreSh.length) = false :=
          Bool.eq_false_iff.mpr hSameRank
        simp only [hSameF, Bool.false_eq_true, ↓reduceIte] at hPrep
        have hBridgeHelper : ∀ (d : Nat) (targetSh : List Nat),
            paramShape = [1, d] → d > 0 →
            (targetSh = [1, 1, d] ∧ coreSh.length = 3 ∨ targetSh = [1, 1, 1, d] ∧ coreSh.length = 4) →
            checkCoreBinaryBroadcast opName coreSh targetSh coreSh = .ok () →
            emitReshapeBridged s!"{baseName}_rsh" paramVid [1, d] targetSh curNextVid = (nv1, pUseVid, pNds) →
            pUseSh = targetSh →
            ∃ (envNext : Env CoreQuantScalar) (pCoreVal : TensorVal UInt16),
              CoreMacroState baseNextVid mp envOnnx envCore nv1 envNext (emitted ++ pNds) ∧
              curNextVid ≤ nv1 ∧
              (∀ v, v < curNextVid → envNext v = envCur v) ∧
              pUseVid < nv1 ∧
              envNext pUseVid = some (liftFp16Tensor pCoreVal) ∧
              pCoreVal.shape = pUseSh ∧
              (∀ (bop : ElemBinaryOp) (hBop : bop = .add ∨ bop = .sub ∨ bop = .mul)
                 (nodeName : String) (lhsVid outVid : ValueId)
                 (envBin : Env CoreQuantScalar) (lhsOnnx : TensorVal UInt16),
                onnxBroadcastShape? xShape paramShape = some xShape →
                lhsOnnx.shape = xShape →
                envBin lhsVid = some (liftFp16Tensor (liftOnnxToCoreTensorVal lhsOnnx)) →
                envBin pUseVid = some (liftFp16Tensor pCoreVal) →
                ∃ yOnnx : TensorVal UInt16,
                  evalOnnxCoreBinaryTensor opName bop lhsOnnx pOnnx = .ok yOnnx ∧
                  yOnnx.shape = xShape ∧
                  (∀ idx, isF16NaN (yOnnx.data idx) = false) ∧
                  evalNode onnxCoreQuantSem envBin {
                    name := nodeName
                    op := .elemBinary bop
                    inputs := #[lhsVid, pUseVid]
                    outputs := #[(outVid, { shape := coreSh.toArray, dtype := .fp16 })]
                  } = some (Env.set envBin outVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx)))) := by
          intro d targetSh hPSh hd hTgt hChk hEmit hUSh
          have hLiftP : liftOnnxToCoreTensorVal pOnnx = pOnnx :=
            liftOnnxToCoreTensorVal_eq_self pOnnx (by rw [hParamSh, hPSh]; rfl)
          rw [hLiftP] at hParamCur
          have hProdTgt : shapeProd targetSh = shapeProd pOnnx.shape := by
            rw [hParamSh, hPSh]
            rcases hTgt with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [shapeProd]
          have hPosArr : (targetSh.toArray.all (· > 0)) = true := by
            rcases hTgt with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [hd]
          let pRsh : TensorVal UInt16 := {
            shape := targetSh
            data := fun idx => pOnnx.data ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt hProdTgt⟩
          }
          have hRsh : evalReshape targetSh.toArray pOnnx = some pRsh := by
            unfold evalReshape
            simp only [List.toList_toArray, hProdTgt, ↓reduceDIte, hPosArr, ↓reduceIte]
            rfl
          obtain ⟨envMid, hNv1, hLeOut, hNoLut, hEvalOnnx, hLowM, hHighM⟩ :=
            emitReshapeBridged_sim hEmit hParamLtCur hParamCur (hParamSh.trans hPSh) hRsh
          have hEvalCore : evalNodes coreFp16QuantSem envCur pNds =
              some (Env.set envMid pUseVid (liftFp16Tensor pRsh)) := by
            rw [evalNodes_onnx_eq_core_of_no_lut _ _ hNoLut]; exact hEvalOnnx
          have stNext : CoreMacroState baseNextVid mp envOnnx envCore nv1
              (Env.set envMid pUseVid (liftFp16Tensor pRsh)) (emitted ++ pNds) :=
            st.appendSub (by omega) hEvalOnnx (fun _ => hEvalCore)
              (fun v hv => by
                simp only [Env.set, beq_false_of_ne (by omega : v ≠ pUseVid)]
                exact hLowM v hv)
              (fun v hv => by
                simp only [Env.set, beq_false_of_ne (by omega : v ≠ pUseVid)]
                exact hHighM v (by omega))
          refine ⟨Env.set envMid pUseVid (liftFp16Tensor pRsh), pRsh, stNext, by omega,
            fun v hv => by
              simp only [Env.set, beq_false_of_ne (by omega : v ≠ pUseVid)]
              exact hLowM v hv,
            hNv1 ▸ Nat.lt_succ_self _, by simp [Env.set], hUSh.symm, ?_⟩
          intro bop hBop nodeName lhsVid outVid envBin lhsOnnx hBcast hLhsSh hEL hER
          have hLiftLhs : liftOnnxToCoreTensorVal lhsOnnx = lhsOnnx :=
            liftOnnxToCoreTensorVal_eq_self lhsOnnx (by rw [hLhsSh, hCoreSelfX])
          rw [hLiftLhs] at hEL
          obtain ⟨yCore, hEv, hYSh, hYNN⟩ :=
            evalCoreBinaryVal_of_check hBop (xCore := lhsOnnx) (zCore := pRsh)
              (by rw [hLhsSh, ← hCoreEqX]; exact hChk)
          have hAlignEq : alignToLogical? pOnnx.shape coreSh = alignToLogical? pRsh.shape coreSh := by
            rw [hParamSh, hPSh]; dsimp only [pRsh]
            unfold alignToLogical?
            rcases hTgt with ⟨rfl, hCLen⟩ | ⟨rfl, hCLen⟩ <;> simp [hd, hCLen]
          have hLen1 : max lhsOnnx.shape.length pOnnx.shape.length = coreSh.length := by
            rw [hLhsSh, ← hCoreEqX, hParamSh, hPSh]
            rcases hTgt with ⟨_, hCLen⟩ | ⟨_, hCLen⟩ <;> (simp only [List.length_cons, List.length_nil]; omega)
          have hLen2 : max lhsOnnx.shape.length pRsh.shape.length = coreSh.length := by
            rw [hLhsSh, ← hCoreEqX]; dsimp only [pRsh]
            rcases hTgt with ⟨rfl, hCLen⟩ | ⟨rfl, hCLen⟩ <;> (simp only [List.length_cons, List.length_nil]; omega)
          have hEvOnnx : evalCoreBinaryVal bop lhsOnnx pOnnx { shape := coreSh.toArray, dtype := .fp16 } =
              some [yCore] := by
            rw [evalCoreBinaryVal_rhs_same_align (p2 := pRsh)
              (by simpa using hLen1) (by simpa using hLen2) (by simpa using hAlignEq)
              hProdTgt.symm (fun i hi1 hi2 => rfl)]
            exact hEv
          have hLiftY : liftOnnxToCoreTensorVal yCore = yCore :=
            liftOnnxToCoreTensorVal_eq_self yCore (by rw [hYSh, hCoreEqX, hCoreSelfX])
          refine ⟨yCore, ?_, hYSh.trans hCoreEqX, hYNN,
            by rw [hLiftY]; exact hMkBin bop nodeName lhsVid pUseVid outVid envBin lhsOnnx pRsh yCore hEv hYSh hEL hER⟩
          unfold evalOnnxCoreBinaryTensor
          rw [hLhsSh, hParamSh, hBcast, ← hCoreEqX]
          simp only [hEvOnnx, pure, Except.pure]
        have hBrArg : ∃ d dimMatch targetSh,
            paramShape = [1, d] ∧
            (targetSh = [1, 1, d] ∧ coreSh.length = 3 ∨ targetSh = [1, 1, 1, d] ∧ coreSh.length = 4) ∧
            emitLayerNormParamBridge opName baseName curNextVid paramVid d dimMatch xShape coreSh targetSh =
              .ok (nv1, pUseVid, pUseSh, pNds) := by
          split at hPrep
          · rename_i d _ _ k; exact ⟨d, k, [1, 1, d], rfl, Or.inl ⟨rfl, rfl⟩, hPrep⟩
          · rename_i d _ _ w; exact ⟨d, w, [1, 1, 1, d], rfl, Or.inr ⟨rfl, rfl⟩, hPrep⟩
          · cases hPrep
        rcases hBrArg with ⟨d, dimMatch, targetSh, hPSh, hTgt, hBr⟩
        unfold emitLayerNormParamBridge at hBr
        split at hBr
        · rename_i hCond
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hCond
          obtain ⟨⟨⟩, hChk, hPure⟩ := except_bind_ok hBr
          cases hEmit : emitReshapeBridged s!"{baseName}_rsh" paramVid [1, d] targetSh curNextVid with
          | mk nvR pairR =>
            rcases pairR with ⟨vidR, ndsR⟩
            rw [hEmit] at hPure; cases hPure
            exact hBridgeHelper d pUseSh hPSh hCond.1 hTgt hChk hEmit rfl
        · cases hBr
  | none =>
    rw [hLogX] at hPrep
    obtain ⟨⟨nvL, p3Vid, p3Sh, pNdsL⟩, hLift, hRest⟩ := except_bind_ok hPrep
    obtain ⟨⟨⟩, hChk, hPure⟩ := except_bind_ok hRest
    cases hPure
    have hValUnf := hValX
    unfold validateCoreLutShape at hValUnf
    rw [hLogX] at hValUnf
    match hXEq : xShape with
    | [m, k] =>
      dsimp only at hValUnf
      split at hValUnf
      · rename_i hCond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
        cases hLog3 : logicalToDims? [1, m, k] with
        | none => rw [hLog3] at hValUnf; cases hValUnf
        | some d3 =>
          rw [hLog3] at hValUnf
          obtain ⟨⟨⟩, _, hPureC⟩ := except_bind_ok hValUnf
          cases hPureC
          have hPPos : paramShape.all (· > 0) = true := by
            unfold checkCoreBinaryBroadcast at hChk
            rw [hLog3] at hChk
            cases hA1 : alignToLogical? [1, m, k] [1, m, k] with
            | none => rw [hA1] at hChk; cases hChk
            | some _ =>
              rw [hA1] at hChk
              cases hA2 : alignToLogical? pUseSh [1, m, k] with
              | none => rw [hA2] at hChk; cases hChk
              | some _ =>
                have hP3Pos : pUseSh.all (· > 0) = true := by
                  unfold alignToLogical? at hA2
                  split at hA2
                  · cases hA2
                  · rename_i hc; simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hc
                    cases hA : pUseSh.all (· > 0)
                    · exact absurd hA hc.1
                    · rfl
                unfold liftBinaryOperand2D at hLift
                match hP : paramShape with
                | [r, c] =>
                  dsimp only at hLift
                  split at hLift
                  · cases hIn : lookupOnnxInitSpec inits paramName with
                    | none => rw [hIn] at hLift; cases hLift
                    | some _ => rw [hIn] at hLift; cases hLift; simpa using hP3Pos
                  · split at hLift
                    · cases hLift; simpa using hP3Pos
                    · cases hEm : emitReshapeBridged s!"{baseName}_r3d" paramVid
                          (onnxShapeToCoreShape [r, c]) [1, r, c] curNextVid with
                      | mk a b => rcases b with ⟨b1, b2⟩; rw [hEm] at hLift; cases hLift; simpa using hP3Pos
                | [] | [_] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
                  dsimp only at hLift; cases hLift; exact hP3Pos
          obtain ⟨envMid, hLeL, hVidLtL, hSh3Eq, hNoLutL, hEvalOnnxL, hEnvMidP, hLowL, hHighL⟩ :=
            liftBinaryOperand2D_sim hLift hParamLtCur hParamOnnx hParamCur hParamSh hInit hPPos
          have hEvalCoreL : evalNodes coreFp16QuantSem envCur pNds = some envMid := by
            rw [evalNodes_onnx_eq_core_of_no_lut _ _ hNoLutL]; exact hEvalOnnxL
          have stNext := st.appendSub hLeL hEvalOnnxL (fun _ => hEvalCoreL) hLowL hHighL
          refine ⟨envMid, liftOnnxTensorVal2DTo3D pOnnx, stNext, hLeL, hLowL, hVidLtL, hEnvMidP, hSh3Eq.symm, ?_⟩
          intro bop hBop nodeName lhsVid outVid envBin lhsOnnx hBcast hLhsSh hEL hER
          have hLiftLhs : liftOnnxToCoreTensorVal lhsOnnx = liftOnnxTensorVal2DTo3D lhsOnnx :=
            liftOnnxToCoreTensorVal_eq_2DTo3D hLhsSh hCond.1 hCond.2
          rw [hLiftLhs] at hEL
          have hLhs3Sh : (liftOnnxTensorVal2DTo3D lhsOnnx).shape = [1, m, k] := by
            unfold liftOnnxTensorVal2DTo3D
            cases lhsOnnx with | mk sh data => dsimp only at hLhsSh; subst hLhsSh; rfl
          obtain ⟨yCore, hEv, hYCoreSh, hYCoreNN⟩ :=
            evalCoreBinaryVal_of_check hBop (xCore := liftOnnxTensorVal2DTo3D lhsOnnx)
              (zCore := liftOnnxTensorVal2DTo3D pOnnx) (by rw [hLhs3Sh, ← hSh3Eq]; exact hChk)
          have hFail2D : evalCoreBinaryVal bop lhsOnnx pOnnx { shape := #[m, k], dtype := .fp16 } = none := by
            unfold evalCoreBinaryVal
            have hDtF : (DType.fp16 != DType.fp16) = false := rfl
            simp only [hDtF, Bool.false_eq_true, ↓reduceIte, List.toList_toArray]
            split
            · rfl
            · split
              · rfl
              · rename_i _ hOut; rw [hLogX] at hOut; cases hOut
          have hProdY : shapeProd [m, k] = shapeProd yCore.shape := by
            rw [hYCoreSh]; simp [shapeProd]
          let yOnnx : TensorVal UInt16 := {
            shape := [m, k]
            data := fun idx => yCore.data ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt hProdY⟩
          }
          have hFallback : evalOnnxPeBinary2DFallback bop lhsOnnx pOnnx [m, k] = some yOnnx := by
            unfold evalOnnxPeBinary2DFallback
            simp only [hCond.1, hCond.2, decide_true, Bool.and_self, ↓reduceIte, hEv,
              hYCoreSh, ↓reduceDIte, Option.some.injEq]
            apply tensorVal_ext_u16
            · rfl
            · intro i hi1 hi2; rfl
          have hLiftY : liftOnnxToCoreTensorVal yOnnx = yCore := by
            apply tensorVal_ext_u16
            · simp [liftOnnxToCoreTensorVal, onnxShapeToCoreShape, yOnnx, hCond.1, hCond.2, hYCoreSh]
            · intro i hi1 hi2
              simp [liftOnnxToCoreTensorVal, yOnnx]
          refine ⟨yOnnx, ?_, rfl, fun idx => hYCoreNN _,
            by rw [hLiftY]; exact hMkBin bop nodeName lhsVid pUseVid outVid envBin _ _ yCore hEv hYCoreSh hEL hER⟩
          unfold evalOnnxCoreBinaryTensor
          simp only [hLhsSh, hParamSh, hBcast, hFail2D, hFallback, pure, Except.pure]
      · cases hValUnf
    | [] | [_] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      dsimp only at hValUnf; cases hValUnf

/-- Extract broadcast and shape-case invariants directly from `resolveCoreReduceStep`. -/
theorem resolveCoreReduceStep_props
    {opName : String} {op : ReduceOp} {inShape redOnnxSh redCoreSh : List Nat}
    {axes emitAxes : Array Nat}
    (hRes : resolveCoreReduceStep opName op inShape axes = .ok (redOnnxSh, redCoreSh, emitAxes))
    (hPos : inShape.all (· > 0) = true) :
    onnxBroadcastShape? inShape redOnnxSh = some inShape ∧
    redCoreSh = onnxShapeToCoreShape redOnnxSh ∧
    ((logicalToDims? inShape).isSome → (logicalToDims? redOnnxSh).isSome) ∧
    (∀ m k, inShape = [m, k] → m ≥ 2 → redOnnxSh = [m, 1]) := by
  unfold resolveCoreReduceStep at hRes
  dsimp only at hRes
  cases hLog : logicalToDims? inShape with
  | some d =>
    rw [hLog] at hRes
    obtain ⟨⟨⟩, _, hRes⟩ := except_bind_ok hRes
    cases hLogOut : logicalToDims? (onnxReduceKeepDimsShape inShape axes) with
    | none => rw [hLogOut] at hRes; cases hRes
    | some outD =>
      rw [hLogOut] at hRes
      cases hPA : parseCoreReduceAxesLogical? inShape.length axes with
      | none => rw [hPA] at hRes; cases hRes
      | some rcRhRw =>
        rcases rcRhRw with ⟨rc, rh, rw_⟩
        rw [hPA] at hRes
        obtain ⟨_, hRes⟩ := except_ite_throw_ok hRes
        obtain ⟨_, hRes⟩ := except_ite_throw_ok hRes
        have hEqs : redOnnxSh = onnxReduceKeepDimsShape inShape axes ∧
            redCoreSh = onnxReduceKeepDimsShape inShape axes := by
          split at hRes
          · cases hRes; exact ⟨rfl, rfl⟩
          · split at hRes
            · cases op with
              | mean => dsimp only at hRes; split at hRes <;> cases hRes; exact ⟨rfl, rfl⟩
              | max => cases hRes; exact ⟨rfl, rfl⟩
              | invSum =>
                dsimp only at hRes
                obtain ⟨⟨⟩, _, hP⟩ := except_bind_ok hRes
                cases hP; exact ⟨rfl, rfl⟩
              | sum | min | l1 | sumSquare | l2 | rsqrtSumSquare | rsqrtMeanSquare => cases hRes
            · cases hRes
        rcases hEqs with ⟨rfl, rfl⟩
        refine ⟨onnxBroadcastShape?_reduceKeepDims hPos,
          (onnxShapeToCoreShape_eq_self_of_logicalToDims hLogOut).symm,
          fun _ => by simp [hLogOut], ?_⟩
        intro m k hIn hm
        subst hIn
        unfold logicalToDims? at hLog
        cases m with
        | zero => omega
        | succ m' =>
          cases m' with
          | zero => omega
          | succ _ => cases hLog
  | none =>
    rw [hLog] at hRes
    match hSh : inShape with
    | [m, k] =>
      dsimp only at hRes
      split at hRes
      · rename_i hCond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
        cases hLog3 : logicalToDims? [1, m, k] with
        | none => rw [hLog3] at hRes; cases hRes
        | some d3 =>
          rw [hLog3] at hRes
          obtain ⟨⟨⟩, _, hP⟩ := except_bind_ok hRes
          cases hP
          refine ⟨?_, ?_, (fun h => by cases h), (fun m' k' hEq _ => by cases hEq; rfl)⟩
          · unfold onnxBroadcastShape?
            dsimp only
            simp only [List.length_cons, List.length_nil, Nat.max_self, Nat.sub_self,
              List.replicate_zero, List.nil_append]
            apply onnxBroadcastShapeAux_self [m, k] [m, 1] rfl hPos
            intro i hi
            match i with
            | 0 => left; rfl
            | 1 => right; rfl
            | _ + 2 => simp at hi; omega
          · dsimp only [onnxShapeToCoreShape]
            have hm2 : m ≥ 2 := hCond.1.1.1
            have hk1 : k ≥ 1 := hCond.1.1.2
            have _ := hk1
            simp [hm2]
      · cases hRes
    | [] | [_] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      dsimp only at hRes; cases hRes


end Vane.Proofs.E2E

