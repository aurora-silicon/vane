module

public import Vane.Proofs.E2E.SimNormAct.Lut
public import Vane.Proofs.E2E.SimNormAct.ReduceMean
public import Vane.Proofs.E2E.SimNormAct.Norm
import all Vane.Frontend.Lower
import all Vane.Pe
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimTensorOpsHelpers.Const
import Vane.Proofs.E2E.SimHelpers
import Vane.Proofs.E2E.SimNormActHelpers.BroadcastBinary
import Vane.Proofs.E2E.SimNormActHelpers.ShapeSteps

public section

/-!
# ONNX → CoreIR Normalization & Activation Per-Op Simulation Lemmas (`Vane.Proofs.E2E.SimNormAct`)

Per-op simulation lemmas for normalization, reduction, and activation operators. `GroupNormalization` and `BatchNormalization` (with their shared broadcast / reduce helpers) are kept here; LUT ops, `ReduceMean`, and `Softmax`/`LayerNormalization`/`Neg`/`RMSNormalization` live in the `SimNormAct.Lut`, `SimNormAct.ReduceMean`, and `SimNormAct.Norm` submodules, publicly re-exported above.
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
    rw [hScSpec] at hStep
    cases hBiSpec : lookupOnnxInitSpec inits nd.inputs[2]! with
    | none => rw [hBiSpec] at hStep; cases hStep
    | some biasSpec =>
      rw [hBiSpec] at hStep
      obtain ⟨⟨is3D, c, h, w⟩, hShapeRes, hStep⟩ := except_bind_ok hStep
      obtain ⟨hScShNe, hStep⟩ := except_ite_throw_ok hStep
      obtain ⟨hBiShNe, hStep⟩ := except_ite_throw_ok hStep
      obtain ⟨hModNe, hStep⟩ := except_ite_throw_ok hStep
      obtain ⟨hGSizeZero, hStep⟩ := except_ite_throw_ok hStep
      obtain ⟨⟨⟩, hRsqrtLut, hStep⟩ := except_bind_ok hStep
      let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
      obtain ⟨⟨nvNorm, vNorm, normNds⟩, hNormBranch, hStep⟩ := except_bind_ok hStep
      cases hStep
      obtain ⟨hcB, hhB, hwB, hShCase⟩ :=
        resolveShape1CHWOr1CT_ok (by unfold resolveGroupNormInputShape at hShapeRes; exact hShapeRes)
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
    rw [hScSpec] at hStep
    cases hBSpec : lookupOnnxInitSpec inits nd.inputs[2]! with
    | none => rw [hBSpec] at hStep; cases hStep
    | some bSpec =>
      rw [hBSpec] at hStep
      cases hMeanSpec : lookupOnnxInitSpec inits nd.inputs[3]! with
      | none => rw [hMeanSpec] at hStep; cases hStep
      | some meanSpec =>
        rw [hMeanSpec] at hStep
        cases hVarSpec : lookupOnnxInitSpec inits nd.inputs[4]! with
        | none => rw [hVarSpec] at hStep; cases hStep
        | some varSpec =>
          rw [hVarSpec] at hStep
          obtain ⟨⟨is3D, c, h, w⟩, hShapeRes, hStep⟩ := except_bind_ok hStep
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
