module

public import Vane.Proofs.E2E.SimExtendedOps
import Vane.Proofs.E2E.SimExtendedRuntime
import Vane.Proofs.E2E.SimDenseAct
import Vane.Proofs.E2E.SimNormActHelpers
import all Vane.Pe
import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers

public section

/-!
# Extended ONNX InstanceNormalization Simulation (`Vane.Proofs.E2E.SimDenseNorm`)

Proves 0-ULP simulation against `evalOnnxNodeExtended` for `InstanceNormalization`
(opset ≥ 6, 4D `[1, C, H, W]` and 3D `[1, C, W]` inputs).
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Proofs.ProofHelpers

private theorem emitInstanceNormCore7_sim
    {baseName : String} {inVid nv : Nat}
    {c h w : Nat} {epsBits : UInt16}
    {envCur : Env CoreQuantScalar} {x4 : TensorVal UInt16}
    (hc : 0 < c ∧ c ≤ 65535) (hh : 0 < h ∧ h ≤ 65535) (hw : 0 < w ∧ w ≤ 65535)
    (hRsqrtLut : checkUnshiftedGeneralLut "InstanceNormalization" (.rsqrt 0.0) = .ok ())
    (hInLt : inVid < nv)
    (hInEnv : envCur inVid = some (liftFp16Tensor x4))
    (hXSh : x4.shape = [1, c, h, w]) :
    let res := emitGroupNormCore7 baseName inVid [1, c, h, w] [1, c, 1, 1] #[2, 3] epsBits nv
    ∃ (muVal diffVal sqVal varVal varEpsVal invStdVal normVal : TensorVal UInt16)
      (envOut : Env CoreQuantScalar),
      evalOnnxCoreReduceTensor "InstanceNormalization" .mean #[2, 3] 0 x4 = .ok muVal ∧
      evalOnnxCoreBinaryTensor "InstanceNormalization" .sub x4 muVal = .ok diffVal ∧
      evalOnnxCoreUnaryTensor "InstanceNormalization" .square diffVal = .ok sqVal ∧
      evalOnnxCoreReduceTensor "InstanceNormalization" .mean #[2, 3] 0 sqVal = .ok varVal ∧
      evalOnnxCoreUnaryTensor "InstanceNormalization" (.scalarAdd epsBits) varVal = .ok varEpsVal ∧
      evalOnnxCoreLutTensor "InstanceNormalization" (.lut (.rsqrt 0.0)) varEpsVal = .ok invStdVal ∧
      evalOnnxCoreBinaryTensor "InstanceNormalization" .mul diffVal invStdVal = .ok normVal ∧
      normVal.shape = [1, c, h, w] ∧
      res.1 = nv + 7 ∧
      res.2.1 = nv + 6 ∧
      evalNodes onnxCoreQuantSem envCur res.2.2 = some envOut ∧
      evalNodes coreFp16QuantSem envCur res.2.2 = some envOut ∧
      envOut (nv + 6) = some (liftFp16Tensor normVal) ∧
      (∀ v, v < nv → envOut v = envCur v) ∧
      (∀ v, nv + 7 ≤ v → envOut v = envCur v) := by
  dsimp only [emitGroupNormCore7]
  have hValTD : ∀ a b d0, 0 < a ∧ a ≤ 65535 → 0 < b ∧ b ≤ 65535 → 0 < d0 ∧ d0 ≤ 65535 →
      validateTensorDims { c := a, h := b, w := d0 } "InstanceNormalization" = .ok () := by
    intro a b d0 ha hb hd; unfold Vane.Pe.validateTensorDims
    have h1 : (a == 0 || a > 65535) = false := by simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
    have h2 : (b == 0 || b > 65535) = false := by simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
    have h3 : (d0 == 0 || d0 > 65535) = false := by simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
    simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
  have hVal4D : ∀ a b d0, 0 < a ∧ a ≤ 65535 → 0 < b ∧ b ≤ 65535 → 0 < d0 ∧ d0 ≤ 65535 →
      validateCoreLutShape "InstanceNormalization" [1, a, b, d0] = .ok [1, a, b, d0] := by
    intro a b d0 ha hb hd; unfold validateCoreLutShape
    have hL : logicalToDims? [1, a, b, d0] = some { c := a, h := b, w := d0 } := by unfold logicalToDims?; simp [ha.1, hb.1, hd.1]
    rw [hL]; simp [bind, Except.bind, pure, Except.pure, hValTD a b d0 ha hb hd]
  have hValWork := hVal4D c h w hc hh hw
  have hValRed := hVal4D c 1 1 hc ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
  have hResRed : resolveCoreReduceStep "InstanceNormalization" .mean [1, c, h, w] #[2, 3] =
      .ok ([1, c, 1, 1], [1, c, 1, 1], #[2, 3]) := by
    unfold resolveCoreReduceStep
    have hRed : onnxReduceKeepDimsShape [1, c, h, w] #[2, 3] = [1, c, 1, 1] := rfl
    have hLogIn : logicalToDims? [1, c, h, w] = some { c := c, h := h, w := w } := by unfold logicalToDims?; simp [hc.1, hh.1, hw.1]
    have hLogOut : logicalToDims? [1, c, 1, 1] = some { c := c, h := 1, w := 1 } := by unfold logicalToDims?; simp [hc.1]
    have hParse : parseCoreReduceAxesLogical? 4 #[2, 3] = some (false, true, true) := by decide
    rw [hRed, hLogIn]
    simp only [bind, Except.bind, pure, Except.pure, hValTD c h w hc hh hw, hLogOut,
      List.length_cons, List.length_nil, hParse, expectedReduceLogicalShape?,
      bne_self_eq_false, Bool.or_false, Bool.true_or, ↓reduceIte, Bool.false_eq_true]
  have hBcastRed : onnxBroadcastShape? [1, c, h, w] [1, c, 1, 1] = some [1, c, h, w] := by
    unfold onnxBroadcastShape?
    simp [onnxBroadcastShapeAux, show c ≠ 0 by omega, show h ≠ 0 by omega, show w ≠ 0 by omega]
    by_cases h2 : h = 1 <;> by_cases h3 : w = 1 <;> simp [h2, h3]
  have hBinChk : checkCoreBinaryBroadcast "InstanceNormalization" [1, c, h, w] [1, c, 1, 1] [1, c, h, w] = .ok () := by
    unfold checkCoreBinaryBroadcast
    have hO : logicalToDims? [1, c, h, w] = some { c := c, h := h, w := w } := by unfold logicalToDims?; simp [hc.1, hh.1, hw.1]
    have hL : alignToLogical? [1, c, h, w] [1, c, h, w] = some { c := c, h := h, w := w } := by unfold alignToLogical?; simp; omega
    have hR : alignToLogical? [1, c, 1, 1] [1, c, h, w] = some { c := c, h := 1, w := 1 } := by unfold alignToLogical?; simp; omega
    have hBc : bcastCompatible { c := c, h := h, w := w } { c := c, h := 1, w := 1 } { c := c, h := h, w := w } = true := by
      unfold bcastCompatible; simp; omega
    simp [hO, hL, hR, hBc, pure, Except.pure]
  have hLiftX : liftOnnxToCoreTensorVal x4 = x4 := liftOnnxToCoreTensorVal_eq_self x4 (by rw [hXSh]; rfl)
  -- Step 1: mean
  obtain ⟨muVal, hEvMean, hMuSh, _, hMeanNd⟩ :=
    evalOnnxCoreReduceTensor_step (nodeName := s!"{baseName}_mean") (outVid := nv)
      (Or.inl rfl) hResRed hXSh (by rw [hLiftX]; exact hInEnv)
  have hLiftMu : liftOnnxToCoreTensorVal muVal = muVal := liftOnnxToCoreTensorVal_eq_self muVal (by rw [hMuSh]; rfl)
  rw [hLiftMu] at hMeanNd
  let env1 := Env.set envCur nv (liftFp16Tensor muVal)
  -- Step 2: diff = sub x4 muVal
  have hEnv1X : env1 inVid = some (liftFp16Tensor x4) := by
    dsimp only [env1]; rw [Env.set_ne _ _ _ _ (Nat.ne_of_lt hInLt)]; exact hInEnv
  have hEnv1Mu : env1 nv = some (liftFp16Tensor muVal) := Env.set_eq _ _ _
  have hChkSub : checkCoreBinaryBroadcast "InstanceNormalization" x4.shape muVal.shape [1, c, h, w] = .ok () := by
    rw [hXSh, hMuSh]; exact hBinChk
  obtain ⟨diffVal, hEvSubCore, hDiffSh, _⟩ :=
    evalCoreBinaryVal_of_check (bop := .sub) (Or.inr (Or.inl rfl)) hChkSub
  have hEvSub : evalOnnxCoreBinaryTensor "InstanceNormalization" .sub x4 muVal = .ok diffVal := by
    unfold evalOnnxCoreBinaryTensor; rw [hXSh, hMuSh, hBcastRed]; simp only [hEvSubCore, pure, Except.pure]
  have hSubNd : evalNode onnxCoreQuantSem env1 {
      name := s!"{baseName}_sub", op := .elemBinary .sub, inputs := #[inVid, nv],
      outputs := #[(nv + 1, { shape := #[1, c, h, w], dtype := .fp16 })]
    } = some (Env.set env1 (nv + 1) (liftFp16Tensor diffVal)) :=
    evalSingleOutputNode_sem onnxCoreQuantSem env1 _ [liftFp16Tensor x4, liftFp16Tensor muVal]
      (nv + 1) _ diffVal rfl (by simp [lookupAll, hEnv1X, hEnv1Mu])
      (by simp [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute,
            unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor, coreFp16EvalCompute, hEvSubCore])
      (by simpa using hDiffSh)
  let env2 := Env.set env1 (nv + 1) (liftFp16Tensor diffVal)
  -- Step 3: sq = square diffVal
  have hLiftDiff : liftOnnxToCoreTensorVal diffVal = diffVal := liftOnnxToCoreTensorVal_eq_self diffVal (by rw [hDiffSh]; rfl)
  obtain ⟨sqVal, hEvSq, hSqSh, hSqNd⟩ :=
    evalOnnxCoreUnaryTensor_step (uop := .square) (nodeName := s!"{baseName}_sq")
      (inVid := nv + 1) (outVid := nv + 2) (envCur := env2)
      (dagOp := .peSquare) rfl hValWork hDiffSh (by rw [hLiftDiff]; exact Env.set_eq env1 (nv + 1) _)
  have hLiftSq : liftOnnxToCoreTensorVal sqVal = sqVal := liftOnnxToCoreTensorVal_eq_self sqVal (by rw [hSqSh]; rfl)
  rw [hLiftSq] at hSqNd
  let env3 := Env.set env2 (nv + 2) (liftFp16Tensor sqVal)
  -- Step 4: var = mean sqVal
  obtain ⟨varVal, hEvVar, hVarSh, _, hVarNd⟩ :=
    evalOnnxCoreReduceTensor_step (nodeName := s!"{baseName}_var")
      (inVid := nv + 2) (outVid := nv + 3) (envCur := env3)
      (Or.inl rfl) hResRed hSqSh (by rw [hLiftSq]; exact Env.set_eq env2 (nv + 2) _)
  have hLiftVar : liftOnnxToCoreTensorVal varVal = varVal := liftOnnxToCoreTensorVal_eq_self varVal (by rw [hVarSh]; rfl)
  rw [hLiftVar] at hVarNd
  let env4 := Env.set env3 (nv + 3) (liftFp16Tensor varVal)
  -- Step 5: varEps = scalarAdd epsBits varVal
  obtain ⟨varEpsVal, hEvEps, hVarEpsSh, hEpsNd⟩ :=
    evalOnnxCoreUnaryTensor_step (uop := .scalarAdd epsBits) (nodeName := s!"{baseName}_eps")
      (inVid := nv + 3) (outVid := nv + 4) (envCur := env4)
      (dagOp := .peChain none (some epsBits) none) rfl hValRed hVarSh (by rw [hLiftVar]; exact Env.set_eq env3 (nv + 3) _)
  have hLiftEps : liftOnnxToCoreTensorVal varEpsVal = varEpsVal := liftOnnxToCoreTensorVal_eq_self varEpsVal (by rw [hVarEpsSh]; rfl)
  rw [hLiftEps] at hEpsNd
  let env5 := Env.set env4 (nv + 4) (liftFp16Tensor varEpsVal)
  -- Step 6: invStd = rsqrt varEpsVal
  obtain ⟨invStdVal, hEvRsqrt, hInvStdSh, _, hRsqrtOnnx, hRsqrtCore⟩ :=
    evalOnnxCoreLutTensor_step (nodeName := s!"{baseName}_rsqrt")
      (inVid := nv + 4) (outVid := nv + 5) (envCur := env5)
      hValRed hRsqrtLut hVarEpsSh (by rw [hLiftEps]; exact Env.set_eq env4 (nv + 4) _)
  have hLiftInv : liftOnnxToCoreTensorVal invStdVal = invStdVal := liftOnnxToCoreTensorVal_eq_self invStdVal (by rw [hInvStdSh]; rfl)
  rw [hLiftInv] at hRsqrtOnnx hRsqrtCore
  let env6 := Env.set env5 (nv + 5) (liftFp16Tensor invStdVal)
  -- Step 7: norm = mul diffVal invStdVal
  have hEnv6Diff : env6 (nv + 1) = some (liftFp16Tensor diffVal) := by
    dsimp only [env6, env5, env4, env3, env2]
    rw [Env.set_ne _ _ _ _ (Nat.ne_of_lt (by omega)), Env.set_ne _ _ _ _ (Nat.ne_of_lt (by omega)),
      Env.set_ne _ _ _ _ (Nat.ne_of_lt (by omega)), Env.set_ne _ _ _ _ (Nat.ne_of_lt (by omega)), Env.set_eq]
  have hEnv6Inv : env6 (nv + 5) = some (liftFp16Tensor invStdVal) := Env.set_eq _ _ _
  have hChkMul : checkCoreBinaryBroadcast "InstanceNormalization" diffVal.shape invStdVal.shape [1, c, h, w] = .ok () := by
    rw [hDiffSh, hInvStdSh]; exact hBinChk
  obtain ⟨normVal, hEvNormCore, hNormSh, _⟩ :=
    evalCoreBinaryVal_of_check (bop := .mul) (Or.inr (Or.inr rfl)) hChkMul
  have hEvNorm : evalOnnxCoreBinaryTensor "InstanceNormalization" .mul diffVal invStdVal = .ok normVal := by
    unfold evalOnnxCoreBinaryTensor; rw [hDiffSh, hInvStdSh, hBcastRed]; simp only [hEvNormCore, pure, Except.pure]
  have hNormNd : evalNode onnxCoreQuantSem env6 {
      name := s!"{baseName}_norm", op := .elemBinary .mul, inputs := #[nv + 1, nv + 5],
      outputs := #[(nv + 6, { shape := #[1, c, h, w], dtype := .fp16 })]
    } = some (Env.set env6 (nv + 6) (liftFp16Tensor normVal)) :=
    evalSingleOutputNode_sem onnxCoreQuantSem env6 _ [liftFp16Tensor diffVal, liftFp16Tensor invStdVal]
      (nv + 6) _ normVal rfl (by simp [lookupAll, hEnv6Diff, hEnv6Inv])
      (by simp [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute,
            unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor, coreFp16EvalCompute, hEvNormCore])
      (by simpa using hNormSh)
  let env7 := Env.set env6 (nv + 6) (liftFp16Tensor normVal)
  refine ⟨muVal, diffVal, sqVal, varVal, varEpsVal, invStdVal, normVal, env7,
    hEvMean, hEvSub, hEvSq, hEvVar, hEvEps, hEvRsqrt, hEvNorm, hNormSh, rfl, rfl,
    ?_, ?_, Env.set_eq _ _ _, fun v hv => ?_, fun v hv => ?_⟩
  · dsimp only [evalNodes]
    rw [hMeanNd]; dsimp only
    rw [hSubNd]; dsimp only
    rw [hSqNd]; dsimp only
    rw [hVarNd]; dsimp only
    rw [hEpsNd]; dsimp only
    rw [hRsqrtOnnx]; dsimp only
    rw [hNormNd]
  · dsimp only [evalNodes]
    rw [(evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)).trans hMeanNd]; dsimp only
    rw [(evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)).trans hSubNd]; dsimp only
    rw [(evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)).trans hSqNd]; dsimp only
    rw [(evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)).trans hVarNd]; dsimp only
    rw [(evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)).trans hEpsNd]; dsimp only
    rw [hRsqrtCore]; dsimp only
    rw [(evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)).trans hNormNd]
  · have hvN : (v : Nat) < nv := hv; dsimp only [env7, env6, env5, env4, env3, env2, env1]
    rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)),
      Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)),
      Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)),
      Env.set_ne _ _ _ v (Nat.ne_of_lt hvN)]
  · have hvN : nv + 7 ≤ (v : Nat) := hv; dsimp only [env7, env6, env5, env4, env3, env2, env1]
    rw [Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)),
      Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)),
      Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)),
      Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega))]

theorem lowerInstanceNorm_sim
    {opset : Int} {st st' : LowerState} {nds : List (IRNode CoreOp)} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hOp : nd.opType = "InstanceNormalization")
    (hStep : lowerInstanceNorm opset st nd = .ok (st', nds))
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st st' nd nds evalSt envCore := by
  obtain ⟨hFreshEval, hOutProps⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  unfold lowerInstanceNorm at hStep
  obtain ⟨hOps, h1⟩ := except_ite_prop_throw_any hStep
  obtain ⟨hIO, h2⟩ := except_ite_throw_any h1
  obtain ⟨epsBits32, hAttr, h3⟩ := except_bind_ok h2
  obtain ⟨hEps32Pos, h4⟩ := except_ite_throw_any h3
  obtain ⟨hEps16Fin, h5⟩ := except_ite_throw_any h4
  obtain ⟨⟨xVid, xShape⟩, hXAct, h6⟩ := except_bind_ok h5
  dsimp only at h6
  cases hScaleLu : lookupStaticFp16TensorVal? st nd.inputs[1]! with | none => simp [hScaleLu] at h6 | some scaleTv =>
  simp only [hScaleLu] at h6
  cases hBiasLu : lookupStaticFp16TensorVal? st nd.inputs[2]! with | none => simp [hBiasLu] at h6 | some biasTv =>
  simp only [hBiasLu] at h6
  have hOut1 : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hFreshEnv : onnxValEnvLookup evalSt.env nd.outputs[0]! = none :=
    (isNameBoundInState_false_parts (hOutProps nd.outputs[0]! (by rw [array_toList_singleton hOut1]; simp)).2).1
  have hXLu := lookupActivation_ok hXAct
  obtain ⟨hXLt, xOnnx, hXOnnx, hXCore, hXSh, hXDims⟩ := hRel.mpValid nd.inputs[0]! xVid xShape false hXLu
  simp only [Bool.false_eq_true, ↓reduceIte] at hXCore
  have hScaleOnnx := hRel.lookupStaticFp16TensorVal_eq hScaleLu
  have hBiasOnnx := hRel.lookupStaticFp16TensorVal_eq hBiasLu
  let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
  let epsBits := canonicalZeroF16 (f32BitsToF16 epsBits32)
  have hShapeCase : ∃ (is3D : Bool) (c h w : Nat),
      scaleTv.shape = [c] ∧ biasTv.shape = [c] ∧
      checkUnshiftedGeneralLut "InstanceNormalization" (.rsqrt 0.0) = .ok () ∧
      ((is3D = false ∧ xShape = [1, c, h, w] ∧ 0 < c ∧ c ≤ 65535 ∧ 0 < h ∧ h ≤ 65535 ∧ 0 < w ∧ w ≤ 65535 ∧
        let (nvCore, vNorm4, core7Nds) := emitGroupNormCore7 baseName xVid [1, c, h, w] [1, c, 1, 1] #[2, 3] epsBits st.nextVid
        st' = { st with nextVid := nvCore + 4, mp := (nd.outputs[0]!, nvCore + 3, xShape, false) :: st.mp } ∧
        nds = core7Nds ++
          [{ name := s!"{baseName}_scale_c", op := .const (.fp16 (tensorValToFp16Bytes scaleTv)),
             inputs := #[], outputs := #[(nvCore, { shape := #[1, c, 1, 1], dtype := .fp16 })] },
           { name := s!"{baseName}_bias_c", op := .const (.fp16 (tensorValToFp16Bytes biasTv)),
             inputs := #[], outputs := #[(nvCore + 1, { shape := #[1, c, 1, 1], dtype := .fp16 })] },
           { name := s!"{baseName}_scale", op := .elemBinary .mul, inputs := #[vNorm4, nvCore],
             outputs := #[(nvCore + 2, { shape := xShape.toArray, dtype := .fp16 })] },
           { name := baseName, op := .elemBinary .add, inputs := #[nvCore + 2, nvCore + 1],
             outputs := #[(nvCore + 3, { shape := xShape.toArray, dtype := .fp16 })] }]) ∨
       (is3D = true ∧ h = 1 ∧ xShape = [1, c, w] ∧ 0 < c ∧ c ≤ 65535 ∧ 0 < w ∧ w ≤ 65535 ∧
        let (nvCore, vNorm4, core7Nds) := emitGroupNormCore7 baseName st.nextVid [1, c, 1, w] [1, c, 1, 1] #[2, 3] epsBits (st.nextVid + 1)
        st' = { st with nextVid := nvCore + 1 + 4, mp := (nd.outputs[0]!, nvCore + 1 + 3, xShape, false) :: st.mp } ∧
        nds = ([{ name := s!"{baseName}_x4d", op := .reshape #[1, c, 1, w], inputs := #[xVid],
                  outputs := #[(st.nextVid, { shape := #[1, c, 1, w], dtype := .fp16 })] }] ++ core7Nds ++
               [{ name := s!"{baseName}_unlift", op := .reshape #[1, c, w], inputs := #[vNorm4],
                  outputs := #[(nvCore, { shape := #[1, c, w], dtype := .fp16 })] }]) ++
          [{ name := s!"{baseName}_scale_c", op := .const (.fp16 (tensorValToFp16Bytes scaleTv)),
             inputs := #[], outputs := #[(nvCore + 1, { shape := #[1, c, 1], dtype := .fp16 })] },
           { name := s!"{baseName}_bias_c", op := .const (.fp16 (tensorValToFp16Bytes biasTv)),
             inputs := #[], outputs := #[(nvCore + 1 + 1, { shape := #[1, c, 1], dtype := .fp16 })] },
           { name := s!"{baseName}_scale", op := .elemBinary .mul, inputs := #[nvCore, nvCore + 1],
             outputs := #[(nvCore + 1 + 2, { shape := xShape.toArray, dtype := .fp16 })] },
           { name := baseName, op := .elemBinary .add, inputs := #[nvCore + 1 + 2, nvCore + 1 + 1],
             outputs := #[(nvCore + 1 + 3, { shape := xShape.toArray, dtype := .fp16 })] }])) := by
    split at h6
    · rename_i c h w
      obtain ⟨hB, h6a⟩ := except_ite_throw_any h6
      obtain ⟨hScF, h6b⟩ := except_ite_throw_any h6a
      obtain ⟨hBiF, h6c⟩ := except_ite_throw_any h6b
      obtain ⟨⟨⟩, hRsq, h6d⟩ := except_bind_ok h6c; cases h6d
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hB
      exact ⟨false, c, h, w, by simpa [bne_eq_false_iff_eq] using hScF, by simpa [bne_eq_false_iff_eq] using hBiF, hRsq,
        Or.inl ⟨rfl, rfl, by omega, by omega, by omega, by omega, by omega, by omega, rfl, rfl⟩⟩
    · rename_i c w
      obtain ⟨hB, h6a⟩ := except_ite_throw_any h6
      obtain ⟨hScF, h6b⟩ := except_ite_throw_any h6a
      obtain ⟨hBiF, h6c⟩ := except_ite_throw_any h6b
      obtain ⟨⟨⟩, hRsq, h6d⟩ := except_bind_ok h6c; cases h6d
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hB
      exact ⟨true, c, 1, w, by simpa [bne_eq_false_iff_eq] using hScF, by simpa [bne_eq_false_iff_eq] using hBiF, hRsq,
        Or.inr ⟨rfl, rfl, rfl, by omega, by omega, by omega, by omega, rfl, rfl⟩⟩
    · cases h6
  obtain ⟨is3D, c, h, w, hScaleSh, hBiasSh, hRsqrtLut, hShCases⟩ := hShapeCase
  have hLiftX : liftOnnxToCoreTensorVal xOnnx = xOnnx := by
    rcases hShCases with ⟨_, hSh, _⟩ | ⟨_, _, hSh, _⟩ <;>
      exact liftOnnxToCoreTensorVal_eq_self xOnnx (by rw [hXSh, hSh]; rfl)
  rw [hLiftX] at hXCore
  have hBounds : (0 < c ∧ c ≤ 65535) ∧ (0 < h ∧ h ≤ 65535) ∧ (0 < w ∧ w ≤ 65535) := by
    rcases hShCases with ⟨_, _, hc1, hc2, hh1, hh2, hw1, hw2, _⟩ | ⟨_, rfl, _, hc1, hc2, hw1, hw2, _⟩
    · exact ⟨⟨hc1, hc2⟩, ⟨hh1, hh2⟩, ⟨hw1, hw2⟩⟩
    · exact ⟨⟨hc1, hc2⟩, ⟨by decide, by decide⟩, ⟨hw1, hw2⟩⟩
  let paramSh : List Nat := if is3D then [1, c, 1] else [1, c, 1, 1]
  have hParamPos : paramSh.all (· > 0) = true := by
    rcases hShCases with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [paramSh, hBounds.1.1]
  have hScaleProd : shapeProd paramSh = shapeProd scaleTv.shape := by
    rcases hShCases with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [paramSh, hScaleSh, shapeProd, Nat.one_mul, Nat.mul_one]
  have hBiasProd : shapeProd paramSh = shapeProd biasTv.shape := by
    rcases hShCases with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [paramSh, hBiasSh, shapeProd, Nat.one_mul, Nat.mul_one]
  let scaleReshaped : TensorVal UInt16 := {
    shape := paramSh, data := fun idx => scaleTv.data ⟨idx.val, hScaleProd ▸ idx.isLt⟩
  }
  let biasReshaped : TensorVal UInt16 := {
    shape := paramSh, data := fun idx => biasTv.data ⟨idx.val, hBiasProd ▸ idx.isLt⟩
  }
  have hEvScaleR : evalReshape paramSh.toArray scaleTv = some scaleReshaped :=
    evalReshape_exact hParamPos hScaleProd
  have hEvBiasR : evalReshape paramSh.toArray biasTv = some biasReshaped :=
    evalReshape_exact hParamPos hBiasProd
  have hBcastAff : onnxBroadcastShape? xShape paramSh = some xShape := by
    rcases hShCases with ⟨rfl, hSh, hc1, _, hh1, _, hw1, _⟩ | ⟨rfl, _, hSh, hc1, _, hw1, _⟩
    · rw [hSh]; unfold onnxBroadcastShape?
      simp [paramSh, onnxBroadcastShapeAux, show c ≠ 0 by omega, show h ≠ 0 by omega, show w ≠ 0 by omega]
      by_cases h2 : h = 1 <;> by_cases h3 : w = 1 <;> simp [h2, h3]
    · rw [hSh]; unfold onnxBroadcastShape?
      simp [paramSh, onnxBroadcastShapeAux, show c ≠ 0 by omega, show w ≠ 0 by omega]
      by_cases h2 : w = 1 <;> simp [h2]
  have hChkAff : checkCoreBinaryBroadcast "InstanceNormalization" xShape paramSh xShape = .ok () := by
    rcases hShCases with ⟨rfl, hSh, hc1, _, hh1, _, hw1, _⟩ | ⟨rfl, _, hSh, hc1, _, hw1, _⟩
    · rw [hSh]; unfold checkCoreBinaryBroadcast
      have hO : logicalToDims? [1, c, h, w] = some { c := c, h := h, w := w } := by unfold logicalToDims?; simp [hc1, hh1, hw1]
      have hL : alignToLogical? [1, c, h, w] [1, c, h, w] = some { c := c, h := h, w := w } := by unfold alignToLogical?; simp; omega
      have hR : alignToLogical? [1, c, 1, 1] [1, c, h, w] = some { c := c, h := 1, w := 1 } := by unfold alignToLogical?; simp; omega
      have hBc : bcastCompatible { c := c, h := h, w := w } { c := c, h := 1, w := 1 } { c := c, h := h, w := w } = true := by
        unfold bcastCompatible; simp; omega
      simp [paramSh, hO, hL, hR, hBc, pure, Except.pure]
    · rw [hSh]; unfold checkCoreBinaryBroadcast
      have hO : logicalToDims? [1, c, w] = some { c := c, h := 1, w := w } := by unfold logicalToDims?; simp [hc1, hw1]
      have hL : alignToLogical? [1, c, w] [1, c, w] = some { c := c, h := 1, w := w } := by unfold alignToLogical?; simp; omega
      have hR : alignToLogical? [1, c, 1] [1, c, w] = some { c := c, h := 1, w := 1 } := by unfold alignToLogical?; simp; omega
      have hBc : bcastCompatible { c := c, h := 1, w := w } { c := c, h := 1, w := 1 } { c := c, h := 1, w := w } = true := by
        unfold bcastCompatible; simp; omega
      simp [paramSh, hO, hL, hR, hBc, pure, Except.pure]
  let affNds (nvN vN : Nat) : List (IRNode CoreOp) :=
    [{ name := s!"{baseName}_scale_c", op := .const (.fp16 (tensorValToFp16Bytes scaleTv)),
       inputs := #[], outputs := #[(nvN, { shape := paramSh.toArray, dtype := .fp16 })] },
     { name := s!"{baseName}_bias_c", op := .const (.fp16 (tensorValToFp16Bytes biasTv)),
       inputs := #[], outputs := #[(nvN + 1, { shape := paramSh.toArray, dtype := .fp16 })] },
     { name := s!"{baseName}_scale", op := .elemBinary .mul, inputs := #[vN, nvN],
       outputs := #[(nvN + 2, { shape := xShape.toArray, dtype := .fp16 })] },
     { name := baseName, op := .elemBinary .add, inputs := #[nvN + 2, nvN + 1],
       outputs := #[(nvN + 3, { shape := xShape.toArray, dtype := .fp16 })] }]
  have hAffTail : ∀ (nvN vN : Nat) (normNds : List (IRNode CoreOp))
      (envN : Env CoreQuantScalar) (normVal : TensorVal UInt16),
      st.nextVid ≤ nvN → vN < nvN → normVal.shape = xShape →
      evalNodes onnxCoreQuantSem envCore normNds = some envN →
      evalNodes coreFp16QuantSem envCore normNds = some envN →
      envN vN = some (liftFp16Tensor normVal) →
      (∀ v, v < st.nextVid → envN v = envCore v) →
      (∀ v, nvN ≤ v → envN v = envCore v) →
      ∃ (scaledVal yVal : TensorVal UInt16) (envOut : Env CoreQuantScalar),
        evalOnnxCoreBinaryTensor "InstanceNormalization" .mul normVal scaleReshaped = .ok scaledVal ∧
        evalOnnxCoreBinaryTensor "InstanceNormalization" .add scaledVal biasReshaped = .ok yVal ∧
        evalNodes onnxCoreQuantSem envCore (normNds ++ affNds nvN vN) = some envOut ∧
        evalNodes coreFp16QuantSem envCore (normNds ++ affNds nvN vN) = some envOut ∧
        LowerStateRel { st with nextVid := nvN + 4, mp := (nd.outputs[0]!, nvN + 3, xShape, false) :: st.mp }
          { evalSt with env := (nd.outputs[0]!, yVal) :: evalSt.env } envOut ∧
        (AllNonNaNExt st evalSt →
          AllNonNaNExt { st with nextVid := nvN + 4, mp := (nd.outputs[0]!, nvN + 3, xShape, false) :: st.mp }
            { evalSt with env := (nd.outputs[0]!, yVal) :: evalSt.env }) := by
    intro nvN vN normNds envN normVal hLeN hVN hNormSh hEvNO hEvNC hEnvN hPresN hHiN
    have hScNd := evalNode_const_tensorValToFp16Bytes (nodeName := s!"{baseName}_scale_c")
      (outVid := nvN) (envCur := envN) hParamPos hScaleProd
    let envS1 := Env.set envN nvN (liftFp16Tensor scaleReshaped)
    have hBiNd := evalNode_const_tensorValToFp16Bytes (nodeName := s!"{baseName}_bias_c")
      (outVid := nvN + 1) (envCur := envS1) hParamPos hBiasProd
    let envS2 := Env.set envS1 (nvN + 1) (liftFp16Tensor biasReshaped)
    have hChkMul1 : checkCoreBinaryBroadcast "InstanceNormalization" normVal.shape scaleReshaped.shape xShape = .ok () := by
      rw [hNormSh]; exact hChkAff
    obtain ⟨scaledVal, hEvMulCore, hScaledSh, _⟩ :=
      evalCoreBinaryVal_of_check (bop := .mul) (Or.inr (Or.inr rfl)) hChkMul1
    have hEvMul : evalOnnxCoreBinaryTensor "InstanceNormalization" .mul normVal scaleReshaped = .ok scaledVal := by
      unfold evalOnnxCoreBinaryTensor; rw [hNormSh]; simp only [scaleReshaped, hBcastAff, hEvMulCore, pure, Except.pure]
    have hEnvS2N : envS2 vN = some (liftFp16Tensor normVal) := by
      dsimp only [envS2, envS1]
      rw [Env.set_ne _ _ _ _ (Nat.ne_of_lt (by omega)), Env.set_ne _ _ _ _ (Nat.ne_of_lt hVN)]; exact hEnvN
    have hEnvS2Sc : envS2 nvN = some (liftFp16Tensor scaleReshaped) := by
      dsimp only [envS2, envS1]
      rw [Env.set_ne _ _ _ _ (Nat.ne_of_lt (Nat.lt_succ_self _)), Env.set_eq]
    have hMulNd : evalNode onnxCoreQuantSem envS2 {
        name := s!"{baseName}_scale", op := .elemBinary .mul, inputs := #[vN, nvN],
        outputs := #[(nvN + 2, { shape := xShape.toArray, dtype := .fp16 })]
      } = some (Env.set envS2 (nvN + 2) (liftFp16Tensor scaledVal)) :=
      evalSingleOutputNode_sem onnxCoreQuantSem envS2 _ [liftFp16Tensor normVal, liftFp16Tensor scaleReshaped]
        (nvN + 2) _ scaledVal rfl (by simp [lookupAll, hEnvS2N, hEnvS2Sc])
        (by simp [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute,
              unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor, coreFp16EvalCompute, hEvMulCore])
        (by simpa using hScaledSh)
    let envS3 := Env.set envS2 (nvN + 2) (liftFp16Tensor scaledVal)
    have hChkAdd1 : checkCoreBinaryBroadcast "InstanceNormalization" scaledVal.shape biasReshaped.shape xShape = .ok () := by
      rw [hScaledSh]; exact hChkAff
    obtain ⟨yVal, hEvAddCore, hYSh, hYNN⟩ :=
      evalCoreBinaryVal_of_check (bop := .add) (Or.inl rfl) hChkAdd1
    have hEvAdd : evalOnnxCoreBinaryTensor "InstanceNormalization" .add scaledVal biasReshaped = .ok yVal := by
      unfold evalOnnxCoreBinaryTensor; rw [hScaledSh]; simp only [biasReshaped, hBcastAff, hEvAddCore, pure, Except.pure]
    have hEnvS3Sc : envS3 (nvN + 2) = some (liftFp16Tensor scaledVal) := Env.set_eq _ _ _
    have hEnvS3Bi : envS3 (nvN + 1) = some (liftFp16Tensor biasReshaped) := by
      dsimp only [envS3, envS2]; rw [Env.set_ne _ _ _ _ (Nat.ne_of_lt (by omega)), Env.set_eq]
    have hAddNd : evalNode onnxCoreQuantSem envS3 {
        name := baseName, op := .elemBinary .add, inputs := #[nvN + 2, nvN + 1],
        outputs := #[(nvN + 3, { shape := xShape.toArray, dtype := .fp16 })]
      } = some (Env.set envS3 (nvN + 3) (liftFp16Tensor yVal)) :=
      evalSingleOutputNode_sem onnxCoreQuantSem envS3 _ [liftFp16Tensor scaledVal, liftFp16Tensor biasReshaped]
        (nvN + 3) _ yVal rfl (by simp [lookupAll, hEnvS3Sc, hEnvS3Bi])
        (by simp [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute,
              unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor, coreFp16EvalCompute, hEvAddCore])
        (by simpa using hYSh)
    let envOut := Env.set envS3 (nvN + 3) (liftFp16Tensor yVal)
    have hLiftY : liftOnnxToCoreTensorVal yVal = yVal := by
      rcases hShCases with ⟨_, hSh, _⟩ | ⟨_, _, hSh, _⟩ <;>
        exact liftOnnxToCoreTensorVal_eq_self yVal (by rw [hYSh, hSh]; rfl)
    refine ⟨scaledVal, yVal, envOut, hEvMul, hEvAdd, ?_, ?_, ?_, fun hNN => allNonNaNExt_add_mp_act hRel hFreshEnv hNN hYNN⟩
    · dsimp only [envS1, envS2, envS3, scaleReshaped, biasReshaped] at hBiNd hMulNd hAddNd
      rw [evalNodes_append, hEvNO]; dsimp only [Option.bind, affNds, evalNodes]
      rw [hScNd]; dsimp only
      rw [hBiNd]; dsimp only
      rw [hMulNd]; dsimp only
      rw [hAddNd]
    · dsimp only [envS1, envS2, envS3, scaleReshaped, biasReshaped] at hBiNd hMulNd hAddNd
      rw [evalNodes_append, hEvNC]; dsimp only [Option.bind, affNds, evalNodes]
      rw [(evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)).trans hScNd]; dsimp only
      rw [(evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)).trans hBiNd]; dsimp only
      rw [(evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)).trans hMulNd]; dsimp only
      rw [(evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)).trans hAddNd]
    · exact lowerStateRel_add_mp_act hRel hFreshEnv (Nat.le_trans hLeN (by omega)) (Nat.lt_succ_self _)
        hYSh (hXDims rfl) (by rw [hLiftY]; exact Env.set_eq _ _ _)
        (fun v hv => by
          have hvN : (v : Nat) < nvN := Nat.lt_of_lt_of_le hv hLeN
          dsimp only [envOut, envS3, envS2, envS1]
          rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)),
            Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_lt hvN)]
          exact hPresN v hv)
        (fun v hv => by
          have hvN : nvN + 4 ≤ (v : Nat) := hv
          dsimp only [envOut, envS3, envS2, envS1]
          rw [Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)),
            Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega))]
          rw [hHiN v (by omega)]; exact hRel.freshCore v (by omega))
  rcases hShCases with ⟨rfl, hSh4, hc1, hc2, hh1, hh2, hw1, hw2, hStEq, hNdsEq⟩ | ⟨rfl, rfl, hSh3, hc1, hc2, hw1, hw2, hStEq, hNdsEq⟩
  · -- 4D case
    obtain ⟨muV, diffV, sqV, varV, varEpsV, invStdV, normV, envN,
      hMean, hSub, hSq, hVar, hEps, hRsq, hNorm, hNormSh, _, _, hEvNO, hEvNC, hEnvN, hPresN, hHiN⟩ :=
      emitInstanceNormCore7_sim (baseName := baseName) (inVid := xVid) (nv := st.nextVid)
        (epsBits := canonicalZeroF16 (f32BitsToF16 epsBits32))
        hBounds.1 hBounds.2.1 hBounds.2.2 hRsqrtLut hXLt hXCore (hXSh.trans hSh4)
    obtain ⟨scV, yV, envOut, hMul, hAdd, hAllO, hAllC, hRel', hNN'⟩ :=
      hAffTail (st.nextVid + 7) (st.nextVid + 6) _ envN normV
        (by omega) (by omega) (hNormSh.trans hSh4.symm) hEvNO hEvNC hEnvN hPresN hHiN
    have hEvScaleR4 : evalReshape #[1, c, 1, 1] scaleTv = some scaleReshaped := by
      simpa [paramSh] using hEvScaleR
    have hEvBiasR4 : evalReshape #[1, c, 1, 1] biasTv = some biasReshaped := by
      simpa [paramSh] using hEvBiasR
    have hEval : evalOnnxNodeExtended opset evalSt nd =
        .ok { evalSt with env := (nd.outputs[0]!, yV) :: evalSt.env } := by
      unfold evalOnnxNodeExtended evalOnnxNodeExtendedDense evalOnnxInstanceNorm
      have hB4 : (c == 0 || h == 0 || w == 0 || c > 65535 || h > 65535 || w > 65535) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
      simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
        hFreshEval, hOp, hOps, hIO, hAttr, hEps32Pos, hEps16Fin, hXOnnx, hScaleOnnx, hBiasOnnx,
        hXSh, hSh4, hB4, hScaleSh, hBiasSh, bne_self_eq_false,
        hMean, hSub, hSq, hVar, hEps, hRsq, hNorm, hEvScaleR4, hEvBiasR4, hMul, hAdd]
    dsimp only [emitGroupNormCore7, epsBits] at hStEq hNdsEq hAllO hAllC
    rw [hStEq, hNdsEq]
    refine ⟨_, envOut, hEval, ?_, hRel', fun hNN => ⟨?_, hNN' hNN⟩⟩
    · simpa [baseName, paramSh, affNds] using hAllO
    · simpa [baseName, paramSh, affNds] using hAllC
  · -- 3D case
    have hPos4 : ([1, c, 1, w] : List Nat).all (· > 0) = true := by simp [hc1, hw1]
    have hProd4 : shapeProd [1, c, 1, w] = shapeProd xOnnx.shape := by
      rw [hXSh, hSh3]; simp [shapeProd, Nat.one_mul, Nat.mul_one]
    let x4 : TensorVal UInt16 := { shape := [1, c, 1, w], data := fun idx => xOnnx.data ⟨idx.val, hProd4 ▸ idx.isLt⟩ }
    have hEvLift : evalReshape #[1, c, 1, w] xOnnx = some x4 := evalReshape_exact hPos4 hProd4
    have hLiftNd : evalNode onnxCoreQuantSem envCore {
        name := s!"{baseName}_x4d", op := .reshape #[1, c, 1, w], inputs := #[xVid],
        outputs := #[(st.nextVid, { shape := #[1, c, 1, w], dtype := .fp16 })]
      } = some (Env.set envCore st.nextVid (liftFp16Tensor x4)) :=
      evalSingleOutputNode_sem onnxCoreQuantSem envCore _ [liftFp16Tensor xOnnx]
        st.nextVid _ x4 rfl (by simp [lookupAll, hXCore])
        (by simp [onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor #[1, c, 1, w] xOnnx x4 hEvLift])
        rfl
    let envL := Env.set envCore st.nextVid (liftFp16Tensor x4)
    obtain ⟨muV, diffV, sqV, varV, varEpsV, invStdV, norm4V, envC7,
      hMean, hSub, hSq, hVar, hEps, hRsq, hNorm4, hNorm4Sh, _, _, hEvC7O, hEvC7C, hEnvC7, hPresC7, hHiC7⟩ :=
      emitInstanceNormCore7_sim (baseName := baseName) (inVid := st.nextVid) (nv := st.nextVid + 1)
        (epsBits := canonicalZeroF16 (f32BitsToF16 epsBits32)) (envCur := envL) (x4 := x4)
        hBounds.1 hBounds.2.1 hBounds.2.2 hRsqrtLut (Nat.lt_succ_self _) (Env.set_eq envCore st.nextVid _) rfl
    have hPos3 : ([1, c, w] : List Nat).all (· > 0) = true := by simp [hc1, hw1]
    have hProd3 : shapeProd [1, c, w] = shapeProd norm4V.shape := by
      rw [hNorm4Sh]; simp [shapeProd, Nat.one_mul, Nat.mul_one]
    let norm3V : TensorVal UInt16 := { shape := [1, c, w], data := fun idx => norm4V.data ⟨idx.val, hProd3 ▸ idx.isLt⟩ }
    have hEvUnlift : evalReshape #[1, c, w] norm4V = some norm3V := evalReshape_exact hPos3 hProd3
    have hUnliftNd : evalNode onnxCoreQuantSem envC7 {
        name := s!"{baseName}_unlift", op := .reshape #[1, c, w], inputs := #[st.nextVid + 1 + 6],
        outputs := #[(st.nextVid + 1 + 7, { shape := #[1, c, w], dtype := .fp16 })]
      } = some (Env.set envC7 (st.nextVid + 1 + 7) (liftFp16Tensor norm3V)) :=
      evalSingleOutputNode_sem onnxCoreQuantSem envC7 _ [liftFp16Tensor norm4V]
        (st.nextVid + 1 + 7) _ norm3V rfl (by simp [lookupAll, hEnvC7])
        (by simp [onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor #[1, c, w] norm4V norm3V hEvUnlift])
        rfl
    let envN := Env.set envC7 (st.nextVid + 1 + 7) (liftFp16Tensor norm3V)
    let norm3Nds :=
      [{ name := s!"{baseName}_x4d", op := .reshape #[1, c, 1, w], inputs := #[xVid],
          outputs := #[(st.nextVid, { shape := #[1, c, 1, w], dtype := .fp16 })] }] ++
       (emitGroupNormCore7 baseName st.nextVid [1, c, 1, w] [1, c, 1, 1] #[2, 3]
         (canonicalZeroF16 (f32BitsToF16 epsBits32)) (st.nextVid + 1)).2.2 ++
       [{ name := s!"{baseName}_unlift", op := .reshape #[1, c, w], inputs := #[st.nextVid + 1 + 6],
          outputs := #[(st.nextVid + 1 + 7, { shape := #[1, c, w], dtype := .fp16 })] }]
    have hEvNO : evalNodes onnxCoreQuantSem envCore norm3Nds = some envN := by
      dsimp only [norm3Nds]; rw [evalNodes_append, evalNodes_append]
      dsimp only [evalNodes]; rw [hLiftNd]; simp only [Option.bind_some]
      dsimp only [envL] at hEvC7O; rw [hEvC7O]; simp only [Option.bind_some]; rw [hUnliftNd]
    have hEvNC : evalNodes coreFp16QuantSem envCore norm3Nds = some envN := by
      dsimp only [norm3Nds]; rw [evalNodes_append, evalNodes_append]
      dsimp only [evalNodes]
      rw [(evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)).trans hLiftNd]; simp only [Option.bind_some]
      dsimp only [envL] at hEvC7C; rw [hEvC7C]; simp only [Option.bind_some]
      rw [(evalNode_onnx_eq_core_of_ne_lut _ _ (fun _ h => by cases h)).trans hUnliftNd]
    obtain ⟨scV, yV, envOut, hMul, hAdd, hAllO, hAllC, hRel', hNN'⟩ :=
      hAffTail (st.nextVid + 1 + 7 + 1) (st.nextVid + 1 + 7) norm3Nds envN norm3V
        (by omega) (by omega) hSh3.symm hEvNO hEvNC (Env.set_eq _ _ _)
        (fun v hv => by
          have hvN : (v : Nat) < st.nextVid := hv; dsimp only [envN]
          rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), hPresC7 v (by omega)]
          exact Env.set_ne _ _ _ v (Nat.ne_of_lt hvN))
        (fun v hv => by
          have hvN : st.nextVid + 1 + 7 + 1 ≤ (v : Nat) := hv; dsimp only [envN]
          rw [Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)), hHiC7 v (by omega)]
          exact Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)))
    have hEvScaleR3 : evalReshape #[1, c, 1] scaleTv = some scaleReshaped := by
      simpa [paramSh] using hEvScaleR
    have hEvBiasR3 : evalReshape #[1, c, 1] biasTv = some biasReshaped := by
      simpa [paramSh] using hEvBiasR
    have hEval : evalOnnxNodeExtended opset evalSt nd =
        .ok { evalSt with env := (nd.outputs[0]!, yV) :: evalSt.env } := by
      unfold evalOnnxNodeExtended evalOnnxNodeExtendedDense evalOnnxInstanceNorm
      have hB3 : (c == 0 || w == 0 || c > 65535 || w > 65535) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
      simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
        hFreshEval, hOp, hOps, hIO, hAttr, hEps32Pos, hEps16Fin, hXOnnx, hScaleOnnx, hBiasOnnx,
        hXSh, hSh3, hB3, hEvLift, hScaleSh, hBiasSh, bne_self_eq_false,
        hMean, hSub, hSq, hVar, hEps, hRsq, hNorm4, hEvUnlift, hEvScaleR3, hEvBiasR3, hMul, hAdd]
    dsimp only [emitGroupNormCore7, epsBits] at hStEq hNdsEq hAllO hAllC
    rw [hStEq, hNdsEq]
    refine ⟨_, envOut, hEval, ?_, hRel', fun hNN => ⟨?_, hNN' hNN⟩⟩
    · simpa [baseName, paramSh, affNds, norm3Nds, emitGroupNormCore7] using hAllO
    · simpa [baseName, paramSh, affNds, norm3Nds, emitGroupNormCore7] using hAllC

end Vane.Proofs.E2E
