module

public import Vane.Proofs.E2E.SimDenseResize.StepHelpers
public import Vane.Proofs.E2E.SimDenseResize.ResizeCore
public import Vane.Proofs.E2E.SimDenseResize.RepeatH
public import Vane.Proofs.E2E.SimDenseResize.ResizeNearest
import Vane.Proofs.E2E.Surface
import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimExtendedBase
import Vane.Proofs.E2E.SimExtendedRuntime.State

import Vane.Proofs.E2E.SimHelpers
public import Vane.Proofs.E2E.SimExtendedOps.Core
import Vane.Proofs.E2E.SimDenseAct.Unary

public section

/-!
# Extended ONNX Spatial Resize Simulation (`Vane.Proofs.E2E.SimDenseResize`)

Proves 0-ULP simulation against `evalOnnxNodeExtended` for `lowerResize_sim` (`Resize`, opset ≥ 11, `"nearest"` + `"linear"`, 4D & 3D, static F32/FP16 `scales` & INT64 `sizes`), built on the shared CoreOp step helpers in `Vane.Proofs.E2E.SimDenseResize.StepHelpers` and the resize emission helpers in `Vane.Proofs.E2E.SimDenseResize.{ResizeCore,RepeatH,ResizeNearest}` (re-exported here), plus the shared weight/bias constant node helper `evalWBConstNodes_sim`.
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
-- 1. Shared CoreOp Step Helpers (PhaseConv, Conv, Reshape, Transpose, Slice)
-- ============================================================================

theorem evalCorePhaseConvVal_exists_none
    {kh kw sy sx groups hx vy : Nat} {pads : Array Nat} {edgePad : Bool}
    {x w : TensorVal UInt16} {b? : Option (TensorVal UInt16)}
    {outSh : List Nat} {inD outD : TensorDims} {pt pl : Nat} {isDw : Bool}
    (hPair : phaseConvShapePairOk x.shape outSh kh sy pads vy = true)
    (hInD : logicalToDims? x.shape = some inD)
    (hOutD : logicalToDims? outSh = some outD)
    (hGeom : checkCorePhaseConvGeom? inD outD kh kw sy sx pads groups hx vy = some (pt, pl, isDw))
    (hWB : corePhaseConvWBShapeOk w b? inD.c outD.c kh kw hx vy isDw = true) :
    ∃ y : TensorVal UInt16,
      evalCorePhaseConvVal kh kw sy sx pads groups hx vy edgePad .none x w b?
        { shape := outSh.toArray, dtype := .fp16 } = some [y] ∧
      y.shape = outSh ∧
      ∀ idx, isF16NaN (y.data idx) = false := by
  unfold evalCorePhaseConvVal
  have hFp : (DType.fp16 != DType.fp16) = false := rfl
  simp only [hFp, List.toList_toArray, hPair, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i inD' outD' actDesc hI hO hA
    have hEq1 : inD' = inD := Option.some.inj (hI.symm.trans hInD)
    have hEq2 : outD' = outD := Option.some.inj (hO.symm.trans hOutD)
    have hEq3 : actDesc = .none := Option.some.inj (hA.symm.trans (show extractConvAct? .none = some .none from rfl))
    subst hEq1; subst hEq2; subst hEq3
    rw [hGeom]; dsimp only; rw [hWB]
    simp only [↓reduceIte, effectiveConvBias?]
    refine ⟨_, rfl, rfl, fun idx => ?_⟩
    dsimp only [tensorToTensorValLogical, ConvActDesc.eval]
    exact isF16NaN_q15ToFp16 _
  · rename_i hContra
    exact False.elim (hContra _ _ _ hInD hOutD rfl)

theorem evalCoreConvVal_exists_none
    {kh kw sy sx groups : Nat} {pads : Array Nat}
    {x w : TensorVal UInt16} {b? : Option (TensorVal UInt16)}
    {outSh : List Nat} {inD outD : TensorDims} {pt pl : Nat} {isDw : Bool}
    (hPair : convShapePairOk x.shape outSh kh kw sy sx pads groups = true)
    (hInD : logicalToDims? x.shape = some inD)
    (hOutD : logicalToDims? outSh = some outD)
    (hGeom : checkCoreConvGeom? inD outD kh kw sy sx pads groups = some (pt, pl, isDw))
    (hWB : coreConvWBShapeOk w b? inD.c outD.c kh kw isDw = true) :
    ∃ y : TensorVal UInt16,
      evalCoreConvVal kh kw sy sx pads groups .none x w b?
        { shape := outSh.toArray, dtype := .fp16 } = some [y] ∧
      y.shape = outSh ∧
      ∀ idx, isF16NaN (y.data idx) = false := by
  unfold evalCoreConvVal
  have hFp : (DType.fp16 != DType.fp16) = false := rfl
  simp only [hFp, List.toList_toArray, hPair, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i inD' outD' actDesc hI hO hA
    have hEq1 : inD' = inD := Option.some.inj (hI.symm.trans hInD)
    have hEq2 : outD' = outD := Option.some.inj (hO.symm.trans hOutD)
    have hEq3 : actDesc = .none := Option.some.inj (hA.symm.trans (show extractConvAct? .none = some .none from rfl))
    subst hEq1; subst hEq2; subst hEq3
    rw [hGeom]; dsimp only; rw [hWB]
    simp only [↓reduceIte, effectiveConvBias?]
    refine ⟨_, rfl, rfl, fun idx => ?_⟩
    dsimp only [tensorToTensorValLogical, ConvActDesc.eval]
    exact isF16NaN_q15ToFp16 _
  · rename_i hContra
    exact False.elim (hContra _ _ _ hInD hOutD rfl)

theorem evalNode_phaseConv_step
    {nodeName : String} {kh kw sy sx groups hx vy : Nat} {pads : Array Nat} {edgePad : Bool}
    {xVid wVid outVid : Nat} {outSh : List Nat} {envCur : Env CoreQuantScalar}
    {x w y : TensorVal UInt16} {b? : Option (TensorVal UInt16)} {bVid? : Option Nat}
    (hIns : ∀ b, b? = some b → ∃ bv, bVid? = some bv ∧ envCur bv = some (liftFp16Tensor b))
    (hNone : b? = none → bVid? = none)
    (hX : envCur xVid = some (liftFp16Tensor x))
    (hW : envCur wVid = some (liftFp16Tensor w))
    (hEv : evalCorePhaseConvVal kh kw sy sx pads groups hx vy edgePad .none x w b?
      { shape := outSh.toArray, dtype := .fp16 } = some [y])
    (hYSh : y.shape = outSh) :
    let ins : Array ValueId := match bVid? with | none => #[xVid, wVid] | some bv => #[xVid, wVid, bv]
    evalNode onnxCoreQuantSem envCur {
      name := nodeName
      op := .phaseConv kh kw sy sx pads groups hx vy edgePad b?.isSome .none
      inputs := ins
      outputs := #[(outVid, { shape := outSh.toArray, dtype := .fp16 })]
    } = some (Env.set envCur outVid (liftFp16Tensor y)) := by
  cases b? with
  | none =>
    have hBN := hNone rfl
    subst hBN
    exact evalSingleOutputNode_sem onnxCoreQuantSem envCur _ [liftFp16Tensor x, liftFp16Tensor w]
      outVid { shape := outSh.toArray, dtype := .fp16 } y rfl (by simp [lookupAll, hX, hW])
      (by simp [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute,
            unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor, coreFp16EvalCompute, hEv])
      (by simpa using hYSh)
  | some b =>
    obtain ⟨bv, hBV, hBEnv⟩ := hIns b rfl
    subst hBV
    exact evalSingleOutputNode_sem onnxCoreQuantSem envCur _ [liftFp16Tensor x, liftFp16Tensor w, liftFp16Tensor b]
      outVid { shape := outSh.toArray, dtype := .fp16 } y rfl (by simp [lookupAll, hX, hW, hBEnv])
      (by simp [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute,
            unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor, coreFp16EvalCompute, hEv])
      (by simpa using hYSh)

theorem evalNode_conv_step
    {nodeName : String} {kh kw sy sx groups : Nat} {pads : Array Nat}
    {xVid wVid outVid : Nat} {outSh : List Nat} {envCur : Env CoreQuantScalar}
    {x w y : TensorVal UInt16} {b? : Option (TensorVal UInt16)} {bVid? : Option Nat}
    (hIns : ∀ b, b? = some b → ∃ bv, bVid? = some bv ∧ envCur bv = some (liftFp16Tensor b))
    (hNone : b? = none → bVid? = none)
    (hX : envCur xVid = some (liftFp16Tensor x))
    (hW : envCur wVid = some (liftFp16Tensor w))
    (hEv : evalCoreConvVal kh kw sy sx pads groups .none x w b?
      { shape := outSh.toArray, dtype := .fp16 } = some [y])
    (hYSh : y.shape = outSh) :
    let ins : Array ValueId := match bVid? with | none => #[xVid, wVid] | some bv => #[xVid, wVid, bv]
    evalNode onnxCoreQuantSem envCur {
      name := nodeName
      op := .conv kh kw sy sx pads groups b?.isSome .none
      inputs := ins
      outputs := #[(outVid, { shape := outSh.toArray, dtype := .fp16 })]
    } = some (Env.set envCur outVid (liftFp16Tensor y)) := by
  cases b? with
  | none =>
    have hBN := hNone rfl
    subst hBN
    exact evalSingleOutputNode_sem onnxCoreQuantSem envCur _ [liftFp16Tensor x, liftFp16Tensor w]
      outVid { shape := outSh.toArray, dtype := .fp16 } y rfl (by simp [lookupAll, hX, hW])
      (by simp [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute,
            unliftFp16Tensor_liftFp16Tensor, coreFp16EvalCompute, hEv])
      (by simpa using hYSh)
  | some b =>
    obtain ⟨bv, hBV, hBEnv⟩ := hIns b rfl
    subst hBV
    exact evalSingleOutputNode_sem onnxCoreQuantSem envCur _ [liftFp16Tensor x, liftFp16Tensor w, liftFp16Tensor b]
      outVid { shape := outSh.toArray, dtype := .fp16 } y rfl (by simp [lookupAll, hX, hW, hBEnv])
      (by simp [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute,
            unliftFp16Tensor_liftFp16Tensor, coreFp16EvalCompute, hEv])
      (by simpa using hYSh)


theorem evalTranspose_0132_exists
    {c h w : Nat} (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    {x : TensorVal UInt16} (hSh : x.shape = [1, c, h, w]) :
    ∃ y : TensorVal UInt16,
      evalTranspose #[0, 1, 3, 2] x = some y ∧
      y.shape = [1, c, w, h] ∧
      ((∀ idx, isF16NaN (x.data idx) = false) → ∀ idx, isF16NaN (y.data idx) = false) := by
  have hPerm : isValidPerm #[0, 1, 3, 2] = true := by
    unfold isValidPerm; rw [← Array.all_toList]; rfl
  have hPos : x.shape.all (· > 0) = true := by rw [hSh]; simp [hc, hh, hw]
  have hProdPos : 0 < shapeProd x.shape := by rw [hSh]; simp [shapeProd, hc, hh, hw]
  have hCond : (isValidPerm #[0, 1, 3, 2] && (#[0, 1, 3, 2] : Array Nat).size == x.shape.length &&
      x.shape.all (· > 0)) = true := by rw [hPerm, hPos, hSh]; simp
  have hTrSh : transposeShape x.shape #[0, 1, 3, 2] = [1, c, w, h] := by rw [hSh]; rfl
  unfold evalTranspose
  simp only [hCond, ↓reduceIte, dite_eq_left hProdPos]
  refine ⟨_, rfl, hTrSh, fun hNN idx => by dsimp only; split <;> exact hNN _⟩

theorem evalNode_transpose_step
    {nodeName : String} {perm : Array Nat} {inVid outVid : Nat} {outSh : List Nat}
    {envCur : Env CoreQuantScalar} {x y : TensorVal UInt16}
    (hX : envCur inVid = some (liftFp16Tensor x))
    (hEv : evalTranspose perm x = some y)
    (hYSh : y.shape = outSh) :
    evalNode onnxCoreQuantSem envCur {
      name := nodeName, op := .transpose perm, inputs := #[inVid],
      outputs := #[(outVid, { shape := outSh.toArray, dtype := .fp16 })]
    } = some (Env.set envCur outVid (liftFp16Tensor y)) :=
  evalSingleOutputNode_sem onnxCoreQuantSem envCur _ [liftFp16Tensor x] outVid _ y rfl
    (by simp [lookupAll, hX])
    (by simp [onnxCoreQuantSem, mkCoreSemantics, evalTranspose_liftFp16Tensor _ _ _ hEv])
    (by simpa using hYSh)


theorem lowerResize_sim
    {opset : Int} {st st' : LowerState} {nds : List (IRNode CoreOp)} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Resize")
    (hStep : lowerResize opset st nd = .ok (st', nds))
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st st' nd nds evalSt envCore := by
  obtain ⟨hFreshEval, hOutProps⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  unfold lowerResize at hStep
  obtain ⟨hOps, h1⟩ := except_ite_prop_throw_any hStep
  obtain ⟨hIO, h2⟩ := except_ite_throw_any h1
  obtain ⟨attrs, hAttrs, h3⟩ := except_bind_ok h2
  obtain ⟨hRoi, h4⟩ := except_ite_throw_any h3
  have hRoiEval : (!isEmptyResizeRoi evalSt.f32Inits nd.inputs[1]!) = false := by
    rw [← hRel.f32InitsEq]; exact hRoi
  obtain ⟨hScSz, h5⟩ := except_ite_throw_any h4
  obtain ⟨⟨xVid, xShape⟩, hXAct, h6⟩ := except_bind_ok h5
  dsimp only at h6
  have hShExtract : ∃ (is3D : Bool) (c h w : Nat),
      ((is3D = false ∧ xShape = [1, c, h, w] ∧ 0 < c ∧ c ≤ 65535 ∧ 0 < h ∧ h ≤ 65535 ∧ 0 < w ∧ w ≤ 65535) ∨
       (is3D = true ∧ h = 1 ∧ xShape = [1, c, w] ∧ 0 < c ∧ c ≤ 65535 ∧ 0 < w ∧ w ≤ 65535)) ∧
      (let scalesName? : Option String := if nd.inputs[2]!.isEmpty then none else some nd.inputs[2]!
       let sizesName := if nd.inputs.size == 4 then nd.inputs[3]! else ""
       let sizesName? : Option String := if sizesName.isEmpty then none else some sizesName
       let localEnv : OnnxValEnv := match scalesName? with
         | some sName => match lookupStaticFp16TensorVal? st sName with | some tv => [(sName, tv)] | none => []
         | none => []
       do
         let (ky, kx) ← resolveOnnxResizeScaleExps (st.toEvalState localEnv) is3D c h w scalesName? sizesName?
         let sy := 1 <<< ky
         let sx := 1 <<< kx
         if h * sy > 65535 || w * sx > 65535 then
           throw s!"lowerOnnxToCore: Resize output spatial dims ({h * sy}, {w * sx}) exceed 65535"
         let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
         if ky == 0 && kx == 0 then
           pure ({ st with mp := (nd.outputs[0]!, xVid, xShape, false) :: st.mp }, [])
         else if attrs.mode == "nearest" then
           let coordNearestOk : Bool :=
             ((attrs.coordMode == "half_pixel" || attrs.coordMode == "pytorch_half_pixel") &&
              (attrs.nearestMode == "round_prefer_floor" || attrs.nearestMode == "round_prefer_ceil")) ||
             (attrs.coordMode == "asymmetric" && attrs.nearestMode == "floor") ||
             (attrs.coordMode == "asymmetric" && attrs.nearestMode == "round_prefer_floor" && ky <= 1 && kx <= 1)
           if !coordNearestOk then
             throw s!"lowerOnnxToCore: Resize nearest unsupported combination coord='{attrs.coordMode}' nearest='{attrs.nearestMode}' scales=({sy}, {sx})"
           let (nv1, finVid, finSh, stageNds) :=
             emitResizeNearest baseName is3D c h w sy sx xVid st.nextVid
           pure ({ st with nextVid := nv1, mp := (nd.outputs[0]!, finVid, finSh, false) :: st.mp }, stageNds)
         else
           if ky > 1 || kx > 1 then
             throw s!"lowerOnnxToCore: Resize linear requires spatial scales in [1, 2], got ({sy}, {sx})"
           let isAsym := attrs.coordMode == "asymmetric"
           let kh := if sy == 2 then 3 else 1
           let pt := if sy == 2 then 1 else 0
           let kw := if sx == 2 then 3 else 1
           let pl := if sx == 2 then 1 else 0
           let wPhase := mkResizeLinearWeight c sx sy isAsym
           let outSh : List Nat := if is3D then [1, c, w * sx] else [1, c, h * sy, w * sx]
           let wVid := st.nextVid
           let outVid := st.nextVid + 1
           let wNd : IRNode CoreOp := {
             name := s!"{baseName}_lin_w", op := .const (.fp16 (tensorValToFp16Bytes wPhase)),
             inputs := #[], outputs := #[(wVid, { shape := wPhase.shape.toArray, dtype := .fp16 })]
           }
           let pcNd : IRNode CoreOp := {
             name := baseName, op := .phaseConv kh kw 1 1 #[pt, pl, pt, pl] c sx sy true false .none,
             inputs := #[xVid, wVid], outputs := #[(outVid, { shape := outSh.toArray, dtype := .fp16 })]
           }
           pure ({ st with nextVid := st.nextVid + 2, mp := (nd.outputs[0]!, outVid, outSh, false) :: st.mp }, [wNd, pcNd])) =
      .ok (st', nds) := by
    split at h6
    · rename_i c h w
      obtain ⟨hB, h6a⟩ := except_ite_throw_any h6
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hB
      exact ⟨false, c, h, w, Or.inl ⟨rfl, rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩, h6a⟩
    · rename_i c w
      obtain ⟨hB, h6a⟩ := except_ite_throw_any h6
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hB
      exact ⟨true, c, 1, w, Or.inr ⟨rfl, rfl, rfl, by omega, by omega, by omega, by omega⟩, h6a⟩
    · cases h6
  obtain ⟨is3D, c, h, w, hShProps, h7⟩ := hShExtract
  obtain ⟨⟨ky, kx⟩, hScaleRes, h8⟩ := except_bind_ok h7
  dsimp only at h8
  obtain ⟨hOutLim, h9⟩ := except_ite_throw_any h8
  have hOut1 : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hFreshEnv : onnxValEnvLookup evalSt.env nd.outputs[0]! = none :=
    (isNameBoundInState_false_parts (hOutProps nd.outputs[0]! (by rw [array_toList_singleton hOut1]; simp)).2).1
  have hXLu := lookupActivation_ok hXAct
  obtain ⟨hXLt, xOnnx, hXOnnx, hXCore, hXSh, hXDims⟩ := hRel.mpValid nd.inputs[0]! xVid xShape false hXLu
  simp only [Bool.false_eq_true, ↓reduceIte] at hXCore
  have hScaleEval := resolveOnnxResizeScaleExps_lift hRel hScaleRes
  have hLiftX : liftOnnxToCoreTensorVal xOnnx = xOnnx := by
    rcases hShProps with ⟨_, hEq, _⟩ | ⟨_, _, hEq, _⟩ <;>
      exact liftOnnxToCoreTensorVal_eq_self xOnnx (by rw [hXSh, hEq]; rfl)
  rw [hLiftX] at hXCore
  have hBounds : (0 < c ∧ c ≤ 65535) ∧ (0 < h ∧ h ≤ 65535) ∧ (0 < w ∧ w ≤ 65535) := by
    rcases hShProps with ⟨_, _, hc1, hc2, hh1, hh2, hw1, hw2⟩ | ⟨_, rfl, _, hc1, hc2, hw1, hw2⟩
    · exact ⟨⟨hc1, hc2⟩, ⟨hh1, hh2⟩, ⟨hw1, hw2⟩⟩
    · exact ⟨⟨hc1, hc2⟩, ⟨by decide, by decide⟩, ⟨hw1, hw2⟩⟩
  have h3Ky : is3D = true → ky = 0 := by
    intro h3; subst h3
    unfold resolveOnnxResizeScaleExps at hScaleEval
    split at hScaleEval
    · split at hScaleEval
      · obtain ⟨_, hA⟩ := except_ite_throw_any hScaleEval
        simp only [↓reduceIte] at hA
        split at hA
        · split at hA <;> cases hA; rfl
        · cases hA
      · split at hScaleEval
        · obtain ⟨_, hA⟩ := except_ite_throw_any hScaleEval
          simp only [↓reduceIte] at hA
          split at hA
          · split at hA <;> cases hA; rfl
          · cases hA
        · cases hScaleEval
    · split at hScaleEval
      · obtain ⟨_, hA⟩ := except_ite_throw_any hScaleEval
        simp only [↓reduceIte] at hA
        split at hA
        · obtain ⟨_, hB⟩ := except_ite_throw_any hA
          obtain ⟨_, hC⟩ := except_ite_throw_any hB
          split at hC <;> cases hC; rfl
        · cases hA
      · cases hScaleEval
    · cases hScaleEval
  have hEvalPrefix : ∀ (y : TensorVal UInt16),
      (if ky == 0 && kx == 0 then pure { evalSt with env := (nd.outputs[0]!, xOnnx) :: evalSt.env }
       else if attrs.mode == "nearest" then
         let coordNearestOk : Bool :=
           ((attrs.coordMode == "half_pixel" || attrs.coordMode == "pytorch_half_pixel") &&
            (attrs.nearestMode == "round_prefer_floor" || attrs.nearestMode == "round_prefer_ceil")) ||
           (attrs.coordMode == "asymmetric" && attrs.nearestMode == "floor") ||
           (attrs.coordMode == "asymmetric" && attrs.nearestMode == "round_prefer_floor" && ky <= 1 && kx <= 1)
         if !coordNearestOk then
           throw s!"evalOnnxNode: Resize nearest unsupported combination coord='{attrs.coordMode}' nearest='{attrs.nearestMode}' scales=({1 <<< ky}, {1 <<< kx})"
         else
           pure { evalSt with env := (nd.outputs[0]!, evalResizeNearestTensor is3D c h w (1 <<< ky) (1 <<< kx) xOnnx) :: evalSt.env }
       else
         if ky > 1 || kx > 1 then
           throw s!"evalOnnxNode: Resize linear requires spatial scales in [1, 2], got ({1 <<< ky}, {1 <<< kx})"
         else
           let isAsym := attrs.coordMode == "asymmetric"
           let kh := if 1 <<< ky == 2 then 3 else 1
           let pt := if 1 <<< ky == 2 then 1 else 0
           let kw := if 1 <<< kx == 2 then 3 else 1
           let pl := if 1 <<< kx == 2 then 1 else 0
           let wPhase := mkResizeLinearWeight c (1 <<< kx) (1 <<< ky) isAsym
           let outSh : List Nat := if is3D then [1, c, w * (1 <<< kx)] else [1, c, h * (1 <<< ky), w * (1 <<< kx)]
           let outTy : TensorType := { shape := outSh.toArray, dtype := .fp16 }
           match evalCorePhaseConvVal kh kw 1 1 #[pt, pl, pt, pl] c (1 <<< kx) (1 <<< ky) true .none xOnnx wPhase none outTy with
           | some [y'] => pure { evalSt with env := (nd.outputs[0]!, y') :: evalSt.env }
           | _ => throw s!"evalOnnxNode: Resize linear evaluation failed for {xOnnx.shape} -> {outSh}") =
      Except.ok { evalSt with env := (nd.outputs[0]!, y) :: evalSt.env } →
      evalOnnxNodeExtended opset evalSt nd = .ok { evalSt with env := (nd.outputs[0]!, y) :: evalSt.env } := by
    intro y hTail
    unfold evalOnnxNodeExtended evalOnnxNodeExtendedDense evalOnnxResize
    simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
      hFreshEval, hOp, hOps, hIO, hAttrs, hRoiEval, hScSz, hXOnnx, hXSh]
    rcases hShProps with ⟨rfl, rfl, hc1, hc2, hh1, hh2, hw1, hw2⟩ | ⟨rfl, rfl, rfl, hc1, hc2, hw1, hw2⟩
    · have hB : (c == 0 || h == 0 || w == 0 || decide (c > 65535) || decide (h > 65535) || decide (w > 65535)) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
      simp only [hB, Bool.false_eq_true, ↓reduceIte, hScaleEval, hOutLim,
        pure, Except.pure, throw, throwThe, MonadExceptOf.throw, hXSh] at hTail ⊢
      exact hTail
    · have hB : (c == 0 || w == 0 || decide (c > 65535) || decide (w > 65535)) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
      simp only [hB, Bool.false_eq_true, ↓reduceIte, hScaleEval, hOutLim,
        pure, Except.pure, throw, throwThe, MonadExceptOf.throw, hXSh] at hTail ⊢
      exact hTail
  by_cases hId : (ky == 0 && kx == 0) = true
  · -- Identity (1×1) branch: zero-copy alias
    simp only [hId, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h9
    obtain ⟨rfl, rfl⟩ := h9
    refine ⟨_, envCore, hEvalPrefix xOnnx (by simp [hId, pure, Except.pure]), rfl, ?_, fun hNN => ⟨rfl, ?_⟩⟩
    · exact lowerStateRel_add_mp_act hRel hFreshEnv (Nat.le_refl _) hXLt hXSh (hXDims rfl)
        (by rw [hLiftX]; exact hXCore) (fun _ _ => rfl) (fun v hv => hRel.freshCore v hv)
    · obtain ⟨tv0, hLu0, hNN0⟩ := hNN.1 _ _ _ hXLu
      have hEq0 : tv0 = xOnnx := Option.some.inj (hLu0.symm.trans hXOnnx)
      subst hEq0; exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN hNN0
  · have hIdF := Bool.eq_false_iff.mpr hId
    simp only [hIdF, Bool.false_eq_true, ↓reduceIte] at h9
    by_cases hMode : (attrs.mode == "nearest") = true
    · -- Nearest-neighbor exact bit-preserving view replication
      simp only [hMode, ↓reduceIte] at h9
      obtain ⟨hCoordOk, h9a⟩ := except_ite_throw_any h9
      cases hEmitN : emitResizeNearest (if nd.name.isEmpty then nd.outputs[0]! else nd.name)
          is3D c h w (1 <<< ky) (1 <<< kx) xVid st.nextVid with
      | mk nv1 p1 =>
        cases p1 with
        | mk finVid p2 =>
          cases p2 with
          | mk finSh stageNds =>
            simp only [hEmitN, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h9a
            obtain ⟨rfl, rfl⟩ := h9a
            have h3H : is3D = true → h = 1 := by
              intro h3; rcases hShProps with ⟨hF, _⟩ | ⟨_, hEq, _⟩
              · rw [h3] at hF; cases hF
              · exact hEq
            have h3Sy : is3D = true → (1 <<< ky) = 1 := by intro h3; simp [h3Ky h3]
            have hSyPos : 0 < 1 <<< ky := by simp only [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos ky
            have hSxPos : 0 < 1 <<< kx := by simp only [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos kx
            have hXShIf : xOnnx.shape = if is3D then [1, c, w] else [1, c, h, w] := by
              rcases hShProps with ⟨rfl, hEq, _⟩ | ⟨rfl, _, hEq, _⟩ <;> simp [hXSh, hEq]
            obtain ⟨envOut, hYSh, hFinDims, hLe1, hFinLt, hNoLut, hEvNds, hEnvFin, hPres, hHi⟩ :=
              emitResizeNearest_sim hEmitN hBounds.1.1 hBounds.2.1.1 hBounds.2.2.1 hSyPos hSxPos
                h3H h3Sy hXLt hXCore hXShIf
            let yTv := evalResizeNearestTensor is3D c h w (1 <<< ky) (1 <<< kx) xOnnx
            have hLiftY : liftOnnxToCoreTensorVal yTv = yTv := by
              cases is3D <;> exact liftOnnxToCoreTensorVal_eq_self yTv (by dsimp [yTv, evalResizeNearestTensor]; rfl)
            have hEval : evalOnnxNodeExtended opset evalSt nd =
                .ok { evalSt with env := (nd.outputs[0]!, yTv) :: evalSt.env } :=
              hEvalPrefix yTv (by
                simp only [hIdF, hMode, hCoordOk, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]; rfl)
            refine ⟨_, envOut, hEval, hEvNds, ?_, fun hNN => ⟨?_, ?_⟩⟩
            · exact lowerStateRel_add_mp_act hRel hFreshEnv hLe1 hFinLt hYSh (hFinDims _ rfl)
                (by rw [hLiftY]; exact hEnvFin) hPres (fun v hv => by rw [hHi v hv]; exact hRel.freshCore v (Nat.le_trans hLe1 hv))
            · rw [evalNodes_onnx_eq_core_of_no_lut _ _ hNoLut]; exact hEvNds
            · obtain ⟨tv0, hLu0, hNN0⟩ := hNN.1 _ _ _ hXLu
              have hEq0 : tv0 = xOnnx := Option.some.inj (hLu0.symm.trans hXOnnx)
              subst hEq0
              exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN (evalResizeNearestTensor_nonNaN hNN0)
    · -- Bilinear / Linear 2× edge-padded phaseConv
      have hModeF := Bool.eq_false_iff.mpr hMode
      simp only [hModeF, Bool.false_eq_true, ↓reduceIte] at h9
      obtain ⟨hKLe1, hRet⟩ := except_ite_throw_any h9
      cases hRet
      have hKBounds : ky ≤ 1 ∧ kx ≤ 1 := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hKLe1; omega
      have hSy : 1 <<< ky = 1 ∨ 1 <<< ky = 2 := by
        have : ky = 0 ∨ ky = 1 := by omega
        rcases this with rfl | rfl <;> simp
      have hSx : 1 <<< kx = 1 ∨ 1 <<< kx = 2 := by
        have : kx = 0 ∨ kx = 1 := by omega
        rcases this with rfl | rfl <;> simp
      have hNotBoth1 : ¬(ky = 0 ∧ kx = 0) := by
        intro ⟨h1, h2⟩; simp [h1, h2] at hIdF
      have hOutLe : h * (1 <<< ky) ≤ 65535 ∧ w * (1 <<< kx) ≤ 65535 := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hOutLim; exact ⟨by omega, by omega⟩
      have hOutPos : 0 < h * (1 <<< ky) ∧ 0 < w * (1 <<< kx) := by
        rcases hSy with h1 | h1 <;> rcases hSx with h2 | h2 <;> rw [h1, h2] <;> omega
      let sy := 1 <<< ky
      let sx := 1 <<< kx
      let kh := if sy == 2 then 3 else 1
      let pt := if sy == 2 then 1 else 0
      let kw := if sx == 2 then 3 else 1
      let pl := if sx == 2 then 1 else 0
      let isAsym := attrs.coordMode == "asymmetric"
      let wPhase := mkResizeLinearWeight c sx sy isAsym
      let outSh : List Nat := if is3D then [1, c, w * sx] else [1, c, h * sy, w * sx]
      have hWPos : wPhase.shape.all (· > 0) = true := by
        dsimp [wPhase, mkResizeLinearWeight]
        rcases hSy with h1 | h1 <;> rcases hSx with h2 | h2 <;> simp [sy, sx, h1, h2, hBounds.1.1]
      have h3Sy : is3D = true → sy = 1 := by intro h3; dsimp [sy]; simp [h3Ky h3]
      have hInD : logicalToDims? xOnnx.shape = some { c := c, h := h, w := w } := by
        rw [hXSh]; rcases hShProps with ⟨_, rfl, _⟩ | ⟨_, rfl, rfl, _⟩ <;> unfold logicalToDims? <;> simp [hBounds.1.1, hBounds.2.1.1, hBounds.2.2.1]
      have hOutD : logicalToDims? outSh = some { c := c, h := h * sy, w := w * sx } := by
        dsimp [outSh, sy, sx]; rcases hShProps with ⟨rfl, _⟩ | ⟨rfl, rfl, _⟩
        · unfold logicalToDims?; simp [hBounds.1.1, hOutPos.1, hOutPos.2]
        · unfold logicalToDims?; simp [hBounds.1.1, hOutPos.2, show 1 <<< ky = 1 from h3Sy rfl]
      have hPair : phaseConvShapePairOk xOnnx.shape outSh kh 1 #[pt, pl, pt, pl] sy = true := by
        rw [hXSh]; dsimp [outSh, kh, pt]
        rcases hShProps with ⟨rfl, rfl, _⟩ | ⟨rfl, _, rfl, _⟩
        · rfl
        · simp [phaseConvShapePairOk, h3Sy rfl]
      have hGeom : checkCorePhaseConvGeom? { c := c, h := h, w := w }
          { c := c, h := h * sy, w := w * sx } kh kw 1 1 #[pt, pl, pt, pl] c sx sy =
          some (pt, pl, decide (c > 1)) := by
        unfold checkCorePhaseConvGeom?
        have hPads : (#[pt, pl, pt, pl] : Array Nat).toList = [pt, pl, pt, pl] := rfl
        rw [hPads]; dsimp only [kh, kw, pt, pl, sy, sx]
        have hKyC : ky = 0 ∨ ky = 1 := by omega
        have hKxC : kx = 0 ∨ kx = 1 := by omega
        rcases hKyC with rfl | rfl <;> rcases hKxC with rfl | rfl
        · exact False.elim (hNotBoth1 ⟨rfl, rfl⟩)
        · have hL1 : h ≤ 65535 := hBounds.2.1.2
          have hL2 : w * 2 ≤ 65535 := by simpa using hOutLe.2
          simp [hL1, hL2]; omega
        · have hL1 : h * 2 ≤ 65535 := by simpa using hOutLe.1
          have hL2 : w ≤ 65535 := hBounds.2.2.2
          simp [hL1, hL2]; omega
        · have hL1 : h * 2 ≤ 65535 := by simpa using hOutLe.1
          have hL2 : w * 2 ≤ 65535 := by simpa using hOutLe.2
          simp [hL1, hL2]; omega
      have hWB : corePhaseConvWBShapeOk wPhase none c c kh kw sx sy (decide (c > 1)) = true := by
        unfold corePhaseConvWBShapeOk; dsimp [wPhase, mkResizeLinearWeight, kh, kw]
        have hLanes : c * sy * sx = c * (sx * sy) := by rw [Nat.mul_assoc, Nat.mul_comm sy sx]
        by_cases hc1 : c > 1
        · simp [hc1, hLanes]
        · have hcEq1 : c = 1 := by omega
          subst hcEq1; simp [Nat.mul_comm]
      obtain ⟨yTv, hEvPC, hYSh, hYNN⟩ :=
        evalCorePhaseConvVal_exists_none (edgePad := true) hPair hInD hOutD hGeom hWB
      have hLiftY : liftOnnxToCoreTensorVal yTv = yTv := by
        cases is3D <;> exact liftOnnxToCoreTensorVal_eq_self yTv (by rw [hYSh]; rfl)
      have hWNd := evalNode_const_tensorValToFp16Bytes_self
        (nodeName := s!"{if nd.name.isEmpty then nd.outputs[0]! else nd.name}_lin_w")
        (outVid := st.nextVid) (envCur := envCore) hWPos
      let env1 := Env.set envCore st.nextVid (liftFp16Tensor wPhase)
      have hEnv1X : env1 xVid = some (liftFp16Tensor xOnnx) := by
        dsimp only [env1]; rw [Env.set_ne _ _ _ _ (Nat.ne_of_lt hXLt)]; exact hXCore
      have hPCNd := evalNode_phaseConv_step
        (nodeName := if nd.name.isEmpty then nd.outputs[0]! else nd.name)
        (xVid := xVid) (wVid := st.nextVid) (outVid := st.nextVid + 1) (bVid? := none)
        (fun _ h => by cases h) (fun _ => rfl) hEnv1X (Env.set_eq _ _ _) hEvPC hYSh
      let env2 := Env.set env1 (st.nextVid + 1) (liftFp16Tensor yTv)
      let linNds : List (IRNode CoreOp) :=
        [{ name := s!"{if nd.name.isEmpty then nd.outputs[0]! else nd.name}_lin_w",
           op := .const (.fp16 (tensorValToFp16Bytes wPhase)), inputs := #[],
           outputs := #[(st.nextVid, { shape := wPhase.shape.toArray, dtype := .fp16 })] },
         { name := if nd.name.isEmpty then nd.outputs[0]! else nd.name,
           op := .phaseConv kh kw 1 1 #[pt, pl, pt, pl] c sx sy true false .none,
           inputs := #[xVid, st.nextVid],
           outputs := #[(st.nextVid + 1, { shape := outSh.toArray, dtype := .fp16 })] }]
      have hEvNds : evalNodes onnxCoreQuantSem envCore linNds = some env2 := by
        dsimp only [env1, Option.isSome] at hPCNd
        dsimp only [linNds, evalNodes]; rw [hWNd]; dsimp only; rw [hPCNd]
      have hNoLut : ∀ nd0 ∈ linNds, ∀ a, nd0.op ≠ .lut a := by
        intro nd0 hM a; simp only [linNds, List.mem_cons, List.not_mem_nil, or_false] at hM
        rcases hM with rfl | rfl <;> (intro h; cases h)
      have hEval := hEvalPrefix yTv (by
        dsimp only [sy, sx, kh, kw, pt, pl, isAsym, wPhase, outSh] at hEvPC
        simp only [hIdF, hModeF, hKLe1, Bool.false_eq_true, ↓reduceIte, hEvPC, pure, Except.pure])
      have hOutDimsSome : (onnxShapeToDims? outSh).isSome = true := by
        rw [onnxShapeToDims?_eq_logicalToDims?_core]
        have : onnxShapeToCoreShape outSh = outSh := by
          dsimp [outSh]; cases is3D <;> rfl
        rw [this, hOutD]; rfl
      refine ⟨_, env2, hEval, hEvNds, ?_, fun hNN => ⟨?_, ?_⟩⟩
      · exact lowerStateRel_add_mp_act hRel hFreshEnv (by omega) (Nat.lt_succ_self _) hYSh hOutDimsSome
          (by rw [hLiftY]; exact Env.set_eq _ _ _)
          (fun v hv => by
            have hvN : (v : Nat) < st.nextVid := hv; dsimp only [env2, env1]
            rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_lt hvN)])
          (fun v hv => by
            have hvN : st.nextVid + 2 ≤ (v : Nat) := hv; dsimp only [env2, env1]
            rw [Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega))]
            exact hRel.freshCore v (by omega))
      · rw [evalNodes_onnx_eq_core_of_no_lut _ _ hNoLut]; exact hEvNds
      · exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN hYNN

-- ============================================================================
-- 2. Shared Weight/Bias Constant Node Helper (Reused by `SimDenseConvT2D` & `SimDenseConvT1D`)
-- ============================================================================
theorem evalWBConstNodes_sim
    {baseName : String} {nv : Nat} {envCur : Env CoreQuantScalar}
    {wTv : TensorVal UInt16} {bTv? : Option (TensorVal UInt16)}
    (hWPos : wTv.shape.all (· > 0) = true)
    (hBPos : ∀ b, bTv? = some b → b.shape.all (· > 0) = true) :
    let wNd : IRNode CoreOp := {
      name := s!"{baseName}_w", op := .const (.fp16 (tensorValToFp16Bytes wTv)),
      inputs := #[], outputs := #[(nv, { shape := wTv.shape.toArray, dtype := .fp16 })]
    }
    let (nv1, bVid?, wbNds) := match bTv? with
      | none => (nv + 1, (none : Option Nat), [wNd])
      | some b =>
        let bNd : IRNode CoreOp := {
          name := s!"{baseName}_b", op := .const (.fp16 (tensorValToFp16Bytes b)),
          inputs := #[], outputs := #[(nv + 1, { shape := b.shape.toArray, dtype := .fp16 })]
        }
        (nv + 2, some (nv + 1), [wNd, bNd])
    ∃ envWB : Env CoreQuantScalar,
      nv < nv1 ∧
      (∀ nd0 ∈ wbNds, ∀ a, nd0.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCur wbNds = some envWB ∧
      envWB nv = some (liftFp16Tensor wTv) ∧
      (∀ b, bTv? = some b → ∃ bv, bVid? = some bv ∧ envWB bv = some (liftFp16Tensor b)) ∧
      (bTv? = none → bVid? = none) ∧
      (∀ v, v < nv → envWB v = envCur v) ∧
      (∀ v, nv1 ≤ v → envWB v = envCur v) := by
  cases bTv? with
  | none =>
    have hW := evalNode_const_tensorValToFp16Bytes_self (nodeName := s!"{baseName}_w") (outVid := nv) (envCur := envCur) hWPos
    refine ⟨Env.set envCur nv (liftFp16Tensor wTv), Nat.lt_succ_self _,
      (fun nd0 hM a => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hM; rcases hM with rfl; intro h; cases h),
      (by dsimp only [evalNodes]; rw [hW]), Env.set_eq _ _ _, (fun _ h => by cases h), (fun _ => rfl),
      (fun v hv => Env.set_ne _ _ _ v (Nat.ne_of_lt hv)),
      (fun v hv => Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)))⟩
  | some b =>
    have hW := evalNode_const_tensorValToFp16Bytes_self (nodeName := s!"{baseName}_w") (outVid := nv) (envCur := envCur) hWPos
    let env1 := Env.set envCur nv (liftFp16Tensor wTv)
    have hB := evalNode_const_tensorValToFp16Bytes_self (nodeName := s!"{baseName}_b") (outVid := nv + 1) (envCur := env1) (hBPos b rfl)
    refine ⟨Env.set env1 (nv + 1) (liftFp16Tensor b), by omega,
      (fun nd0 hM a => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hM; rcases hM with rfl | rfl <;> (intro h; cases h)),
      (by dsimp only [evalNodes]; rw [hW]; dsimp only; rw [hB]),
      (by rw [Env.set_ne _ _ _ nv (Nat.ne_of_lt (Nat.lt_succ_self _))]; exact Env.set_eq _ _ _),
      (fun b' hEq => ⟨nv + 1, rfl, by cases hEq; exact Env.set_eq _ _ _⟩),
      (fun h => by cases h),
      (fun v hv => by
        have hvN : (v : Nat) < nv := hv; dsimp only [env1]
        rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_lt hvN)]),
      (fun v hv => by
        have hvN : nv + 2 ≤ (v : Nat) := hv; dsimp only [env1]
        rw [Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega))])⟩

end Vane.Proofs.E2E
