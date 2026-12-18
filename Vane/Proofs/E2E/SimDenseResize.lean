module

public import Vane.Proofs.E2E.SimExtendedOps
import Vane.Proofs.E2E.SimExtendedRuntime
import Vane.Proofs.E2E.SimDenseAct
import Vane.Proofs.E2E.Surface
import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers

public section

/-!
# Extended ONNX Spatial Resize Simulation (`Vane.Proofs.E2E.SimDenseResize`)

Proves 0-ULP simulation against `evalOnnxNodeExtended` for:
- `lowerResize_sim` (`Resize`, opset ≥ 11, `"nearest"` + `"linear"`, 4D & 3D, static F32/FP16 `scales` & INT64 `sizes`)
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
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

theorem evalNode_reshape_step
    {nodeName : String} {inVid outVid : Nat} {outSh : List Nat}
    {envCur : Env CoreQuantScalar} {x y : TensorVal UInt16}
    (hX : envCur inVid = some (liftFp16Tensor x))
    (hEv : evalReshape outSh.toArray x = some y)
    (hYSh : y.shape = outSh) :
    evalNode onnxCoreQuantSem envCur {
      name := nodeName, op := .reshape outSh.toArray, inputs := #[inVid],
      outputs := #[(outVid, { shape := outSh.toArray, dtype := .fp16 })]
    } = some (Env.set envCur outVid (liftFp16Tensor y)) :=
  evalSingleOutputNode_sem onnxCoreQuantSem envCur _ [liftFp16Tensor x] outVid _ y rfl
    (by simp [lookupAll, hX])
    (by simp [onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hEv])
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

private theorem sliceAxisDim_zero_one {d : Nat} (hd : 0 < d) : sliceAxisDim 0 d 1 = d := by
  unfold sliceAxisDim
  have hF : (1 == 0 || decide (d ≤ 0)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨by decide, by omega⟩
  simp only [hF, Bool.false_eq_true, ↓reduceIte]; omega

theorem evalSlice_prefix4D_exists
    {c h w oh ow : Nat} (hc : 0 < c) (hoh : 0 < oh) (how : 0 < ow)
    (hLeH : oh ≤ h) (hLeW : ow ≤ w)
    {x : TensorVal UInt16} (hSh : x.shape = [1, c, h, w]) :
    ∃ y : TensorVal UInt16,
      evalSlice #[0, 0, 0, 0] #[1, c, oh, ow] #[1, 1, 1, 1] x = some y ∧
      y.shape = [1, c, oh, ow] ∧
      ((∀ idx, isF16NaN (x.data idx) = false) → ∀ idx, isF16NaN (y.data idx) = false) := by
  have hProdPos : 0 < shapeProd x.shape := by
    rw [hSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
    exact Nat.mul_pos hc (Nat.mul_pos (by omega) (by omega))
  have hValid : (List.range 4).all (fun i =>
      let b := (#[0, 0, 0, 0] : Array Nat).getD i 0
      let e := (#[1, c, oh, ow] : Array Nat).getD i 0
      let s := (#[1, 1, 1, 1] : Array Nat).getD i 0
      let d := x.shape.getD i 0
      s > 0 && b < e && e ≤ d) = true := by
    rw [hSh]; simp [List.range_succ, hc, hoh, how, hLeH, hLeW]
  have hOutSh : (List.range 4).map (fun i =>
      sliceAxisDim ((#[0, 0, 0, 0] : Array Nat).getD i 0) ((#[1, c, oh, ow] : Array Nat).getD i 0)
        ((#[1, 1, 1, 1] : Array Nat).getD i 0)) = [1, c, oh, ow] := by
    simp [List.range_succ, sliceAxisDim_zero_one (by decide : 0 < 1),
      sliceAxisDim_zero_one hc, sliceAxisDim_zero_one hoh, sliceAxisDim_zero_one how]
  have hLen : x.shape.length = 4 := by rw [hSh]; rfl
  have hV : validSliceParams x.shape #[0, 0, 0, 0] #[1, c, oh, ow] #[1, 1, 1, 1] = true := by
    unfold validSliceParams; rw [hLen]
    simpa [show (#[0, 0, 0, 0] : Array Nat).size = 4 from rfl,
      show (#[1, c, oh, ow] : Array Nat).size = 4 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).size = 4 from rfl] using hValid
  have hPos : x.shape.all (· > 0) = true := by rw [hSh]; simp; omega
  unfold evalSlice
  simp only [hV, hPos, Bool.and_self, ↓reduceIte, dite_eq_left hProdPos]
  refine ⟨_, rfl, ?_, fun hNN idx => by dsimp only; split <;> exact hNN _⟩
  unfold sliceShape; rw [hLen]; exact hOutSh

theorem evalSlice_prefix3D_exists
    {c w ow : Nat} (hc : 0 < c) (how : 0 < ow) (hLeW : ow ≤ w)
    {x : TensorVal UInt16} (hSh : x.shape = [1, c, w]) :
    ∃ y : TensorVal UInt16,
      evalSlice #[0, 0, 0] #[1, c, ow] #[1, 1, 1] x = some y ∧
      y.shape = [1, c, ow] ∧
      ((∀ idx, isF16NaN (x.data idx) = false) → ∀ idx, isF16NaN (y.data idx) = false) := by
  have hProdPos : 0 < shapeProd x.shape := by
    rw [hSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
    exact Nat.mul_pos hc (by omega)
  have hValid : (List.range 3).all (fun i =>
      let b := (#[0, 0, 0] : Array Nat).getD i 0
      let e := (#[1, c, ow] : Array Nat).getD i 0
      let s := (#[1, 1, 1] : Array Nat).getD i 0
      let d := x.shape.getD i 0
      s > 0 && b < e && e ≤ d) = true := by
    rw [hSh]; simp [List.range_succ, hc, how, hLeW]
  have hOutSh : (List.range 3).map (fun i =>
      sliceAxisDim ((#[0, 0, 0] : Array Nat).getD i 0) ((#[1, c, ow] : Array Nat).getD i 0)
        ((#[1, 1, 1] : Array Nat).getD i 0)) = [1, c, ow] := by
    simp [List.range_succ, sliceAxisDim_zero_one (by decide : 0 < 1),
      sliceAxisDim_zero_one hc, sliceAxisDim_zero_one how]
  have hLen : x.shape.length = 3 := by rw [hSh]; rfl
  have hV : validSliceParams x.shape #[0, 0, 0] #[1, c, ow] #[1, 1, 1] = true := by
    unfold validSliceParams; rw [hLen]
    simpa [show (#[0, 0, 0] : Array Nat).size = 3 from rfl,
      show (#[1, c, ow] : Array Nat).size = 3 from rfl,
      show (#[1, 1, 1] : Array Nat).size = 3 from rfl] using hValid
  have hPos : x.shape.all (· > 0) = true := by rw [hSh]; simp; omega
  unfold evalSlice
  simp only [hV, hPos, Bool.and_self, ↓reduceIte, dite_eq_left hProdPos]
  refine ⟨_, rfl, ?_, fun hNN idx => by dsimp only; split <;> exact hNN _⟩
  unfold sliceShape; rw [hLen]; exact hOutSh

theorem evalNode_slice_step
    {nodeName : String} {beg en stp : Array Nat} {inVid outVid : Nat} {outSh : List Nat}
    {envCur : Env CoreQuantScalar} {x y : TensorVal UInt16}
    (hX : envCur inVid = some (liftFp16Tensor x))
    (hEv : evalSlice beg en stp x = some y)
    (hYSh : y.shape = outSh) :
    evalNode onnxCoreQuantSem envCur {
      name := nodeName, op := .slice beg en stp, inputs := #[inVid],
      outputs := #[(outVid, { shape := outSh.toArray, dtype := .fp16 })]
    } = some (Env.set envCur outVid (liftFp16Tensor y)) :=
  evalSingleOutputNode_sem onnxCoreQuantSem envCur _ [liftFp16Tensor x] outVid _ y rfl
    (by simp [lookupAll, hX])
    (by simp [onnxCoreQuantSem, mkCoreSemantics, evalSlice_liftFp16Tensor _ _ _ _ _ hEv])
    (by simpa using hYSh)

-- ============================================================================
-- 2. `lowerResize_sim`
-- ============================================================================

private theorem resolveOnnxResizeScaleExps_lift
    {st : LowerState} {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    {is3D : Bool} {c h w : Nat} {scalesName? sizesName? : Option String} {ky kx : Nat}
    (hRel : LowerStateRel st evalSt envCore)
    (hRes : resolveOnnxResizeScaleExps
      (st.toEvalState (match scalesName? with
        | some sName => match lookupStaticFp16TensorVal? st sName with
          | some tv => [(sName, tv)]
          | none => []
        | none => [])) is3D c h w scalesName? sizesName? = .ok (ky, kx)) :
    resolveOnnxResizeScaleExps evalSt is3D c h w scalesName? sizesName? = .ok (ky, kx) := by
  unfold resolveOnnxResizeScaleExps at hRes ⊢
  cases scalesName? with
  | none =>
    cases sizesName? with
    | none => exact hRes
    | some szName =>
      dsimp only [LowerState.toEvalState] at hRes
      rw [hRel.int64InitsEq] at hRes; exact hRes
  | some sName =>
    cases sizesName? with
    | some _ => exact hRes
    | none =>
      dsimp only [LowerState.toEvalState] at hRes
      rw [hRel.f32InitsEq] at hRes
      cases hF32 : onnxF32EnvLookup evalSt.f32Inits sName with
      | some fSpec => simpa [hF32] using hRes
      | none =>
        simp only [hF32] at hRes ⊢
        cases hStat : lookupStaticFp16TensorVal? st sName with
        | none => simp [hStat, onnxValEnvLookup] at hRes
        | some tv =>
          have hEvalLu := hRel.lookupStaticFp16TensorVal_eq hStat
          simp only [hStat, onnxValEnvLookup, beq_self_eq_true, ↓reduceIte] at hRes
          simpa [hEvalLu] using hRes

private theorem emitResizeNearestStages_sim
    {baseName : String} {is3D : Bool} {c : Nat}
    (hc : 0 < c ∧ c ≤ 65535) :
    ∀ (fuel ky kx hCur wCur curVid nv : Nat)
      {nv1 finVid : Nat} {finSh : List Nat} {nds : List (IRNode CoreOp)}
      {envCur : Env CoreQuantScalar} {curTv : TensorVal UInt16},
      emitResizeNearestStages baseName is3D c fuel ky kx hCur wCur curVid nv =
        .ok (nv1, finVid, finSh, nds) →
      (is3D = true → hCur = 1) →
      (0 < hCur ∧ hCur ≤ 65535) →
      (0 < wCur ∧ wCur ≤ 65535) →
      (is3D = true → ky = 0) →
      curVid < nv →
      curTv.shape = (if is3D then [1, c, wCur] else [1, c, hCur, wCur]) →
      envCur curVid = some (liftFp16Tensor curTv) →
      ∃ (yTv : TensorVal UInt16) (envOut : Env CoreQuantScalar),
        runResizeNearestStages is3D c fuel ky kx curTv = .ok yTv ∧
        yTv.shape = finSh ∧
        (finSh = if is3D then [1, c, wCur * (2 ^ kx)] else [1, c, hCur * (2 ^ ky), wCur * (2 ^ kx)]) ∧
        (∀ sh, sh = finSh → (onnxShapeToDims? sh).isSome = true) ∧
        nv ≤ nv1 ∧
        finVid < nv1 ∧
        (∀ nd0 ∈ nds, ∀ a, nd0.op ≠ .lut a) ∧
        evalNodes onnxCoreQuantSem envCur nds = some envOut ∧
        envOut finVid = some (liftFp16Tensor yTv) ∧
        ((ky = 0 ∧ kx = 0 → ∀ idx, isF16NaN (curTv.data idx) = false) →
          ∀ idx, isF16NaN (yTv.data idx) = false) ∧
        (∀ v, v < nv → envOut v = envCur v) ∧
        (∀ v, nv1 ≤ v → envOut v = envCur v) := by
  intro fuel
  induction fuel with
  | zero =>
    intro ky kx hCur wCur curVid nv nv1 finVid finSh nds envCur curTv hStep h3H hh hw h3K hCurLt hSh hEnv
    cases ky with
    | succ _ => cases hStep
    | zero =>
      cases kx with
      | succ _ => cases hStep
      | zero =>
        cases hStep
        refine ⟨curTv, envCur, rfl, hSh, ?_, ?_, Nat.le_refl _, hCurLt, (fun _ h => by cases h), rfl, hEnv,
          (fun hNN => hNN ⟨rfl, rfl⟩), (fun _ _ => rfl), (fun _ _ => rfl)⟩
        · cases is3D <;> simp
        · intro sh hEq; subst hEq; cases is3D <;> unfold onnxShapeToDims? logicalToDims? <;> simp [hc.1, hh.1, hw.1]
  | succ fuel ih =>
    intro ky kx hCur wCur curVid nv nv1 finVid finSh nds envCur curTv hStep h3H hh hw h3K hCurLt hSh hEnv
    unfold emitResizeNearestStages at hStep
    by_cases hZero : (ky == 0 && kx == 0) = true
    · simp only [hZero, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hStep
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hStep
      have hKZ : ky = 0 ∧ kx = 0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hZero; exact hZero
      refine ⟨curTv, envCur, ?_, hSh, ?_, ?_, Nat.le_refl _, hCurLt, (fun _ h => by cases h), rfl, hEnv,
        (fun hNN => hNN hKZ), (fun _ _ => rfl), (fun _ _ => rfl)⟩
      · unfold runResizeNearestStages; simp [hZero]
      · rcases hKZ with ⟨rfl, rfl⟩; cases is3D <;> simp
      · intro sh hEq; subst hEq; cases is3D <;> unfold onnxShapeToDims? logicalToDims? <;> simp [hc.1, hh.1, hw.1]
    · have hZeroF := Bool.eq_false_iff.mpr hZero
      simp only [hZeroF, Bool.false_eq_true, ↓reduceIte] at hStep
      obtain ⟨hLimF, hStep1⟩ := except_ite_throw_any hStep
      obtain ⟨⟨nvN, finV, finS, restNds⟩, hRec, hRet⟩ := except_bind_ok hStep1
      dsimp only at hRet; cases hRet
      let vy := if ky > 0 then 2 else 1
      let hx := if kx > 0 then 2 else 1
      have hVy : vy = 1 ∨ vy = 2 := by dsimp [vy]; split <;> simp
      have hHx : hx = 1 ∨ hx = 2 := by dsimp [hx]; split <;> simp
      have h3Vy : is3D = true → vy = 1 := by intro h3; dsimp [vy]; simp [h3K h3]
      have hOutBounds : (0 < hCur * vy ∧ hCur * vy ≤ 65535) ∧ (0 < wCur * hx ∧ wCur * hx ≤ 65535) := by
        cases is3D
        · simp only [Bool.false_and, Bool.false_or, Bool.not_false, Bool.true_and,
            Bool.or_eq_false_iff, decide_eq_false_iff_not] at hLimF
          exact ⟨⟨by rcases hVy with h1 | h1 <;> rw [h1] <;> omega, by dsimp only [vy]; omega⟩,
                 ⟨by rcases hHx with h1 | h1 <;> rw [h1] <;> omega, by dsimp only [hx]; omega⟩⟩
        · simp only [Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false,
            decide_eq_false_iff_not] at hLimF
          have hV1 := h3Vy rfl; have hH1 := h3H rfl
          exact ⟨⟨by rw [hV1, hH1]; decide, by rw [hV1, hH1]; decide⟩,
                 ⟨by rcases hHx with h1 | h1 <;> rw [h1] <;> omega, by dsimp only [hx]; omega⟩⟩
      let outSh : List Nat := if is3D then [1, c, wCur * hx] else [1, c, hCur * vy, wCur * hx]
      let wTv := mkResizeNearestWeight c hx vy
      have hWPos : wTv.shape.all (· > 0) = true := by
        dsimp [wTv, mkResizeNearestWeight]
        rcases hVy with h1 | h1 <;> rcases hHx with h2 | h2 <;> simp [h1, h2, hc.1]
      have hInD : logicalToDims? curTv.shape = some { c := c, h := hCur, w := wCur } := by
        rw [hSh]; cases is3D
        · unfold logicalToDims?; simp [hc.1, hh.1, hw.1]
        · unfold logicalToDims?; simp [hc.1, hw.1, h3H rfl]
      have hOutD : logicalToDims? outSh = some { c := c, h := hCur * vy, w := wCur * hx } := by
        dsimp [outSh]; cases is3D
        · unfold logicalToDims?; simp [hc.1, hOutBounds.1.1, hOutBounds.2.1]
        · unfold logicalToDims?; simp [hc.1, hOutBounds.2.1, h3H rfl, h3Vy rfl]
      have hPair : phaseConvShapePairOk curTv.shape outSh 1 1 #[0, 1, 0, 1] vy = true := by
        rw [hSh]; dsimp [outSh]; cases is3D
        · rfl
        · simp [phaseConvShapePairOk, h3Vy rfl]
      have hGeom : checkCorePhaseConvGeom? { c := c, h := hCur, w := wCur }
          { c := c, h := hCur * vy, w := wCur * hx } 1 3 1 1 #[0, 1, 0, 1] c hx vy =
          some (0, 1, decide (c > 1)) := by
        unfold checkCorePhaseConvGeom?
        have hPads : (#[0, 1, 0, 1] : Array Nat).toList = [0, 1, 0, 1] := rfl
        rw [hPads]; dsimp only
        have hHO : (hCur + 0 + 0 - 1) / 1 + 1 = hCur := by omega
        have hWO : (wCur + 1 + 1 - 3) / 1 + 1 = wCur := by omega
        have hH1 : hCur + 0 + 0 ≥ 1 := by omega
        have hW3 : wCur + 1 + 1 ≥ 3 := by omega
        have hB1 := hOutBounds.1.2
        have hB2 := hOutBounds.2.2
        rcases hVy with h1 | h1 <;> rcases hHx with h2 | h2 <;>
          (rw [h1] at hB1 ⊢; rw [h2] at hB2 ⊢; simp [hB1, hB2]; omega)
      have hWB : corePhaseConvWBShapeOk wTv none c c 1 3 hx vy (decide (c > 1)) = true := by
        unfold corePhaseConvWBShapeOk; dsimp [wTv, mkResizeNearestWeight]
        have hLanes : c * vy * hx = c * (hx * vy) := by rw [Nat.mul_assoc, Nat.mul_comm vy hx]
        by_cases hc1 : c > 1
        · simp [hc1, hLanes]
        · have hcEq1 : c = 1 := by omega
          subst hcEq1; simp [Nat.mul_comm]
      obtain ⟨nextTv, hEvPC, hNextSh, hNextNN⟩ :=
        evalCorePhaseConvVal_exists_none (edgePad := false) hPair hInD hOutD hGeom hWB
      have hWNd := evalNode_const_tensorValToFp16Bytes_self (nodeName := s!"{baseName}_nr_w_{max ky kx}")
        (outVid := nv) (envCur := envCur) hWPos
      let env1 := Env.set envCur nv (liftFp16Tensor wTv)
      have hEnv1Cur : env1 curVid = some (liftFp16Tensor curTv) := by
        dsimp only [env1]; rw [Env.set_ne _ _ _ _ (Nat.ne_of_lt hCurLt)]; exact hEnv
      have hPCNd := evalNode_phaseConv_step (nodeName := s!"{baseName}_nr_{max ky kx}")
        (xVid := curVid) (wVid := nv) (outVid := nv + 1) (bVid? := none)
        (fun _ h => by cases h) (fun _ => rfl) hEnv1Cur (Env.set_eq _ _ _) hEvPC hNextSh
      let env2 := Env.set env1 (nv + 1) (liftFp16Tensor nextTv)
      have h3HNext : is3D = true → hCur * vy = 1 := by intro h3; rw [h3H h3, h3Vy h3]
      have h3KNext : is3D = true → (if ky > 0 then ky - 1 else 0) = 0 := by intro h3; simp [h3K h3]
      obtain ⟨yTv, envOut, hRunRec, hYSh, hFinEq, hFinDims, hLeRec, hFinLt, hNoLutRec, hEvRec, hEnvFin, hYNNRec, hPresRec, hHiRec⟩ :=
        ih (if ky > 0 then ky - 1 else 0) (if kx > 0 then kx - 1 else 0) (hCur * vy) (wCur * hx)
          (nv + 1) (nv + 2) (envCur := env2) hRec h3HNext hOutBounds.1 hOutBounds.2 h3KNext
          (Nat.lt_succ_self _) hNextSh (Env.set_eq _ _ _)
      have hRun : runResizeNearestStages is3D c (fuel + 1) ky kx curTv = .ok yTv := by
        unfold runResizeNearestStages
        simp only [hZeroF, Bool.false_eq_true, ↓reduceIte]
        have hB1 := hOutBounds.1.2
        have hB2 := hOutBounds.2.2
        dsimp only [vy, hx, outSh, wTv] at hEvPC hB1 hB2
        cases is3D
        · rw [hSh]; simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_and, hB1, hB2, decide_true, Bool.not_true]
          rw [show evalCorePhaseConvVal 1 3 1 1 #[0, 1, 0, 1] c (if kx > 0 then 2 else 1) (if ky > 0 then 2 else 1)
              false .none curTv (mkResizeNearestWeight c (if kx > 0 then 2 else 1) (if ky > 0 then 2 else 1)) none
              { shape := [1, c, hCur * (if ky > 0 then 2 else 1), wCur * (if kx > 0 then 2 else 1)].toArray, dtype := .fp16 } =
              some [nextTv] from hEvPC]
          exact hRunRec
        · rw [hSh]; simp only [↓reduceIte, beq_self_eq_true, Bool.true_and, hB2, decide_true, Bool.not_true, Bool.false_eq_true]
          rw [show evalCorePhaseConvVal 1 3 1 1 #[0, 1, 0, 1] c (if kx > 0 then 2 else 1) (if ky > 0 then 2 else 1)
              false .none curTv (mkResizeNearestWeight c (if kx > 0 then 2 else 1) (if ky > 0 then 2 else 1)) none
              { shape := [1, c, wCur * (if kx > 0 then 2 else 1)].toArray, dtype := .fp16 } =
              some [nextTv] from hEvPC]
          exact hRunRec
      have hFinPow : finSh = if is3D then [1, c, wCur * 2 ^ kx] else [1, c, hCur * 2 ^ ky, wCur * 2 ^ kx] := by
        rw [hFinEq]
        have hPy : hCur * vy * 2 ^ (if ky > 0 then ky - 1 else 0) = hCur * 2 ^ ky := by
          cases ky with
          | zero => simp [vy]
          | succ k => simp [vy, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm]
        have hPx : wCur * hx * 2 ^ (if kx > 0 then kx - 1 else 0) = wCur * 2 ^ kx := by
          cases kx with
          | zero => simp [hx]
          | succ k => simp [hx, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm]
        cases is3D <;> simp [hPy, hPx]
      refine ⟨yTv, envOut, hRun, hYSh, hFinPow, hFinDims, by omega, hFinLt, ?_, ?_, hEnvFin, ?_, ?_, ?_⟩
      · intro nd0 hMem a
        simp only [List.mem_cons] at hMem
        rcases hMem with rfl | rfl | hR
        · intro h; cases h
        · intro h; cases h
        · exact hNoLutRec nd0 hR a
      · dsimp only [env1, outSh, vy, hx, wTv, Option.isSome] at hPCNd
        dsimp only [evalNodes]
        rw [hWNd]; dsimp only
        rw [hPCNd]; dsimp only
        exact hEvRec
      · intro _; exact hYNNRec (fun _ => hNextNN)
      · intro v hv
        have hvN : (v : Nat) < nv := hv
        rw [hPresRec v (by omega)]
        dsimp only [env2, env1]
        rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_lt hvN)]
      · intro v hv
        have hvN : nv1 ≤ (v : Nat) := hv
        rw [hHiRec v hv]
        dsimp only [env2, env1]
        rw [Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega)), Env.set_ne _ _ _ v (Nat.ne_of_gt (by omega))]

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
           let (nv1, finVid, finSh, stageNds) ←
             emitResizeNearestStages baseName is3D c (max ky kx) ky kx h w xVid st.nextVid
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
         else do
           let y' ← runResizeNearestStages is3D c (max ky kx) ky kx xOnnx
           pure { evalSt with env := (nd.outputs[0]!, y') :: evalSt.env }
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
      .ok { evalSt with env := (nd.outputs[0]!, y) :: evalSt.env } →
      evalOnnxNodeExtended opset evalSt nd = .ok { evalSt with env := (nd.outputs[0]!, y) :: evalSt.env } := by
    intro y hTail
    unfold evalOnnxNodeExtended evalOnnxNodeExtendedDense evalOnnxResize
    simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
      hFreshEval, hOp, hOps, hIO, hAttrs, hRoiEval, hScSz, hXOnnx, hXSh]
    rcases hShProps with ⟨rfl, rfl, hc1, hc2, hh1, hh2, hw1, hw2⟩ | ⟨rfl, rfl, rfl, hc1, hc2, hw1, hw2⟩
    · have hB : (c == 0 || h == 0 || w == 0 || decide (c > 65535) || decide (h > 65535) || decide (w > 65535)) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
      simp only [hB, Bool.false_eq_true, ↓reduceIte, hScaleEval, hOutLim,
        bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, hXSh] at hTail ⊢
      exact hTail
    · have hB : (c == 0 || w == 0 || decide (c > 65535) || decide (w > 65535)) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
      simp only [hB, Bool.false_eq_true, ↓reduceIte, hScaleEval, hOutLim,
        bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, hXSh] at hTail ⊢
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
    · -- Nearest-neighbor cascaded 2× phaseConv stages
      simp only [hMode, ↓reduceIte] at h9
      obtain ⟨hCoordOk, h9a⟩ := except_ite_throw_any h9
      obtain ⟨⟨nv1, finVid, finSh, stageNds⟩, hStages, hRet⟩ := except_bind_ok h9a
      dsimp only at hRet; cases hRet
      have h3H : is3D = true → h = 1 := by
        intro h3; rcases hShProps with ⟨hF, _⟩ | ⟨_, hEq, _⟩
        · rw [h3] at hF; cases hF
        · exact hEq
      have hXShIf : xOnnx.shape = if is3D then [1, c, w] else [1, c, h, w] := by
        rcases hShProps with ⟨rfl, hEq, _⟩ | ⟨rfl, _, hEq, _⟩ <;> simp [hXSh, hEq]
      obtain ⟨yTv, envOut, hRun, hYSh, hFinEq, hFinDims, hLe1, hFinLt, hNoLut, hEvNds, hEnvFin, hYNN, hPres, hHi⟩ :=
        emitResizeNearestStages_sim hBounds.1 (max ky kx) ky kx h w xVid st.nextVid
          hStages h3H hBounds.2.1 hBounds.2.2 h3Ky hXLt hXShIf hXCore
      have hLiftY : liftOnnxToCoreTensorVal yTv = yTv := by
        cases is3D <;> exact liftOnnxToCoreTensorVal_eq_self yTv (by rw [hYSh, hFinEq]; rfl)
      have hEval : evalOnnxNodeExtended opset evalSt nd =
          .ok { evalSt with env := (nd.outputs[0]!, yTv) :: evalSt.env } :=
        hEvalPrefix yTv (by
          simp only [hIdF, hMode, hCoordOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, hRun])
      refine ⟨_, envOut, hEval, hEvNds, ?_, fun hNN => ⟨?_, ?_⟩⟩
      · exact lowerStateRel_add_mp_act hRel hFreshEnv hLe1 hFinLt hYSh (hFinDims _ rfl)
          (by rw [hLiftY]; exact hEnvFin) hPres (fun v hv => by rw [hHi v hv]; exact hRel.freshCore v (Nat.le_trans hLe1 hv))
      · rw [evalNodes_onnx_eq_core_of_no_lut _ _ hNoLut]; exact hEvNds
      · exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN (hYNN fun ⟨hky, hkx⟩ => by simp [hky, hkx] at hIdF)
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
