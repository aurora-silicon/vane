module

public import Vane.Proofs.E2E.SimExtendedOps
import Vane.Proofs.E2E.SimExtendedRuntime
import Vane.Proofs.E2E.SimDenseAct
import Vane.Proofs.E2E.SimTensorOpsHelpers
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

private theorem tensorVal_eq_of_shape_data {a b : TensorVal UInt16}
    (hSh : a.shape = b.shape)
    (hData : ∀ i (ha : i < shapeProd a.shape) (hb : i < shapeProd b.shape),
      a.data ⟨i, ha⟩ = b.data ⟨i, hb⟩) : a = b := by
  cases a with | mk sa da =>
  cases b with | mk sb db =>
  dsimp only at hSh hData
  subst hSh
  congr 1; funext ⟨i, hi⟩
  exact hData i hi hi

private theorem evalResizeNearestTensor_nonNaN {is3D : Bool} {c h w sy sx : Nat}
    {x : TensorVal UInt16} (hNN : ∀ i, isF16NaN (x.data i) = false) :
    ∀ i, isF16NaN ((evalResizeNearestTensor is3D c h w sy sx x).data i) = false := by
  intro i
  cases is3D <;> (
    dsimp only [evalResizeNearestTensor]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · exact hNN _
    · decide)

private theorem evalResizeNearestTensor_4d_at {c h w sy sx : Nat}
    (_hc : 0 < c) (hh : 0 < h) (hw : 0 < w) (hsy : 0 < sy) (hsx : 0 < sx)
    (x : TensorVal UInt16) (_hXSh : x.shape = [1, c, h, w])
    {ci oy ox : Nat} (_hCi : ci < c) (hOy : oy < h * sy) (hOx : ox < w * sx)
    (h1 : flatIndex [1, c, h * sy, w * sx] [0, ci, oy, ox] <
      shapeProd (evalResizeNearestTensor false c h w sy sx x).shape)
    (h2 : flatIndex [1, c, h, w] [0, ci, oy / sy, ox / sx] < shapeProd x.shape) :
    (evalResizeNearestTensor false c h w sy sx x).data
      ⟨flatIndex [1, c, h * sy, w * sx] [0, ci, oy, ox], h1⟩ =
    x.data ⟨flatIndex [1, c, h, w] [0, ci, oy / sy, ox / sx], h2⟩ := by
  have hOutH : 0 < h * sy := Nat.mul_pos hh hsy
  have hOutW : 0 < w * sx := Nat.mul_pos hw hsx
  have hFl := flatIndex_4d_eq' c (h * sy) (w * sx) ci oy ox
  have hIdx : flatIndex [1, c, h * sy, w * sx] [0, ci, oy, ox] =
      (ci * (h * sy) + oy) * (w * sx) + ox := by
    rw [hFl, Nat.add_mul, Nat.mul_assoc ci (h * sy) (w * sx)]
  have hModW : ((ci * (h * sy) + oy) * (w * sx) + ox) % (w * sx) = ox := by
    rw [Nat.mul_comm (ci * (h * sy) + oy) (w * sx), Nat.mul_add_mod, Nat.mod_eq_of_lt hOx]
  have hDivW : ((ci * (h * sy) + oy) * (w * sx) + ox) / (w * sx) = ci * (h * sy) + oy := by
    rw [Nat.mul_comm (ci * (h * sy) + oy) (w * sx), Nat.mul_add_div hOutW,
      Nat.div_eq_of_lt hOx, Nat.add_zero]
  have hModH : (ci * (h * sy) + oy) % (h * sy) = oy := by
    rw [Nat.mul_comm ci (h * sy), Nat.mul_add_mod, Nat.mod_eq_of_lt hOy]
  have hDivH : (ci * (h * sy) + oy) / (h * sy) = ci := by
    rw [Nat.mul_comm ci (h * sy), Nat.mul_add_div hOutH, Nat.div_eq_of_lt hOy, Nat.add_zero]
  have hInEq : (ci * h + oy / sy) * w + ox / sx = flatIndex [1, c, h, w] [0, ci, oy / sy, ox / sx] := by
    rw [flatIndex_4d_eq', Nat.add_mul, Nat.mul_assoc]
  dsimp only [evalResizeNearestTensor]
  simp only [hIdx, hModW, hDivW, hModH, hDivH, Bool.false_eq_true, ↓reduceIte, hInEq, h2, ↓reduceDIte]

private theorem evalResizeNearestTensor_3d_at {c w sx : Nat}
    (_hc : 0 < c) (hw : 0 < w) (hsx : 0 < sx)
    (x : TensorVal UInt16) (_hXSh : x.shape = [1, c, w])
    {ci ox : Nat} (_hCi : ci < c) (hOx : ox < w * sx)
    (h1 : ci * (w * sx) + ox < shapeProd (evalResizeNearestTensor true c 1 w 1 sx x).shape)
    (h2 : ci * w + ox / sx < shapeProd x.shape) :
    (evalResizeNearestTensor true c 1 w 1 sx x).data ⟨ci * (w * sx) + ox, h1⟩ =
    x.data ⟨ci * w + ox / sx, h2⟩ := by
  have hOutW : 0 < w * sx := Nat.mul_pos hw hsx
  have hModW : (ci * (w * sx) + ox) % (w * sx) = ox := by
    rw [Nat.mul_comm ci (w * sx), Nat.mul_add_mod, Nat.mod_eq_of_lt hOx]
  have hDivW : (ci * (w * sx) + ox) / (w * sx) = ci := by
    rw [Nat.mul_comm ci (w * sx), Nat.mul_add_div hOutW, Nat.div_eq_of_lt hOx, Nat.add_zero]
  dsimp only [evalResizeNearestTensor]
  simp only [hModW, hDivW, ↓reduceIte, Nat.mul_one, Nat.zero_div, Nat.add_zero, h2, ↓reduceDIte]

private theorem concatLookup_replicate_unit_rsz (ax : Nat) (t : TensorVal UInt16)
    (hDim1 : t.shape.getD ax 0 = 1) :
    ∀ (n coord : Nat), coord < n →
      concatLookup ax (List.replicate n t) coord = some (t, 0)
  | 0, _, h => by cases h
  | k + 1, 0, _ => by
    simp only [List.replicate_succ, concatLookup, hDim1, Nat.zero_lt_one, ↓reduceIte]
  | k + 1, c + 1, h => by
    simp only [List.replicate_succ, concatLookup, hDim1]
    have hNotLt : ¬ (c + 1 < 1) := by omega
    simp only [hNotLt, ↓reduceIte, Nat.add_sub_cancel]
    exact concatLookup_replicate_unit_rsz ax t hDim1 k c (by omega)

private theorem foldl_add_const_rsz {α : Type} (c : Nat) :
    ∀ (l : List α) (init : Nat),
      l.foldl (fun acc _ => acc + c) init = init + l.length * c
  | [], init => by simp
  | _ :: rest, init => by
    simp only [List.foldl_cons, List.length_cons]
    rw [foldl_add_const_rsz c rest (init + c), Nat.add_mul, Nat.one_mul]
    omega

private theorem evalConcat_replicate_4d_ax2 {c f w : Nat}
    (hc : 0 < c) (hf : 0 < f) (hw : 0 < w)
    (t : TensorVal UInt16) (hSh : t.shape = [1, c, 1, w]) :
    ∃ y : TensorVal UInt16,
      evalConcat 2 (List.replicate f t) = some y ∧
      y.shape = [1, c, f, w] ∧
      ∀ (ci fi wi : Nat), ci < c → fi < f → wi < w →
        ∀ (h1 : flatIndex [1, c, f, w] [0, ci, fi, wi] < shapeProd y.shape)
          (h2 : flatIndex [1, c, 1, w] [0, ci, 0, wi] < shapeProd t.shape),
          y.data ⟨flatIndex [1, c, f, w] [0, ci, fi, wi], h1⟩ =
            t.data ⟨flatIndex [1, c, 1, w] [0, ci, 0, wi], h2⟩ := by
  have hRepCons : List.replicate f t = t :: List.replicate (f - 1) t := by
    cases f with | zero => omega | succ k => rfl
  have hT0Pos : t.shape.all (· > 0) = true := by rw [hSh]; simp [hc, hw]
  have hN0Pos : 0 < shapeProd t.shape := by rw [hSh]; simp [shapeProd, hc, hw]
  have hCompat : (List.replicate f t).all (fun x =>
      x.shape.length == t.shape.length &&
      x.shape.all (· > 0) &&
      (List.range t.shape.length).all fun i => i == 2 || x.shape.getD i 0 == t.shape.getD i 0) = true := by
    simp only [List.all_eq_true, List.mem_replicate]
    rintro x ⟨_, rfl⟩
    simp only [beq_self_eq_true, hT0Pos, Bool.true_and, List.all_eq_true, Bool.or_true, implies_true]
  have hSum : (List.replicate f t).foldl (fun acc x => acc + x.shape.getD 2 0) 0 = f := by
    have hEq : (List.replicate f t).foldl (fun acc x => acc + x.shape.getD 2 0) 0 =
        (List.replicate f t).foldl (fun acc _ => acc + 1) 0 := by
      clear hRepCons hT0Pos hN0Pos hCompat
      suffices ∀ n init, (List.replicate n t).foldl (fun acc x => acc + x.shape.getD 2 0) init =
          (List.replicate n t).foldl (fun acc _ => acc + 1) init from this f 0
      intro n; induction n with
      | zero => intro _; rfl
      | succ k ih => intro init; simp only [List.replicate_succ, List.foldl_cons, hSh]; exact ih _
    rw [hEq, foldl_add_const_rsz]; simp
  have hOutSh : ((List.range t.shape.length).map fun i =>
      if i == 2 then (List.replicate f t).foldl (fun acc x => acc + x.shape.getD 2 0) 0
      else t.shape.getD i 0) = [1, c, f, w] := by
    rw [hSum, hSh]; rfl
  have hDim1 : t.shape.getD 2 0 = 1 := by rw [hSh]; rfl
  have hNotGe : decide (2 ≥ t.shape.length) = false := by rw [hSh]; rfl
  have hRkEq : t.shape.length = 4 := by rw [hSh]; rfl
  unfold evalConcat
  rw [hRepCons]; dsimp only; rw [← hRepCons]
  simp only [hNotGe, hT0Pos, hCompat, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    dite_eq_left hN0Pos]
  refine ⟨_, rfl, hOutSh, fun ci fi wi hCi hFi hWi h1 h2 => ?_⟩
  dsimp only
  have hUnf : unflatten ((List.range t.shape.length).map fun i =>
      if i == 2 then (List.replicate f t).foldl (fun acc x => acc + x.shape.getD 2 0) 0
      else t.shape.getD i 0) (flatIndex [1, c, f, w] [0, ci, fi, wi]) = [0, ci, fi, wi] := by
    rw [hOutSh]; exact unflatten_flatIndex_4d' hCi hFi hWi
  rw [hUnf]
  have hGet2 : ([0, ci, fi, wi] : List Nat).getD 2 0 = fi := rfl
  rw [hGet2, concatLookup_replicate_unit_rsz 2 t hDim1 f fi hFi]
  dsimp only
  have hInCoords : ((List.range t.shape.length).map fun i =>
      if i == 2 then 0 else ([0, ci, fi, wi] : List Nat).getD i 0) = [0, ci, 0, wi] := by
    rw [hRkEq]; rfl
  rw [hInCoords]
  have hIdxEq : flatIndex t.shape [0, ci, 0, wi] = flatIndex [1, c, 1, w] [0, ci, 0, wi] := by rw [hSh]
  simp only [hIdxEq, h2, ↓reduceDIte]

private theorem evalSlice_ax1_4d {c h w off chunk : Nat}
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w) (hChunk : 0 < chunk) (hLe : off + chunk ≤ c)
    (t : TensorVal UInt16) (hSh : t.shape = [1, c, h, w]) :
    ∃ tSl : TensorVal UInt16,
      evalSlice #[0, off, 0, 0] #[1, off + chunk, h, w] #[1, 1, 1, 1] t = some tSl ∧
      tSl.shape = [1, chunk, h, w] ∧
      ∀ (di hi wi : Nat), di < chunk → hi < h → wi < w →
        ∀ (h1 : flatIndex [1, chunk, h, w] [0, di, hi, wi] < shapeProd tSl.shape)
          (h2 : flatIndex [1, c, h, w] [0, off + di, hi, wi] < shapeProd t.shape),
          tSl.data ⟨flatIndex [1, chunk, h, w] [0, di, hi, wi], h1⟩ =
            t.data ⟨flatIndex [1, c, h, w] [0, off + di, hi, wi], h2⟩ := by
  have hR4 : List.range ([1, c, h, w] : List Nat).length = [0, 1, 2, 3] := rfl
  have hVal : validSliceParams t.shape #[0, off, 0, 0] #[1, off + chunk, h, w] #[1, 1, 1, 1] = true := by
    rw [hSh]; unfold validSliceParams; rw [hR4]
    simp only [List.length_cons, List.length_nil, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true, decide_eq_true_eq, List.getD_cons_zero, List.getD_cons_succ,
      show (#[0, off, 0, 0] : Array Nat).size = 4 from rfl,
      show (#[1, off + chunk, h, w] : Array Nat).size = 4 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).size = 4 from rfl,
      show (#[0, off, 0, 0] : Array Nat).getD 0 0 = 0 from rfl,
      show (#[0, off, 0, 0] : Array Nat).getD 1 0 = off from rfl,
      show (#[0, off, 0, 0] : Array Nat).getD 2 0 = 0 from rfl,
      show (#[0, off, 0, 0] : Array Nat).getD 3 0 = 0 from rfl,
      show (#[1, off + chunk, h, w] : Array Nat).getD 0 0 = 1 from rfl,
      show (#[1, off + chunk, h, w] : Array Nat).getD 1 0 = off + chunk from rfl,
      show (#[1, off + chunk, h, w] : Array Nat).getD 2 0 = h from rfl,
      show (#[1, off + chunk, h, w] : Array Nat).getD 3 0 = w from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 0 0 = 1 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 1 0 = 1 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 2 0 = 1 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 3 0 = 1 from rfl]
    refine ⟨⟨⟨rfl, rfl⟩, rfl⟩, ?_⟩; omega
  have hPos : t.shape.all (· > 0) = true := by rw [hSh]; simp [hc, hh, hw]
  have hNInPos : 0 < shapeProd t.shape := by
    rw [hSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
    exact Nat.mul_pos hc (Nat.mul_pos hh hw)
  have hOutSh : sliceShape t.shape #[0, off, 0, 0] #[1, off + chunk, h, w] #[1, 1, 1, 1] = [1, chunk, h, w] := by
    rw [hSh]; unfold sliceShape; rw [hR4]
    have hD1 : sliceAxisDim off (off + chunk) 1 = chunk := by
      unfold sliceAxisDim
      have hF : (1 == 0 || decide (off + chunk ≤ off)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨by decide, by omega⟩
      simp only [hF, Bool.false_eq_true, ↓reduceIte]; omega
    simp only [List.map_cons, List.map_nil,
      show (#[0, off, 0, 0] : Array Nat).getD 0 0 = 0 from rfl,
      show (#[0, off, 0, 0] : Array Nat).getD 1 0 = off from rfl,
      show (#[0, off, 0, 0] : Array Nat).getD 2 0 = 0 from rfl,
      show (#[0, off, 0, 0] : Array Nat).getD 3 0 = 0 from rfl,
      show (#[1, off + chunk, h, w] : Array Nat).getD 0 0 = 1 from rfl,
      show (#[1, off + chunk, h, w] : Array Nat).getD 1 0 = off + chunk from rfl,
      show (#[1, off + chunk, h, w] : Array Nat).getD 2 0 = h from rfl,
      show (#[1, off + chunk, h, w] : Array Nat).getD 3 0 = w from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 0 0 = 1 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 1 0 = 1 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 2 0 = 1 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 3 0 = 1 from rfl,
      sliceAxisDim_zero_one (by decide : 0 < 1), hD1,
      sliceAxisDim_zero_one hh, sliceAxisDim_zero_one hw]
  unfold evalSlice
  simp only [hVal, hPos, Bool.and_self, ↓reduceIte, dite_eq_left hNInPos]
  refine ⟨_, rfl, hOutSh, fun di hi wi hDi hHi hWi h1 h2 => ?_⟩
  dsimp only
  have hUnf : unflatten (sliceShape t.shape #[0, off, 0, 0] #[1, off + chunk, h, w] #[1, 1, 1, 1])
      (flatIndex [1, chunk, h, w] [0, di, hi, wi]) = [0, di, hi, wi] := by
    rw [hOutSh]; exact unflatten_flatIndex_4d' hDi hHi hWi
  have hInIdx : flatIndex t.shape
      ((List.range t.shape.length).map fun i =>
        (#[0, off, 0, 0] : Array Nat).getD i 0 +
          (unflatten (sliceShape t.shape #[0, off, 0, 0] #[1, off + chunk, h, w] #[1, 1, 1, 1])
            (flatIndex [1, chunk, h, w] [0, di, hi, wi])).getD i 0 *
          (#[1, 1, 1, 1] : Array Nat).getD i 0) =
      flatIndex [1, c, h, w] [0, off + di, hi, wi] := by
    rw [hUnf, hSh, hR4]
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      show (#[0, off, 0, 0] : Array Nat).getD 0 0 = 0 from rfl,
      show (#[0, off, 0, 0] : Array Nat).getD 1 0 = off from rfl,
      show (#[0, off, 0, 0] : Array Nat).getD 2 0 = 0 from rfl,
      show (#[0, off, 0, 0] : Array Nat).getD 3 0 = 0 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 0 0 = 1 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 1 0 = 1 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 2 0 = 1 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 3 0 = 1 from rfl,
      Nat.zero_add, Nat.mul_one]
  simp only [hInIdx, h2, ↓reduceDIte]

private theorem evalSlice_ax2_4d {c h w off chunk : Nat}
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w) (hChunk : 0 < chunk) (hLe : off + chunk ≤ h)
    (t : TensorVal UInt16) (hSh : t.shape = [1, c, h, w]) :
    ∃ tSl : TensorVal UInt16,
      evalSlice #[0, 0, off, 0] #[1, c, off + chunk, w] #[1, 1, 1, 1] t = some tSl ∧
      tSl.shape = [1, c, chunk, w] ∧
      ∀ (ci di wi : Nat), ci < c → di < chunk → wi < w →
        ∀ (h1 : flatIndex [1, c, chunk, w] [0, ci, di, wi] < shapeProd tSl.shape)
          (h2 : flatIndex [1, c, h, w] [0, ci, off + di, wi] < shapeProd t.shape),
          tSl.data ⟨flatIndex [1, c, chunk, w] [0, ci, di, wi], h1⟩ =
            t.data ⟨flatIndex [1, c, h, w] [0, ci, off + di, wi], h2⟩ := by
  have hR4 : List.range ([1, c, h, w] : List Nat).length = [0, 1, 2, 3] := rfl
  have hVal : validSliceParams t.shape #[0, 0, off, 0] #[1, c, off + chunk, w] #[1, 1, 1, 1] = true := by
    rw [hSh]; unfold validSliceParams; rw [hR4]
    simp only [List.length_cons, List.length_nil, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true, decide_eq_true_eq, List.getD_cons_zero, List.getD_cons_succ,
      show (#[0, 0, off, 0] : Array Nat).size = 4 from rfl,
      show (#[1, c, off + chunk, w] : Array Nat).size = 4 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).size = 4 from rfl,
      show (#[0, 0, off, 0] : Array Nat).getD 0 0 = 0 from rfl,
      show (#[0, 0, off, 0] : Array Nat).getD 1 0 = 0 from rfl,
      show (#[0, 0, off, 0] : Array Nat).getD 2 0 = off from rfl,
      show (#[0, 0, off, 0] : Array Nat).getD 3 0 = 0 from rfl,
      show (#[1, c, off + chunk, w] : Array Nat).getD 0 0 = 1 from rfl,
      show (#[1, c, off + chunk, w] : Array Nat).getD 1 0 = c from rfl,
      show (#[1, c, off + chunk, w] : Array Nat).getD 2 0 = off + chunk from rfl,
      show (#[1, c, off + chunk, w] : Array Nat).getD 3 0 = w from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 0 0 = 1 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 1 0 = 1 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 2 0 = 1 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 3 0 = 1 from rfl]
    refine ⟨⟨⟨rfl, rfl⟩, rfl⟩, ?_⟩; omega
  have hPos : t.shape.all (· > 0) = true := by rw [hSh]; simp [hc, hh, hw]
  have hNInPos : 0 < shapeProd t.shape := by
    rw [hSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
    exact Nat.mul_pos hc (Nat.mul_pos hh hw)
  have hOutSh : sliceShape t.shape #[0, 0, off, 0] #[1, c, off + chunk, w] #[1, 1, 1, 1] = [1, c, chunk, w] := by
    rw [hSh]; unfold sliceShape; rw [hR4]
    have hD2 : sliceAxisDim off (off + chunk) 1 = chunk := by
      unfold sliceAxisDim
      have hF : (1 == 0 || decide (off + chunk ≤ off)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨by decide, by omega⟩
      simp only [hF, Bool.false_eq_true, ↓reduceIte]; omega
    simp only [List.map_cons, List.map_nil,
      show (#[0, 0, off, 0] : Array Nat).getD 0 0 = 0 from rfl,
      show (#[0, 0, off, 0] : Array Nat).getD 1 0 = 0 from rfl,
      show (#[0, 0, off, 0] : Array Nat).getD 2 0 = off from rfl,
      show (#[0, 0, off, 0] : Array Nat).getD 3 0 = 0 from rfl,
      show (#[1, c, off + chunk, w] : Array Nat).getD 0 0 = 1 from rfl,
      show (#[1, c, off + chunk, w] : Array Nat).getD 1 0 = c from rfl,
      show (#[1, c, off + chunk, w] : Array Nat).getD 2 0 = off + chunk from rfl,
      show (#[1, c, off + chunk, w] : Array Nat).getD 3 0 = w from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 0 0 = 1 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 1 0 = 1 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 2 0 = 1 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 3 0 = 1 from rfl,
      sliceAxisDim_zero_one (by decide : 0 < 1), sliceAxisDim_zero_one hc,
      hD2, sliceAxisDim_zero_one hw]
  unfold evalSlice
  simp only [hVal, hPos, Bool.and_self, ↓reduceIte, dite_eq_left hNInPos]
  refine ⟨_, rfl, hOutSh, fun ci di wi hCi hDi hWi h1 h2 => ?_⟩
  dsimp only
  have hUnf : unflatten (sliceShape t.shape #[0, 0, off, 0] #[1, c, off + chunk, w] #[1, 1, 1, 1])
      (flatIndex [1, c, chunk, w] [0, ci, di, wi]) = [0, ci, di, wi] := by
    rw [hOutSh]; exact unflatten_flatIndex_4d' hCi hDi hWi
  have hInIdx : flatIndex t.shape
      ((List.range t.shape.length).map fun i =>
        (#[0, 0, off, 0] : Array Nat).getD i 0 +
          (unflatten (sliceShape t.shape #[0, 0, off, 0] #[1, c, off + chunk, w] #[1, 1, 1, 1])
            (flatIndex [1, c, chunk, w] [0, ci, di, wi])).getD i 0 *
          (#[1, 1, 1, 1] : Array Nat).getD i 0) =
      flatIndex [1, c, h, w] [0, ci, off + di, wi] := by
    rw [hUnf, hSh, hR4]
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      show (#[0, 0, off, 0] : Array Nat).getD 0 0 = 0 from rfl,
      show (#[0, 0, off, 0] : Array Nat).getD 1 0 = 0 from rfl,
      show (#[0, 0, off, 0] : Array Nat).getD 2 0 = off from rfl,
      show (#[0, 0, off, 0] : Array Nat).getD 3 0 = 0 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 0 0 = 1 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 1 0 = 1 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 2 0 = 1 from rfl,
      show (#[1, 1, 1, 1] : Array Nat).getD 3 0 = 1 from rfl,
      Nat.zero_add, Nat.mul_one]
  simp only [hInIdx, h2, ↓reduceDIte]

private theorem evalConcat_ax1_4d {c h w : Nat} (_hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (ts : List (TensorVal UInt16))
    (hNE : ts ≠ [])
    (hSum : ts.foldl (fun acc t => acc + t.shape.getD 1 0) 0 = c)
    (hShs : ∀ t ∈ ts, ∃ d, 0 < d ∧ t.shape = [1, d, h, w]) :
    ∃ y : TensorVal UInt16,
      evalConcat 1 ts = some y ∧
      y.shape = [1, c, h, w] ∧
      ∀ (ci hi wi : Nat), ci < c → hi < h → wi < w →
        ∀ t loc, concatLookup 1 ts ci = some (t, loc) →
          ∀ (h1 : flatIndex [1, c, h, w] [0, ci, hi, wi] < shapeProd y.shape)
            (h2 : flatIndex t.shape [0, loc, hi, wi] < shapeProd t.shape),
            y.data ⟨flatIndex [1, c, h, w] [0, ci, hi, wi], h1⟩ =
              t.data ⟨flatIndex t.shape [0, loc, hi, wi], h2⟩ := by
  cases ts with
  | nil => exact absurd rfl hNE
  | cons t0 rest =>
    obtain ⟨d0, hd0, hT0Sh⟩ := hShs t0 (List.mem_cons_self ..)
    have hCond1 : (decide (1 ≥ t0.shape.length) || !t0.shape.all (· > 0)) = false := by
      rw [hT0Sh]; simp [hd0, hh, hw]
    have hCompat : (t0 :: rest).all (fun t =>
        t.shape.length == t0.shape.length && t.shape.all (· > 0) &&
        (List.range t0.shape.length).all fun i => i == 1 || t.shape.getD i 0 == t0.shape.getD i 0) = true := by
      rw [List.all_eq_true]
      intro t ht
      obtain ⟨dt, hdt, hTSh⟩ := hShs t ht
      rw [hTSh, hT0Sh]
      have hR4 : List.range ([1, d0, h, w] : List Nat).length = [0, 1, 2, 3] := rfl
      rw [hR4]; simp [hdt, hh, hw]
    have hOutSh : ((List.range t0.shape.length).map fun i =>
        if i == 1 then (t0 :: rest).foldl (fun acc t => acc + t.shape.getD 1 0) 0
        else t0.shape.getD i 0) = [1, c, h, w] := by
      rw [hSum, hT0Sh]
      have hR4 : List.range ([1, d0, h, w] : List Nat).length = [0, 1, 2, 3] := rfl
      rw [hR4]; simp
    have hN0Pos : 0 < shapeProd t0.shape := by
      rw [hT0Sh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
      exact Nat.mul_pos hd0 (Nat.mul_pos hh hw)
    unfold evalConcat
    simp only [hCond1, Bool.false_eq_true, ↓reduceIte, hCompat, Bool.not_true, dite_eq_left hN0Pos]
    refine ⟨_, rfl, hOutSh, fun ci hi wi hCi hHi hWi t loc hCL h1 h2 => ?_⟩
    dsimp only
    have hUnf : unflatten ((List.range t0.shape.length).map fun i =>
        if i == 1 then (t0 :: rest).foldl (fun acc t => acc + t.shape.getD 1 0) 0
        else t0.shape.getD i 0) (flatIndex [1, c, h, w] [0, ci, hi, wi]) = [0, ci, hi, wi] := by
      rw [hOutSh]; exact unflatten_flatIndex_4d' hCi hHi hWi
    rw [hUnf]
    have hGet1 : ([0, ci, hi, wi] : List Nat).getD 1 0 = ci := rfl
    rw [hGet1, hCL]
    dsimp only
    have hInC : ((List.range t0.shape.length).map fun j =>
        if j == 1 then loc else ([0, ci, hi, wi] : List Nat).getD j 0) = [0, loc, hi, wi] := by
      rw [hT0Sh]; rfl
    rw [hInC]; simp only [h2, ↓reduceDIte]

private theorem evalConcat_ax2_4d {c h w : Nat} (hc : 0 < c) (_hh : 0 < h) (hw : 0 < w)
    (ts : List (TensorVal UInt16))
    (hNE : ts ≠ [])
    (hSum : ts.foldl (fun acc t => acc + t.shape.getD 2 0) 0 = h)
    (hShs : ∀ t ∈ ts, ∃ d, 0 < d ∧ t.shape = [1, c, d, w]) :
    ∃ y : TensorVal UInt16,
      evalConcat 2 ts = some y ∧
      y.shape = [1, c, h, w] ∧
      ∀ (ci hi wi : Nat), ci < c → hi < h → wi < w →
        ∀ t loc, concatLookup 2 ts hi = some (t, loc) →
          ∀ (h1 : flatIndex [1, c, h, w] [0, ci, hi, wi] < shapeProd y.shape)
            (h2 : flatIndex t.shape [0, ci, loc, wi] < shapeProd t.shape),
            y.data ⟨flatIndex [1, c, h, w] [0, ci, hi, wi], h1⟩ =
              t.data ⟨flatIndex t.shape [0, ci, loc, wi], h2⟩ := by
  cases ts with
  | nil => exact absurd rfl hNE
  | cons t0 rest =>
    obtain ⟨d0, hd0, hT0Sh⟩ := hShs t0 (List.mem_cons_self ..)
    have hCond1 : (decide (2 ≥ t0.shape.length) || !t0.shape.all (· > 0)) = false := by
      rw [hT0Sh]; simp [hc, hd0, hw]
    have hCompat : (t0 :: rest).all (fun t =>
        t.shape.length == t0.shape.length && t.shape.all (· > 0) &&
        (List.range t0.shape.length).all fun i => i == 2 || t.shape.getD i 0 == t0.shape.getD i 0) = true := by
      rw [List.all_eq_true]
      intro t ht
      obtain ⟨dt, hdt, hTSh⟩ := hShs t ht
      rw [hTSh, hT0Sh]
      have hR4 : List.range ([1, c, d0, w] : List Nat).length = [0, 1, 2, 3] := rfl
      rw [hR4]; simp [hc, hdt, hw]
    have hOutSh : ((List.range t0.shape.length).map fun i =>
        if i == 2 then (t0 :: rest).foldl (fun acc t => acc + t.shape.getD 2 0) 0
        else t0.shape.getD i 0) = [1, c, h, w] := by
      rw [hSum, hT0Sh]
      have hR4 : List.range ([1, c, d0, w] : List Nat).length = [0, 1, 2, 3] := rfl
      rw [hR4]; simp
    have hN0Pos : 0 < shapeProd t0.shape := by
      rw [hT0Sh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
      exact Nat.mul_pos hc (Nat.mul_pos hd0 hw)
    unfold evalConcat
    simp only [hCond1, Bool.false_eq_true, ↓reduceIte, hCompat, Bool.not_true, dite_eq_left hN0Pos]
    refine ⟨_, rfl, hOutSh, fun ci hi wi hCi hHi hWi t loc hCL h1 h2 => ?_⟩
    dsimp only
    have hUnf : unflatten ((List.range t0.shape.length).map fun i =>
        if i == 2 then (t0 :: rest).foldl (fun acc t => acc + t.shape.getD 2 0) 0
        else t0.shape.getD i 0) (flatIndex [1, c, h, w] [0, ci, hi, wi]) = [0, ci, hi, wi] := by
      rw [hOutSh]; exact unflatten_flatIndex_4d' hCi hHi hWi
    rw [hUnf]
    have hGet2 : ([0, ci, hi, wi] : List Nat).getD 2 0 = hi := rfl
    rw [hGet2, hCL]
    dsimp only
    have hInC : ((List.range t0.shape.length).map fun j =>
        if j == 2 then loc else ([0, ci, hi, wi] : List Nat).getD j 0) = [0, ci, loc, wi] := by
      rw [hT0Sh]; rfl
    rw [hInC]; simp only [h2, ↓reduceDIte]

private theorem evalTranspose_0132_4d_rsz {c h w : Nat}
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w)
    (t : TensorVal UInt16) (hSh : t.shape = [1, c, h, w]) :
    ∃ y : TensorVal UInt16,
      evalTranspose #[0, 1, 3, 2] t = some y ∧
      y.shape = [1, c, w, h] ∧
      ∀ (ci wi hi : Nat), ci < c → wi < w → hi < h →
        ∀ (h1 : flatIndex [1, c, w, h] [0, ci, wi, hi] < shapeProd y.shape)
          (h2 : flatIndex [1, c, h, w] [0, ci, hi, wi] < shapeProd t.shape),
          y.data ⟨flatIndex [1, c, w, h] [0, ci, wi, hi], h1⟩ =
            t.data ⟨flatIndex [1, c, h, w] [0, ci, hi, wi], h2⟩ := by
  have hPerm : isValidPerm #[0, 1, 3, 2] = true := by
    unfold isValidPerm; rw [← Array.all_toList]; rfl
  have hPos : t.shape.all (· > 0) = true := by rw [hSh]; simp [hc, hh, hw]
  have hProdPos : 0 < shapeProd t.shape := by rw [hSh]; simp [shapeProd, hc, hh, hw]
  have hCond : (isValidPerm #[0, 1, 3, 2] && (#[0, 1, 3, 2] : Array Nat).size == t.shape.length &&
      t.shape.all (· > 0)) = true := by rw [hPerm, hPos, hSh]; simp
  have hTrSh : transposeShape t.shape #[0, 1, 3, 2] = [1, c, w, h] := by rw [hSh]; rfl
  unfold evalTranspose
  simp only [hCond, ↓reduceIte, dite_eq_left hProdPos]
  refine ⟨_, rfl, hTrSh, fun ci wi hi hCi hWi hHi h1 h2 => ?_⟩
  dsimp only
  have hInv : invPerm #[0, 1, 3, 2] = #[0, 1, 3, 2] := by decide
  have hInIdx : flatIndex t.shape
      ((List.range t.shape.length).map fun a =>
        (unflatten (transposeShape t.shape #[0, 1, 3, 2]) (flatIndex [1, c, w, h] [0, ci, wi, hi])).getD
          ((invPerm #[0, 1, 3, 2]).getD a 0) 0) =
      flatIndex [1, c, h, w] [0, ci, hi, wi] := by
    rw [hInv, hTrSh, unflatten_flatIndex_4d' hCi hWi hHi, hSh]
    rw [show List.range ([1, c, h, w] : List Nat).length = [0, 1, 2, 3] from rfl]
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      show (#[0, 1, 3, 2] : Array Nat).getD 0 0 = 0 from rfl,
      show (#[0, 1, 3, 2] : Array Nat).getD 1 0 = 1 from rfl,
      show (#[0, 1, 3, 2] : Array Nat).getD 2 0 = 3 from rfl,
      show (#[0, 1, 3, 2] : Array Nat).getD 3 0 = 2 from rfl]
  simp only [hInIdx, h2, ↓reduceDIte]

private theorem emitRepeatHFast_sim
    {baseName : String} {inVid outVid nextVid nv1 c h w factor : Nat}
    {nds : List (IRNode CoreOp)}
    {envCur : Env CoreQuantScalar} {tv : TensorVal UInt16}
    (hEmit : emitRepeatHFast baseName inVid c h w factor nextVid = (nv1, outVid, nds))
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w) (hf : 0 < factor)
    (_hVidLt : inVid < nextVid)
    (hCore : envCur inVid = some (liftFp16Tensor tv))
    (hTvSh : tv.shape = [1, c, h, w]) :
    ∃ (y : TensorVal UInt16) (envOut : Env CoreQuantScalar),
      nv1 = outVid + 1 ∧
      nextVid ≤ outVid ∧
      (∀ nd0 ∈ nds, ∀ a, nd0.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCur nds = some envOut ∧
      envOut outVid = some (liftFp16Tensor y) ∧
      y.shape = [1, c, h * factor, w] ∧
      (∀ ci oy wi, ci < c → oy < h * factor → wi < w →
        ∀ (h1 : flatIndex [1, c, h * factor, w] [0, ci, oy, wi] < shapeProd y.shape)
          (h2 : flatIndex [1, c, h, w] [0, ci, oy / factor, wi] < shapeProd tv.shape),
          y.data ⟨flatIndex [1, c, h * factor, w] [0, ci, oy, wi], h1⟩ =
            tv.data ⟨flatIndex [1, c, h, w] [0, ci, oy / factor, wi], h2⟩) ∧
      (∀ v, v < nextVid → envOut v = envCur v) ∧
      (∀ v, nv1 ≤ v → envOut v = envCur v) := by
  unfold emitRepeatHFast at hEmit
  rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
  have hch : 0 < c * h := Nat.mul_pos hc hh
  have hProd0 : shapeProd [1, c * h, 1, w] = shapeProd tv.shape := by
    rw [hTvSh]; simp [shapeProd, Nat.mul_assoc]
  have hPos0 : ([1, c * h, 1, w] : List Nat).all (· > 0) = true := by simp [hch, hw]
  let t0 : TensorVal UInt16 := {
    shape := [1, c * h, 1, w]
    data := fun idx => tv.data ⟨idx.val, hProd0 ▸ idx.isLt⟩
  }
  have hR0 : evalReshape #[1, c * h, 1, w] tv = some t0 :=
    evalReshape_exact (outSh := [1, c * h, 1, w]) hPos0 hProd0
  obtain ⟨t1, hCat, hT1Sh, hT1Data⟩ := evalConcat_replicate_4d_ax2 hch hf hw t0 rfl
  have hProd2 : shapeProd [1, c, h * factor, w] = shapeProd t1.shape := by
    rw [hT1Sh]; simp [shapeProd, Nat.mul_assoc]
  have hPos2 : ([1, c, h * factor, w] : List Nat).all (· > 0) = true := by
    simp [hc, Nat.mul_pos hh hf, hw]
  let y : TensorVal UInt16 := {
    shape := [1, c, h * factor, w]
    data := fun idx => t1.data ⟨idx.val, hProd2 ▸ idx.isLt⟩
  }
  have hR1 : evalReshape #[1, c, h * factor, w] t1 = some y :=
    evalReshape_exact (outSh := [1, c, h * factor, w]) hPos2 hProd2
  have hNd0 := evalNode_reshape_step (nodeName := s!"{baseName}_r0") (inVid := inVid)
    (outVid := nextVid) (outSh := [1, c * h, 1, w]) hCore hR0 rfl
  let env1 := Env.set envCur nextVid (liftFp16Tensor t0)
  have hNd1 := evalNode_concat_replicate_4d env1 s!"{baseName}_cat" 2 factor nextVid (nextVid + 1)
    [1, c * h, factor, w] t0 t1 (Env.set_eq envCur nextVid (liftFp16Tensor t0)) hCat hT1Sh
  let env2 := Env.set env1 (nextVid + 1) (liftFp16Tensor t1)
  have hNd2 := evalNode_reshape_step (nodeName := baseName) (inVid := nextVid + 1)
    (outVid := nextVid + 2) (outSh := [1, c, h * factor, w])
    (Env.set_eq env1 (nextVid + 1) (liftFp16Tensor t1)) hR1 rfl
  let env3 := Env.set env2 (nextVid + 2) (liftFp16Tensor y)
  refine ⟨y, env3, rfl, by omega, ?_, ?_, Env.set_eq _ _ _, rfl, ?_, ?_, ?_⟩
  · intro nd0 hM a
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    rcases hM with rfl | rfl | rfl <;> (intro h; cases h)
  · dsimp only [evalNodes]; rw [hNd0]; dsimp only; rw [hNd1]; dsimp only; rw [hNd2]
  · intro ci oy wi hCi hOy hWi h1 h2
    have hIy : oy / factor < h := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hRem : oy % factor < factor := Nat.mod_lt oy hf
    have hChH : ci * h + oy / factor < c * h := by
      have hMul : (ci + 1) * h ≤ c * h := Nat.mul_le_mul_right h hCi
      rw [Nat.add_mul, Nat.one_mul] at hMul; omega
    have hIdx1 : flatIndex [1, c, h * factor, w] [0, ci, oy, wi] =
        flatIndex [1, c * h, factor, w] [0, ci * h + oy / factor, oy % factor, wi] := by
      rw [flatIndex_4d_eq', flatIndex_4d_eq']
      have hDm := Nat.div_add_mod oy factor
      have hMul1 : ci * (h * factor * w) = ci * h * (factor * w) := by
        rw [Nat.mul_assoc, Nat.mul_assoc]
      have hMul2 : (ci * h + oy / factor) * (factor * w) =
          ci * h * (factor * w) + (oy / factor) * factor * w := by
        rw [Nat.add_mul, Nat.mul_assoc (oy / factor) factor w]
      have hMul3 : oy * w = (oy / factor) * factor * w + (oy % factor) * w := by
        rw [← Nat.add_mul, Nat.mul_comm (oy / factor) factor, hDm]
      omega
    have hIdx0 : flatIndex [1, c * h, 1, w] [0, ci * h + oy / factor, 0, wi] =
        flatIndex [1, c, h, w] [0, ci, oy / factor, wi] := by
      rw [flatIndex_4d_eq', flatIndex_4d_eq']
      simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero, Nat.add_mul, Nat.mul_assoc]
    have hLt1 : flatIndex [1, c * h, factor, w] [0, ci * h + oy / factor, oy % factor, wi] <
        shapeProd t1.shape := by rw [hT1Sh]; exact flatIndex_4d_lt' hChH hRem hWi
    have hLt0 : flatIndex [1, c * h, 1, w] [0, ci * h + oy / factor, 0, wi] <
        shapeProd t0.shape := flatIndex_4d_lt' hChH Nat.zero_lt_one hWi
    dsimp only [y]
    have hStep1 : t1.data ⟨flatIndex [1, c, h * factor, w] [0, ci, oy, wi], hProd2 ▸ h1⟩ =
        t1.data ⟨flatIndex [1, c * h, factor, w] [0, ci * h + oy / factor, oy % factor, wi], hLt1⟩ := by
      congr 1; exact Fin.ext hIdx1
    rw [hStep1, hT1Data (ci * h + oy / factor) (oy % factor) wi hChH hRem hWi hLt1 hLt0]
    dsimp only [t0]
    congr 1; exact Fin.ext hIdx0
  · intro v hv
    dsimp only [env3, env2, env1]
    rw [Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega)]
  · intro v hv
    dsimp only [env3, env2, env1]
    rw [Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega), Env.set_ne _ _ _ v (by omega)]

private theorem emitRepeatHChunkC_sim
    {baseName : String} {inVid c h w factor chunkC : Nat}
    (fuel off nextVid nv1 : Nat) (chunkVids : List ValueId) (chunkNds : List (IRNode CoreOp))
    (envCur : Env CoreQuantScalar) (tv : TensorVal UInt16)
    (hEmit : emitRepeatHChunkC baseName inVid c h w factor chunkC fuel off nextVid = (nv1, chunkVids, chunkNds))
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w) (hf : 0 < factor) (hChunkPos : 0 < chunkC)
    (hOffLe : off ≤ c) (hFuel : c - off ≤ fuel)
    (hVidLt : inVid < nextVid)
    (hCore : envCur inVid = some (liftFp16Tensor tv))
    (hTvSh : tv.shape = [1, c, h, w]) :
    ∃ (envMid : Env CoreQuantScalar) (ts : List (TensorVal UInt16)),
      nextVid ≤ nv1 ∧
      (∀ nd0 ∈ chunkNds, ∀ a, nd0.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCur chunkNds = some envMid ∧
      lookupAll envMid chunkVids = some (ts.map liftFp16Tensor) ∧
      (∀ v, v < nextVid → envMid v = envCur v) ∧
      (∀ v, nv1 ≤ v → envMid v = envCur v) ∧
      (off < c → ts ≠ []) ∧
      ts.foldl (fun acc t => acc + t.shape.getD 1 0) 0 = c - off ∧
      (∀ t ∈ ts, ∃ d, 0 < d ∧ t.shape = [1, d, h * factor, w]) ∧
      (∀ coord, coord < c - off →
        ∃ (t : TensorVal UInt16) (loc : Nat),
          loc < t.shape.getD 1 0 ∧
          concatLookup 1 ts coord = some (t, loc) ∧
          ∀ oy wi, oy < h * factor → wi < w →
            ∀ (h1 : flatIndex t.shape [0, loc, oy, wi] < shapeProd t.shape)
              (h2 : flatIndex [1, c, h, w] [0, off + coord, oy / factor, wi] < shapeProd tv.shape),
              t.data ⟨flatIndex t.shape [0, loc, oy, wi], h1⟩ =
                tv.data ⟨flatIndex [1, c, h, w] [0, off + coord, oy / factor, wi], h2⟩) := by
  induction fuel generalizing off nextVid nv1 chunkVids chunkNds envCur with
  | zero =>
    unfold emitRepeatHChunkC at hEmit
    rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
    refine ⟨envCur, [], Nat.le_refl _, (fun _ h => by cases h), rfl, rfl,
      (fun _ _ => rfl), (fun _ _ => rfl), (fun h => by omega), (by simp; omega),
      (fun _ h => by cases h), (fun _ h => by omega)⟩
  | succ fuel ih =>
    unfold emitRepeatHChunkC at hEmit
    by_cases hDone : off ≥ c
    · simp only [hDone, ↓reduceIte] at hEmit
      rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
      refine ⟨envCur, [], Nat.le_refl _, (fun _ h => by cases h), rfl, rfl,
        (fun _ _ => rfl), (fun _ _ => rfl), (fun h => by omega), (by simp; omega),
        (fun _ h => by cases h), (fun _ h => by omega)⟩
    · simp only [hDone, ↓reduceIte] at hEmit
      let chunk := min chunkC (c - off)
      have hChunkGt : 0 < chunk := by dsimp [chunk]; omega
      have hOffChunkLe : off + chunk ≤ c := by dsimp [chunk]; omega
      cases hFast : emitRepeatHFast s!"{baseName}_cf_{off}" nextVid chunk h w factor (nextVid + 1) with
      | mk nvF pF =>
        cases pF with
        | mk repVid repNds =>
          cases hRest : emitRepeatHChunkC baseName inVid c h w factor chunkC fuel (off + chunk) nvF with
          | mk nvR pR =>
            cases pR with
            | mk vidsRest ndsRest =>
              simp only [chunk, hFast, hRest] at hEmit
              rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
              obtain ⟨tSl, hSlEv, hTSlSh, hTSlData⟩ := evalSlice_ax1_4d hc hh hw hChunkGt hOffChunkLe tv hTvSh
              have hNdSl := evalNode_slice_step (nodeName := s!"{baseName}_csl_{off}") (inVid := inVid)
                (outVid := nextVid) (outSh := [1, chunk, h, w]) hCore hSlEv hTSlSh
              let envSl := Env.set envCur nextVid (liftFp16Tensor tSl)
              obtain ⟨tRep, envRep, hNvF, hRepGe, hNoLutF, hEvF, hEnvRep, hTRepSh, hTRepData, hLoF, hHiF⟩ :=
                emitRepeatHFast_sim hFast hChunkGt hh hw hf (Nat.lt_succ_self nextVid) (Env.set_eq _ _ _) hTSlSh
              have hEnvRepIn : envRep inVid = some (liftFp16Tensor tv) := by
                rw [hLoF inVid (by omega)]
                rw [Env.set_ne envCur nextVid (liftFp16Tensor tSl) inVid (Nat.ne_of_lt hVidLt)]; exact hCore
              obtain ⟨envMid, tsRest, hLeR, hNoLutR, hEvR, hLuR, hLoR, hHiR, _, hSumR, hShsR, hDataR⟩ :=
                ih (off + chunk) nvF nvR vidsRest ndsRest envRep hRest
                  hOffChunkLe (by omega) (by omega) hEnvRepIn
              have hEnvMidRep : envMid repVid = some (liftFp16Tensor tRep) := by
                rw [hLoR repVid (by omega)]; exact hEnvRep
              refine ⟨envMid, tRep :: tsRest, by omega, ?_, ?_, ?_, ?_, ?_, (fun _ h => by cases h), ?_, ?_, ?_⟩
              · intro nd0 hM a
                rcases List.mem_cons.mp hM with rfl | hM'
                · intro h; cases h
                · rcases List.mem_append.mp hM' with hF | hR
                  · exact hNoLutF nd0 hF a
                  · exact hNoLutR nd0 hR a
              · rw [List.cons_append]; dsimp only [evalNodes]; rw [hNdSl]; dsimp only
                rw [evalNodes_append, hEvF]; exact hEvR
              · simp only [lookupAll, hEnvMidRep, hLuR, List.map_cons]
              · intro v hv
                rw [hLoR v (by omega), hLoF v (by omega)]
                rw [Env.set_ne envCur nextVid (liftFp16Tensor tSl) v (Nat.ne_of_lt hv)]
              · intro v hv
                rw [hHiR v hv, hHiF v (by omega)]
                rw [Env.set_ne envCur nextVid (liftFp16Tensor tSl) v (by omega)]
              · simp only [List.foldl_cons, Nat.zero_add]
                rw [foldl_add_shift, hSumR, hTRepSh, show ([1, chunk, h * factor, w] : List Nat).getD 1 0 = chunk from rfl]
                omega
              · intro t ht
                rcases List.mem_cons.mp ht with rfl | ht'
                · exact ⟨chunk, hChunkGt, hTRepSh⟩
                · exact hShsR t ht'
              · intro coord hCoord
                by_cases hLtC : coord < chunk
                · refine ⟨tRep, coord, by rw [hTRepSh]; exact hLtC, ?_, ?_⟩
                  · simp only [concatLookup, hTRepSh, List.getD_cons_succ, List.getD_cons_zero, hLtC, ↓reduceIte]
                  · intro oy wi hOy hWi h1 h2
                    have h1' : flatIndex [1, chunk, h * factor, w] [0, coord, oy, wi] < shapeProd tRep.shape := by
                      rw [hTRepSh]; exact flatIndex_4d_lt' hLtC hOy hWi
                    have hSlLt : flatIndex [1, chunk, h, w] [0, coord, oy / factor, wi] < shapeProd tSl.shape := by
                      rw [hTSlSh]; exact flatIndex_4d_lt' hLtC (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])) hWi
                    have hArg1 : (⟨flatIndex tRep.shape [0, coord, oy, wi], h1⟩ : Fin (shapeProd tRep.shape)) =
                        ⟨flatIndex [1, chunk, h * factor, w] [0, coord, oy, wi], h1'⟩ := by
                      apply Fin.ext; dsimp only; rw [hTRepSh]
                    rw [hArg1, hTRepData coord oy wi hLtC hOy hWi h1' hSlLt]
                    exact hTSlData coord (oy / factor) wi hLtC (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])) hWi hSlLt h2
                · obtain ⟨t, loc, hLocLt, hCL, hDat⟩ := hDataR (coord - chunk) (by omega)
                  refine ⟨t, loc, hLocLt, ?_, ?_⟩
                  · simp only [concatLookup, hTRepSh, List.getD_cons_succ, List.getD_cons_zero, hLtC, ↓reduceIte]
                    exact hCL
                  · intro oy wi hOy hWi h1 h2
                    have hAdd : off + chunk + (coord - chunk) = off + coord := by omega
                    have h2' : flatIndex [1, c, h, w] [0, off + chunk + (coord - chunk), oy / factor, wi] < shapeProd tv.shape := by
                      rwa [hAdd]
                    rw [hDat oy wi hOy hWi h1 h2']
                    congr 1; apply Fin.ext; dsimp only; rw [hAdd]

private theorem emitRepeatHSmallH_sim
    {baseName : String} {inVid outVid nextVid nv1 c h w factor : Nat}
    {nds : List (IRNode CoreOp)}
    {envCur : Env CoreQuantScalar} {tv : TensorVal UInt16}
    (hEmit : emitRepeatHSmallH baseName inVid c h w factor nextVid = (nv1, outVid, nds))
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w) (hf : 0 < factor)
    (hVidLt : inVid < nextVid)
    (hCore : envCur inVid = some (liftFp16Tensor tv))
    (hTvSh : tv.shape = [1, c, h, w]) :
    ∃ (y : TensorVal UInt16) (envOut : Env CoreQuantScalar),
      nv1 = outVid + 1 ∧
      nextVid ≤ outVid ∧
      (∀ nd0 ∈ nds, ∀ a, nd0.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCur nds = some envOut ∧
      envOut outVid = some (liftFp16Tensor y) ∧
      y.shape = [1, c, h * factor, w] ∧
      (∀ ci oy wi, ci < c → oy < h * factor → wi < w →
        ∀ (h1 : flatIndex [1, c, h * factor, w] [0, ci, oy, wi] < shapeProd y.shape)
          (h2 : flatIndex [1, c, h, w] [0, ci, oy / factor, wi] < shapeProd tv.shape),
          y.data ⟨flatIndex [1, c, h * factor, w] [0, ci, oy, wi], h1⟩ =
            tv.data ⟨flatIndex [1, c, h, w] [0, ci, oy / factor, wi], h2⟩) ∧
      (∀ v, v < nextVid → envOut v = envCur v) ∧
      (∀ v, nv1 ≤ v → envOut v = envCur v) := by
  unfold emitRepeatHSmallH at hEmit
  by_cases hSmall : c * h ≤ 1024
  · simp only [hSmall, ↓reduceIte] at hEmit
    exact emitRepeatHFast_sim hEmit hc hh hw hf hVidLt hCore hTvSh
  · simp only [hSmall, ↓reduceIte] at hEmit
    cases hChunks : emitRepeatHChunkC baseName inVid c h w factor (max 1 (1024 / h)) c 0 nextVid with
    | mk nvC pC =>
      cases pC with
      | mk vidsC ndsC =>
        rw [hChunks] at hEmit
        rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
        obtain ⟨envC, tsC, hLeC, hNoLutC, hEvC, hLuC, hLoC, hHiC, hNEC, hSumC, hShsC, hDataC⟩ :=
          emitRepeatHChunkC_sim c 0 nextVid nvC vidsC ndsC envCur tv hChunks
            hc hh hw hf (by omega) (Nat.zero_le c) (by omega) hVidLt hCore hTvSh
        have hSumC' : tsC.foldl (fun acc t => acc + t.shape.getD 1 0) 0 = c := by simpa using hSumC
        obtain ⟨y, hCatEv, hYSh, hYData⟩ :=
          evalConcat_ax1_4d hc (Nat.mul_pos hh hf) hw tsC (hNEC hc) hSumC' hShsC
        have hNdCat : evalNode onnxCoreQuantSem envC {
            name := baseName, op := .concat 1, inputs := vidsC.toArray,
            outputs := #[(nvC, { shape := #[1, c, h * factor, w], dtype := .fp16 })]
          } = some (Env.set envC nvC (liftFp16Tensor y)) :=
          evalSingleOutputNode_sem onnxCoreQuantSem envC _ (tsC.map liftFp16Tensor) nvC _ y rfl
            (by simpa using hLuC)
            (by simp [onnxCoreQuantSem, mkCoreSemantics, evalConcat_liftFp16Tensor hCatEv])
            (by simpa using hYSh)
        refine ⟨y, Env.set envC nvC (liftFp16Tensor y), rfl, hLeC, ?_, ?_, Env.set_eq _ _ _, hYSh, ?_, ?_, ?_⟩
        · intro nd0 hM a
          rcases List.mem_append.mp hM with hC | hS
          · exact hNoLutC nd0 hC a
          · rcases List.mem_singleton.mp hS with rfl; intro h; cases h
        · rw [evalNodes_append, hEvC]; simp only [Option.bind_some, evalNodes, hNdCat]
        · intro ci oy wi hCi hOy hWi h1 h2
          obtain ⟨t, loc, hLocLt, hCL, hDat⟩ := hDataC ci (by omega)
          have hTMem := concatLookup_mem hCL
          obtain ⟨d, _, hTSh⟩ := hShsC t hTMem
          have hLocLt' : loc < d := by rw [hTSh] at hLocLt; exact hLocLt
          have hFltT : flatIndex t.shape [0, loc, oy, wi] < shapeProd t.shape := by
            rw [hTSh]; exact flatIndex_4d_lt' hLocLt' hOy hWi
          rw [hYData ci oy wi hCi hOy hWi t loc hCL h1 hFltT]
          have h2' : flatIndex [1, c, h, w] [0, 0 + ci, oy / factor, wi] < shapeProd tv.shape := by
            simpa using h2
          rw [hDat oy wi hOy hWi hFltT h2']
          congr 1; apply Fin.ext; dsimp only; simp
        · intro v hv
          rw [Env.set_ne _ _ _ v (by omega)]; exact hLoC v hv
        · intro v hv
          rw [Env.set_ne _ _ _ v (by omega)]; exact hHiC v (by omega)

private theorem emitRepeatHChunkH_sim
    {baseName : String} {inVid c h w factor : Nat}
    (fuel off nextVid nv1 : Nat) (chunkVids : List ValueId) (chunkNds : List (IRNode CoreOp))
    (envCur : Env CoreQuantScalar) (tv : TensorVal UInt16)
    (hEmit : emitRepeatHChunkH baseName inVid c h w factor fuel off nextVid = (nv1, chunkVids, chunkNds))
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w) (hf : 0 < factor)
    (hOffLe : off ≤ h) (hFuel : h - off ≤ fuel)
    (hVidLt : inVid < nextVid)
    (hCore : envCur inVid = some (liftFp16Tensor tv))
    (hTvSh : tv.shape = [1, c, h, w]) :
    ∃ (envMid : Env CoreQuantScalar) (ts : List (TensorVal UInt16)),
      nextVid ≤ nv1 ∧
      (∀ nd0 ∈ chunkNds, ∀ a, nd0.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCur chunkNds = some envMid ∧
      lookupAll envMid chunkVids = some (ts.map liftFp16Tensor) ∧
      (∀ v, v < nextVid → envMid v = envCur v) ∧
      (∀ v, nv1 ≤ v → envMid v = envCur v) ∧
      (off < h → ts ≠ []) ∧
      ts.foldl (fun acc t => acc + t.shape.getD 2 0) 0 = (h - off) * factor ∧
      (∀ t ∈ ts, ∃ d, 0 < d ∧ t.shape = [1, c, d, w]) ∧
      (∀ coord, coord < (h - off) * factor →
        ∃ (t : TensorVal UInt16) (loc : Nat),
          loc < t.shape.getD 2 0 ∧
          concatLookup 2 ts coord = some (t, loc) ∧
          ∀ ci wi, ci < c → wi < w →
            ∀ (h1 : flatIndex t.shape [0, ci, loc, wi] < shapeProd t.shape)
              (h2 : flatIndex [1, c, h, w] [0, ci, off + coord / factor, wi] < shapeProd tv.shape),
              t.data ⟨flatIndex t.shape [0, ci, loc, wi], h1⟩ =
                tv.data ⟨flatIndex [1, c, h, w] [0, ci, off + coord / factor, wi], h2⟩) := by
  induction fuel generalizing off nextVid nv1 chunkVids chunkNds envCur with
  | zero =>
    unfold emitRepeatHChunkH at hEmit
    rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
    have hEq : h - off = 0 := by omega
    refine ⟨envCur, [], Nat.le_refl _, (fun _ h => by cases h), rfl, rfl,
      (fun _ _ => rfl), (fun _ _ => rfl), (fun h => by omega), (by simp [hEq]),
      (fun _ h => by cases h), (fun _ h => by simp [hEq] at h)⟩
  | succ fuel ih =>
    unfold emitRepeatHChunkH at hEmit
    by_cases hDone : off ≥ h
    · simp only [hDone, ↓reduceIte] at hEmit
      rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
      have hEq : h - off = 0 := by omega
      refine ⟨envCur, [], Nat.le_refl _, (fun _ h => by cases h), rfl, rfl,
        (fun _ _ => rfl), (fun _ _ => rfl), (fun h => by omega), (by simp [hEq]),
        (fun _ h => by cases h), (fun _ h => by simp [hEq] at h)⟩
    · simp only [hDone, ↓reduceIte] at hEmit
      let chunk := min 1024 (h - off)
      have hChunkGt : 0 < chunk := by dsimp [chunk]; omega
      have hOffChunkLe : off + chunk ≤ h := by dsimp [chunk]; omega
      cases hSm : emitRepeatHSmallH s!"{baseName}_hf_{off}" nextVid c chunk w factor (nextVid + 1) with
      | mk nvS pS =>
        cases pS with
        | mk repVid repNds =>
          cases hRest : emitRepeatHChunkH baseName inVid c h w factor fuel (off + chunk) nvS with
          | mk nvR pR =>
            cases pR with
            | mk vidsRest ndsRest =>
              simp only [chunk, hSm, hRest] at hEmit
              rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
              obtain ⟨tSl, hSlEv, hTSlSh, hTSlData⟩ := evalSlice_ax2_4d hc hh hw hChunkGt hOffChunkLe tv hTvSh
              have hNdSl := evalNode_slice_step (nodeName := s!"{baseName}_hsl_{off}") (inVid := inVid)
                (outVid := nextVid) (outSh := [1, c, chunk, w]) hCore hSlEv hTSlSh
              let envSl := Env.set envCur nextVid (liftFp16Tensor tSl)
              obtain ⟨tRep, envRep, hNvS, hRepGe, hNoLutS, hEvS, hEnvRep, hTRepSh, hTRepData, hLoS, hHiS⟩ :=
                emitRepeatHSmallH_sim hSm hc hChunkGt hw hf (Nat.lt_succ_self nextVid) (Env.set_eq _ _ _) hTSlSh
              have hEnvRepIn : envRep inVid = some (liftFp16Tensor tv) := by
                rw [hLoS inVid (by omega)]
                rw [Env.set_ne envCur nextVid (liftFp16Tensor tSl) inVid (Nat.ne_of_lt hVidLt)]; exact hCore
              obtain ⟨envMid, tsRest, hLeR, hNoLutR, hEvR, hLuR, hLoR, hHiR, _, hSumR, hShsR, hDataR⟩ :=
                ih (off + chunk) nvS nvR vidsRest ndsRest envRep hRest
                  hOffChunkLe (by omega) (by omega) hEnvRepIn
              have hEnvMidRep : envMid repVid = some (liftFp16Tensor tRep) := by
                rw [hLoR repVid (by omega)]; exact hEnvRep
              refine ⟨envMid, tRep :: tsRest, by omega, ?_, ?_, ?_, ?_, ?_, (fun _ h => by cases h), ?_, ?_, ?_⟩
              · intro nd0 hM a
                rcases List.mem_cons.mp hM with rfl | hM'
                · intro h; cases h
                · rcases List.mem_append.mp hM' with hS | hR
                  · exact hNoLutS nd0 hS a
                  · exact hNoLutR nd0 hR a
              · rw [List.cons_append]; dsimp only [evalNodes]; rw [hNdSl]; dsimp only
                rw [evalNodes_append, hEvS]; exact hEvR
              · simp only [lookupAll, hEnvMidRep, hLuR, List.map_cons]
              · intro v hv
                rw [hLoR v (by omega), hLoS v (by omega)]
                rw [Env.set_ne envCur nextVid (liftFp16Tensor tSl) v (Nat.ne_of_lt hv)]
              · intro v hv
                rw [hHiR v hv, hHiS v (by omega)]
                rw [Env.set_ne envCur nextVid (liftFp16Tensor tSl) v (by omega)]
              · simp only [List.foldl_cons, Nat.zero_add]
                rw [foldl_add_shift, hSumR, hTRepSh,
                  show ([1, c, chunk * factor, w] : List Nat).getD 2 0 = chunk * factor from rfl,
                  ← Nat.add_mul]
                congr 1; omega
              · intro t ht
                rcases List.mem_cons.mp ht with rfl | ht'
                · exact ⟨chunk * factor, Nat.mul_pos hChunkGt hf, hTRepSh⟩
                · exact hShsR t ht'
              · intro coord hCoord
                by_cases hLtC : coord < chunk * factor
                · refine ⟨tRep, coord, by rw [hTRepSh]; exact hLtC, ?_, ?_⟩
                  · simp only [concatLookup, hTRepSh, List.getD_cons_succ, List.getD_cons_zero, hLtC, ↓reduceIte]
                  · intro ci wi hCi hWi h1 h2
                    have h1' : flatIndex [1, c, chunk * factor, w] [0, ci, coord, wi] < shapeProd tRep.shape := by
                      rw [hTRepSh]; exact flatIndex_4d_lt' hCi hLtC hWi
                    have hDivLt : coord / factor < chunk := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
                    have hSlLt : flatIndex [1, c, chunk, w] [0, ci, coord / factor, wi] < shapeProd tSl.shape := by
                      rw [hTSlSh]; exact flatIndex_4d_lt' hCi hDivLt hWi
                    have hArg1 : (⟨flatIndex tRep.shape [0, ci, coord, wi], h1⟩ : Fin (shapeProd tRep.shape)) =
                        ⟨flatIndex [1, c, chunk * factor, w] [0, ci, coord, wi], h1'⟩ := by
                      apply Fin.ext; dsimp only; rw [hTRepSh]
                    rw [hArg1, hTRepData ci coord wi hCi hLtC hWi h1' hSlLt]
                    exact hTSlData ci (coord / factor) wi hCi hDivLt hWi hSlLt h2
                · have hCoordGe : chunk * factor ≤ coord := by omega
                  have hSubLt : coord - chunk * factor < (h - (off + chunk)) * factor := by
                    have hSplit : (h - off) * factor = chunk * factor + (h - (off + chunk)) * factor := by
                      rw [← Nat.add_mul]; congr 1; omega
                    omega
                  obtain ⟨t, loc, hLocLt, hCL, hDat⟩ := hDataR (coord - chunk * factor) hSubLt
                  refine ⟨t, loc, hLocLt, ?_, ?_⟩
                  · simp only [concatLookup, hTRepSh, List.getD_cons_succ, List.getD_cons_zero, hLtC, ↓reduceIte]
                    exact hCL
                  · intro ci wi hCi hWi h1 h2
                    have hDivEq : off + chunk + (coord - chunk * factor) / factor = off + coord / factor := by
                      have hStep : (coord - chunk * factor) / factor + chunk = coord / factor := by
                        have hEqC : (coord - chunk * factor) + chunk * factor = coord := Nat.sub_add_cancel hCoordGe
                        rw [← Nat.add_mul_div_right (coord - chunk * factor) chunk hf, hEqC]
                      omega
                    have h2' : flatIndex [1, c, h, w] [0, ci, off + chunk + (coord - chunk * factor) / factor, wi] <
                        shapeProd tv.shape := by rwa [hDivEq]
                    rw [hDat ci wi hCi hWi h1 h2']
                    congr 1; apply Fin.ext; dsimp only; rw [hDivEq]

private theorem emitRepeatH_sim
    {baseName : String} {inVid outVid nextVid nv1 c h w factor : Nat}
    {nds : List (IRNode CoreOp)}
    {envCur : Env CoreQuantScalar} {tv : TensorVal UInt16}
    (hEmit : emitRepeatH baseName inVid c h w factor nextVid = (nv1, outVid, nds))
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w) (hf : 0 < factor)
    (hVidLt : inVid < nextVid)
    (hCore : envCur inVid = some (liftFp16Tensor tv))
    (hTvSh : tv.shape = [1, c, h, w]) :
    ∃ (y : TensorVal UInt16) (envOut : Env CoreQuantScalar),
      nv1 = outVid + 1 ∧
      nextVid ≤ outVid ∧
      (∀ nd0 ∈ nds, ∀ a, nd0.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCur nds = some envOut ∧
      envOut outVid = some (liftFp16Tensor y) ∧
      y.shape = [1, c, h * factor, w] ∧
      (∀ ci oy wi, ci < c → oy < h * factor → wi < w →
        ∀ (h1 : flatIndex [1, c, h * factor, w] [0, ci, oy, wi] < shapeProd y.shape)
          (h2 : flatIndex [1, c, h, w] [0, ci, oy / factor, wi] < shapeProd tv.shape),
          y.data ⟨flatIndex [1, c, h * factor, w] [0, ci, oy, wi], h1⟩ =
            tv.data ⟨flatIndex [1, c, h, w] [0, ci, oy / factor, wi], h2⟩) ∧
      (∀ v, v < nextVid → envOut v = envCur v) ∧
      (∀ v, nv1 ≤ v → envOut v = envCur v) := by
  unfold emitRepeatH at hEmit
  by_cases hLe : h ≤ 1024
  · simp only [hLe, ↓reduceIte] at hEmit
    exact emitRepeatHSmallH_sim hEmit hc hh hw hf hVidLt hCore hTvSh
  · simp only [hLe, ↓reduceIte] at hEmit
    cases hChunks : emitRepeatHChunkH baseName inVid c h w factor h 0 nextVid with
    | mk nvC pC =>
      cases pC with
      | mk vidsC ndsC =>
        rw [hChunks] at hEmit
        rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
        obtain ⟨envC, tsC, hLeC, hNoLutC, hEvC, hLuC, hLoC, hHiC, hNEC, hSumC, hShsC, hDataC⟩ :=
          emitRepeatHChunkH_sim h 0 nextVid nvC vidsC ndsC envCur tv hChunks
            hc hh hw hf (Nat.zero_le h) (by omega) hVidLt hCore hTvSh
        have hSumC' : tsC.foldl (fun acc t => acc + t.shape.getD 2 0) 0 = h * factor := by simpa using hSumC
        obtain ⟨y, hCatEv, hYSh, hYData⟩ :=
          evalConcat_ax2_4d hc (Nat.mul_pos hh hf) hw tsC (hNEC hh) hSumC' hShsC
        have hNdCat : evalNode onnxCoreQuantSem envC {
            name := baseName, op := .concat 2, inputs := vidsC.toArray,
            outputs := #[(nvC, { shape := #[1, c, h * factor, w], dtype := .fp16 })]
          } = some (Env.set envC nvC (liftFp16Tensor y)) :=
          evalSingleOutputNode_sem onnxCoreQuantSem envC _ (tsC.map liftFp16Tensor) nvC _ y rfl
            (by simpa using hLuC)
            (by simp [onnxCoreQuantSem, mkCoreSemantics, evalConcat_liftFp16Tensor hCatEv])
            (by simpa using hYSh)
        refine ⟨y, Env.set envC nvC (liftFp16Tensor y), rfl, hLeC, ?_, ?_, Env.set_eq _ _ _, hYSh, ?_, ?_, ?_⟩
        · intro nd0 hM a
          rcases List.mem_append.mp hM with hC | hS
          · exact hNoLutC nd0 hC a
          · rcases List.mem_singleton.mp hS with rfl; intro h; cases h
        · rw [evalNodes_append, hEvC]; simp only [Option.bind_some, evalNodes, hNdCat]
        · intro ci oy wi hCi hOy hWi h1 h2
          obtain ⟨t, loc, hLocLt, hCL, hDat⟩ := hDataC oy (by simpa using hOy)
          have hTMem := concatLookup_mem hCL
          obtain ⟨d, _, hTSh⟩ := hShsC t hTMem
          have hLocLt' : loc < d := by rw [hTSh] at hLocLt; exact hLocLt
          have hFltT : flatIndex t.shape [0, ci, loc, wi] < shapeProd t.shape := by
            rw [hTSh]; exact flatIndex_4d_lt' hCi hLocLt' hWi
          rw [hYData ci oy wi hCi hOy hWi t loc hCL h1 hFltT]
          have h2' : flatIndex [1, c, h, w] [0, ci, 0 + oy / factor, wi] < shapeProd tv.shape := by
            simpa using h2
          rw [hDat ci wi hCi hWi hFltT h2']
          congr 1; apply Fin.ext; dsimp only; simp
        · intro v hv
          rw [Env.set_ne _ _ _ v (by omega)]; exact hLoC v hv
        · intro v hv
          rw [Env.set_ne _ _ _ v (by omega)]; exact hHiC v (by omega)

private theorem emitRepeatW_sim
    {baseName : String} {inVid outVid nextVid nv1 c h w factor : Nat}
    {nds : List (IRNode CoreOp)}
    {envCur : Env CoreQuantScalar} {tv : TensorVal UInt16}
    (hEmit : emitRepeatW baseName inVid c h w factor nextVid = (nv1, outVid, nds))
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w) (hf : 0 < factor)
    (hVidLt : inVid < nextVid)
    (hCore : envCur inVid = some (liftFp16Tensor tv))
    (hTvSh : tv.shape = [1, c, h, w]) :
    ∃ (y : TensorVal UInt16) (envOut : Env CoreQuantScalar),
      nv1 = outVid + 1 ∧
      nextVid ≤ outVid ∧
      (∀ nd0 ∈ nds, ∀ a, nd0.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCur nds = some envOut ∧
      envOut outVid = some (liftFp16Tensor y) ∧
      y.shape = [1, c, h, w * factor] ∧
      (∀ ci hi ox, ci < c → hi < h → ox < w * factor →
        ∀ (h1 : flatIndex [1, c, h, w * factor] [0, ci, hi, ox] < shapeProd y.shape)
          (h2 : flatIndex [1, c, h, w] [0, ci, hi, ox / factor] < shapeProd tv.shape),
          y.data ⟨flatIndex [1, c, h, w * factor] [0, ci, hi, ox], h1⟩ =
            tv.data ⟨flatIndex [1, c, h, w] [0, ci, hi, ox / factor], h2⟩) ∧
      (∀ v, v < nextVid → envOut v = envCur v) ∧
      (∀ v, nv1 ≤ v → envOut v = envCur v) := by
  unfold emitRepeatW at hEmit
  cases hTr1 : emitChunkedTransposeHW s!"{baseName}_tr1" inVid c h w nextVid with
  | mk nvA pA =>
    cases pA with
    | mk vTr1 tr1Nds =>
      cases hRh : emitRepeatH s!"{baseName}_rh" vTr1 c w h factor nvA with
      | mk nvB pB =>
        cases pB with
        | mk vRep repNds =>
          cases hTr2 : emitChunkedTransposeHW baseName vRep c (w * factor) h nvB with
          | mk nvC pC =>
            cases pC with
            | mk vOut tr2Nds =>
              simp only [hTr1, hRh, hTr2] at hEmit
              rcases Prod.mk.inj hEmit with ⟨rfl, hE'⟩; rcases Prod.mk.inj hE' with ⟨rfl, rfl⟩
              obtain ⟨t1, hT1Ev, hT1Sh, hT1Data⟩ := evalTranspose_0132_4d_rsz hc hh hw tv hTvSh
              obtain ⟨envM1, hNvA, hTr1Ge, hNoLut1, hEv1, hLo1, hHi1⟩ :=
                emitChunkedTransposeHW_sim hTr1 hc hh hw hVidLt hCore hTvSh hT1Ev
              let env1 := Env.set envM1 vTr1 (liftFp16Tensor t1)
              obtain ⟨t2, env2, hNvB, hRepGe, hNoLut2, hEv2, hEnv2Rep, hT2Sh, hT2Data, hLo2, hHi2⟩ :=
                emitRepeatH_sim hRh hc hw hh hf (by omega) (Env.set_eq _ _ _) hT1Sh
              obtain ⟨y, hYEv, hYSh, hYData⟩ :=
                evalTranspose_0132_4d_rsz hc (Nat.mul_pos hw hf) hh t2 hT2Sh
              obtain ⟨envM3, hNvC, hTr2Ge, hNoLut3, hEv3, hLo3, hHi3⟩ :=
                emitChunkedTransposeHW_sim hTr2 hc (Nat.mul_pos hw hf) hh (by omega) hEnv2Rep hT2Sh hYEv
              let env3 := Env.set envM3 vOut (liftFp16Tensor y)
              refine ⟨y, env3, hNvC, by omega, ?_, ?_, Env.set_eq _ _ _, hYSh, ?_, ?_, ?_⟩
              · intro nd0 hM a
                rcases List.mem_append.mp hM with h12 | h3
                · rcases List.mem_append.mp h12 with h1 | h2
                  · exact hNoLut1 nd0 h1 a
                  · exact hNoLut2 nd0 h2 a
                · exact hNoLut3 nd0 h3 a
              · rw [evalNodes_append, evalNodes_append, hEv1, Option.bind_some, hEv2]; exact hEv3
              · intro ci hi ox hCi hHi hOx h1 h2
                have hIx : ox / factor < w := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
                have hLt2 : flatIndex [1, c, w * factor, h] [0, ci, ox, hi] < shapeProd t2.shape := by
                  rw [hT2Sh]; exact flatIndex_4d_lt' hCi hOx hHi
                have hLt1 : flatIndex [1, c, w, h] [0, ci, ox / factor, hi] < shapeProd t1.shape := by
                  rw [hT1Sh]; exact flatIndex_4d_lt' hCi hIx hHi
                rw [hYData ci hi ox hCi hHi hOx h1 hLt2,
                  hT2Data ci ox hi hCi hOx hHi hLt2 hLt1,
                  hT1Data ci (ox / factor) hi hCi hIx hHi hLt1 h2]
              · intro v hv
                dsimp only [env3]
                rw [Env.set_ne envM3 vOut _ v (by omega), hLo3 v (by omega), hLo2 v (by omega)]
                rw [Env.set_ne envM1 vTr1 _ v (by omega), hLo1 v hv]
              · intro v hv
                dsimp only [env3]
                rw [Env.set_ne envM3 vOut _ v (by omega), hHi3 v (by omega), hHi2 v (by omega)]
                rw [Env.set_ne envM1 vTr1 _ v (by omega), hHi1 v (by omega)]

private theorem emitResizeNearest_sim
    {baseName : String} {is3D : Bool} {c h w sy sx xVid nextVid nv1 finVid : Nat}
    {finSh : List Nat} {nds : List (IRNode CoreOp)}
    {envCur : Env CoreQuantScalar} {xTv : TensorVal UInt16}
    (hEmit : emitResizeNearest baseName is3D c h w sy sx xVid nextVid = (nv1, finVid, finSh, nds))
    (hc : 0 < c) (hh : 0 < h) (hw : 0 < w) (hsy : 0 < sy) (hsx : 0 < sx)
    (h3H : is3D = true → h = 1) (h3Sy : is3D = true → sy = 1)
    (hVidLt : xVid < nextVid)
    (hCore : envCur xVid = some (liftFp16Tensor xTv))
    (hXSh : xTv.shape = if is3D then [1, c, w] else [1, c, h, w]) :
    ∃ (envOut : Env CoreQuantScalar),
      let yTv := evalResizeNearestTensor is3D c h w sy sx xTv
      yTv.shape = finSh ∧
      (∀ sh, sh = finSh → (onnxShapeToDims? sh).isSome = true) ∧
      nextVid ≤ nv1 ∧
      finVid < nv1 ∧
      (∀ nd0 ∈ nds, ∀ a, nd0.op ≠ .lut a) ∧
      evalNodes onnxCoreQuantSem envCur nds = some envOut ∧
      envOut finVid = some (liftFp16Tensor yTv) ∧
      (∀ v, v < nextVid → envOut v = envCur v) ∧
      (∀ v, nv1 ≤ v → envOut v = envCur v) := by
  cases is3D with
  | true =>
    have hHEq := h3H rfl; subst hHEq
    have hSyEq := h3Sy rfl; subst hSyEq
    simp only [↓reduceIte] at hXSh
    unfold emitResizeNearest at hEmit
    simp only [↓reduceIte] at hEmit
    by_cases hSx1 : sx ≤ 1
    · have hSxEq : sx = 1 := by omega
      subst hSxEq
      simp only [hSx1, ↓reduceIte] at hEmit
      rcases Prod.mk.inj hEmit with ⟨rfl, hE1⟩
      rcases Prod.mk.inj hE1 with ⟨rfl, hE2⟩
      rcases Prod.mk.inj hE2 with ⟨rfl, rfl⟩
      have hYEq : evalResizeNearestTensor true c 1 w 1 1 xTv = xTv := by
        apply tensorVal_eq_of_shape_data
        · simp [evalResizeNearestTensor, hXSh]
        · intro i h1 h2
          have hiLt : i < c * w := by rw [hXSh] at h2; simpa [shapeProd] using h2
          have hCi : i / w < c := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
          have hOx : i % w < w := Nat.mod_lt i hw
          have hDecomp : (i / w) * (w * 1) + i % w = i := by
            rw [Nat.mul_one, Nat.mul_comm (i / w) w]; exact Nat.div_add_mod i w
          have h1' : (i / w) * (w * 1) + i % w <
              shapeProd (evalResizeNearestTensor true c 1 w 1 1 xTv).shape := by rwa [hDecomp]
          have h2' : (i / w) * w + (i % w) / 1 < shapeProd xTv.shape := by
            have hEq : (i / w) * w + (i % w) / 1 = i := by
              rw [Nat.div_one, Nat.mul_comm]; exact Nat.div_add_mod i w
            rwa [hEq]
          have hAt := evalResizeNearestTensor_3d_at hc hw Nat.zero_lt_one xTv hXSh hCi
            (by simpa using hOx) h1' h2'
          have hL : (evalResizeNearestTensor true c 1 w 1 1 xTv).data ⟨i, h1⟩ =
              (evalResizeNearestTensor true c 1 w 1 1 xTv).data ⟨(i / w) * (w * 1) + i % w, h1'⟩ := by
            congr 1; exact Fin.ext hDecomp.symm
          rw [hL, hAt]; congr 1; apply Fin.ext; dsimp only; rw [Nat.div_one, Nat.mul_comm]; exact Nat.div_add_mod i w
      refine ⟨envCur, ?_, ?_, Nat.le_refl _, hVidLt, (fun _ h => by cases h), rfl, ?_,
        (fun _ _ => rfl), (fun _ _ => rfl)⟩
      · rw [hYEq]; exact hXSh
      · intro sh hEq; subst hEq; unfold onnxShapeToDims? logicalToDims?; simp [hc, hw]
      · rw [hYEq]; exact hCore
    · simp only [hSx1, ↓reduceIte] at hEmit
      cases hRw : emitRepeatW s!"{baseName}_rw" nextVid c 1 w sx (nextVid + 1) with
      | mk nvW pW =>
        cases pW with
        | mk v4Out repNds =>
          rw [hRw] at hEmit
          rcases Prod.mk.inj hEmit with ⟨rfl, hE1⟩
          rcases Prod.mk.inj hE1 with ⟨rfl, hE2⟩
          rcases Prod.mk.inj hE2 with ⟨rfl, rfl⟩
          have hProdIn : shapeProd [1, c, 1, w] = shapeProd xTv.shape := by rw [hXSh]; simp [shapeProd]
          let x4 : TensorVal UInt16 := {
            shape := [1, c, 1, w]
            data := fun idx => xTv.data ⟨idx.val, hProdIn ▸ idx.isLt⟩
          }
          have hRIn : evalReshape #[1, c, 1, w] xTv = some x4 :=
            evalReshape_exact (outSh := [1, c, 1, w]) (by simp [hc, hw]) hProdIn
          have hNdIn := evalNode_reshape_step (nodeName := s!"{baseName}_in4d") (inVid := xVid)
            (outVid := nextVid) (outSh := [1, c, 1, w]) hCore hRIn rfl
          let env1 := Env.set envCur nextVid (liftFp16Tensor x4)
          obtain ⟨y4, env2, hNvW, hV4Ge, hNoLutW, hEvW, hEnv2W, hY4Sh, hY4Data, hLoW, hHiW⟩ :=
            emitRepeatW_sim hRw hc Nat.zero_lt_one hw hsx (Nat.lt_succ_self nextVid)
              (Env.set_eq envCur nextVid (liftFp16Tensor x4)) rfl
          have hProdOut : shapeProd [1, c, w * sx] = shapeProd y4.shape := by
            rw [hY4Sh]; simp [shapeProd]
          let y3 : TensorVal UInt16 := {
            shape := [1, c, w * sx]
            data := fun idx => y4.data ⟨idx.val, hProdOut ▸ idx.isLt⟩
          }
          have hROut : evalReshape #[1, c, w * sx] y4 = some y3 :=
            evalReshape_exact (outSh := [1, c, w * sx]) (by simp [hc, Nat.mul_pos hw hsx]) hProdOut
          have hNdOut := evalNode_reshape_step (nodeName := baseName) (inVid := v4Out)
            (outVid := nvW) (outSh := [1, c, w * sx]) hEnv2W hROut rfl
          have hY3Eq : y3 = evalResizeNearestTensor true c 1 w 1 sx xTv := by
            apply tensorVal_eq_of_shape_data
            · rfl
            · intro i h1 h2
              have hiLt : i < c * (w * sx) := by dsimp only [y3] at h1; simpa [shapeProd] using h1
              have hOutW : 0 < w * sx := Nat.mul_pos hw hsx
              have hCi : i / (w * sx) < c := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
              have hOx : i % (w * sx) < w * sx := Nat.mod_lt i hOutW
              have hIx : (i % (w * sx)) / sx < w := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm sx w])
              have hDecomp : (i / (w * sx)) * (w * sx) + i % (w * sx) = i := by
                rw [Nat.mul_comm (i / (w * sx)) (w * sx)]; exact Nat.div_add_mod i (w * sx)
              have hFl4 : flatIndex [1, c, 1, w * sx] [0, i / (w * sx), 0, i % (w * sx)] = i := by
                rw [flatIndex_4d_eq']; simpa using hDecomp
              have hFlIn : flatIndex [1, c, 1, w] [0, i / (w * sx), 0, (i % (w * sx)) / sx] =
                  (i / (w * sx)) * w + (i % (w * sx)) / sx := by
                rw [flatIndex_4d_eq']; simp
              have hLtY4 : flatIndex [1, c, 1, w * sx] [0, i / (w * sx), 0, i % (w * sx)] <
                  shapeProd y4.shape := by rw [hY4Sh]; exact flatIndex_4d_lt' hCi Nat.zero_lt_one hOx
              have hLtX4 : flatIndex [1, c, 1, w] [0, i / (w * sx), 0, (i % (w * sx)) / sx] <
                  shapeProd x4.shape := flatIndex_4d_lt' hCi Nat.zero_lt_one hIx
              have h2A : (i / (w * sx)) * (w * sx) + i % (w * sx) <
                  shapeProd (evalResizeNearestTensor true c 1 w 1 sx xTv).shape := by rwa [hDecomp]
              have h2B : (i / (w * sx)) * w + (i % (w * sx)) / sx < shapeProd xTv.shape := by
                rw [← hFlIn, ← hProdIn]; exact hLtX4
              dsimp only [y3]
              have hL1 : y4.data ⟨i, hProdOut ▸ h1⟩ =
                  y4.data ⟨flatIndex [1, c, 1, w * sx] [0, i / (w * sx), 0, i % (w * sx)], hLtY4⟩ := by
                congr 1; exact Fin.ext hFl4.symm
              rw [hL1, hY4Data (i / (w * sx)) 0 (i % (w * sx)) hCi Nat.zero_lt_one hOx hLtY4 hLtX4]
              dsimp only [x4]
              have hR1 : (evalResizeNearestTensor true c 1 w 1 sx xTv).data ⟨i, h2⟩ =
                  (evalResizeNearestTensor true c 1 w 1 sx xTv).data ⟨(i / (w * sx)) * (w * sx) + i % (w * sx), h2A⟩ := by
                congr 1; exact Fin.ext hDecomp.symm
              rw [hR1, evalResizeNearestTensor_3d_at hc hw hsx xTv hXSh hCi hOx h2A h2B]
              congr 1; exact Fin.ext hFlIn
          refine ⟨Env.set env2 nvW (liftFp16Tensor y3), rfl, ?_, by omega, Nat.lt_succ_self _, ?_, ?_, ?_, ?_, ?_⟩
          · intro sh hEq; subst hEq; unfold onnxShapeToDims? logicalToDims?; simp [hc, Nat.mul_pos hw hsx]
          · intro nd0 hM a
            rcases List.mem_cons.mp hM with rfl | hM'
            · intro h; cases h
            · rcases List.mem_append.mp hM' with hW | hS
              · exact hNoLutW nd0 hW a
              · rcases List.mem_singleton.mp hS with rfl; intro h; cases h
          · rw [List.cons_append]; dsimp only [evalNodes]; rw [hNdIn]; dsimp only
            rw [evalNodes_append, hEvW]; simp only [Option.bind_some, evalNodes, hNdOut]
          · rw [← hY3Eq]; exact Env.set_eq _ _ _
          · intro v hv
            rw [Env.set_ne _ _ _ v (by omega), hLoW v (by omega)]
            rw [Env.set_ne envCur nextVid (liftFp16Tensor x4) v (Nat.ne_of_lt hv)]
          · intro v hv
            rw [Env.set_ne _ _ _ v (by omega), hHiW v (by omega)]
            rw [Env.set_ne envCur nextVid (liftFp16Tensor x4) v (by omega)]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hXSh
    unfold emitResizeNearest at hEmit
    simp only [Bool.false_eq_true, ↓reduceIte] at hEmit
    -- Step 1: optional W-axis repeat
    have hStepW : ∃ (nv1 vW : Nat) (wNds : List (IRNode CoreOp)) (tW : TensorVal UInt16) (env1 : Env CoreQuantScalar),
        (if sx ≤ 1 then (nextVid, xVid, [])
         else emitRepeatW (if sy ≤ 1 then baseName else s!"{baseName}_rw") xVid c h w sx nextVid) = (nv1, vW, wNds) ∧
        nextVid ≤ nv1 ∧ vW < nv1 ∧
        (∀ nd0 ∈ wNds, ∀ a, nd0.op ≠ .lut a) ∧
        evalNodes onnxCoreQuantSem envCur wNds = some env1 ∧
        env1 vW = some (liftFp16Tensor tW) ∧
        tW.shape = [1, c, h, w * sx] ∧
        (∀ ci hi ox, ci < c → hi < h → ox < w * sx →
          ∀ (h1 : flatIndex [1, c, h, w * sx] [0, ci, hi, ox] < shapeProd tW.shape)
            (h2 : flatIndex [1, c, h, w] [0, ci, hi, ox / sx] < shapeProd xTv.shape),
            tW.data ⟨flatIndex [1, c, h, w * sx] [0, ci, hi, ox], h1⟩ =
              xTv.data ⟨flatIndex [1, c, h, w] [0, ci, hi, ox / sx], h2⟩) ∧
        (∀ v, v < nextVid → env1 v = envCur v) ∧
        (∀ v, nv1 ≤ v → env1 v = envCur v) := by
      by_cases hSx1 : sx ≤ 1
      · have hSxEq : sx = 1 := by omega
        subst hSxEq
        refine ⟨nextVid, xVid, [], xTv, envCur, by simp, Nat.le_refl _, hVidLt,
          (fun _ h => by cases h), rfl, hCore, by simpa using hXSh, ?_,
          (fun _ _ => rfl), (fun _ _ => rfl)⟩
        intro ci hi ox hCi hHi hOx h1 h2
        congr 1; apply Fin.ext; dsimp only; simp [flatIndex_4d_eq']
      · cases hRw : emitRepeatW (if sy ≤ 1 then baseName else s!"{baseName}_rw") xVid c h w sx nextVid with
        | mk nvA pA =>
          cases pA with
          | mk vA ndsA =>
            obtain ⟨tW, env1, hNvA, hVAGe, hNoLutW, hEvW, hEnv1W, hTWSh, hTWData, hLoW, hHiW⟩ :=
              emitRepeatW_sim hRw hc hh hw hsx hVidLt hCore hXSh
            exact ⟨nvA, vA, ndsA, tW, env1, by simp [hSx1], by omega, by omega,
              hNoLutW, hEvW, hEnv1W, hTWSh, hTWData, hLoW, hHiW⟩
    obtain ⟨nvA, vW, wNds, tW, env1, hWEq, hLeA, hVWLt, hNoLutW, hEvW, hEnv1W, hTWSh, hTWData, hLoW, hHiW⟩ := hStepW
    rw [hWEq] at hEmit; dsimp only at hEmit
    -- Step 2: optional H-axis repeat
    have hStepH : ∃ (y : TensorVal UInt16) (env2 : Env CoreQuantScalar),
        nvA ≤ nv1 ∧ finVid < nv1 ∧
        finSh = [1, c, h * sy, w * sx] ∧
        (∀ nd0 ∈ nds, ∀ a, nd0.op ≠ .lut a) ∧
        evalNodes onnxCoreQuantSem envCur nds = some env2 ∧
        env2 finVid = some (liftFp16Tensor y) ∧
        y.shape = [1, c, h * sy, w * sx] ∧
        (∀ ci oy ox, ci < c → oy < h * sy → ox < w * sx →
          ∀ (h1 : flatIndex [1, c, h * sy, w * sx] [0, ci, oy, ox] < shapeProd y.shape)
            (h2 : flatIndex [1, c, h, w] [0, ci, oy / sy, ox / sx] < shapeProd xTv.shape),
            y.data ⟨flatIndex [1, c, h * sy, w * sx] [0, ci, oy, ox], h1⟩ =
              xTv.data ⟨flatIndex [1, c, h, w] [0, ci, oy / sy, ox / sx], h2⟩) ∧
        (∀ v, v < nextVid → env2 v = envCur v) ∧
        (∀ v, nv1 ≤ v → env2 v = envCur v) := by
      by_cases hSy1 : sy ≤ 1
      · have hSyEq : sy = 1 := by omega
        subst hSyEq
        simp only [hSy1, ↓reduceIte] at hEmit
        rcases Prod.mk.inj hEmit with ⟨rfl, hE1⟩
        rcases Prod.mk.inj hE1 with ⟨rfl, hE2⟩
        rcases Prod.mk.inj hE2 with ⟨rfl, rfl⟩
        refine ⟨tW, env1, Nat.le_refl _, hVWLt, rfl, (by simpa using hNoLutW), (by simpa using hEvW),
          hEnv1W, by simpa using hTWSh, ?_, hLoW, hHiW⟩
        intro ci oy ox hCi hOy hOx h1 h2
        have hOy' : oy < h := by simpa using hOy
        have h1' : flatIndex [1, c, h, w * sx] [0, ci, oy, ox] < shapeProd tW.shape := by
          rw [hTWSh]; exact flatIndex_4d_lt' hCi hOy' hOx
        have h2' : flatIndex [1, c, h, w] [0, ci, oy, ox / sx] < shapeProd xTv.shape := by
          simpa using h2
        have hArg : (⟨flatIndex [1, c, h * 1, w * sx] [0, ci, oy, ox], h1⟩ : Fin (shapeProd tW.shape)) =
            ⟨flatIndex [1, c, h, w * sx] [0, ci, oy, ox], h1'⟩ := by
          apply Fin.ext; dsimp only; simp [flatIndex_4d_eq']
        rw [hArg, hTWData ci oy ox hCi hOy' hOx h1' h2']
        congr 1; apply Fin.ext; dsimp only; simp
      · simp only [hSy1, ↓reduceIte] at hEmit
        cases hRh : emitRepeatH baseName vW c h (w * sx) sy nvA with
        | mk nvB pB =>
          cases pB with
          | mk vOut hNds =>
            rw [hRh] at hEmit; dsimp only at hEmit
            rcases Prod.mk.inj hEmit with ⟨rfl, hE1⟩
            rcases Prod.mk.inj hE1 with ⟨rfl, hE2⟩
            rcases Prod.mk.inj hE2 with ⟨rfl, rfl⟩
            obtain ⟨y, env2, hNvB, hOutGe, hNoLutH, hEvH, hEnv2Out, hYSh, hYData, hLoH, hHiH⟩ :=
              emitRepeatH_sim hRh hc hh (Nat.mul_pos hw hsx) hsy hVWLt hEnv1W hTWSh
            refine ⟨y, env2, by omega, by omega, rfl, ?_, ?_, hEnv2Out, hYSh, ?_, ?_, ?_⟩
            · intro nd0 hM a
              rcases List.mem_append.mp hM with hW | hH
              · exact hNoLutW nd0 hW a
              · exact hNoLutH nd0 hH a
            · rw [evalNodes_append, hEvW]; exact hEvH
            · intro ci oy ox hCi hOy hOx h1 h2
              have hIy : oy / sy < h := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
              have hLtW : flatIndex [1, c, h, w * sx] [0, ci, oy / sy, ox] < shapeProd tW.shape := by
                rw [hTWSh]; exact flatIndex_4d_lt' hCi hIy hOx
              rw [hYData ci oy ox hCi hOy hOx h1 hLtW,
                hTWData ci (oy / sy) ox hCi hIy hOx hLtW h2]
            · intro v hv; rw [hLoH v (by omega), hLoW v hv]
            · intro v hv; rw [hHiH v hv, hHiW v (by omega)]
    obtain ⟨y, env2, hLeB, hFinLt, hFinSh, hNoLut, hEvNds, hEnvFin, hYSh, hYData, hLo, hHi⟩ := hStepH
    have hYEq : y = evalResizeNearestTensor false c h w sy sx xTv := by
      apply tensorVal_eq_of_shape_data
      · rw [hYSh]; rfl
      · intro i h1 h2
        have h1' : i < shapeProd [1, c, h * sy, w * sx] := by rwa [hYSh] at h1
        obtain ⟨ci, oy, ox, hCi, hOy, hOx, _, hFl⟩ :=
          unflatten_4d_coords' hc (Nat.mul_pos hh hsy) (Nat.mul_pos hw hsx) h1'
        have hLt1 : flatIndex [1, c, h * sy, w * sx] [0, ci, oy, ox] < shapeProd y.shape := by
          rwa [hFl]
        have hLt2 : flatIndex [1, c, h * sy, w * sx] [0, ci, oy, ox] <
            shapeProd (evalResizeNearestTensor false c h w sy sx xTv).shape := by rwa [hFl]
        have hIx : ox / sx < w := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hIy : oy / sy < h := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hLtIn : flatIndex [1, c, h, w] [0, ci, oy / sy, ox / sx] < shapeProd xTv.shape := by
          rw [hXSh]; exact flatIndex_4d_lt' hCi hIy hIx
        have hL : y.data ⟨i, h1⟩ = y.data ⟨flatIndex [1, c, h * sy, w * sx] [0, ci, oy, ox], hLt1⟩ := by
          congr 1; exact Fin.ext hFl.symm
        have hR : (evalResizeNearestTensor false c h w sy sx xTv).data ⟨i, h2⟩ =
            (evalResizeNearestTensor false c h w sy sx xTv).data
              ⟨flatIndex [1, c, h * sy, w * sx] [0, ci, oy, ox], hLt2⟩ := by
          congr 1; exact Fin.ext hFl.symm
        rw [hL, hR, hYData ci oy ox hCi hOy hOx hLt1 hLtIn,
          evalResizeNearestTensor_4d_at hc hh hw hsy hsx xTv hXSh hCi hOy hOx hLt2 hLtIn]
    refine ⟨env2, ?_, ?_, by omega, hFinLt, hNoLut, hEvNds, ?_, hLo, hHi⟩
    · rw [← hYEq, hYSh, hFinSh]
    · intro sh hEq; subst hEq; rw [hFinSh]
      unfold onnxShapeToDims? logicalToDims?; simp [hc, Nat.mul_pos hh hsy, Nat.mul_pos hw hsx]
    · rw [← hYEq]; exact hEnvFin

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
