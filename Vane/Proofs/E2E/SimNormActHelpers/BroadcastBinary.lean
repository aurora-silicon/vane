module

import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimTensorOpsHelpers.Const
public import Vane.Proofs.E2E.SimHelpers.Lowering
import Vane.Proofs.E2E.SimHelpers.EnvRel
import Vane.Proofs.E2E.SimNormActHelpers.ShapeSteps

public section

/-!
Binary broadcast helpers and binary step lemma (`Vane.Proofs.E2E.SimNormActHelpers.BroadcastBinary`).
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

-- ============================================================================
-- 4. Binary Broadcast Helpers (Softmax / LayerNormalization)
-- ============================================================================

theorem onnxBroadcastShapeAux_self :
    ∀ (xs ys : List Nat) (hLen : xs.length = ys.length),
      xs.all (· > 0) = true →
      (∀ i (hi : i < xs.length),
        ys[i]'(hLen ▸ hi) = xs[i] ∨ ys[i]'(hLen ▸ hi) = 1) →
      onnxBroadcastShapeAux xs ys = some xs
  | [], [], _, _, _ => rfl
  | x :: xs, y :: ys, hLen, hPos, hAt => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hPos
    have h0 := hAt 0 (Nat.zero_lt_succ _)
    dsimp only [List.getElem_cons_zero] at h0
    have hRec := onnxBroadcastShapeAux_self xs ys (by simpa using hLen) hPos.2
      (fun i hi => by simpa using hAt (i + 1) (Nat.succ_lt_succ hi))
    unfold onnxBroadcastShapeAux
    rcases h0 with hEq | hOne
    · rw [hEq]
      have hx0 : x ≠ 0 := by omega
      simp [hx0, hRec]
    · rw [hOne]
      have hx0 : x ≠ 0 := by omega
      by_cases hx1 : x = 1
      · subst hx1; simp [hRec]
      · simp [hx0, hx1, hRec]

private theorem replicate_add_list {α : Type} (a b : Nat) (x : α) :
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp
  | succ n ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih, List.cons_append]

private theorem onnxBroadcastShapeAux_prepend_ones :
    ∀ (pre xs ys : List Nat), pre.all (· > 0) = true →
      onnxBroadcastShapeAux xs ys = some xs →
      onnxBroadcastShapeAux (pre ++ xs) (List.replicate pre.length 1 ++ ys) = some (pre ++ xs)
  | [], xs, ys, _, h => by simpa using h
  | p :: pre, xs, ys, hPos, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hPos
    have hRec := onnxBroadcastShapeAux_prepend_ones pre xs ys hPos.2 h
    simp only [List.cons_append, List.length_cons, List.replicate_succ]
    unfold onnxBroadcastShapeAux
    have hp0 : p ≠ 0 := by omega
    by_cases hp1 : p = 1
    · subst hp1; simp [hRec]
    · simp [hp0, hp1, hRec]

theorem onnxBroadcastShape?_of_validLayerNormParam {xShape paramShape : List Nat} {ax : Nat}
    (hPos : xShape.all (· > 0) = true)
    (hValid : validOnnxLayerNormParamShape xShape paramShape ax = true) :
    onnxBroadcastShape? xShape paramShape = some xShape := by
  unfold validOnnxLayerNormParamShape at hValid
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hValid
  rcases hValid with ⟨hLen, hTail⟩ | ⟨⟨_, hFull⟩, _⟩
  · unfold onnxBroadcastShape? at hTail ⊢
    have hMaxTail : max (xShape.drop ax).length paramShape.length = (xShape.drop ax).length :=
      Nat.max_eq_left hLen
    have hSubTail : (xShape.drop ax).length - (xShape.drop ax).length = 0 := Nat.sub_self _
    simp only [hMaxTail, hSubTail, List.replicate_zero, List.nil_append] at hTail
    have hLeFull : paramShape.length ≤ xShape.length := by
      have : (xShape.drop ax).length ≤ xShape.length := by simp
      omega
    have hMaxFull : max xShape.length paramShape.length = xShape.length := Nat.max_eq_left hLeFull
    have hSubFull : xShape.length - xShape.length = 0 := Nat.sub_self _
    simp only [hMaxFull, hSubFull, List.replicate_zero, List.nil_append]
    have hTakePos : (xShape.take ax).all (· > 0) = true := by
      rw [List.all_eq_true]
      intro d hd
      exact List.all_eq_true.mp hPos d (List.mem_of_mem_take hd)
    have hLenSum : xShape.length - paramShape.length =
        (xShape.take ax).length + ((xShape.drop ax).length - paramShape.length) := by
      have hT := congrArg List.length (List.take_append_drop ax xShape)
      rw [List.length_append] at hT
      omega
    rw [hLenSum, replicate_add_list, List.append_assoc]
    have hRes := onnxBroadcastShapeAux_prepend_ones (xShape.take ax) (xShape.drop ax)
      (List.replicate ((xShape.drop ax).length - paramShape.length) 1 ++ paramShape) hTakePos hTail
    rwa [List.take_append_drop] at hRes
  · exact hFull

private theorem reduceKeepDims_foldl_len (l cur : List Nat) :
    (l.foldl (fun sh ax => if ax < sh.length then sh.set ax 1 else sh) cur).length = cur.length := by
  induction l generalizing cur with
  | nil => rfl
  | cons a tl ih =>
    dsimp only [List.foldl]
    rw [ih]
    split <;> simp

theorem onnxBroadcastShape?_reduceKeepDims {xShape : List Nat} {axes : Array Nat}
    (hPos : xShape.all (· > 0) = true) :
    onnxBroadcastShape? xShape (onnxReduceKeepDimsShape xShape axes) = some xShape := by
  have hFold : ∀ (l : List Nat) (cur : List Nat) (hL : cur.length = xShape.length),
      (∀ i (hi : i < xShape.length), cur[i]'(by omega) = xShape[i] ∨ cur[i]'(by omega) = 1) →
      ∀ i (hi : i < xShape.length),
        (l.foldl (fun sh ax => if ax < sh.length then sh.set ax 1 else sh) cur)[i]'(by
          rw [reduceKeepDims_foldl_len]; omega) = xShape[i] ∨
        (l.foldl (fun sh ax => if ax < sh.length then sh.set ax 1 else sh) cur)[i]'(by
          rw [reduceKeepDims_foldl_len]; omega) = 1 := by
    intro l
    induction l with
    | nil => intro cur hL hA; exact hA
    | cons a tl ih =>
      intro cur hL hA
      dsimp only [List.foldl]
      exact ih (if a < cur.length then cur.set a 1 else cur)
        (by split <;> simp [hL])
        (fun i hi => by
          by_cases hlt : a < cur.length
          · simp only [hlt, ↓reduceIte]
            by_cases hEq : a = i
            · subst hEq; right; simp [List.getElem_set_self]
            · rw [List.getElem_set_ne hEq]; exact hA i hi
          · simp only [hlt, ↓reduceIte]; exact hA i hi)
  have hRedEq : onnxReduceKeepDimsShape xShape axes =
      axes.toList.foldl (fun sh ax => if ax < sh.length then sh.set ax 1 else sh) xShape := by
    unfold onnxReduceKeepDimsShape; rw [Array.foldl_toList]
  have hRedLen : (onnxReduceKeepDimsShape xShape axes).length = xShape.length := by
    rw [hRedEq, reduceKeepDims_foldl_len]
  unfold onnxBroadcastShape?
  dsimp only
  rw [hRedLen, Nat.max_self, Nat.sub_self]
  simp only [List.replicate_zero, List.nil_append]
  apply onnxBroadcastShapeAux_self _ _ hRedLen.symm hPos
  intro i hi
  have hAt := hFold axes.toList xShape rfl (fun j _ => Or.inl rfl) i hi
  simpa [hRedEq] using hAt

theorem evalCoreBinaryVal_rhs_same_align {bop : ElemBinaryOp}
    {a p1 p2 : TensorVal UInt16} {outTy : TensorType}
    (hLen1 : max a.shape.length p1.shape.length = outTy.shape.toList.length)
    (hLen2 : max a.shape.length p2.shape.length = outTy.shape.toList.length)
    (hAlign : alignToLogical? p1.shape outTy.shape.toList = alignToLogical? p2.shape outTy.shape.toList)
    (hProd : shapeProd p1.shape = shapeProd p2.shape)
    (hData : ∀ i (hi1 : i < shapeProd p1.shape) (hi2 : i < shapeProd p2.shape),
      p1.data ⟨i, hi1⟩ = p2.data ⟨i, hi2⟩) :
    evalCoreBinaryVal bop a p1 outTy = evalCoreBinaryVal bop a p2 outTy := by
  unfold evalCoreBinaryVal
  dsimp only
  split
  · rfl
  · simp only [hLen1, hLen2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · rename_i outD hOut
      cases hAx : alignToLogical? a.shape outTy.shape.toList with
      | none => rfl
      | some dx =>
        rw [hAlign]
        cases hAz : alignToLogical? p2.shape outTy.shape.toList with
        | none => rfl
        | some dz =>
          dsimp only
          have hIff : (shapeProd a.shape = dx.c * (dx.h * dx.w) ∧
              shapeProd p1.shape = dz.c * (dz.h * dz.w) ∧ outD = bcastDims dx dz) ↔
              (shapeProd a.shape = dx.c * (dx.h * dx.w) ∧
              shapeProd p2.shape = dz.c * (dz.h * dz.w) ∧ outD = bcastDims dx dz) := by
            rw [hProd]
          by_cases hc : shapeProd a.shape = dx.c * (dx.h * dx.w) ∧
              shapeProd p2.shape = dz.c * (dz.h * dz.w) ∧ outD = bcastDims dx dz
          · have hc1 := hIff.mpr hc
            rw [dite_eq_left hc1, dite_eq_left hc]
            by_cases hb : BcastValid dx outD ∧ BcastValid dz outD
            · rw [dite_eq_left hb, dite_eq_left hb]
              have hTzEq : tensorValToTensorAligned dz p1 hc1.2.1 =
                  tensorValToTensorAligned dz p2 hc.2.1 := by
                funext ch r col
                dsimp only [tensorValToTensorAligned]
                exact hData _ _ _
              rw [hTzEq]
            · rw [dite_eq_right hb, dite_eq_right hb]
          · have hc1 : ¬(shapeProd a.shape = dx.c * (dx.h * dx.w) ∧
                shapeProd p1.shape = dz.c * (dz.h * dz.w) ∧ outD = bcastDims dx dz) :=
              fun h => hc (hIff.mp h)
            rw [dite_eq_right hc1, dite_eq_right hc]

theorem evalCoreBinaryVal_of_check {bop : ElemBinaryOp}
    (hBop : bop = .add ∨ bop = .sub ∨ bop = .mul)
    {opName : String} {xCore zCore : TensorVal UInt16} {outCoreSh : List Nat}
    (hCheck : checkCoreBinaryBroadcast opName xCore.shape zCore.shape outCoreSh = .ok ()) :
    ∃ yCore : TensorVal UInt16,
      evalCoreBinaryVal bop xCore zCore { shape := outCoreSh.toArray, dtype := .fp16 } = some [yCore] ∧
      yCore.shape = outCoreSh ∧
      ∀ idx, isF16NaN (yCore.data idx) = false := by
  unfold checkCoreBinaryBroadcast at hCheck
  cases hOut : logicalToDims? outCoreSh with
  | none => rw [hOut] at hCheck; cases hCheck
  | some outD =>
    rw [hOut] at hCheck
    cases hL : alignToLogical? xCore.shape outCoreSh with
    | none => rw [hL] at hCheck; cases hCheck
    | some lhsD =>
      rw [hL] at hCheck
      cases hR : alignToLogical? zCore.shape outCoreSh with
      | none => rw [hR] at hCheck; cases hCheck
      | some rhsD =>
        rw [hR] at hCheck
        obtain ⟨hCondF, _⟩ := except_ite_throw_ok hCheck
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, Bool.not_eq_false'] at hCondF
        rcases hCondF with ⟨hLenEq, hBcast⟩
        have hSupp : IsSupportedPeBin bop := by
          rcases hBop with rfl | rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
        have hNoDiv : bop = .div → (extractNeActOp? (.lut .inverse)).isSome = true := by
          intro h; rcases hBop with rfl | rfl | rfl <;> cases h
        exact evalCoreBinaryVal_pe_exists bop hSupp hNoDiv xCore zCore outCoreSh outD lhsD rhsD
          hOut hL hR hLenEq hBcast

/-- One-step simulation for `evalOnnxCoreBinaryTensor` when the RHS is a kept-dims reduced tensor
    (used in `Softmax` `x - maxVal`, `exp * invSum` and `LayerNormalization` `x - mean`,
    `diff * invStd`), covering 4D/3D/2D `[1, C]` and lifted 2D `[M, K]` (`M ≥ 2`). -/
theorem evalOnnxCoreBinaryTensor_step_reduced
    {opName nodeName : String} {bop : ElemBinaryOp}
    (hBop : bop = .add ∨ bop = .sub ∨ bop = .mul)
    {inShape coreSh redOnnxSh redCoreSh : List Nat}
    {lhsVid rhsVid outVid : ValueId}
    {envCur : Env CoreQuantScalar} {xOnnx rOnnx : TensorVal UInt16}
    (hBcast : onnxBroadcastShape? inShape redOnnxSh = some inShape)
    (hValIn : validateCoreLutShape opName inShape = .ok coreSh)
    (hRedCoreSh : redCoreSh = onnxShapeToCoreShape redOnnxSh)
    (hRedShapeCase : (logicalToDims? inShape).isSome → (logicalToDims? redOnnxSh).isSome)
    (hRed2DCase : ∀ m k, inShape = [m, k] → m ≥ 2 → redOnnxSh = [m, 1])
    (hCheck : checkCoreBinaryBroadcast opName coreSh redCoreSh coreSh = .ok ())
    (hXSh : xOnnx.shape = inShape)
    (hRSh : rOnnx.shape = redOnnxSh)
    (hEnvL : envCur lhsVid = some (liftFp16Tensor (liftOnnxToCoreTensorVal xOnnx)))
    (hEnvR : envCur rhsVid = some (liftFp16Tensor (liftOnnxToCoreTensorVal rOnnx))) :
    ∃ yOnnx : TensorVal UInt16,
      evalOnnxCoreBinaryTensor opName bop xOnnx rOnnx = .ok yOnnx ∧
      yOnnx.shape = inShape ∧
      (∀ idx, isF16NaN (yOnnx.data idx) = false) ∧
      let binNd : IRNode CoreOp := {
        name := nodeName
        op := .elemBinary bop
        inputs := #[lhsVid, rhsVid]
        outputs := #[(outVid, { shape := coreSh.toArray, dtype := .fp16 })]
      }
      evalNode onnxCoreQuantSem envCur binNd =
        some (Env.set envCur outVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
  have hMkBin : ∀ (xC rC yC : TensorVal UInt16),
      evalCoreBinaryVal bop xC rC { shape := coreSh.toArray, dtype := .fp16 } = some [yC] →
      yC.shape = coreSh →
      envCur lhsVid = some (liftFp16Tensor xC) →
      envCur rhsVid = some (liftFp16Tensor rC) →
      evalNode onnxCoreQuantSem envCur {
        name := nodeName
        op := .elemBinary bop
        inputs := #[lhsVid, rhsVid]
        outputs := #[(outVid, { shape := coreSh.toArray, dtype := .fp16 })]
      } = some (Env.set envCur outVid (liftFp16Tensor yC)) := by
    intro xC rC yC hEv hYCSh hEL hER
    exact evalSingleOutputNode_sem onnxCoreQuantSem envCur {
      name := nodeName
      op := .elemBinary bop
      inputs := #[lhsVid, rhsVid]
      outputs := #[(outVid, { shape := coreSh.toArray, dtype := .fp16 })]
    } [liftFp16Tensor xC, liftFp16Tensor rC] outVid { shape := coreSh.toArray, dtype := .fp16 } yC rfl
      (by simp [lookupAll, hEL, hER])
      (by simp [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
            coreFp16QuantEvalCompute, unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor,
            coreFp16EvalCompute, hEv])
      (by simpa using hYCSh)
  have hXCoreSh : (liftOnnxToCoreTensorVal xOnnx).shape = coreSh := by
    rw [liftOnnxToCoreTensorVal_shape, hXSh, validateCoreLutShape_coreShape hValIn]
  have hRCoreSh : (liftOnnxToCoreTensorVal rOnnx).shape = redCoreSh := by
    rw [liftOnnxToCoreTensorVal_shape, hRSh, hRedCoreSh]
  obtain ⟨yCore, hEvalCore, hYCoreSh, hYCoreNN⟩ :=
    evalCoreBinaryVal_of_check hBop (xCore := liftOnnxToCoreTensorVal xOnnx)
      (zCore := liftOnnxToCoreTensorVal rOnnx) (by rwa [hXCoreSh, hRCoreSh])
  have hNdOk := hMkBin _ _ yCore hEvalCore hYCoreSh hEnvL hEnvR
  unfold validateCoreLutShape at hValIn
  cases hLog : logicalToDims? inShape with
  | some d =>
    rw [hLog] at hValIn
    obtain ⟨⟨⟩, _, hPure⟩ := except_bind_ok hValIn
    cases hPure
    have hCoreEqIn := onnxShapeToCoreShape_eq_self_of_logicalToDims hLog
    have hLiftX : liftOnnxToCoreTensorVal xOnnx = xOnnx :=
      liftOnnxToCoreTensorVal_eq_self xOnnx (by rw [hXSh, hCoreEqIn])
    cases hLogR : logicalToDims? redOnnxSh with
    | none =>
      have := hRedShapeCase (by simp [hLog])
      simp [hLogR] at this
    | some dR =>
      have hCoreEqR := onnxShapeToCoreShape_eq_self_of_logicalToDims hLogR
      have hLiftR : liftOnnxToCoreTensorVal rOnnx = rOnnx :=
        liftOnnxToCoreTensorVal_eq_self rOnnx (by rw [hRSh, hCoreEqR])
      rw [hLiftX, hLiftR] at hEvalCore
      have hLiftY : liftOnnxToCoreTensorVal yCore = yCore :=
        liftOnnxToCoreTensorVal_eq_self yCore (by rw [hYCoreSh, hCoreEqIn])
      refine ⟨yCore, ?_, hYCoreSh, hYCoreNN, by rw [hLiftY]; exact hNdOk⟩
      unfold evalOnnxCoreBinaryTensor
      simp only [hXSh, hRSh, hBcast, hEvalCore, pure, Except.pure]
  | none =>
    rw [hLog] at hValIn
    match hSh : inShape with
    | [m, k] =>
      dsimp only at hValIn
      split at hValIn
      · rename_i hCond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
        cases hLog3 : logicalToDims? [1, m, k] with
        | none => rw [hLog3] at hValIn; cases hValIn
        | some d3 =>
          rw [hLog3] at hValIn
          obtain ⟨⟨⟩, _, hPure⟩ := except_bind_ok hValIn
          cases hPure
          have hRedEq : redOnnxSh = [m, 1] := hRed2DCase m k rfl hCond.1
          have hLiftX : liftOnnxToCoreTensorVal xOnnx = liftOnnxTensorVal2DTo3D xOnnx :=
            liftOnnxToCoreTensorVal_eq_2DTo3D hXSh hCond.1 hCond.2
          have hLiftR : liftOnnxToCoreTensorVal rOnnx = liftOnnxTensorVal2DTo3D rOnnx :=
            liftOnnxToCoreTensorVal_eq_2DTo3D (hRSh.trans hRedEq) hCond.1 (by omega)
          rw [hLiftX, hLiftR] at hEvalCore
          have hFail2D : evalCoreBinaryVal bop xOnnx rOnnx { shape := #[m, k], dtype := .fp16 } = none := by
            unfold evalCoreBinaryVal
            have hDtF : (DType.fp16 != DType.fp16) = false := rfl
            simp only [hDtF, Bool.false_eq_true, ↓reduceIte, List.toList_toArray]
            split
            · rfl
            · split
              · rfl
              · rename_i _ hOut; rw [hLog] at hOut; cases hOut
          have hProdY : shapeProd [m, k] = shapeProd yCore.shape := by
            rw [hYCoreSh]; simp [shapeProd]
          let yOnnx : TensorVal UInt16 := {
            shape := [m, k]
            data := fun idx => yCore.data ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt hProdY⟩
          }
          have hFallback : evalOnnxPeBinary2DFallback bop xOnnx rOnnx [m, k] = some yOnnx := by
            unfold evalOnnxPeBinary2DFallback
            simp only [hCond.1, hCond.2, decide_true, Bool.and_self, ↓reduceIte, hEvalCore,
              hYCoreSh, ↓reduceDIte, Option.some.injEq]
            apply tensorVal_ext_u16
            · rfl
            · intro i hi1 hi2; rfl
          have hLiftY : liftOnnxToCoreTensorVal yOnnx = yCore := by
            apply tensorVal_ext_u16
            · simp [liftOnnxToCoreTensorVal, onnxShapeToCoreShape, yOnnx, hCond.1, hCond.2, hYCoreSh]
            · intro i hi1 hi2
              simp [liftOnnxToCoreTensorVal, yOnnx]
          refine ⟨yOnnx, ?_, rfl, fun idx => hYCoreNN _, by rw [hLiftY]; exact hNdOk⟩
          unfold evalOnnxCoreBinaryTensor
          simp only [hXSh, hRSh, hBcast, hFail2D, hFallback, pure, Except.pure]
      · cases hValIn
    | [] | [_] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      dsimp only at hValIn; cases hValIn


end Vane.Proofs.E2E

