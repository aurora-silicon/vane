module

import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimExtendedBase
public import Vane.Proofs.E2E.SimExtendedRuntime.State
import Vane.Proofs.E2E.SimExtendedRuntime.ExpandHelpers
public import Vane.Proofs.E2E.SimExtendedRuntime.Gather
public import Vane.Proofs.E2E.SimExtendedRuntime.Conv2DPatchify
import Vane.Proofs.E2E.SimTensorOpsHelpers.Bridged
import Vane.Proofs.E2E.SimTensorOpsHelpers.Concat2D
import Vane.Proofs.E2E.SimTensorOpsHelpers.Const
import Vane.Proofs.E2E.SimExtendedHelpers.Expand
import Vane.Proofs.E2E.SimExtendedHelpers.MaterializeCoords
import Vane.Proofs.E2E.SimHelpers
import Vane.Proofs.E2E.SimNormActHelpers.BroadcastBinary
import Vane.Proofs.E2E.SimNormActHelpers.ShapeSteps

public section

/-!
# Extended ONNX New Runtime Op Simulation (`Vane.Proofs.E2E.SimExtendedRuntime`)

Proves 0-ULP simulation against `evalOnnxNodeExtended` for:
- `lowerErf_sim` (`Erf`, opset ≥ 9)
- `lowerPow_sim` (`Pow`, opset ≥ 7, static scalar exponents `2.0, 1.0, 0.5, -0.5, -1.0, 3.0`)
- `lowerExpandFp16_sim` (`Expand`, opset ≥ 8, runtime FP16 4D/3D/2D)
- `lowerGatherAct_sim` (activation `Gather`, opset ≥ 1, rank-5 symbolic collapse + 3D/4D/2D)
- `lowerConv2DPatchify_sim` (power-of-two patchify 2D `Conv`: `4×4 s=4`, `8×8 s=8`, `16×16 s=16`)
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
-- 2. `lowerErf_sim`
-- ============================================================================

theorem lowerErf_sim
    {opset : Int} {st : LowerState} {nv1 : Nat} {mp1 : OnnxLowerMap}
    {nds : List (IRNode CoreOp)} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Erf")
    (hStep : lowerErf opset st.nextVid st.mp nd = .ok (nv1, mp1, nds))
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st { st with nextVid := nv1, mp := mp1 } nd nds evalSt envCore := by
  obtain ⟨hFreshEval, hOutProps⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  unfold lowerErf at hStep
  obtain ⟨hOp9, h1⟩ := except_ite_prop_throw_any hStep
  obtain ⟨hIO, h2⟩ := except_ite_throw_any h1
  obtain ⟨hAt, h3⟩ := except_ite_throw_any h2
  have hOut1 : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hFreshEnv : onnxValEnvLookup evalSt.env nd.outputs[0]! = none :=
    (isNameBoundInState_false_parts (hOutProps nd.outputs[0]! (by rw [array_toList_singleton hOut1]; simp)).2).1
  unfold lowerUnshiftedLutOp at h3
  dsimp only at h3
  obtain ⟨⟨⟩, _, h5⟩ := except_bind_ok h3
  obtain ⟨p, hAct, h6⟩ := except_bind_ok h5
  rcases p with ⟨inVid, inShape⟩
  dsimp only at h6
  obtain ⟨coreSh, hValSh, h7⟩ := except_bind_ok h6
  obtain ⟨⟨⟩, hLutOk, h8⟩ := except_bind_ok h7
  cases h8
  have hLu := lookupActivation_ok hAct
  obtain ⟨_, tvIn, hOnnxIn, hCoreIn, hTvSh, hDimsFn⟩ := hRel.mpValid nd.inputs[0]! inVid inShape false hLu
  simp only [Bool.false_eq_true, ↓reduceIte] at hCoreIn
  obtain ⟨yOnnx, hEvLut, hYSh, hYNN, hNdOnnx, hNdCore⟩ :=
    evalOnnxCoreLutTensor_step (nodeName := if nd.name.isEmpty then nd.outputs[0]! else nd.name)
      (outVid := st.nextVid) hValSh hLutOk hTvSh hCoreIn
  have hEval : evalOnnxNodeExtended opset evalSt nd =
      .ok { evalSt with env := (nd.outputs[0]!, yOnnx) :: evalSt.env } := by
    unfold evalOnnxNodeExtended evalOnnxErf
    simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
      hFreshEval, hOp, hOp9, hIO, hAt, hOnnxIn, hEvLut]
  refine ⟨_, Env.set envCore st.nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx)),
    hEval, by simp only [evalNodes, hNdOnnx], ?_, fun hNN => ⟨by simp only [evalNodes, hNdCore], ?_⟩⟩
  · exact lowerStateRel_add_mp_act hRel hFreshEnv (Nat.le_succ _) (Nat.lt_succ_self _)
      hYSh (hDimsFn rfl) (Env.set_eq _ _ _)
      (fun v hv => Env.set_ne _ _ _ v (Nat.ne_of_lt hv))
      (fun v hv => by
        have hGt : st.nextVid < v := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hv
        rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hGt)]; exact hRel.freshCore v (Nat.le_of_lt hGt))
  · exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN hYNN


-- ============================================================================
-- 3. `lowerPow_sim`
-- ============================================================================

private theorem evalOnnxCoreBinaryTensor_same_shape_mul
    {opName nodeName : String} {inShape coreSh : List Nat}
    {lhsVid rhsVid outVid : ValueId}
    {envCur : Env CoreQuantScalar} {aOnnx bOnnx : TensorVal UInt16}
    (hVal : validateCoreLutShape opName inShape = .ok coreSh)
    (hASh : aOnnx.shape = inShape) (hBSh : bOnnx.shape = inShape)
    (hEnvL : envCur lhsVid = some (liftFp16Tensor (liftOnnxToCoreTensorVal aOnnx)))
    (hEnvR : envCur rhsVid = some (liftFp16Tensor (liftOnnxToCoreTensorVal bOnnx))) :
    ∃ yOnnx : TensorVal UInt16,
      evalOnnxCoreBinaryTensor opName .mul aOnnx bOnnx = .ok yOnnx ∧
      yOnnx.shape = inShape ∧
      (∀ idx, isF16NaN (yOnnx.data idx) = false) ∧
      let binNd : IRNode CoreOp := {
        name := nodeName, op := .elemBinary .mul, inputs := #[lhsVid, rhsVid],
        outputs := #[(outVid, { shape := coreSh.toArray, dtype := .fp16 })]
      }
      evalNode onnxCoreQuantSem envCur binNd =
        some (Env.set envCur outVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
  have hCoreShEq := validateCoreLutShape_coreShape hVal
  have hPos := validateCoreLutShape_all_pos hVal
  have hBcastSelf : ∀ s : List Nat, s.all (· > 0) = true → onnxBroadcastShape? s s = some s := by
    intro s hs
    have hAux : ∀ l : List Nat, l.all (· > 0) = true → onnxBroadcastShapeAux l l = some l := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons x r ih =>
        intro hl; simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
        unfold onnxBroadcastShapeAux
        have hx0 : (x == 0) = false := beq_false_of_ne (by omega)
        simp [hx0, ih hl.2]
    unfold onnxBroadcastShape?
    simp [hAux s hs]
  have hBc := hBcastSelf inShape hPos
  have hDimsSome := validateCoreLutShape_dimsSome hVal
  obtain ⟨d, hDOnnx⟩ := Option.isSome_iff_exists.mp hDimsSome
  have hCoreD : logicalToDims? coreSh = some d := by
    rw [hCoreShEq]; exact (onnxShapeToDims?_eq_logicalToDims?_core inShape).symm.trans hDOnnx
  have hAlignSelf : ∀ sh d0, logicalToDims? sh = some d0 → alignToLogical? sh sh = some d0 := by
    intro sh d0 hL
    have hP := logicalToDims?_all_pos hL
    unfold alignToLogical?
    simp only [hP, Bool.not_true, Nat.lt_irrefl, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      Nat.sub_self, List.replicate_zero, List.nil_append]
    unfold logicalToDims? at hL
    split at hL
    · split at hL
      · rename_i hP2; cases hL; simp [hP2]
      · cases hL
    · split at hL
      · rename_i hP2; cases hL; simp [hP2]
      · cases hL
    · split at hL
      · rename_i hP2; cases hL; simp [hP2]
      · cases hL
    · cases hL
  have hAlignC := hAlignSelf coreSh d hCoreD
  have hBcComp : bcastCompatible d d d = true := by
    unfold bcastCompatible; simp
  obtain ⟨yCore, hEvCore, hYCoreSh, hYCoreNN⟩ :=
    evalCoreBinaryVal_pe_exists .mul (Or.inr (Or.inr (Or.inl rfl))) (fun h => by cases h)
      (liftOnnxToCoreTensorVal aOnnx) (liftOnnxToCoreTensorVal bOnnx) coreSh d d d
      hCoreD (by rw [liftOnnxToCoreTensorVal_shape, hASh, ← hCoreShEq]; exact hAlignC)
      (by rw [liftOnnxToCoreTensorVal_shape, hBSh, ← hCoreShEq]; exact hAlignC)
      (by rw [liftOnnxToCoreTensorVal_shape, liftOnnxToCoreTensorVal_shape, hASh, hBSh, ← hCoreShEq, Nat.max_self])
      hBcComp
  have hNd : evalNode onnxCoreQuantSem envCur {
      name := nodeName, op := .elemBinary .mul, inputs := #[lhsVid, rhsVid],
      outputs := #[(outVid, { shape := coreSh.toArray, dtype := .fp16 })]
    } = some (Env.set envCur outVid (liftFp16Tensor yCore)) :=
    evalSingleOutputNode_sem onnxCoreQuantSem envCur _
      [liftFp16Tensor (liftOnnxToCoreTensorVal aOnnx), liftFp16Tensor (liftOnnxToCoreTensorVal bOnnx)]
      outVid _ yCore rfl (by simp [lookupAll, hEnvL, hEnvR])
      (by simp [onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute,
            unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor, coreFp16EvalCompute, hEvCore])
      (by simpa using hYCoreSh)
  cases hLog : logicalToDims? inShape with
  | some dIn =>
    have hDeq : dIn = d := Option.some.inj ((onnxShapeToDims?_of_logicalToDims? hLog).symm.trans hDOnnx)
    subst hDeq
    have hCoreEqIn : coreSh = inShape := by
      rw [hCoreShEq]; exact onnxShapeToCoreShape_of_logicalToDims? hLog
    have hLiftA : liftOnnxToCoreTensorVal aOnnx = aOnnx :=
      liftOnnxToCoreTensorVal_of_logicalToDims (hASh.symm ▸ hLog)
    have hLiftB : liftOnnxToCoreTensorVal bOnnx = bOnnx :=
      liftOnnxToCoreTensorVal_of_logicalToDims (hBSh.symm ▸ hLog)
    have hEvOnnx : evalOnnxCoreBinaryTensor opName .mul aOnnx bOnnx = .ok yCore := by
      unfold evalOnnxCoreBinaryTensor
      rw [hASh, hBSh, hBc]; dsimp only
      rw [hCoreEqIn, hLiftA, hLiftB] at hEvCore
      simp only [hEvCore]; rfl
    have hLiftY : liftOnnxToCoreTensorVal yCore = yCore :=
      liftOnnxToCoreTensorVal_of_logicalToDims (by rw [hYCoreSh, hCoreEqIn]; exact hLog)
    exact ⟨yCore, hEvOnnx, hYCoreSh.trans hCoreEqIn, hYCoreNN, by rw [hLiftY]; exact hNd⟩
  | none =>
    unfold onnxShapeToDims? onnxShapeToCoreShape at hDOnnx
    rw [hLog] at hDOnnx
    dsimp only at hDOnnx
    split at hDOnnx
    · rename_i m k
      split at hDOnnx
      · rename_i hC
        have hMk : m ≥ 2 ∧ k ≥ 1 := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hC; exact hC
        have hCore3 : coreSh = [1, m, k] := by
          rw [hCoreShEq]; simp [onnxShapeToCoreShape, hMk.1, Nat.ne_of_gt hMk.2]
        have hLiftA := liftOnnxToCoreTensorVal_eq_2DTo3D hASh hMk.1 hMk.2
        have hLiftB := liftOnnxToCoreTensorVal_eq_2DTo3D hBSh hMk.1 hMk.2
        obtain ⟨y2, hUnlift, hY2Sh, hY2Data⟩ := unliftOnnxTensorVal3DTo2D_some (hYCoreSh.trans hCore3)
        have hLiftY2 := liftOnnxToCoreTensorVal_unlift3DTo2D hMk.1 hMk.2 (hYCoreSh.trans hCore3) hUnlift
        have hCoreNone : evalCoreBinaryVal .mul aOnnx bOnnx { shape := [m, k].toArray } = none := by
          unfold evalCoreBinaryVal
          simp only [List.toList_toArray, hASh, hBSh,
            show (DType.fp16 != DType.fp16) = false from rfl,
            show (max [m, k].length [m, k].length != [m, k].length) = false from rfl,
            Bool.false_eq_true, ↓reduceIte]
          split
          · rfl
          · rename_i _ hEq; rw [hLog] at hEq; cases hEq
        have hEvOnnx : evalOnnxCoreBinaryTensor opName .mul aOnnx bOnnx = .ok y2 := by
          unfold evalOnnxCoreBinaryTensor
          rw [hASh, hBSh, hBc]; dsimp only
          rw [hCoreNone]; dsimp only
          unfold evalOnnxPeBinary2DFallback
          simp only [hMk.1, hMk.2, decide_true, Bool.and_self, ↓reduceIte]
          rw [hCore3, hLiftA, hLiftB] at hEvCore
          simp only [hEvCore]
          unfold unliftOnnxTensorVal3DTo2D at hUnlift
          simp only [hYCoreSh.trans hCore3, ↓reduceDIte, Option.some.injEq] at hUnlift
          simp only [hYCoreSh.trans hCore3, ↓reduceDIte, hUnlift]; rfl
        refine ⟨y2, hEvOnnx, hY2Sh, fun idx => ?_, by rw [hLiftY2]; exact hNd⟩
        have hLt3 : idx.val < shapeProd yCore.shape := by
          rw [hYCoreSh, hCore3]
          have h := idx.isLt
          simp only [hY2Sh, shapeProd, Nat.one_mul, Nat.mul_one] at h ⊢; exact h
        rw [hY2Data idx.val idx.isLt hLt3]
        exact hYCoreNN ⟨idx.val, hLt3⟩
      · rw [hLog] at hDOnnx; cases hDOnnx
    · rw [hLog] at hDOnnx; cases hDOnnx

theorem lowerPow_sim
    {opset : Int} {st st' : LowerState} {nds : List (IRNode CoreOp)} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Pow")
    (hStep : lowerPow opset st nd = .ok (st', nds))
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st st' nd nds evalSt envCore := by
  obtain ⟨hFreshEval, hOutProps⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  unfold lowerPow at hStep
  obtain ⟨hOp7, h1⟩ := except_ite_prop_throw_any hStep
  obtain ⟨hIO, h2⟩ := except_ite_throw_any h1
  obtain ⟨hAt, h3⟩ := except_ite_throw_any h2
  obtain ⟨pX, hXAct, h4⟩ := except_bind_ok h3
  rcases pX with ⟨xVid, xShape⟩
  dsimp only at h4
  have hOut1 : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hFreshEnv : onnxValEnvLookup evalSt.env nd.outputs[0]! = none :=
    (isNameBoundInState_false_parts (hOutProps nd.outputs[0]! (by rw [array_toList_singleton hOut1]; simp)).2).1
  cases hExp : lookupStaticFp16TensorVal? st nd.inputs[1]! with
  | none => simp [hExp] at h4
  | some expTv =>
    simp only [hExp] at h4
    have hOnnxExp := hRel.lookupStaticFp16TensorVal_eq hExp
    have hLuX := lookupActivation_ok hXAct
    obtain ⟨hXLt, tvX, hOnnxX, hCoreX, hTvXSh, hDimsXFn⟩ := hRel.mpValid nd.inputs[0]! xVid xShape false hLuX
    simp only [Bool.false_eq_true, ↓reduceIte] at hCoreX
    by_cases hProd1 : shapeProd expTv.shape = 1
    · simp only [hProd1, ↓reduceDIte] at h4
      obtain ⟨hBc, h5⟩ := except_ite_throw_any h4
      let expWord := expTv.data ⟨0, by rw [hProd1]; exact Nat.zero_lt_one⟩
      have hEvalBase : evalOnnxNodeExtended opset evalSt nd =
          ((if expWord == 0x4000 then evalOnnxCoreUnaryTensor "Pow" .square tvX
            else if expWord == 0x3c00 then pure tvX
            else if expWord == 0x3800 then evalOnnxCoreLutTensor "Pow" (.lut .sqrt) tvX
            else if expWord == 0xb800 then evalOnnxCoreLutTensor "Pow" (.lut (.rsqrt 0.0)) tvX
            else if expWord == 0xbc00 then evalOnnxCoreLutTensor "Pow" (.lut .inverse) tvX
            else if expWord == 0x4200 then
              evalOnnxCoreUnaryTensor "Pow" .square tvX >>= fun sq => evalOnnxCoreBinaryTensor "Pow" .mul sq tvX
            else throw s!"evalOnnxNode: Pow unsupported FP16 exponent word {expWord}") >>= fun z =>
            pure { evalSt with env := (nd.outputs[0]!, z) :: evalSt.env }) := by
        unfold evalOnnxNodeExtended evalOnnxPow
        simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
          hFreshEval, hOp, hOp7, hIO, hAt, hOnnxX, hOnnxExp, hProd1, ↓reduceDIte, hTvXSh, hBc, expWord]
        split <;> try rfl
        split <;> try rfl
        split <;> try rfl
        split <;> try rfl
        split <;> try rfl
        split
        · cases evalOnnxCoreUnaryTensor "Pow" .square tvX <;> rfl
        · rfl
      have hEvalWrap : ∀ (z : TensorVal UInt16),
          (if expWord == 0x4000 then evalOnnxCoreUnaryTensor "Pow" .square tvX
           else if expWord == 0x3c00 then pure tvX
           else if expWord == 0x3800 then evalOnnxCoreLutTensor "Pow" (.lut .sqrt) tvX
           else if expWord == 0xb800 then evalOnnxCoreLutTensor "Pow" (.lut (.rsqrt 0.0)) tvX
           else if expWord == 0xbc00 then evalOnnxCoreLutTensor "Pow" (.lut .inverse) tvX
           else if expWord == 0x4200 then
             evalOnnxCoreUnaryTensor "Pow" .square tvX >>= fun sq => evalOnnxCoreBinaryTensor "Pow" .mul sq tvX
           else throw s!"evalOnnxNode: Pow unsupported FP16 exponent word {expWord}") = .ok z →
          evalOnnxNodeExtended opset evalSt nd = .ok { evalSt with env := (nd.outputs[0]!, z) :: evalSt.env } := by
        intro z hZ; rw [hEvalBase, hZ]; rfl
      -- Case 1: expWord == 0x3c00 (1.0)
      by_cases h10 : (expWord == 0x3c00) = true
      · simp only [expWord, h10, ↓reduceIte] at h5; cases h5
        have hNe40 : (expWord == 0x4000) = false := by rw [beq_iff_eq.mp h10]; decide
        have hEval := hEvalWrap tvX (by simp [hNe40, h10]; rfl)
        refine ⟨_, envCore, hEval, rfl, ?_, fun hNN => ⟨rfl, ?_⟩⟩
        · exact lowerStateRel_add_mp_act hRel hFreshEnv (Nat.le_refl _) hXLt hTvXSh (hDimsXFn rfl)
            hCoreX (fun _ _ => rfl) hRel.freshCore
        · obtain ⟨tv0, hO0, hNN0⟩ := hNN.1 nd.inputs[0]! xVid xShape hLuX
          have hEq : tv0 = tvX := Option.some.inj (hO0.symm.trans hOnnxX)
          subst hEq
          exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN hNN0
      · have h10F : (expWord == 0x3c00) = false := Bool.eq_false_iff.mpr h10
        simp only [expWord, h10F, Bool.false_eq_true, ↓reduceIte] at h5
        obtain ⟨coreSh, hValSh, h6⟩ := except_bind_ok h5
        -- Case 2: expWord == 0x4000 (2.0)
        by_cases h20 : (expWord == 0x4000) = true
        · simp only [expWord, h20, ↓reduceIte] at h6; cases h6
          obtain ⟨z, hEvSq, hZSh, hNdSq⟩ :=
            evalOnnxCoreUnaryTensor_step (nodeName := if nd.name.isEmpty then nd.outputs[0]! else nd.name)
              (outVid := st.nextVid) (uop := .square) (by rfl : coreUnaryToDagOp? .square = some _) hValSh hTvXSh hCoreX
          have hEval := hEvalWrap z (by simp [h20, hEvSq])
          have hNoLut : ∀ n ∈ [({ name := if nd.name.isEmpty then nd.outputs[0]! else nd.name,
                                  op := .elemUnary .square, inputs := #[xVid],
                                  outputs := #[(st.nextVid, { shape := coreSh.toArray, dtype := .fp16 })] } : IRNode CoreOp)],
              ∀ a, n.op ≠ .lut a := fun n hm a => by rcases List.mem_singleton.mp hm with rfl; intro h; cases h
          refine ⟨_, Env.set envCore st.nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal z)),
            hEval, by simp only [evalNodes, hNdSq], ?_, fun hNN => ⟨?_, ?_⟩⟩
          · exact lowerStateRel_add_mp_act hRel hFreshEnv (Nat.le_succ _) (Nat.lt_succ_self _)
              hZSh (hDimsXFn rfl) (Env.set_eq _ _ _)
              (fun v hv => Env.set_ne _ _ _ v (Nat.ne_of_lt hv))
              (fun v hv => by
                have hGt : st.nextVid < v := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hv
                rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hGt)]; exact hRel.freshCore v (Nat.le_of_lt hGt))
          · rw [evalNodes_onnx_eq_core_of_no_lut envCore _ hNoLut]; simp only [evalNodes, hNdSq]
          · exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN (evalOnnxCoreUnaryTensor_nonNaN (dagOp := .peSquare) rfl trivial hEvSq)
        · have h20F : (expWord == 0x4000) = false := Bool.eq_false_iff.mpr h20
          simp only [expWord, h20F, Bool.false_eq_true, ↓reduceIte] at h6
          -- Case 3: expWord == 0x3800 (0.5 -> sqrt)
          by_cases h05 : (expWord == 0x3800) = true
          · simp only [expWord, h05, ↓reduceIte] at h6
            obtain ⟨⟨⟩, hLutOk, h7⟩ := except_bind_ok h6; cases h7
            obtain ⟨z, hEvL, hZSh, hZNN, hNdOnnx, hNdCore⟩ :=
              evalOnnxCoreLutTensor_step (nodeName := if nd.name.isEmpty then nd.outputs[0]! else nd.name)
                (outVid := st.nextVid) hValSh hLutOk hTvXSh hCoreX
            have hEval := hEvalWrap z (by simp [h20F, h10F, h05, hEvL])
            refine ⟨_, Env.set envCore st.nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal z)),
              hEval, by simp only [evalNodes, hNdOnnx], ?_, fun hNN => ⟨by simp only [evalNodes, hNdCore], ?_⟩⟩
            · exact lowerStateRel_add_mp_act hRel hFreshEnv (Nat.le_succ _) (Nat.lt_succ_self _)
                hZSh (hDimsXFn rfl) (Env.set_eq _ _ _)
                (fun v hv => Env.set_ne _ _ _ v (Nat.ne_of_lt hv))
                (fun v hv => by
                  have hGt : st.nextVid < v := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hv
                  rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hGt)]; exact hRel.freshCore v (Nat.le_of_lt hGt))
            · exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN hZNN
          · have h05F : (expWord == 0x3800) = false := Bool.eq_false_iff.mpr h05
            simp only [expWord, h05F, Bool.false_eq_true, ↓reduceIte] at h6
            -- Case 4: expWord == 0xb800 (-0.5 -> rsqrt)
            by_cases hm05 : (expWord == 0xb800) = true
            · simp only [expWord, hm05, ↓reduceIte] at h6
              obtain ⟨⟨⟩, hLutOk, h7⟩ := except_bind_ok h6; cases h7
              obtain ⟨z, hEvL, hZSh, hZNN, hNdOnnx, hNdCore⟩ :=
                evalOnnxCoreLutTensor_step (nodeName := if nd.name.isEmpty then nd.outputs[0]! else nd.name)
                  (outVid := st.nextVid) hValSh hLutOk hTvXSh hCoreX
              have hEval := hEvalWrap z (by simp [h20F, h10F, h05F, hm05, hEvL])
              refine ⟨_, Env.set envCore st.nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal z)),
                hEval, by simp only [evalNodes, hNdOnnx], ?_, fun hNN => ⟨by simp only [evalNodes, hNdCore], ?_⟩⟩
              · exact lowerStateRel_add_mp_act hRel hFreshEnv (Nat.le_succ _) (Nat.lt_succ_self _)
                  hZSh (hDimsXFn rfl) (Env.set_eq _ _ _)
                  (fun v hv => Env.set_ne _ _ _ v (Nat.ne_of_lt hv))
                  (fun v hv => by
                    have hGt : st.nextVid < v := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hv
                    rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hGt)]; exact hRel.freshCore v (Nat.le_of_lt hGt))
              · exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN hZNN
            · have hm05F : (expWord == 0xb800) = false := Bool.eq_false_iff.mpr hm05
              simp only [expWord, hm05F, Bool.false_eq_true, ↓reduceIte] at h6
              -- Case 5: expWord == 0xbc00 (-1.0 -> inverse)
              by_cases hm10 : (expWord == 0xbc00) = true
              · simp only [expWord, hm10, ↓reduceIte] at h6
                obtain ⟨⟨⟩, hLutOk, h7⟩ := except_bind_ok h6; cases h7
                obtain ⟨z, hEvL, hZSh, hZNN, hNdOnnx, hNdCore⟩ :=
                  evalOnnxCoreLutTensor_step (nodeName := if nd.name.isEmpty then nd.outputs[0]! else nd.name)
                    (outVid := st.nextVid) hValSh hLutOk hTvXSh hCoreX
                have hEval := hEvalWrap z (by simp [h20F, h10F, h05F, hm05F, hm10, hEvL])
                refine ⟨_, Env.set envCore st.nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal z)),
                  hEval, by simp only [evalNodes, hNdOnnx], ?_, fun hNN => ⟨by simp only [evalNodes, hNdCore], ?_⟩⟩
                · exact lowerStateRel_add_mp_act hRel hFreshEnv (Nat.le_succ _) (Nat.lt_succ_self _)
                    hZSh (hDimsXFn rfl) (Env.set_eq _ _ _)
                    (fun v hv => Env.set_ne _ _ _ v (Nat.ne_of_lt hv))
                    (fun v hv => by
                      have hGt : st.nextVid < v := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hv
                      rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hGt)]; exact hRel.freshCore v (Nat.le_of_lt hGt))
                · exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN hZNN
              · have hm10F : (expWord == 0xbc00) = false := Bool.eq_false_iff.mpr hm10
                simp only [expWord, hm10F, Bool.false_eq_true, ↓reduceIte] at h6
                -- Case 6: expWord == 0x4200 (3.0 -> square + mul)
                by_cases h30 : (expWord == 0x4200) = true
                · simp only [expWord, h30, ↓reduceIte] at h6; cases h6
                  let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
                  obtain ⟨sq, hEvSq, hSqSh, hNdSq⟩ :=
                    evalOnnxCoreUnaryTensor_step (nodeName := s!"{baseName}_sq")
                      (outVid := st.nextVid) (uop := .square) (by rfl : coreUnaryToDagOp? .square = some _) hValSh hTvXSh hCoreX
                  let env1 := Env.set envCore st.nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal sq))
                  have hCoreX1 : env1 xVid = some (liftFp16Tensor (liftOnnxToCoreTensorVal tvX)) := by
                    dsimp only [env1]; rw [Env.set_ne _ _ _ xVid (Nat.ne_of_lt hXLt)]; exact hCoreX
                  obtain ⟨z, hEvMul, hZSh, hZNN, hNdMul⟩ :=
                    evalOnnxCoreBinaryTensor_same_shape_mul (opName := "Pow") (nodeName := baseName)
                      (outVid := st.nextVid + 1) hValSh hSqSh hTvXSh (Env.set_eq _ _ _) hCoreX1
                  have hEval := hEvalWrap z (by simp [h20F, h10F, h05F, hm05F, hm10F, h30, hEvSq, hEvMul, bind, Except.bind])
                  have hNoLut : ∀ n ∈ [
                      ({ name := s!"{baseName}_sq", op := .elemUnary .square, inputs := #[xVid],
                         outputs := #[(st.nextVid, { shape := coreSh.toArray, dtype := .fp16 })] } : IRNode CoreOp),
                      ({ name := baseName, op := .elemBinary .mul, inputs := #[st.nextVid, xVid],
                         outputs := #[(st.nextVid + 1, { shape := coreSh.toArray, dtype := .fp16 })] } : IRNode CoreOp)],
                      ∀ a, n.op ≠ .lut a := by
                    intro n hm a; rcases List.mem_cons.mp hm with rfl | hm'
                    · intro h; cases h
                    · rcases List.mem_singleton.mp hm' with rfl; intro h; cases h
                  have hEvBoth : evalNodes onnxCoreQuantSem envCore [
                      ({ name := s!"{baseName}_sq", op := .elemUnary .square, inputs := #[xVid],
                         outputs := #[(st.nextVid, { shape := coreSh.toArray, dtype := .fp16 })] } : IRNode CoreOp),
                      ({ name := baseName, op := .elemBinary .mul, inputs := #[st.nextVid, xVid],
                         outputs := #[(st.nextVid + 1, { shape := coreSh.toArray, dtype := .fp16 })] } : IRNode CoreOp)] =
                      some (Env.set env1 (st.nextVid + 1) (liftFp16Tensor (liftOnnxToCoreTensorVal z))) := by
                    dsimp only [env1] at hNdMul ⊢
                    simp only [evalNodes, hNdSq, hNdMul]
                  refine ⟨_, Env.set env1 (st.nextVid + 1) (liftFp16Tensor (liftOnnxToCoreTensorVal z)),
                    hEval, hEvBoth, ?_, fun hNN => ⟨?_, ?_⟩⟩
                  · exact lowerStateRel_add_mp_act hRel hFreshEnv (by omega) (Nat.lt_succ_self _)
                      hZSh (hDimsXFn rfl) (Env.set_eq _ _ _)
                      (fun v hv => by
                        dsimp only [env1]
                        rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (Nat.lt_trans hv (Nat.lt_succ_self _))),
                            Env.set_ne _ _ _ v (Nat.ne_of_lt hv)])
                      (fun v hv => by
                        dsimp only [env1]
                        have hGt1 : st.nextVid + 1 < v := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hv
                        have hGt0 : st.nextVid < v := Nat.lt_trans (Nat.lt_succ_self _) hGt1
                        rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hGt1), Env.set_ne _ _ _ v (Nat.ne_of_gt hGt0)]
                        exact hRel.freshCore v (Nat.le_of_lt hGt0))
                  · rw [evalNodes_onnx_eq_core_of_no_lut envCore _ hNoLut]; exact hEvBoth
                  · exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN hZNN
                · have h30F : (expWord == 0x4200) = false := Bool.eq_false_iff.mpr h30
                  simp only [expWord, h30F, Bool.false_eq_true, ↓reduceIte] at h6; cases h6
    · simp only [hProd1, ↓reduceDIte] at h4; cases h4


theorem lowerExpandFp16_sim
    {opset : Int} {st st' : LowerState} {nds : List (IRNode CoreOp)} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hNotI64 : (nd.inputs.size >= 1 && (onnxInt64EnvLookup st.int64Inits nd.inputs[0]!).isSome) = false)
    (hOp : nd.opType = "Expand")
    (hStep : lowerExpandFp16 opset st nd = .ok (st', nds))
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st st' nd nds evalSt envCore := by
  obtain ⟨hFreshEval, hOutProps⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  unfold lowerExpandFp16 at hStep
  obtain ⟨hOp8, h1⟩ := except_ite_prop_throw_any hStep
  obtain ⟨hIO, h2⟩ := except_ite_throw_any h1
  obtain ⟨hAt, h3⟩ := except_ite_throw_any h2
  obtain ⟨⟨inVid, inShape⟩, hAct, h4⟩ := except_bind_ok h3
  have hOut1 : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hIn1 : nd.inputs.size ≥ 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; omega
  have hFreshEnv : onnxValEnvLookup evalSt.env nd.outputs[0]! = none :=
    (isNameBoundInState_false_parts (hOutProps nd.outputs[0]! (by rw [array_toList_singleton hOut1]; simp)).2).1
  have hNotI640 : onnxInt64EnvLookup evalSt.int64Inits nd.inputs[0]! = none := by
    rw [← hRel.int64InitsEq]
    simp only [hIn1, decide_true, Bool.true_and, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hNotI64
    exact hNotI64
  cases hShSp : onnxInt64EnvLookup st.int64Inits nd.inputs[1]! with
  | none => simp [hShSp] at h4
  | some shapeSpec =>
    simp only [hShSp] at h4
    obtain ⟨h1D, h5⟩ := except_ite_throw_any h4
    cases hTgt : parseStaticInitDims shapeSpec.values.toList with
    | error _ => simp [hTgt, bind, Except.bind] at h5
    | ok targetShape =>
      simp only [hTgt] at h5
      obtain ⟨_, hEqT, h5⟩ := except_bind_ok h5; cases hEqT
      cases hBc : onnxBroadcastShape? inShape targetShape with
      | none => simp [hBc] at h5
      | some outShape =>
        simp only [hBc] at h5
        obtain ⟨hOutDimsNone, h6⟩ := except_ite_throw_any h5
        have hOutDimsSome : (onnxShapeToDims? outShape).isSome = true := by
          cases hX : onnxShapeToDims? outShape <;> simp [hX] at hOutDimsNone ⊢
        have hOutPos := onnxShapeToDims?_all_pos (Option.isSome_iff_exists.mp hOutDimsSome).choose_spec
        have hOutNe : outShape.isEmpty = false := by
          obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hOutDimsSome
          cases outShape with
          | nil => unfold onnxShapeToDims? onnxShapeToCoreShape logicalToDims? at hd; cases hd
          | cons _ _ => rfl
        have hLu := lookupActivation_ok hAct
        obtain ⟨hInLt, tvIn, hOnnxIn, hCoreIn, hTvSh, hInDimsFn⟩ := hRel.mpValid nd.inputs[0]! inVid inShape false hLu
        simp only [Bool.false_eq_true, ↓reduceIte] at hCoreIn
        have hInPos : inShape.all (· > 0) = true :=
          onnxShapeToDims?_all_pos (Option.isSome_iff_exists.mp (hInDimsFn rfl)).choose_spec
        have hNInPos : 0 < shapeProd tvIn.shape := by
          rw [hTvSh]; exact shapeProd_pos_of_all_pos inShape hInPos
        have hShSpE : onnxInt64EnvLookup evalSt.int64Inits nd.inputs[1]! = some shapeSpec := by
          rw [← hRel.int64InitsEq]; exact hShSp
        let ySpec : TensorVal UInt16 := {
          shape := outShape
          data := fun outIdx =>
            let outCoords := unflatten outShape outIdx.val
            let inCoords := broadcastInCoords tvIn.shape outShape.length outCoords
            let fIdx := flatIndex tvIn.shape inCoords
            if hlt : fIdx < shapeProd tvIn.shape then tvIn.data ⟨fIdx, hlt⟩ else tvIn.data ⟨0, hNInPos⟩
        }
        have hEvalSpec : evalOnnxNodeExtended opset evalSt nd =
            .ok { evalSt with env := (nd.outputs[0]!, ySpec) :: evalSt.env } := by
          have hNInPos' : 0 < shapeProd inShape := hTvSh ▸ hNInPos
          unfold evalOnnxNodeExtended evalOnnxExpand
          simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
            hFreshEval, hOp, hOp8, hIO, hAt, hShSpE, h1D, hNotI640, hOnnxIn, hTgt, hTvSh, hBc,
            hOutNe, hNInPos', ↓reduceDIte]
          apply congrArg (fun tv => (Except.ok { evalSt with env := (nd.outputs[0]!, tv) :: evalSt.env } : Except String OnnxEvalState))
          dsimp only [ySpec]
          apply tensorVal_ext_u16
          · rfl
          · intro i hi1 hi2
            simp only [hTvSh]
        have hYSpecNN : (∀ idx, isF16NaN (tvIn.data idx) = false) → ∀ idx, isF16NaN (ySpec.data idx) = false := by
          intro hInNN idx; dsimp only [ySpec]; split <;> exact hInNN _
        -- Case 1: outShape == inShape (identity alias, 0 nodes)
        by_cases hSame : (outShape == inShape) = true
        · simp only [hSame, ↓reduceIte] at h6; cases h6
          have hEqSh : outShape = inShape := beq_iff_eq.mp hSame
          have hYEqIn : ySpec = tvIn := by
            apply tensorVal_ext_u16 (hEqSh.trans hTvSh.symm)
            intro i h1' h2'
            dsimp only [ySpec]
            have h1'' : i < shapeProd tvIn.shape := by rw [hTvSh, ← hEqSh]; exact h1'
            have hBcId : broadcastInCoords tvIn.shape outShape.length (unflatten outShape i) =
                unflatten tvIn.shape i := by
              rw [hEqSh, ← hTvSh]; exact broadcastInCoords_self tvIn.shape (hTvSh.symm ▸ hInPos) i h1''
            rw [hBcId, flatIndex_unflatten_id tvIn.shape (hTvSh.symm ▸ hInPos) i h1'']
            simp only [h1'', ↓reduceDIte]
          rw [hYEqIn] at hEvalSpec
          refine ⟨_, envCore, hEvalSpec, rfl, ?_, fun hNN => ⟨rfl, ?_⟩⟩
          · exact lowerStateRel_add_mp_act hRel hFreshEnv (Nat.le_refl _) hInLt
              (hTvSh.trans hEqSh.symm) hOutDimsSome hCoreIn (fun _ _ => rfl) hRel.freshCore
          · obtain ⟨tv0, hO0, hNN0⟩ := hNN.1 nd.inputs[0]! inVid inShape hLu
            have hEq : tv0 = tvIn := Option.some.inj (hO0.symm.trans hOnnxIn)
            subst hEq
            exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN hNN0
        · have hSameF : (outShape == inShape) = false := Bool.eq_false_iff.mpr hSame
          simp only [hSameF, Bool.false_eq_true, ↓reduceIte] at h6
          -- Extract broadcast compatibility on paddedIn vs outShape
          unfold onnxBroadcastShape? at hBc
          obtain ⟨hLenEq, hOLen, hPadInPos, _, _, hPadCompat⟩ :=
            onnxBroadcastShapeAux_pos_and_compat
              (List.replicate (max inShape.length targetShape.length - inShape.length) 1 ++ inShape)
              (List.replicate (max inShape.length targetShape.length - targetShape.length) 1 ++ targetShape)
              outShape hBc
          have hInLeOut : inShape.length ≤ outShape.length := by
            rw [hOLen, List.length_append, List.length_replicate]; omega
          have hPadEq : List.replicate (outShape.length - inShape.length) 1 ++ inShape =
              List.replicate (max inShape.length targetShape.length - inShape.length) 1 ++ inShape := by
            have hMaxEq : outShape.length = max inShape.length targetShape.length := by
              rw [hOLen, List.length_append, List.length_replicate]; omega
            rw [hMaxEq]
          rw [← hPadEq] at hPadInPos hPadCompat
          -- Match on `(paddedIn, outShape)`
          let paddedIn := List.replicate (outShape.length - inShape.length) 1 ++ inShape
          obtain ⟨c0, d0h, w0, c1, d1h, w1, hCase4, h7⟩ := expand_match4_split h6
          dsimp only at h7
          have hDims4Props :
              0 < c0 ∧ 0 < d0h ∧ 0 < w0 ∧ 0 < c1 ∧ 0 < d1h ∧ 0 < w1 ∧
              (c0 = c1 ∨ c0 = 1) ∧ (d0h = d1h ∨ d0h = 1) ∧ (w0 = w1 ∨ w0 = 1) ∧
              shapeProd inShape = shapeProd [1, c0, d0h, w0] ∧
              shapeProd outShape = shapeProd [1, c1, d1h, w1] ∧
              ∀ (ci hi wi : Nat), ci < c1 → hi < d1h → wi < w1 →
                let ci0 := if c0 = 1 then 0 else ci
                let hi0 := if d0h = 1 then 0 else hi
                let wi0 := if w0 = 1 then 0 else wi
                flatIndex tvIn.shape (broadcastInCoords tvIn.shape outShape.length
                  (unflatten outShape (flatIndex [1, c1, d1h, w1] [0, ci, hi, wi]))) =
                flatIndex [1, c0, d0h, w0] [0, ci0, hi0, wi0] := by
            have hProdPad : shapeProd (List.replicate (outShape.length - inShape.length) 1 ++ inShape) = shapeProd inShape := by
              induction (outShape.length - inShape.length) with
              | zero => simp
              | succ r ih => simp [List.replicate_succ, shapeProd, ih]
            have hBcPad : ∀ outCoords,
                flatIndex tvIn.shape (broadcastInCoords tvIn.shape outShape.length outCoords) =
                flatIndex (List.replicate (outShape.length - inShape.length) 1 ++ inShape)
                  (broadcastInCoords (List.replicate (outShape.length - inShape.length) 1 ++ inShape) outShape.length outCoords) := by
              intro oc; rw [hTvSh]
              exact broadcastInCoords_prepend_ones (outShape.length - inShape.length) inShape outShape.length oc (by omega)
            rcases hCase4 with ⟨hPSh, hOSh⟩ | ⟨hPSh, hOSh⟩ | ⟨rfl, rfl, rfl, rfl, hPSh, hOSh⟩ | ⟨rfl, rfl, hPSh, hOSh⟩
            · -- [1, c0, d0h, w0], [1, c1, d1h, w1]
              rw [hPSh] at hPadInPos hPadCompat hProdPad
              rw [hOSh] at hOutPos hPadCompat
              simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hPadInPos hOutPos
              refine ⟨hPadInPos.2.1, hPadInPos.2.2.1, hPadInPos.2.2.2, hOutPos.2.1, hOutPos.2.2.1, hOutPos.2.2.2,
                hPadCompat 1 (by simp), hPadCompat 2 (by simp), hPadCompat 3 (by simp),
                hProdPad.symm, by rw [hOSh], fun ci hi wi hCi hHi hWi => ?_⟩
              rw [hBcPad, hPSh, hOSh]
              rw [unflatten_flatIndex_4d' hCi hHi hWi]
              unfold broadcastInCoords
              simp only [List.length_cons, List.length_nil, Nat.sub_self, Nat.zero_add,
                show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil,
                List.getD_cons_zero, List.getD_cons_succ, beq_self_eq_true, ↓reduceIte]
              by_cases hc : c0 = 1 <;> by_cases hh : d0h = 1 <;> by_cases hw : w0 = 1 <;>
                simp [hc, hh, hw]
            · -- [c0, d0h, w0], [c1, d1h, w1]
              rw [hPSh] at hPadInPos hPadCompat hProdPad
              rw [hOSh] at hOutPos hPadCompat
              simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hPadInPos hOutPos
              refine ⟨hPadInPos.1, hPadInPos.2.1, hPadInPos.2.2, hOutPos.1, hOutPos.2.1, hOutPos.2.2,
                hPadCompat 0 (by simp), hPadCompat 1 (by simp), hPadCompat 2 (by simp),
                by rw [← hProdPad]; simp [shapeProd], by rw [hOSh]; simp [shapeProd], fun ci hi wi hCi hHi hWi => ?_⟩
              rw [hBcPad, hPSh, hOSh]
              have hUnf3 : unflatten [c1, d1h, w1] (flatIndex [1, c1, d1h, w1] [0, ci, hi, wi]) = [ci, hi, wi] := by
                have hFlEq : flatIndex [1, c1, d1h, w1] [0, ci, hi, wi] = flatIndex [c1, d1h, w1] [ci, hi, wi] := by
                  simp [flatIndex, shapeProd]
                rw [hFlEq]
                have hU4 := unflatten_flatIndex_4d' hCi hHi hWi
                have hLt3 : flatIndex [c1, d1h, w1] [ci, hi, wi] < shapeProd [c1, d1h, w1] := by
                  rw [← hFlEq]; simpa [shapeProd] using flatIndex_4d_lt' hCi hHi hWi
                have hLt3' : flatIndex [c1, d1h, w1] [ci, hi, wi] < c1 * (d1h * (w1 * 1)) := by
                  simpa [shapeProd] using hLt3
                rw [hFlEq] at hU4
                unfold unflatten at hU4
                simp only [shapeProd, Nat.mod_eq_of_lt hLt3'] at hU4
                exact (List.cons.inj hU4).2
              rw [hUnf3]
              unfold broadcastInCoords
              simp only [List.length_cons, List.length_nil, Nat.sub_self, Nat.zero_add,
                show List.range 3 = [0, 1, 2] from rfl, List.map_cons, List.map_nil,
                List.getD_cons_zero, List.getD_cons_succ]
              by_cases hc : c0 = 1 <;> by_cases hh : d0h = 1 <;> by_cases hw : w0 = 1 <;>
                simp [hc, hh, hw, flatIndex, shapeProd]
            · -- [1, c0], [1, c1]
              rw [hPSh] at hPadInPos hPadCompat hProdPad
              rw [hOSh] at hOutPos hPadCompat
              simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hPadInPos hOutPos
              refine ⟨hPadInPos.2, Nat.zero_lt_one, Nat.zero_lt_one, hOutPos.2, Nat.zero_lt_one, Nat.zero_lt_one,
                hPadCompat 1 (by simp), Or.inl rfl, Or.inl rfl,
                by rw [← hProdPad]; simp [shapeProd], by rw [hOSh]; simp [shapeProd], fun ci hi wi hCi hHi hWi => ?_⟩
              have hHi0 : hi = 0 := by omega
              have hWi0 : wi = 0 := by omega
              subst hHi0; subst hWi0
              rw [hBcPad, hPSh, hOSh]
              have hFl : flatIndex [1, c1, 1, 1] [0, ci, 0, 0] = ci := by simp [flatIndex, shapeProd]
              rw [hFl]
              have hUnf2 : unflatten [1, c1] ci = [0, ci] := by
                simp [unflatten, shapeProd, Nat.div_eq_of_lt hCi, Nat.mod_eq_of_lt hCi]
              rw [hUnf2]
              unfold broadcastInCoords
              simp only [List.length_cons, List.length_nil, Nat.sub_self, Nat.zero_add,
                show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_nil,
                List.getD_cons_zero, List.getD_cons_succ, beq_self_eq_true, ↓reduceIte]
              by_cases hc : c0 = 1 <;> simp [hc, flatIndex, shapeProd]
            · -- [d0h, w0], [d1h, w1]
              rw [hPSh] at hPadInPos hPadCompat hProdPad
              rw [hOSh] at hOutPos hPadCompat
              simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hPadInPos hOutPos
              refine ⟨Nat.zero_lt_one, hPadInPos.1, hPadInPos.2, Nat.zero_lt_one, hOutPos.1, hOutPos.2,
                Or.inl rfl, hPadCompat 0 (by simp), hPadCompat 1 (by simp),
                by rw [← hProdPad]; simp [shapeProd], by rw [hOSh]; simp [shapeProd], fun ci hi wi hCi hHi hWi => ?_⟩
              have hCi0 : ci = 0 := by omega
              subst hCi0
              rw [hBcPad, hPSh, hOSh]
              have hFl : flatIndex [1, 1, d1h, w1] [0, 0, hi, wi] = hi * w1 + wi := by
                rw [flatIndex_4d_eq']; simp
              rw [hFl]
              have hUnf2 : unflatten [d1h, w1] (hi * w1 + wi) = [hi, wi] := by
                simp only [unflatten, shapeProd, Nat.mul_one, Nat.div_one]
                rw [Nat.mul_comm hi w1, Nat.mul_add_div hOutPos.2, Nat.div_eq_of_lt hWi, Nat.add_zero,
                    Nat.mul_add_mod, Nat.mod_eq_of_lt hWi]
              rw [hUnf2]
              unfold broadcastInCoords
              simp only [List.length_cons, List.length_nil, Nat.sub_self, Nat.zero_add,
                show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_nil,
                List.getD_cons_zero, List.getD_cons_succ]
              by_cases hh : d0h = 1 <;> by_cases hw : w0 = 1 <;> simp [hh, hw, flatIndex, shapeProd]
          obtain ⟨hc0, hh0, hw0, hc1, hh1, hw1, hBcC, hBcH, hBcW, hProdIn4, hProdOut4, hIdxMatch⟩ := hDims4Props
          -- Fast path vs general 4D path
          by_cases hFast : (onnxShapeToCoreShape inShape == [1, 1, w0] &&
              onnxShapeToCoreShape outShape == [1, d1h, w1] && w0 == w1 && d1h > 1) = true
          · simp only [hFast, ↓reduceIte] at h7; cases h7
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hFast
            rcases hFast with ⟨⟨⟨hInC3, hOutC3⟩, hW01⟩, hH1Gt⟩
            subst hW01
            have hC01 : c0 = 1 ∧ d0h = 1 := by
              have hP1 : shapeProd [1, c0, d0h, w0] = w0 := by
                rw [← hProdIn4, ← shapeProd_onnxShapeToCoreShape inShape, hInC3]; simp [shapeProd]
              have hP2 : c0 * d0h * w0 = 1 * w0 := by simpa [shapeProd, Nat.mul_assoc] using hP1
              have hCh1 : c0 * d0h = 1 := Nat.eq_of_mul_eq_mul_right hw0 hP2
              have hC0Le : c0 ≤ 1 := by
                have := Nat.mul_le_mul_left c0 hh0; omega
              have hH0Le : d0h ≤ 1 := by
                have := Nat.mul_le_mul_right d0h hc0; omega
              omega
            have hC11 : c1 = 1 := by
              have hP1 : shapeProd [1, c1, d1h, w0] = d1h * w0 := by
                rw [← hProdOut4, ← shapeProd_onnxShapeToCoreShape outShape, hOutC3]; simp [shapeProd]
              have hP2 : c1 * (d1h * w0) = 1 * (d1h * w0) := by simpa [shapeProd, Nat.mul_assoc] using hP1
              exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hh1 hw0) hP2
            rcases hC01 with ⟨rfl, rfl⟩; subst hC11
            obtain ⟨yCore, hCatEv, hYCoreSh, hYCoreData⟩ :=
              evalConcat_replicate_3d_axis1 hh1 hw0 (liftOnnxToCoreTensorVal tvIn)
                (by rw [liftOnnxToCoreTensorVal_shape, hTvSh, hInC3])
            have hYCoreEq : yCore = liftOnnxToCoreTensorVal ySpec := by
              apply tensorVal_ext_u16 (hYCoreSh.trans (by rw [liftOnnxToCoreTensorVal_shape, hOutC3]))
              intro i hi1 hi2
              have hILt : i < shapeProd [1, 1, d1h, w0] := by rw [hYCoreSh] at hi1; simpa [shapeProd] using hi1
              obtain ⟨ci0, hi, wi, hCi0, hHi, hWi, _, hFlat4⟩ := unflatten_4d_coords' Nat.zero_lt_one hh1 hw0 hILt
              have hCi0Eq : ci0 = 0 := by omega
              subst hCi0Eq
              have hIEq : i = hi * w0 + wi := by
                rw [← hFlat4, flatIndex_4d_eq']; simp
              have h1' : hi * w0 + wi < shapeProd yCore.shape := by rwa [← hIEq]
              have h2' : wi < shapeProd (liftOnnxToCoreTensorVal tvIn).shape := by
                rw [liftOnnxToCoreTensorVal_shape, hTvSh, hInC3]; simpa [shapeProd] using hWi
              have hIdx1 : (⟨i, hi1⟩ : Fin (shapeProd yCore.shape)) = ⟨hi * w0 + wi, h1'⟩ := Fin.ext hIEq
              rw [hIdx1, hYCoreData hi wi hHi hWi h1' h2']
              dsimp only [liftOnnxToCoreTensorVal, ySpec]
              have hOutFlat : flatIndex [1, 1, d1h, w0] [0, 0, hi, wi] = i := hFlat4
              have hInFlat := hIdxMatch 0 hi wi Nat.zero_lt_one hHi hWi
              rw [hOutFlat] at hInFlat
              have hInFlat' : flatIndex tvIn.shape (broadcastInCoords tvIn.shape outShape.length (unflatten outShape i)) = wi := by
                rw [hInFlat, flatIndex_4d_eq']
                by_cases hw1 : w0 = 1 <;> simp [hw1] <;> omega
              have hWiIn : wi < shapeProd tvIn.shape := by
                rw [← shapeProd_onnxShapeToCoreShape tvIn.shape, hTvSh, hInC3]; simpa [shapeProd] using hWi
              simp only [hInFlat', hWiIn, ↓reduceDIte]
            have hCatNd := evalNode_concat_replicate_4d envCore (if nd.name.isEmpty then nd.outputs[0]! else nd.name)
              1 d1h inVid st.nextVid [1, d1h, w0] (liftOnnxToCoreTensorVal tvIn) yCore hCoreIn hCatEv hYCoreSh
            rw [hYCoreEq] at hCatNd
            have hArrEq : ([1, d1h, w0] : List Nat).toArray = #[1, d1h, w0] := rfl
            rw [hArrEq] at hCatNd
            have hNoLut : ∀ n ∈ [({ name := if nd.name.isEmpty then nd.outputs[0]! else nd.name,
                                    op := .concat 1, inputs := Array.replicate d1h inVid,
                                    outputs := #[(st.nextVid, { shape := #[1, d1h, w0], dtype := .fp16 })] } : IRNode CoreOp)],
                ∀ a, n.op ≠ .lut a := fun n hm a => by rcases List.mem_singleton.mp hm with rfl; intro h; cases h
            refine ⟨_, Env.set envCore st.nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal ySpec)),
              hEvalSpec, by simp only [evalNodes, hCatNd], ?_, fun hNN => ⟨?_, ?_⟩⟩
            · exact lowerStateRel_add_mp_act hRel hFreshEnv (Nat.le_succ _) (Nat.lt_succ_self _)
                rfl hOutDimsSome (Env.set_eq _ _ _)
                (fun v hv => Env.set_ne _ _ _ v (Nat.ne_of_lt hv))
                (fun v hv => by
                  have hGt : st.nextVid < v := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hv
                  rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hGt)]; exact hRel.freshCore v (Nat.le_of_lt hGt))
            · rw [evalNodes_onnx_eq_core_of_no_lut envCore _ hNoLut]; simp only [evalNodes, hCatNd]
            · obtain ⟨tv0, hO0, hNN0⟩ := hNN.1 nd.inputs[0]! inVid inShape hLu
              have hEq : tv0 = tvIn := Option.some.inj (hO0.symm.trans hOnnxIn)
              subst hEq
              exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN (hYSpecNN hNN0)
          · -- General 4D path: pre-reshape -> emitExpand4D -> post-reshape
            have hFastF : (onnxShapeToCoreShape inShape == [1, 1, w0] &&
                onnxShapeToCoreShape outShape == [1, d1h, w1] && w0 == w1 && d1h > 1) = false :=
              Bool.eq_false_iff.mpr hFast
            simp only [hFastF, Bool.false_eq_true, ↓reduceIte] at h7
            let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
            let inCoreSh := onnxShapeToCoreShape inShape
            let outCoreSh := onnxShapeToCoreShape outShape
            let in4Sh := [1, c0, d0h, w0]
            let out4Sh := [1, c1, d1h, w1]
            let tvIn4 : TensorVal UInt16 := {
              shape := in4Sh
              data := fun idx => (liftOnnxToCoreTensorVal tvIn).data ⟨idx.val, by
                rw [liftOnnxToCoreTensorVal_shape, shapeProd_onnxShapeToCoreShape, hTvSh, hProdIn4]; exact idx.isLt⟩
            }
            -- Pre-reshape step
            have hPreStep : ∃ (nv1 vIn4 : Nat) (preNds : List (IRNode CoreOp)) (env1 : Env CoreQuantScalar),
                (if inCoreSh == in4Sh then (st.nextVid, inVid, [])
                 else emitReshapeBridged s!"{baseName}_epre" inVid inCoreSh in4Sh st.nextVid) = (nv1, vIn4, preNds) ∧
                st.nextVid ≤ nv1 ∧ vIn4 < nv1 ∧
                (∀ n ∈ preNds, ∀ a, n.op ≠ .lut a) ∧
                evalNodes onnxCoreQuantSem envCore preNds = some env1 ∧
                env1 vIn4 = some (liftFp16Tensor tvIn4) ∧
                (∀ v, v < st.nextVid → env1 v = envCore v) ∧
                (∀ v, nv1 ≤ v → env1 v = envCore v) := by
              by_cases hEq : inCoreSh = in4Sh
              · simp only [hEq, beq_self_eq_true, ↓reduceIte]
                have hTvEq : liftOnnxToCoreTensorVal tvIn = tvIn4 := by
                  apply tensorVal_ext_u16 (by rw [liftOnnxToCoreTensorVal_shape, hTvSh]; exact hEq)
                  intro i _ _; rfl
                exact ⟨st.nextVid, inVid, [], envCore, rfl, Nat.le_refl _, hInLt, (fun _ h => by cases h),
                  rfl, hTvEq ▸ hCoreIn, (fun _ _ => rfl), (fun _ _ => rfl)⟩
              · simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte]
                cases hEm : emitReshapeBridged s!"{baseName}_epre" inVid inCoreSh in4Sh st.nextVid with
                | mk nv1 p1 =>
                  rcases p1 with ⟨vIn4, preNds⟩
                  have hRsh : evalReshape in4Sh.toArray (liftOnnxToCoreTensorVal tvIn) = some tvIn4 := by
                    unfold evalReshape
                    have hP : shapeProd (liftOnnxToCoreTensorVal tvIn).shape = shapeProd in4Sh := by
                      rw [liftOnnxToCoreTensorVal_shape, shapeProd_onnxShapeToCoreShape, hTvSh, hProdIn4]
                    have hPos4 : in4Sh.toArray.all (· > 0) = true := by
                      rw [← Array.all_toList]; simp [in4Sh, hc0, hh0, hw0]
                    simp only [List.toList_toArray, hP, ↓reduceDIte, hPos4, ↓reduceIte]; rfl
                  obtain ⟨envMid, rfl, hGe, hNoL, hEv, hLo, hHi⟩ :=
                    emitReshapeBridged_sim hEm hInLt hCoreIn (by rw [liftOnnxToCoreTensorVal_shape, hTvSh]) hRsh
                  exact ⟨vIn4 + 1, vIn4, preNds, Env.set envMid vIn4 (liftFp16Tensor tvIn4), rfl,
                    Nat.le_trans hGe (Nat.le_succ _), Nat.lt_succ_self _, hNoL, hEv, Env.set_eq _ _ _,
                    fun v hv => by rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (Nat.lt_of_lt_of_le hv hGe)), hLo v hv],
                    fun v hv => by
                      have hGt : vIn4 < v := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hv
                      rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hGt), hHi v (Nat.le_of_lt hGt)]⟩
            obtain ⟨nv1, vIn4, preNds, env1, hPreEq, hLe1, hVIn4Lt, hNoL1, hEv1, hCore1, hLo1, hHi1⟩ := hPreStep
            rw [hPreEq] at h7; dsimp only at h7
            cases hEmExp : emitExpand4D baseName vIn4 c0 d0h w0 c1 d1h w1 nv1 with
            | mk nv2 p2 =>
              rcases p2 with ⟨vExp4, expNds⟩
              rw [hEmExp] at h7; dsimp only at h7
              obtain ⟨y4, env2, hLe2, hVExpLt, hNoL2, hEv2, hCore2, hLo2, hHi2, hY4Sh, hY4Data⟩ :=
                emitExpand4D_sim hEmExp hc0 hh0 hw0 hc1 hh1 hw1 hBcC hBcH hBcW hVIn4Lt hCore1 rfl
              -- Verify `y4` matches `ySpec` at every flat index!
              have hY4DataSpec : ∀ (i : Nat) (h1' : i < shapeProd y4.shape) (h2' : i < shapeProd ySpec.shape),
                  y4.data ⟨i, h1'⟩ = ySpec.data ⟨i, h2'⟩ := by
                intro i h1' h2'
                have hILt : i < shapeProd [1, c1, d1h, w1] := by rw [← hY4Sh]; exact h1'
                obtain ⟨ci, hi, wi, hCi, hHi, hWi, _, hFlat4⟩ := unflatten_4d_coords' hc1 hh1 hw1 hILt
                have hA : flatIndex [1, c1, d1h, w1] [0, ci, hi, wi] < shapeProd y4.shape := by rwa [hFlat4]
                have hB : flatIndex [1, c0, d0h, w0] [0, if c0 = 1 then 0 else ci, if d0h = 1 then 0 else hi, if w0 = 1 then 0 else wi] < shapeProd tvIn4.shape :=
                  flatIndex_4d_lt' (by split <;> omega) (by split <;> omega) (by split <;> omega)
                have hIdxEq : (⟨i, h1'⟩ : Fin (shapeProd y4.shape)) = ⟨flatIndex [1, c1, d1h, w1] [0, ci, hi, wi], hA⟩ :=
                  Fin.ext hFlat4.symm
                rw [hIdxEq, hY4Data ci hi wi hCi hHi hWi hA hB]
                dsimp only [tvIn4, liftOnnxToCoreTensorVal, ySpec]
                have hM := hIdxMatch ci hi wi hCi hHi hWi
                rw [hFlat4] at hM
                rw [hM]
                have hBLt : flatIndex [1, c0, d0h, w0] [0, if c0 = 1 then 0 else ci, if d0h = 1 then 0 else hi, if w0 = 1 then 0 else wi] < shapeProd tvIn.shape := by
                  rw [hTvSh, hProdIn4]; exact hB
                simp only [hBLt, ↓reduceDIte]
              -- Post-reshape step
              have hPostStep : ∃ (nv3 outVid : Nat) (postNds : List (IRNode CoreOp)) (env3 : Env CoreQuantScalar),
                  (if outCoreSh == out4Sh then (nv2, vExp4, [])
                   else emitReshapeBridged baseName vExp4 out4Sh outCoreSh nv2) = (nv3, outVid, postNds) ∧
                  nv2 ≤ nv3 ∧ outVid < nv3 ∧
                  (∀ n ∈ postNds, ∀ a, n.op ≠ .lut a) ∧
                  evalNodes onnxCoreQuantSem env2 postNds = some env3 ∧
                  env3 outVid = some (liftFp16Tensor (liftOnnxToCoreTensorVal ySpec)) ∧
                  (∀ v, v < nv2 → env3 v = env2 v) ∧
                  (∀ v, nv3 ≤ v → env3 v = env2 v) := by
                by_cases hEq : outCoreSh = out4Sh
                · simp only [hEq, beq_self_eq_true, ↓reduceIte]
                  have hYEq : y4 = liftOnnxToCoreTensorVal ySpec := by
                    apply tensorVal_ext_u16 (hY4Sh.trans hEq.symm)
                    intro i hi1 hi2
                    have hi2' : i < shapeProd ySpec.shape := by
                      rw [liftOnnxToCoreTensorVal_shape, shapeProd_onnxShapeToCoreShape] at hi2; exact hi2
                    exact hY4DataSpec i hi1 hi2'
                  exact ⟨nv2, vExp4, [], env2, rfl, Nat.le_refl _, hVExpLt, (fun _ h => by cases h),
                    rfl, hYEq ▸ hCore2, (fun _ _ => rfl), (fun _ _ => rfl)⟩
                · simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte]
                  cases hEm : emitReshapeBridged baseName vExp4 out4Sh outCoreSh nv2 with
                  | mk nv3 p3 =>
                    rcases p3 with ⟨outVid, postNds⟩
                    have hRsh : evalReshape outCoreSh.toArray y4 = some (liftOnnxToCoreTensorVal ySpec) := by
                      unfold evalReshape
                      have hP : shapeProd y4.shape = shapeProd outCoreSh := by
                        rw [hY4Sh, ← hProdOut4]; exact (shapeProd_onnxShapeToCoreShape outShape).symm
                      have hPosOutC : outCoreSh.toArray.all (· > 0) = true := by
                        rw [← Array.all_toList]
                        have hLog := (onnxShapeToDims?_eq_logicalToDims?_core outShape).symm.trans
                          (Option.isSome_iff_exists.mp hOutDimsSome).choose_spec
                        simpa using logicalToDims?_all_pos hLog
                      simp only [List.toList_toArray, hP, ↓reduceDIte, hPosOutC, ↓reduceIte, Option.some.injEq]
                      apply tensorVal_ext_u16
                      · rfl
                      · intro i hi1 hi2
                        have hi2' : i < shapeProd ySpec.shape := by
                          rw [liftOnnxToCoreTensorVal_shape, shapeProd_onnxShapeToCoreShape] at hi2; exact hi2
                        exact hY4DataSpec i (hP ▸ hi1) hi2'
                    obtain ⟨envMid, rfl, hGe, hNoL, hEv, hLo, hHi⟩ :=
                      emitReshapeBridged_sim hEm hVExpLt hCore2 hY4Sh hRsh
                    exact ⟨outVid + 1, outVid, postNds, Env.set envMid outVid (liftFp16Tensor (liftOnnxToCoreTensorVal ySpec)),
                      rfl, Nat.le_trans hGe (Nat.le_succ _), Nat.lt_succ_self _, hNoL, hEv, Env.set_eq _ _ _,
                      fun v hv => by rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (Nat.lt_of_lt_of_le hv hGe)), hLo v hv],
                      fun v hv => by
                        have hGt : outVid < v := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hv
                        rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hGt), hHi v (Nat.le_of_lt hGt)]⟩
              obtain ⟨nv3, outVid, postNds, env3, hPostEq, hLe3, hOutLt, hNoL3, hEv3, hCore3, hLo3, hHi3⟩ := hPostStep
              rw [hPostEq] at h7; cases h7
              have hNoLutAll : ∀ n ∈ preNds ++ expNds ++ postNds, ∀ a, n.op ≠ .lut a := by
                intro n hm a
                rcases List.mem_append.mp hm with hm12 | hm3
                · rcases List.mem_append.mp hm12 with hm1 | hm2
                  · exact hNoL1 n hm1 a
                  · exact hNoL2 n hm2 a
                · exact hNoL3 n hm3 a
              have hEvAll : evalNodes onnxCoreQuantSem envCore (preNds ++ expNds ++ postNds) = some env3 := by
                rw [evalNodes_append, evalNodes_append, hEv1, Option.bind_some, hEv2, Option.bind_some, hEv3]
              refine ⟨_, env3, hEvalSpec, hEvAll, ?_, fun hNN => ⟨?_, ?_⟩⟩
              · exact lowerStateRel_add_mp_act hRel hFreshEnv (Nat.le_trans hLe1 (Nat.le_trans hLe2 hLe3)) hOutLt rfl hOutDimsSome hCore3
                  (fun v hv => by
                    rw [hLo3 v (Nat.lt_of_lt_of_le hv (Nat.le_trans hLe1 hLe2)),
                        hLo2 v (Nat.lt_of_lt_of_le hv hLe1), hLo1 v hv])
                  (fun v hv => by
                    rw [hHi3 v hv, hHi2 v (Nat.le_trans hLe3 hv),
                        hHi1 v (Nat.le_trans (Nat.le_trans hLe2 hLe3) hv)]
                    exact hRel.freshCore v (Nat.le_trans (Nat.le_trans hLe1 (Nat.le_trans hLe2 hLe3)) hv))
              · rw [evalNodes_onnx_eq_core_of_no_lut envCore _ hNoLutAll]; exact hEvAll
              · obtain ⟨tv0, hO0, hNN0⟩ := hNN.1 nd.inputs[0]! inVid inShape hLu
                have hEq : tv0 = tvIn := Option.some.inj (hO0.symm.trans hOnnxIn)
                subst hEq
                exact allNonNaNExt_add_mp_act hRel hFreshEnv hNN (hYSpecNN hNN0)

end Vane.Proofs.E2E
