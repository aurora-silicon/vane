module

public import Vane.Proofs.E2E.SimTensorOps.Concat
public import Vane.Proofs.E2E.SimTensorOps.Transpose
public import Vane.Proofs.E2E.SimTensorOps.MatMul
import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimTensorOpsHelpers
public import Vane.Proofs.E2E.SimHelpers.LookupConcat
import Vane.Proofs.E2E.SimHelpers

public section

/-!
# ONNX → CoreIR Tensor-Op Per-Op Simulation Lemmas (`Vane.Proofs.E2E.SimTensorOps`)

Per-op simulation lemmas for tensor view, const-binary, and matrix operators:
- `lowerOnnxPeBinary_sim` (`Sub`, `Add`, `Mul`, `Div` with FP16 initializer operands & 2D fallback)
- `lowerReshape_sim` (opset ≥ 5 with 1D `INT64` shape initializer)
- `lowerSlice_sim` (opset ≥ 10 with 1D `INT64` `starts`/`ends`/`axes?`/`steps?`)

`lowerConcat_sim`, `lowerTranspose_sim`, and `lowerMatMul_sim` live in `Vane.Proofs.E2E.SimTensorOps.{Concat,Transpose,MatMul}`, re-exported here so downstream importers need no changes.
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
-- Small Shared Structural Helpers
-- ============================================================================

private theorem alignToLogical?_all_pos {sh outSh : List Nat} {d : TensorDims}
    (h : alignToLogical? sh outSh = some d) : sh.all (· > 0) = true := by
  unfold alignToLogical? at h
  split at h
  · cases h
  · rename_i hCond
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or] at hCond
    cases hAll : sh.all (· > 0)
    · exact absurd hAll hCond.1
    · rfl

private theorem except_slice_opt_param_ok {α : Type} {cond : Bool}
    {lookup : Except String (Array Int)} {m : Nat} {errMsg1 : Nat → String}
    {dflt : Array Int} {k : Array Int → Except String α} {res : α}
    (h : (if cond = true then
            lookup >>= fun a =>
              (if (a.size != m) = true then (throw (errMsg1 a.size) : Except String Unit) >>= fun _ => pure a >>= k else pure a >>= k)
          else pure dflt >>= k) = .ok res) :
    ∃ xs : Array Int,
      ((cond = true ∧ lookup = .ok xs ∧ (xs.size != m) = false) ∨ (cond = false ∧ xs = dflt)) ∧
      k xs = .ok res := by
  by_cases hc : cond = true
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨a, ha, h1⟩ := except_bind_ok h
    obtain ⟨hsz, h2⟩ := except_ite_throw_ok h1
    exact ⟨a, Or.inl ⟨hc, ha, hsz⟩, by simpa [bind, Except.bind, pure, Except.pure] using h2⟩
  · have hcf : cond = false := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h
    exact ⟨dflt, Or.inr ⟨hcf, rfl⟩, h⟩

private theorem liftBinaryOperand2D_sh_pos
    {opName baseName inName : String} {inits : List OnnxInitSpec}
    {nextVid nv1 : Nat} {vid vid1 : ValueId} {sh sh1 : List Nat} {isConst : Bool}
    {nds : List (IRNode CoreOp)}
    (hLift : liftBinaryOperand2D opName baseName inits nextVid inName vid sh isConst =
      .ok (nv1, vid1, sh1, nds))
    (hPos1 : sh1.all (· > 0) = true) :
    sh.all (· > 0) = true := by
  unfold liftBinaryOperand2D at hLift
  match sh with
  | [r, c] =>
    dsimp only at hLift
    cases isConst with
    | true =>
      cases hSp : lookupOnnxInitSpec inits inName with
      | none => simp [hSp] at hLift
      | some spec =>
        rw [hSp] at hLift
        cases hLift
        simpa using hPos1
    | false =>
      by_cases hGe : (decide (r ≥ 2) && decide (c ≥ 1)) = true
      · simp only [hGe, ↓reduceIte] at hLift
        cases hLift
        simpa using hPos1
      · have hGeF : (decide (r ≥ 2) && decide (c ≥ 1)) = false := Bool.eq_false_iff.mpr hGe
        simp only [hGeF, Bool.false_eq_true, ↓reduceIte] at hLift
        cases hLift
        simpa using hPos1
  | [] | [_] | _ :: _ :: _ :: _ =>
    cases hLift
    exact hPos1

-- ============================================================================
-- 1. `lowerOnnxPeBinary_sim` (`Sub`, `Add`, `Mul`, `Div`, const operands & 2D lift)
-- ============================================================================

theorem lowerOnnxPeBinary_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode}
    {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    {opName : String} {bop : ElemBinaryOp}
    (hBop : IsSupportedPeBin bop)
    (hEvalOnnxEq : ∀ env', evalOnnxPeBinary opName bop envOnnx nd = .ok env' →
      evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd = .ok (env', int64Inits, deqEnv))
    (hBinOk : lowerOnnxPeBinary opName bop inits nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds deqEnv envOnnx envCore := by
  unfold lowerOnnxPeBinary at hBinOk
  obtain ⟨hArity, hS1⟩ := except_ite_throw_ok hBinOk
  obtain ⟨hAttrs, hS2⟩ := except_ite_throw_ok hS1
  obtain ⟨hDivCheck, hS3⟩ := except_ite_throw_ok hS2
  have hDiv : bop = .div → (extractNeActOp? (.lut .inverse)).isSome = true := by
    intro hEq; subst hEq
    cases hEx : extractNeActOp? (.lut .inverse) with
    | none => rw [hEx] at hDivCheck; cases hDivCheck
    | some _ => rfl
  obtain ⟨⟨⟩, hFresh, hS4⟩ := except_bind_ok hS3
  obtain ⟨hOutNonEmpty, hNotDup⟩ := checkOutFresh_ok hFresh
  obtain ⟨⟨lhsVid, lhsShape, lhsIsC⟩, hLhsAny, hS5⟩ := except_bind_ok hS4
  obtain ⟨⟨rhsVid, rhsShape, rhsIsC⟩, hRhsAny, hS6⟩ := except_bind_ok hS5
  obtain ⟨_, hS7⟩ := except_ite_throw_ok hS6
  have hLuL := lookupAnyTensor_ok hLhsAny
  have hLuR := lookupAnyTensor_ok hRhsAny
  obtain ⟨hLhsLt, tvL, hOnnxL, hCoreL, hShL, _⟩ := hRel.2.1 nd.inputs[0]! lhsVid lhsShape lhsIsC hLuL
  obtain ⟨hRhsLt, tvR, hOnnxR, hCoreR, hShR, _⟩ := hRel.2.1 nd.inputs[1]! rhsVid rhsShape rhsIsC hLuR
  let outName := nd.outputs[0]!
  have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
    rw [← hRel.1 outName]; exact hNotDup
  cases hBcast : onnxBroadcastShape? lhsShape rhsShape with
  | none => simp [hBcast] at hS7
  | some outShape =>
    simp only [hBcast] at hS7
    have hBcastO : onnxBroadcastShape? tvL.shape tvR.shape = some outShape := by
      rw [hShL, hShR]; exact hBcast
    cases hOutD : logicalToDims? outShape with
    | some outD =>
      simp only [hOutD] at hS7
      cases hLhsD : alignToLogical? lhsShape outShape with
      | none => simp [hLhsD] at hS7
      | some lhsD =>
        simp only [hLhsD] at hS7
        cases hRhsD : alignToLogical? rhsShape outShape with
        | none => simp [hRhsD] at hS7
        | some rhsD =>
          simp only [hRhsD] at hS7
          obtain ⟨hGeomOk, hS8⟩ := except_ite_throw_ok hS7
          cases hS8
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, Bool.not_eq_false'] at hGeomOk
          obtain ⟨hRankEq, hBcTrue⟩ := hGeomOk
          obtain ⟨yOnnx, hEvalBinO, hYOnnxSh, hYOnnxNN⟩ :=
            evalCoreBinaryVal_pe_exists bop hBop hDiv tvL tvR outShape outD lhsD rhsD hOutD
              (hShL.symm ▸ hLhsD) (hShR.symm ▸ hRhsD)
              (by rw [hShL, hShR]; exact hRankEq) hBcTrue
          have hLiftY : liftOnnxToCoreTensorVal yOnnx = yOnnx :=
            liftOnnxToCoreTensorVal_of_logicalToDims (hYOnnxSh.symm ▸ hOutD)
          have hEvalBinCore : evalCoreBinaryVal bop
              (if lhsIsC then tvL else liftOnnxToCoreTensorVal tvL)
              (if rhsIsC then tvR else liftOnnxToCoreTensorVal tvR)
              { shape := outShape.toArray, dtype := .fp16 } = some [liftOnnxToCoreTensorVal yOnnx] := by
            rw [hLiftY, evalCoreBinaryVal_liftOnnxToCore bop hBop hDiv tvL tvR lhsIsC rhsIsC
              outShape outD lhsD rhsD hOutD (hShL.symm ▸ hLhsD) (hShR.symm ▸ hRhsD)
              (by rw [hShL, hShR]; exact hRankEq) hBcTrue]
            exact hEvalBinO
          have hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
              .ok (((outName, yOnnx) :: envOnnx), int64Inits, deqEnv) := by
            apply hEvalOnnxEq; unfold evalOnnxPeBinary
            simp only [hArity, hAttrs, outName, hOutNonEmpty, hNotDupOnnx,
              Bool.false_eq_true, ↓reduceIte, hOnnxL, hOnnxR, hBcastO, hEvalBinO, pure, Except.pure]
          let coreNdDef : IRNode CoreOp := {
            name := if nd.name.isEmpty then outName else nd.name
            op := .elemBinary bop
            inputs := #[lhsVid, rhsVid]
            outputs := #[(nextVid, { shape := outShape.toArray, dtype := .fp16 })]
          }
          have hNd := evalSingleOutputNode_sem onnxCoreQuantSem envCore coreNdDef
            [liftFp16Tensor (if lhsIsC then tvL else liftOnnxToCoreTensorVal tvL),
             liftFp16Tensor (if rhsIsC then tvR else liftOnnxToCoreTensorVal tvR)]
            nextVid _ (liftOnnxToCoreTensorVal yOnnx) rfl
            (by simp [coreNdDef, lookupAll, hCoreL, hCoreR])
            (by simp [coreNdDef, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
                  coreFp16QuantEvalCompute, unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor,
                  coreFp16EvalCompute, hEvalBinCore])
            (by rw [hLiftY]; simpa using hYOnnxSh)
          exact (CoreMacroState.init hRel).finishSingleNoLut hRel hYOnnxSh
            (by rw [onnxShapeToDims?_of_logicalToDims? hOutD]; rfl) hNotDupOnnx hEvalNd coreNdDef
            (fun _ h => by cases h) hNd (fun _ => hYOnnxNN)
    | none =>
      simp only [hOutD] at hS7
      cases hOutSh : outShape with
      | nil => rw [hOutSh] at hS7; cases hS7
      | cons m r1 =>
        cases r1 with
        | nil => rw [hOutSh] at hS7; cases hS7
        | cons k r2 =>
          cases r2 with
          | cons _ _ => rw [hOutSh] at hS7; cases hS7
          | nil =>
            rw [hOutSh] at hS7 hOutD hBcastO
            obtain ⟨hMkGeNeg, hS8⟩ := except_ite_throw_ok hS7
            have hMkGe : (m >= 2 && k >= 1) = true := by
              simpa only [Bool.not_eq_false'] using hMkGeNeg
            have hMkProps : 2 ≤ m ∧ 1 ≤ k := by
              simpa [Bool.and_eq_true, decide_eq_true_eq] using hMkGe
            cases hOutD3 : logicalToDims? [1, m, k] with
            | none => simp [hOutD3] at hS8
            | some outD3 =>
              simp only [hOutD3] at hS8
              obtain ⟨⟨nvA, lhs3Vid, lhs3Sh, lhsNds⟩, hLiftL, hS9⟩ := except_bind_ok hS8
              obtain ⟨⟨nvB, rhs3Vid, rhs3Sh, rhsNds⟩, hLiftR, hS10⟩ := except_bind_ok hS9
              cases hLhsD3 : alignToLogical? lhs3Sh [1, m, k] with
              | none => simp [hLhsD3] at hS10
              | some lhsD3 =>
                simp only [hLhsD3] at hS10
                cases hRhsD3 : alignToLogical? rhs3Sh [1, m, k] with
                | none => simp [hRhsD3] at hS10
                | some rhsD3 =>
                  simp only [hRhsD3] at hS10
                  obtain ⟨hGeom3, hS11⟩ := except_ite_throw_ok hS10
                  cases hS11
                  simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, Bool.not_eq_false'] at hGeom3
                  obtain ⟨hRank3, hBc3⟩ := hGeom3
                  have hPosL := liftBinaryOperand2D_sh_pos hLiftL (alignToLogical?_all_pos hLhsD3)
                  have hPosR := liftBinaryOperand2D_sh_pos hLiftR (alignToLogical?_all_pos hRhsD3)
                  obtain ⟨envMid1, hLe1, hLhs3Lt, hLhs3ShEq, hNoLutL, hEvalL, hEnv1L, hFrLo1, hFrHi1⟩ :=
                    liftBinaryOperand2D_sim hLiftL hLhsLt hOnnxL hCoreL hShL hInit hPosL
                  have hCoreR1 : envMid1 rhsVid =
                      some (liftFp16Tensor (if rhsIsC then tvR else liftOnnxToCoreTensorVal tvR)) := by
                    rw [hFrLo1 rhsVid hRhsLt]; exact hCoreR
                  obtain ⟨envMid2, hLe2, hRhs3Lt, hRhs3ShEq, hNoLutR, hEvalR, hEnv2R, hFrLo2, hFrHi2⟩ :=
                    liftBinaryOperand2D_sim hLiftR (Nat.lt_of_lt_of_le hRhsLt hLe1) hOnnxR hCoreR1 hShR hInit hPosR
                  have hEnv2L : envMid2 lhs3Vid = some (liftFp16Tensor (liftOnnxTensorVal2DTo3D tvL)) := by
                    rw [hFrLo2 lhs3Vid hLhs3Lt]; exact hEnv1L
                  let lhs3 := liftOnnxTensorVal2DTo3D tvL
                  let rhs3 := liftOnnxTensorVal2DTo3D tvR
                  obtain ⟨y3, hEvalBin3, hY3Sh, hY3NN⟩ :=
                    evalCoreBinaryVal_pe_exists bop hBop hDiv lhs3 rhs3 [1, m, k] outD3 lhsD3 rhsD3 hOutD3
                      (hLhs3ShEq ▸ hLhsD3) (hRhs3ShEq ▸ hRhsD3)
                      (by rw [← hLhs3ShEq, ← hRhs3ShEq]; exact hRank3) hBc3
                  have hProdY : shapeProd [m, k] = shapeProd y3.shape := by
                    rw [hY3Sh]; simp [shapeProd]
                  let yOnnx : TensorVal UInt16 := {
                    shape := [m, k]
                    data := fun idx => y3.data ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt hProdY⟩
                  }
                  have hCoreShY : onnxShapeToCoreShape [m, k] = [1, m, k] := by
                    simp [onnxShapeToCoreShape, hMkGe]
                  have hLiftY3 : liftOnnxToCoreTensorVal yOnnx = y3 := by
                    apply tensorVal_ext_u16
                    · rw [liftOnnxToCoreTensorVal_shape]; exact hCoreShY.trans hY3Sh.symm
                    · intro i h1 h2; rfl
                  have hEvalBinDirectNone :
                      evalCoreBinaryVal bop tvL tvR { shape := #[m, k], dtype := .fp16 } = none := by
                    unfold evalCoreBinaryVal
                    have hFp : (DType.fp16 != DType.fp16) = false := rfl
                    have hOutD' : logicalToDims? (#[m, k] : Array Nat).toList = none := hOutD
                    simp only [hFp, Bool.false_eq_true, ↓reduceIte]
                    split
                    · rfl
                    · split
                      · rfl
                      · rename_i hOut; rw [hOutD'] at hOut; cases hOut
                  have hEvalFallback : evalOnnxPeBinary2DFallback bop tvL tvR [m, k] = some yOnnx := by
                    unfold evalOnnxPeBinary2DFallback
                    simp only [hMkGe, ↓reduceIte]
                    change (match evalCoreBinaryVal bop lhs3 rhs3 { shape := #[1, m, k], dtype := .fp16 } with
                      | some [y3'] =>
                        if hY : y3'.shape = [1, m, k] then
                          some { shape := [m, k], data := fun idx => y3'.data ⟨idx.val, _⟩ }
                        else none
                      | _ => none) = some yOnnx
                    rw [hEvalBin3]
                    dsimp only
                    rw [dite_eq_left hY3Sh]
                  have hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
                      .ok (((outName, yOnnx) :: envOnnx), int64Inits, deqEnv) := by
                    apply hEvalOnnxEq; unfold evalOnnxPeBinary
                    simp only [hArity, hAttrs, outName, hOutNonEmpty, hNotDupOnnx,
                      Bool.false_eq_true, ↓reduceIte, hOnnxL, hOnnxR, hBcastO, hEvalBinDirectNone,
                      hEvalFallback, pure, Except.pure]
                  let coreNdDef : IRNode CoreOp := {
                    name := if nd.name.isEmpty then outName else nd.name
                    op := .elemBinary bop
                    inputs := #[lhs3Vid, rhs3Vid]
                    outputs := #[(nvB, { shape := #[1, m, k], dtype := .fp16 })]
                  }
                  have hNdBin : evalNode onnxCoreQuantSem envMid2 coreNdDef =
                      some (Env.set envMid2 nvB (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
                    rw [hLiftY3]
                    exact evalSingleOutputNode_sem onnxCoreQuantSem envMid2 coreNdDef
                      [liftFp16Tensor lhs3, liftFp16Tensor rhs3] nvB _ y3 rfl
                      (by simp [coreNdDef, lookupAll, hEnv2L, hEnv2R, lhs3, rhs3])
                      (by simp [coreNdDef, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
                            coreFp16QuantEvalCompute, unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor,
                            coreFp16EvalCompute, hEvalBin3])
                      (by simpa using hY3Sh)
                  have hOutDimsOnnx : (onnxShapeToDims? [m, k]).isSome = true := by
                    rw [onnxShapeToDims?_eq_logicalToDims?_core, hCoreShY, hOutD3]; rfl
                  let st2 := (CoreMacroState.init hRel).appendNoLut hLe1 hNoLutL hEvalL hFrLo1 hFrHi1
                    |>.appendNoLut hLe2 hNoLutR hEvalR hFrLo2 hFrHi2
                  simpa [coreNdDef, outName, yOnnx, List.append_assoc] using
                    st2.finishSingleNoLut hRel rfl hOutDimsOnnx hNotDupOnnx hEvalNd coreNdDef
                      (fun _ h => by cases h) hNdBin (fun _ _ => hY3NN _)


-- ============================================================================
-- 3. `lowerReshape_sim`
-- ============================================================================

theorem lowerReshape_sim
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
    (hOpRsh : nd.opType = "Reshape")
    (hStep : lowerReshape opset int64Inits nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds deqEnv envOnnx envCore := by
  unfold lowerReshape at hStep
  obtain ⟨hOpsetGe, hS1⟩ := except_ite_prop_throw_ok hStep
  obtain ⟨hArity, hS2⟩ := except_ite_throw_ok hS1
  obtain ⟨allowZero, hAllowZero, hS3⟩ := except_bind_ok hS2
  obtain ⟨⟨⟩, hFresh, hS4⟩ := except_bind_ok hS3
  obtain ⟨hOutNonEmpty, hNotDup⟩ := checkOutFresh_ok hFresh
  obtain ⟨⟨inVid, inShape⟩, hInAct, hS5⟩ := except_bind_ok hS4
  cases hShSpec : onnxInt64EnvLookup int64Inits nd.inputs[1]! with
  | none => simp [hShSpec] at hS5
  | some shapeSpec =>
    simp only [hShSpec] at hS5
    obtain ⟨h1D, hS6⟩ := except_ite_throw_ok hS5
    obtain ⟨outShape, hResSh, hS7⟩ := except_bind_ok hS6
    obtain ⟨hOutDimsNone, hS8⟩ := except_ite_throw_ok hS7
    let outName := nd.outputs[0]!
    let baseName := if nd.name.isEmpty then outName else nd.name
    let coreInSh := onnxShapeToCoreShape inShape
    let coreOutSh := onnxShapeToCoreShape outShape
    cases hEmit : emitReshapeBridged baseName inVid coreInSh coreOutSh nextVid with
    | mk nvR pairR =>
      cases pairR with
      | mk outVidR ndsR =>
        rw [show (if nd.name.isEmpty then nd.outputs[0]! else nd.name) = baseName from rfl,
            show onnxShapeToCoreShape inShape = coreInSh from rfl,
            show onnxShapeToCoreShape outShape = coreOutSh from rfl, hEmit] at hS8
        dsimp only at hS8
        cases hS8
        have hOutDims : (onnxShapeToDims? outShape).isSome = true := by
          cases h : onnxShapeToDims? outShape with
          | none => rw [h] at hOutDimsNone; cases hOutDimsNone
          | some _ => rfl
        have hLu := lookupActivation_ok hInAct
        obtain ⟨hInVidLt, tvIn, hOnnxIn, hCoreIn, hTvSh, _⟩ := hRel.2.1 nd.inputs[0]! inVid inShape false hLu
        simp only [Bool.false_eq_true, ↓reduceIte] at hCoreIn
        have hResShO : resolveOnnxReshapeShape allowZero tvIn.shape shapeSpec.values = .ok outShape := by
          rw [hTvSh]; exact hResSh
        obtain ⟨_, _, yOnnx, hEvalRsh, hYSh, hEvalRshCore, hYNN⟩ :=
          evalReshape_of_resolveOnnxReshapeShape hResShO
        have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
          rw [← hRel.1 outName]; exact hNotDup
        have hOutSz1 : nd.outputs.size = 1 := by
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hArity; exact hArity.2
        have hNotI64 : (onnxInt64EnvLookup int64Inits outName).isSome = false :=
          checkOutputsDisjoint_single hOutSz1 hOutNonEmpty hDisjI64
        have hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
            .ok (((outName, yOnnx) :: envOnnx), int64Inits, deqEnv) := by
          unfold evalOnnxNode
          simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ, hDisjD, hOpRsh]
          unfold evalOnnxReshape
          simp only [bind, Except.bind, hOpsetGe, hArity, hAllowZero, outName, hOutNonEmpty,
            hNotDupOnnx, hNotI64, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hOnnxIn, hShSpec,
            h1D, hResShO, hEvalRsh, pure, Except.pure]
        have hCoreInSh : (liftOnnxToCoreTensorVal tvIn).shape = coreInSh := by
          rw [liftOnnxToCoreTensorVal_shape, hTvSh]
        obtain ⟨envMid, hNvEq, hLeOut, hNoLut, hEvalOnnxStep, hFrLo, hFrHi⟩ :=
          emitReshapeBridged_sim hEmit hInVidLt hCoreIn hCoreInSh hEvalRshCore
        rw [hNvEq]
        exact lowerOnnxNodeResult_single (emitted := coreNds) (envMid := envMid) (nvMid := outVidR)
          hRel hLeOut hFrLo hFrHi hYSh hOutDims hNotDupOnnx hEvalNd hEvalOnnxStep
          (fun hNN =>
            ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore coreNds hNoLut]
                exact hEvalOnnxStep,
             hYNN (allNonNaN_val hNN hLu hOnnxIn)⟩)


-- ============================================================================
-- 5. `lowerSlice_sim`
-- ============================================================================

theorem lowerSlice_sim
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
    (hOpSl : nd.opType = "Slice")
    (hStep : lowerSlice opset int64Inits nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds deqEnv envOnnx envCore := by
  unfold lowerSlice at hStep
  obtain ⟨hOpsetGe, hS1⟩ := except_ite_prop_throw_ok hStep
  obtain ⟨hArity, hS2⟩ := except_ite_throw_ok hS1
  obtain ⟨hAttrs, hS3⟩ := except_ite_throw_ok hS2
  obtain ⟨⟨⟩, hFresh, hS4⟩ := except_bind_ok hS3
  obtain ⟨hOutNonEmpty, hNotDup⟩ := checkOutFresh_ok hFresh
  obtain ⟨⟨inVid, inShape⟩, hInAct, hS5⟩ := except_bind_ok hS4
  obtain ⟨hPosNeg, hS6⟩ := except_ite_throw_ok hS5
  have hPos : inShape.all (· > 0) = true := by simpa only [Bool.not_eq_false'] using hPosNeg
  obtain ⟨starts, hStarts, hS7⟩ := except_bind_ok hS6
  obtain ⟨ends, hEnds, hS8⟩ := except_bind_ok hS7
  obtain ⟨hStEnSz, hS9⟩ := except_ite_throw_ok hS8
  obtain ⟨hMLt, hS10⟩ := except_ite_prop_throw_ok hS9
  dsimp only at hS10
  obtain ⟨axes, hAxes, hS11⟩ := except_slice_opt_param_ok
    (errMsg1 := fun sz => s!"lowerOnnxToCore: Slice axes length {sz} != starts length {starts.size}") hS10
  obtain ⟨steps, hSteps, hS12⟩ := except_slice_opt_param_ok
    (errMsg1 := fun sz => s!"lowerOnnxToCore: Slice steps length {sz} != starts length {starts.size}") hS11
  obtain ⟨⟨beg, en, st⟩, hApply, hS13⟩ := except_bind_ok hS12
  obtain ⟨hValNeg, hS14⟩ := except_ite_throw_ok hS13
  have hVal : validSliceParams inShape beg en st = true := by
    simpa only [Bool.not_eq_false'] using hValNeg
  obtain ⟨hOutDimsNone, hS15⟩ := except_ite_throw_ok hS14
  let outShape := sliceShape inShape beg en st
  have hOutDims : (onnxShapeToDims? outShape).isSome = true := by
    cases h : onnxShapeToDims? outShape with
    | none => rw [h] at hOutDimsNone; cases hOutDimsNone
    | some _ => rfl
  have hLu := lookupActivation_ok hInAct
  obtain ⟨hInVidLt, tvIn, hOnnxIn, hCoreIn, hTvSh, _⟩ := hRel.2.1 nd.inputs[0]! inVid inShape false hLu
  simp only [Bool.false_eq_true, ↓reduceIte] at hCoreIn
  obtain ⟨yOnnx, hEvalSl, hYSh, hYNN⟩ := evalSlice_exists_of_valid (hTvSh.symm ▸ hPos) (hTvSh.symm ▸ hVal)
  have hYOutSh : yOnnx.shape = outShape := hYSh.trans (by rw [hTvSh])
  let outName := nd.outputs[0]!
  have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
    rw [← hRel.1 outName]; exact hNotDup
  have hOutSz1 : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hArity; exact hArity.2
  have hNotI64 : (onnxInt64EnvLookup int64Inits outName).isSome = false :=
    checkOutputsDisjoint_single hOutSz1 hOutNonEmpty hDisjI64
  have hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
      .ok (((outName, yOnnx) :: envOnnx), int64Inits, deqEnv) := by
    unfold evalOnnxNode
    simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ, hDisjD, hOpSl]
    unfold evalOnnxSlice
    simp only [bind, Except.bind, pure, Except.pure, hOpsetGe, hArity, hAttrs, outName, hOutNonEmpty,
      hNotDupOnnx, hNotI64, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hOnnxIn,
      hStarts, hEnds, hStEnSz, hTvSh, hMLt]
    rcases hAxes with ⟨hC4, hLuA, hASz⟩ | ⟨hC4, rfl⟩
    · simp only [hC4, ↓reduceIte, hLuA, hASz, Bool.false_eq_true]
      rcases hSteps with ⟨hC5, hLuS, hSSz⟩ | ⟨hC5, rfl⟩
      · simp only [hC5, ↓reduceIte, hLuS, hSSz, Bool.false_eq_true, hApply, hEvalSl]
      · simp only [hC5, Bool.false_eq_true, ↓reduceIte, hApply, hEvalSl]
    · simp only [hC4, Bool.false_eq_true, ↓reduceIte]
      rcases hSteps with ⟨hC5, hLuS, hSSz⟩ | ⟨hC5, rfl⟩
      · simp only [hC5, ↓reduceIte, hLuS, hSSz, Bool.false_eq_true, hApply, hEvalSl]
      · simp only [hC5, Bool.false_eq_true, ↓reduceIte, hApply, hEvalSl]
  have hYNNFun : AllNonNaN mp envOnnx → ∀ idx, isF16NaN (yOnnx.data idx) = false :=
    fun hNN => hYNN (allNonNaN_val hNN hLu hOnnxIn)
  have hOutLen : outShape.length = inShape.length := by simp [outShape, sliceShape]
  by_cases hLift2D : (inShape.length == 2 && inShape.getD 0 0 >= 2) = true
  · simp only [hLift2D, ↓reduceIte] at hS15
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hLift2D
    obtain ⟨hLen2, hMGe2⟩ := hLift2D
    rcases inShape with _ | ⟨mIn, _ | ⟨kIn, _ | _⟩⟩ <;> simp at hLen2
    simp only [List.getD_cons_zero] at hMGe2
    have hPos2 : 0 < mIn ∧ 0 < kIn := by simp at hPos; exact hPos
    obtain ⟨hY2Sh, hO0Pos, hO1Pos, y3, hEvalSl3, hY3Sh, hEq1, hNe1⟩ :=
      evalSlice_2d_lift hTvSh hMGe2 hPos2.2 (hTvSh.symm ▸ hVal) hEvalSl
    let o0 := outShape.getD 0 0
    let o1 := outShape.getD 1 0
    have hO0Eq : yOnnx.shape.getD 0 0 = o0 := by rw [hYOutSh]
    have hO1Eq : yOnnx.shape.getD 1 0 = o1 := by rw [hYOutSh]
    rw [hO0Eq] at hY2Sh hO0Pos hY3Sh hEq1 hNe1
    rw [hO1Eq] at hY2Sh hO1Pos hY3Sh hEq1
    let beg3 := #[0, beg.getD 0 0, beg.getD 1 0]
    let en3 := #[1, en.getD 0 0, en.getD 1 0]
    let st3 := #[1, st.getD 0 0, st.getD 1 0]
    let baseName := if nd.name.isEmpty then outName else nd.name
    by_cases hO01 : (o0 == 1) = true
    · have hO01S : ((sliceShape [mIn, kIn] beg en st).getD 0 0 == 1) = true := hO01
      simp only [hO01S, ↓reduceIte] at hS15
      cases hEmit : emitReshapeBridged baseName nextVid [1, 1, o1] [1, o1] (nextVid + 1) with
      | mk nvR pairR =>
        cases pairR with
        | mk outVidR rshNds =>
          rw [show (if nd.name.isEmpty then outName else nd.name) = baseName from rfl,
              show outShape.getD 1 0 = o1 from rfl, hEmit] at hS15
          dsimp only at hS15
          cases hS15
          have hO01' : o0 = 1 := beq_iff_eq.mp hO01
          have hRsh := hEq1 hO01'
          let slNode : IRNode CoreOp := {
            name := s!"{baseName}_sl3"
            op := .slice beg3 en3 st3
            inputs := #[inVid]
            outputs := #[(nextVid, { shape := #[1, o0, o1], dtype := .fp16 })]
          }
          let envMid1 := Env.set envCore nextVid (liftFp16Tensor y3)
          have hNd1 : evalNode onnxCoreQuantSem envCore slNode = some envMid1 :=
            evalSingleOutputNode_sem onnxCoreQuantSem envCore slNode
              [liftFp16Tensor (liftOnnxToCoreTensorVal tvIn)] nextVid _ y3 rfl
              (by simp [slNode, lookupAll, hCoreIn])
              (by simp only [slNode, onnxCoreQuantSem, mkCoreSemantics]
                  exact congrArg (Option.map fun r => [r]) (evalSlice_liftFp16Tensor _ _ _ _ _ hEvalSl3))
              (by simpa using hY3Sh)
          obtain ⟨envMid2, hNvEq, hLeOut, hNoLutRsh, hEvalRshNds, hFrLoRsh, hFrHiRsh⟩ :=
            emitReshapeBridged_sim (envCore := envMid1) hEmit (by omega) (by simp [envMid1, Env.set]) (hO01' ▸ hY3Sh) hRsh
          have hEvalOnnxStep : evalNodes onnxCoreQuantSem envCore (slNode :: rshNds) =
              some (Env.set envMid2 outVidR (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
            simp only [evalNodes, hNd1]
            exact hEvalRshNds
          have hNoLutAll : ∀ x ∈ slNode :: rshNds, ∀ a, x.op ≠ .lut a := by
            intro x hx a hOp
            rcases List.mem_cons.mp hx with rfl | hx2
            · cases hOp
            · exact hNoLutRsh x hx2 a hOp
          rw [hNvEq]
          exact lowerOnnxNodeResult_single (emitted := slNode :: rshNds) (envMid := envMid2) (nvMid := outVidR)
            hRel (by omega)
            (fun v hv => by
              rw [hFrLoRsh v (by omega)]
              simp [envMid1, Env.set, beq_false_of_ne (by omega : v ≠ nextVid)])
            (fun v hv => by
              rw [hFrHiRsh v hv]
              simp [envMid1, Env.set, beq_false_of_ne (by omega : v ≠ nextVid)])
            hYOutSh hOutDims hNotDupOnnx hEvalNd hEvalOnnxStep
            (fun hNN =>
              ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore (slNode :: rshNds) hNoLutAll]
                  exact hEvalOnnxStep,
               hYNNFun hNN⟩)
    · have hO01F : (o0 == 1) = false := Bool.eq_false_iff.mpr hO01
      have hO01FS : ((sliceShape [mIn, kIn] beg en st).getD 0 0 == 1) = false := hO01F
      simp only [hO01FS, Bool.false_eq_true, ↓reduceIte] at hS15
      cases hS15
      have hY3Eq : y3 = liftOnnxToCoreTensorVal yOnnx := hNe1 (beq_eq_false_iff_ne.mp hO01F)
      let slNode : IRNode CoreOp := {
        name := baseName
        op := .slice beg3 en3 st3
        inputs := #[inVid]
        outputs := #[(nextVid, { shape := #[1, o0, o1], dtype := .fp16 })]
      }
      have hNd := evalSingleOutputNode_sem onnxCoreQuantSem envCore slNode
        [liftFp16Tensor (liftOnnxToCoreTensorVal tvIn)] nextVid _ y3 rfl
        (by simp [slNode, lookupAll, hCoreIn])
        (by simp only [slNode, onnxCoreQuantSem, mkCoreSemantics]
            exact congrArg (Option.map fun r => [r]) (evalSlice_liftFp16Tensor _ _ _ _ _ hEvalSl3))
        (by simpa using hY3Sh)
      exact (CoreMacroState.init hRel).finishSingleNoLut hRel hYOutSh hOutDims hNotDupOnnx hEvalNd slNode
        (fun _ h => by cases h) (by rwa [← hY3Eq]) hYNNFun
  · have hLift2DF : (inShape.length == 2 && inShape.getD 0 0 >= 2) = false := Bool.eq_false_iff.mpr hLift2D
    simp only [hLift2DF, Bool.false_eq_true, ↓reduceIte] at hS15
    cases hS15
    have hInOutNL : onnxShapeToCoreShape inShape = inShape ∧ onnxShapeToCoreShape outShape = outShape := by
      rcases inShape with _ | ⟨mIn, _ | ⟨kIn, _ | _⟩⟩
      · exact ⟨rfl, by rw [List.eq_nil_of_length_eq_zero hOutLen]; rfl⟩
      · rcases hO : outShape with _ | ⟨a, _ | _⟩
        · rw [hO] at hOutLen; cases hOutLen
        · exact ⟨rfl, rfl⟩
        · rw [hO] at hOutLen; cases hOutLen
      · simp only [List.length_cons, List.length_nil, beq_self_eq_true, Bool.true_and,
          List.getD_cons_zero, decide_eq_false_iff_not, Nat.not_le] at hLift2DF
        have hPos2 : 0 < mIn ∧ 0 < kIn := by simp at hPos; exact hPos
        have hM1 : mIn = 1 := by omega
        subst hM1
        have hOut1 : outShape = [1, sliceAxisDim (beg.getD 1 0) (en.getD 1 0) (st.getD 1 0)] := by
          unfold validSliceParams at hVal
          simp only [List.length_cons, List.length_nil, List.range, List.range.loop,
            List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
            decide_eq_true_eq, beq_iff_eq, List.getD_cons_zero] at hVal
          obtain ⟨_, ⟨⟨⟨hs0, hb0⟩, he0⟩, _⟩⟩ := hVal
          have hb0z : beg.getD 0 0 = 0 := by omega
          have he01 : en.getD 0 0 = 1 := by omega
          have hDim0 : sliceAxisDim (beg.getD 0 0) (en.getD 0 0) (st.getD 0 0) = 1 := by
            rw [hb0z, he01]; unfold sliceAxisDim
            have hF : (st.getD 0 0 == 0 || decide (1 ≤ 0)) = false := by
              rw [beq_false_of_ne (by omega)]; rfl
            simp only [hF, Bool.false_eq_true, ↓reduceIte]
            have : (1 - 0 + st.getD 0 0 - 1) / st.getD 0 0 = st.getD 0 0 / st.getD 0 0 := by congr 1; omega
            rw [this, Nat.div_self hs0]
          simp only [outShape, sliceShape, List.length_cons, List.length_nil,
            List.range, List.range.loop, List.map_cons, List.map_nil, hDim0]
        exact ⟨by simp [onnxShapeToCoreShape], by simp [hOut1, onnxShapeToCoreShape]⟩
      · rcases hO : outShape with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
        · rw [hO] at hOutLen; cases hOutLen
        · rw [hO] at hOutLen; cases hOutLen
        · rw [hO] at hOutLen; cases hOutLen
        · exact ⟨rfl, rfl⟩
    have hLiftIn : liftOnnxToCoreTensorVal tvIn = tvIn :=
      liftOnnxToCoreTensorVal_eq_self tvIn (by rw [hTvSh, hInOutNL.1])
    have hLiftY : liftOnnxToCoreTensorVal yOnnx = yOnnx :=
      liftOnnxToCoreTensorVal_eq_self yOnnx (by rw [hYOutSh, hInOutNL.2])
    rw [hLiftIn] at hCoreIn
    let coreNdDef : IRNode CoreOp := {
      name := if nd.name.isEmpty then outName else nd.name
      op := .slice beg en st
      inputs := #[inVid]
      outputs := #[(nextVid, { shape := outShape.toArray, dtype := .fp16 })]
    }
    have hNd := evalSingleOutputNode_sem onnxCoreQuantSem envCore coreNdDef
      [liftFp16Tensor tvIn] nextVid _ yOnnx rfl
      (by simp [coreNdDef, lookupAll, hCoreIn])
      (by simp [coreNdDef, onnxCoreQuantSem, mkCoreSemantics, evalSlice_liftFp16Tensor _ _ _ _ _ hEvalSl])
      (by simpa using hYOutSh)
    exact (CoreMacroState.init hRel).finishSingleNoLut hRel hYOutSh hOutDims hNotDupOnnx hEvalNd coreNdDef
      (fun _ h => by cases h) (by rwa [hLiftY]) hYNNFun

end Vane.Proofs.E2E
