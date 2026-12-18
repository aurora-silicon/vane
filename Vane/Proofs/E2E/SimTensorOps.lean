module

import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers
public import Vane.Proofs.E2E.SimHelpers
import Vane.Proofs.E2E.SimTensorOpsHelpers

public section

/-!
# ONNX → CoreIR Tensor-Op Per-Op Simulation Lemmas (`Vane.Proofs.E2E.SimTensorOps`)

Per-op simulation lemmas for tensor view, const-binary, and matrix operators:
- `lowerOnnxPeBinary_sim` (`Sub`, `Add`, `Mul`, `Div` with FP16 initializer operands & 2D fallback)
- `lowerConcat_sim` (general normalized `axis`, `≥ 1` activation/const inputs, 4D H=1 W-axis, 2D lift)
- `lowerReshape_sim` (opset ≥ 5 with 1D `INT64` shape initializer)
- `lowerTranspose_sim` (4D/3D/2D explicit or default reverse `perm`)
- `lowerSlice_sim` (opset ≥ 10 with 1D `INT64` `starts`/`ends`/`axes?`/`steps?`)
- `lowerMatMul_sim` (2D, 3D, 3D×2D broadcast, 4D, 4D×2D broadcast over activation/const operands)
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
-- 2. `lowerConcat_sim` (general axis, ≥ 1 act/const inputs, H=1 W-axis, 2D lift)
-- ============================================================================

private theorem lowerConcatDirect_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode}
    {nextVid : Nat} {mp : OnnxLowerMap}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    {ax : Nat} {inInfos : List (ValueId × List Nat × Bool)} {outShape : List Nat}
    {tsO : List (TensorVal UInt16)} {yOnnx : TensorVal UInt16}
    (hOutDims : (onnxShapeToDims? outShape).isSome = true)
    (hNotDupOnnx : (onnxValEnvLookup envOnnx nd.outputs[0]!).isSome = false)
    (hCoreIns : lookupAll envCore (inInfos.map Prod.fst) =
      some ((tsO.zip inInfos).map fun p =>
        liftFp16Tensor (if p.2.2.2 then p.1 else liftOnnxToCoreTensorVal p.1)))
    (hNoLiftIns : ∀ (p : TensorVal UInt16 × (ValueId × List Nat × Bool)),
      p ∈ tsO.zip inInfos → onnxShapeToCoreShape p.1.shape = p.1.shape)
    (hNoLiftOut : onnxShapeToCoreShape outShape = outShape)
    (hLenEq : tsO.length = inInfos.length)
    (hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
      .ok (((nd.outputs[0]!, yOnnx) :: envOnnx), int64Inits, deqEnv))
    (hEvalCat : evalConcat ax tsO = some yOnnx)
    (hYSh : yOnnx.shape = outShape)
    (hYNN : AllNonNaN mp envOnnx → ∀ idx, isF16NaN (yOnnx.data idx) = false)
    (hRel : LowerEnvRel nextVid mp envOnnx envCore) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid (nextVid + 1) mp
      ((nd.outputs[0]!, nextVid, outShape, false) :: mp)
      [({
          name := if nd.name.isEmpty then nd.outputs[0]! else nd.name
          op := .concat ax
          inputs := (inInfos.map Prod.fst).toArray
          outputs := #[(nextVid, { shape := outShape.toArray, dtype := .fp16 })]
        } : IRNode CoreOp)] deqEnv envOnnx envCore := by
  have hMapEq : ((tsO.zip inInfos).map fun p =>
      liftFp16Tensor (if p.2.2.2 then p.1 else liftOnnxToCoreTensorVal p.1)) =
      tsO.map liftFp16Tensor := by
    have h1 : ((tsO.zip inInfos).map fun p =>
        liftFp16Tensor (if p.2.2.2 then p.1 else liftOnnxToCoreTensorVal p.1)) =
        (tsO.zip inInfos).map (fun p => liftFp16Tensor p.1) := by
      apply List.map_congr_left
      intro p hp
      cases p.2.2.2
      · simp [liftOnnxToCoreTensorVal_eq_self p.1 (hNoLiftIns p hp)]
      · rfl
    rw [h1]
    have hFst : ∀ {α β : Type} (l1 : List α) (l2 : List β), l1.length = l2.length → (l1.zip l2).map Prod.fst = l1 := by
      intro α β l1 l2 hL
      induction l1 generalizing l2 with
      | nil => simp
      | cons a tl ihL =>
        cases l2 with
        | nil => simp at hL
        | cons b tlB => simp [ihL tlB (Nat.succ.inj hL)]
    have hComp : (tsO.zip inInfos).map (fun p => liftFp16Tensor p.1) =
        ((tsO.zip inInfos).map Prod.fst).map liftFp16Tensor := by
      rw [List.map_map]; rfl
    rw [hComp, hFst tsO inInfos hLenEq]
  rw [hMapEq] at hCoreIns
  have hLiftY : liftOnnxToCoreTensorVal yOnnx = yOnnx :=
    liftOnnxToCoreTensorVal_eq_self yOnnx (by rw [hYSh, hNoLiftOut])
  let outName := nd.outputs[0]!
  let coreNdDef : IRNode CoreOp := {
    name := if nd.name.isEmpty then outName else nd.name
    op := .concat ax
    inputs := (inInfos.map Prod.fst).toArray
    outputs := #[(nextVid, { shape := outShape.toArray, dtype := .fp16 })]
  }
  have hNd := evalSingleOutputNode_sem onnxCoreQuantSem envCore coreNdDef (tsO.map liftFp16Tensor) nextVid _ yOnnx rfl
    (by simpa [coreNdDef] using hCoreIns)
    (by simp [coreNdDef, onnxCoreQuantSem, mkCoreSemantics, evalConcat_liftFp16Tensor hEvalCat])
    (by simpa using hYSh)
  exact (CoreMacroState.init hRel).finishSingleNoLut hRel hYSh hOutDims hNotDupOnnx hEvalNd coreNdDef
    (fun _ h => by cases h) (by rwa [hLiftY]) hYNN

private theorem classifyConcatMode_h1w {ax : Nat} {inShapes : List (List Nat)} {outShape : List Nat}
    {cO wO : Nat} (h : classifyConcatMode ax inShapes outShape = .h1w cO wO) :
    outShape = [1, cO, 1, wO] ∧ ax = 3 := by
  unfold classifyConcatMode at h
  split at h
  · split at h
    · rename_i hCond; cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hCond
      exact ⟨rfl, hCond.1⟩
    · cases h
  · split at h <;> cases h
  · cases h

private theorem classifyConcatMode_lift2D {ax : Nat} {inShapes : List (List Nat)} {outShape : List Nat}
    {m k : Nat} (h : classifyConcatMode ax inShapes outShape = .lift2D m k) :
    outShape = [m, k] ∧ (m >= 2 && k >= 1) = true := by
  unfold classifyConcatMode at h
  split at h
  · split at h <;> cases h
  · split at h
    · rename_i hCond; cases h; exact ⟨rfl, hCond⟩
    · cases h
  · cases h

private theorem classifyConcatMode_direct_not2D {ax : Nat} {inShapes : List (List Nat)} {outShape : List Nat}
    (h : classifyConcatMode ax inShapes outShape = .direct) :
    ∀ m k, outShape = [m, k] → ¬(m ≥ 2 ∧ k ≥ 1) := by
  intro m k hEq hGe
  subst hEq; unfold classifyConcatMode at h
  have hT : (decide (m ≥ 2) && decide (k ≥ 1)) = true := by simp [hGe.1, hGe.2]
  simp [hT] at h

theorem lowerConcat_sim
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
    (hOpCat : nd.opType = "Concat")
    (hStep : lowerConcat inits nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds deqEnv envOnnx envCore := by
  unfold lowerConcat at hStep
  obtain ⟨hArity, hS1⟩ := except_ite_throw_ok hStep
  obtain ⟨rawAxis, hRawAxis, hS2⟩ := except_bind_ok hS1
  obtain ⟨⟨⟩, hFresh, hS3⟩ := except_bind_ok hS2
  obtain ⟨hOutNonEmpty, hNotDup⟩ := checkOutFresh_ok hFresh
  obtain ⟨inInfos, hInAny, hS4⟩ := except_bind_ok hS3
  obtain ⟨⟨⟩, hChkNN, hS5⟩ := except_bind_ok hS4
  obtain ⟨hRankNz, hS6⟩ := except_ite_throw_ok hS5
  obtain ⟨hNormRange, hS7⟩ := except_ite_throw_ok hS6
  obtain ⟨outShape, hResGen, hS8⟩ := except_bind_ok hS7
  obtain ⟨hOutDimsNone, hS9⟩ := except_ite_throw_ok hS8
  have hOutDims : (onnxShapeToDims? outShape).isSome = true := by
    cases h : onnxShapeToDims? outShape with
    | none => rw [h] at hOutDimsNone; cases hOutDimsNone
    | some _ => rfl
  obtain ⟨tsO, hOnnxIns, hLenTs, hLenInf, hCoreIns, hShO, hAt, hNNAll⟩ :=
    lookupAnyTensors_sim hRel hInAny
  let firstShape := match inInfos with | (_, sh, _) :: _ => sh | [] => []
  let rank := firstShape.length
  let normAxis := if rawAxis < 0 then rawAxis + (rank : Int) else rawAxis
  let ax := normAxis.toNat
  have hResGenO : resolveOnnxConcatGeneralShape ax (tsO.map (·.shape)) = .ok outShape := by
    rw [hShO]; exact hResGen
  obtain ⟨hInShNE, hAxLtOut, hOutPos, hEachSh⟩ := resolveOnnxConcatGeneralShape_mem hResGenO
  obtain ⟨yOnnx, hEvalCat, hYOnnxSh, hYOnnxNN⟩ := evalConcat_general_exists hResGenO
  have hTsNE : tsO ≠ [] := by intro h; simp [h] at hInShNE
  have hFirstRank : ∀ t0 tRest, tsO = t0 :: tRest → t0.shape.length = rank := by
    intro t0 tRest hTs
    cases hInf : inInfos with
    | nil => simp [hInf, hTs] at hLenTs hLenInf; omega
    | cons p0 pRest =>
      have hShEq : t0.shape = p0.2.1 := by
        have := hShO; rw [hTs, hInf] at this; exact (List.cons.inj this).1
      simp only [rank, firstShape, hInf, hShEq]
  let outName := nd.outputs[0]!
  have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
    rw [← hRel.1 outName]; exact hNotDup
  have hEvalCatOk : evalOnnxConcat envOnnx nd = .ok ((outName, yOnnx) :: envOnnx) := by
    unfold evalOnnxConcat
    simp only [bind, Except.bind, hArity, hRawAxis, outName, hOutNonEmpty, hNotDupOnnx,
      Bool.false_eq_true, ↓reduceIte, hOnnxIns]
    cases hTs : tsO with
    | nil => exact absurd hTs hTsNE
    | cons t0 tRest =>
      have hR := hFirstRank t0 tRest hTs
      dsimp only
      rw [hR]
      have hRankNzNat : (rank == 0) = false := by
        cases hR0 : rank with
        | zero =>
          have h0 : ((rank : Int) == 0) = false := hRankNz
          rw [hR0] at h0; cases h0
        | succ _ => rfl
      simp only [hRankNzNat, Bool.false_eq_true, ↓reduceIte]
      change (if normAxis < 0 || normAxis ≥ (rank : Int) then _
        else match evalConcat ax (t0 :: tRest) with
          | some y => pure ((outName, y) :: envOnnx)
          | none => _) = Except.ok ((outName, yOnnx) :: envOnnx)
      simp only [show (decide (normAxis < 0) || decide (normAxis ≥ (rank : Int))) = false from hNormRange,
        Bool.false_eq_true, ↓reduceIte]
      rw [← hTs, hEvalCat]; rfl
  have hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
      .ok (((outName, yOnnx) :: envOnnx), int64Inits, deqEnv) := by
    unfold evalOnnxNode
    simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ, hDisjD,
      hOpCat, hEvalCatOk, pure, Except.pure]
  have hYNNFun : AllNonNaN mp envOnnx → ∀ idx, isF16NaN (yOnnx.data idx) = false :=
    fun hNN => hYOnnxNN (hNNAll hNN hInit hChkNN)
  -- Helper: when `outShape` is not 2D with m >= 2, no input gets 2D-lifted.
  have hNoLiftOf : (∀ m k, outShape = [m, k] → ¬(m ≥ 2 ∧ k ≥ 1)) →
      (∀ (p : TensorVal UInt16 × (ValueId × List Nat × Bool)),
        p ∈ tsO.zip inInfos → onnxShapeToCoreShape p.1.shape = p.1.shape) ∧
      onnxShapeToCoreShape outShape = outShape := by
    intro hNot2D
    have hOutCore : onnxShapeToCoreShape outShape = outShape := by
      cases outShape with
      | nil => rfl
      | cons a r1 =>
        cases r1 with
        | nil => rfl
        | cons b r2 =>
          cases r2 with
          | cons _ _ => rfl
          | nil =>
            have hN := hNot2D a b rfl
            unfold onnxShapeToCoreShape
            have hF : (decide (a ≥ 2) && decide (b ≥ 1)) = false := by
              cases h1 : decide (a ≥ 2)
              · rfl
              · cases h2 : decide (b ≥ 1)
                · rfl
                · exact absurd ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩ hN
            simp only [hF, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun p hp => ?_, hOutCore⟩
    have hMemT : p.1 ∈ tsO := (List.of_mem_zip hp).1
    have hMemSh : p.1.shape ∈ tsO.map (·.shape) := List.mem_map_of_mem hMemT
    obtain ⟨hPLen, hPPos, hPOther, hPAxLe⟩ := hEachSh p.1.shape hMemSh
    cases hPSh : p.1.shape with
    | nil => rfl
    | cons r0 r1 =>
      cases r1 with
      | nil => rfl
      | cons c0 r2 =>
        cases r2 with
        | cons _ _ => rfl
        | nil =>
          rw [hPSh] at hPLen hPPos hPOther hPAxLe
          cases hOSh : outShape with
          | nil => rw [hOSh] at hPLen; cases hPLen
          | cons mO rO1 =>
            cases rO1 with
            | nil => rw [hOSh] at hPLen; cases hPLen
            | cons kO rO2 =>
              cases rO2 with
              | cons _ _ => rw [hOSh] at hPLen; cases hPLen
              | nil =>
                rw [hOSh] at hOutPos hAxLtOut hPOther hPAxLe
                have hO1 : 0 < mO ∧ 0 < kO := by simp at hOutPos; exact hOutPos
                have hM1 : mO = 1 := by
                  have hN := hNot2D mO kO hOSh; omega
                have hR0Le : r0 ≤ 1 := by
                  by_cases hAx0 : ax = 0
                  · rw [hAx0] at hPAxLe; simpa [hM1] using hPAxLe
                  · have := hPOther 0 (by simp) (Ne.symm hAx0); simp [hM1] at this; omega
                unfold onnxShapeToCoreShape
                have hF : (decide (r0 ≥ 2) && decide (c0 ≥ 1)) = false := by
                  have : decide (r0 ≥ 2) = false := decide_eq_false (by omega)
                  simp [this]
                simp [hF]
  -- Dispatch on `inInfos` matching `lowerConcat`
  cases hInf : inInfos with
  | nil =>
    cases hTs : tsO with
    | nil => exact absurd hTs hTsNE
    | cons _ _ => rw [hInf] at hLenInf; rw [hTs] at hLenTs; simp at hLenInf hLenTs; omega
  | cons p0 pRest =>
    cases pRest with
    | nil =>
      -- 1-input Concat
      rcases p0 with ⟨inVid, inSh0, isConst⟩
      simp only [hInf] at hS9
      have hTsSing : ∃ tv0, tsO = [tv0] := by
        cases tsO with
        | nil => simp [hInf] at hLenTs hLenInf; omega
        | cons a tl =>
          cases tl with
          | nil => exact ⟨a, rfl⟩
          | cons _ _ => simp [hInf] at hLenTs hLenInf; omega
      rcases hTsSing with ⟨tv0, hTsEq⟩
      have hAt0 := hAt 0 (by simp [hInf, Array.length_toList] at hLenInf ⊢; omega) (by simp [hTsEq]) (by simp [hInf])
      simp only [hTsEq, hInf, List.getElem_cons_zero] at hAt0
      rcases hAt0 with ⟨hLu0, hOnnx0, hCore0, hSh0, _⟩
      have hInName0 : nd.inputs.toList[0]'(by simp [hInf, Array.length_toList] at hLenInf ⊢; omega) = nd.inputs[0]! := by
        have hGt : 0 < nd.inputs.size := by simp [hInf, Array.length_toList] at hLenInf; omega
        simp [hGt]
      rw [hInName0] at hLu0 hOnnx0
      have hSinglePos : tv0.shape.all (· > 0) = true :=
        (hEachSh tv0.shape (by simp [hTsEq])).2.1
      have hSingleLen : ax < tv0.shape.length := by
        have := (hEachSh tv0.shape (by simp [hTsEq])).1
        omega
      have hYEqTv0 : yOnnx = tv0 := by
        rw [hTsEq] at hEvalCat
        exact Option.some.inj (hEvalCat.symm.trans (evalConcat_singleton hSingleLen hSinglePos))
      have hOutEqIn : outShape = tv0.shape := hYOnnxSh.symm.trans (congrArg TensorVal.shape hYEqTv0)
      cases hIsC : isConst with
      | true =>
        simp only [hIsC, ↓reduceIte] at hS9
        cases hSpec : lookupOnnxInitSpec inits nd.inputs[0]! with
        | none => simp [hSpec] at hS9
        | some spec =>
          simp only [hSpec] at hS9
          obtain ⟨⟨nvM, outVidM, ndsM⟩, hMat, hPure⟩ := except_bind_ok hS9
          cases hPure
          obtain ⟨envMid, hNvEq, hNextLe, hCorePos, hBytesSz, hNoLutM, hEvalM, hEnvMidSet, hFrLoM, hFrHiM, hMidAtOut⟩ :=
            materializeConstAsActivation_sim (envCore := envCore) hMat
          have hSpecOnnx := hInit nd.inputs[0]! spec hSpec
          have hTv0Spec : tv0 = { shape := spec.shape, data := fun idx => (f16BytesToWords spec.fp16Bytes).getD idx.val 0x0000 } :=
            Option.some.inj (hOnnx0.symm.trans hSpecOnnx)
          have hTvCoreEq : ({
              shape := onnxShapeToCoreShape outShape
              data := fun idx => (f16BytesToWords spec.fp16Bytes).getD idx.val 0x0000
            } : TensorVal UInt16) = liftOnnxToCoreTensorVal yOnnx := by
            subst yOnnx
            apply tensorVal_ext_u16
            · rw [liftOnnxToCoreTensorVal_shape, hYOnnxSh]
            · intro i h1 h2
              have h2' : i < shapeProd tv0.shape := by rw [← hOutEqIn]; simpa [shapeProd_onnxShapeToCoreShape] using h1
              rw [liftOnnxToCoreTensorVal_data tv0 i h2 h2']
              generalize hGen : tv0 = tG at hTv0Spec h2' ⊢
              subst hTv0Spec; rfl
          let envMidPre : Env CoreQuantScalar := fun v => if v == outVidM then envCore v else envMid v
          have hEnvMidEq : Env.set envMidPre outVidM (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx)) = envMid := by
            funext v
            by_cases hv : v = outVidM
            · subst hv; simp [Env.set, ← hTvCoreEq, hMidAtOut]
            · simp [Env.set, envMidPre, hv]
          have hEvalStep : evalNodes onnxCoreQuantSem envCore ndsM =
              some (Env.set envMidPre outVidM (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
            rw [hEnvMidEq]; exact hEvalM
          rw [hNvEq]
          exact lowerOnnxNodeResult_single (emitted := ndsM) (envMid := envMidPre) (nvMid := outVidM)
            hRel hNextLe
            (fun v hv => by
              dsimp only [envMidPre]
              split
              · rfl
              · exact hFrLoM v hv)
            (fun v hv => by
              dsimp only [envMidPre]
              by_cases hve : v = outVidM
              · simp [hve]
              · simp only [beq_false_of_ne hve, Bool.false_eq_true, ↓reduceIte]
                exact hFrHiM v (by omega))
            hYOnnxSh hOutDims hNotDupOnnx hEvalNd hEvalStep
            (fun hNN => ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore ndsM hNoLutM]; exact hEvalStep, hYNNFun hNN⟩)
      | false =>
        simp only [hIsC, Bool.false_eq_true, ↓reduceIte] at hS9 hCore0
        cases hS9
        let coreOutSh := onnxShapeToCoreShape outShape
        let coreNdDef : IRNode CoreOp := {
          name := if nd.name.isEmpty then outName else nd.name
          op := .reshape coreOutSh.toArray
          inputs := #[inVid]
          outputs := #[(nextVid, { shape := coreOutSh.toArray, dtype := .fp16 })]
        }
        have hEvalRsh : evalReshape coreOutSh.toArray (liftOnnxToCoreTensorVal tv0) =
            some (liftOnnxToCoreTensorVal yOnnx) := by
          unfold evalReshape
          have hProd : shapeProd coreOutSh.toArray.toList = shapeProd (liftOnnxToCoreTensorVal tv0).shape := by
            simp [coreOutSh, liftOnnxToCoreTensorVal_shape, hOutEqIn]
          have hPosArr : coreOutSh.toArray.all (· > 0) = true := by
            have hCP := onnxShapeToCoreShape_all_pos hOutPos
            rw [Array.all_eq_true]; intro i hi
            exact (List.all_eq_true.mp hCP) coreOutSh[i] (List.getElem_mem hi)
          rw [dite_eq_left hProd, ite_eq_left hPosArr]
          apply congrArg some
          subst hYEqTv0
          apply tensorVal_ext_u16 (by simp [coreOutSh, liftOnnxToCoreTensorVal_shape, hYOnnxSh])
          intro i h1 h2; rfl
        have hEvalOnnxStep : evalNodes onnxCoreQuantSem envCore [coreNdDef] =
            some (Env.set envCore nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
          have hNd := evalSingleOutputNode_sem onnxCoreQuantSem envCore coreNdDef
            [liftFp16Tensor (liftOnnxToCoreTensorVal tv0)] nextVid _ (liftOnnxToCoreTensorVal yOnnx) rfl
            (by simp [coreNdDef, lookupAll, hCore0])
            (by simp [coreNdDef, onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hEvalRsh])
            (by simp [coreOutSh, liftOnnxToCoreTensorVal_shape, hYOnnxSh])
          simp [evalNodes, hNd]
        exact lowerOnnxNodeResult_single (emitted := [coreNdDef]) (envMid := envCore)
          hRel (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ => rfl) hYOnnxSh hOutDims hNotDupOnnx
          hEvalNd hEvalOnnxStep
          (fun hNN =>
            ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore [coreNdDef]
                      (fun x hx a hOp => by simp only [List.mem_singleton] at hx; subst hx; cases hOp)]
                exact hEvalOnnxStep,
             hYNNFun hNN⟩)
    | cons p1 pRest2 =>
      -- 2+ inputs Concat
      have hAxDef : (if rawAxis < 0 then rawAxis + (p0.2.1.length : Int) else rawAxis).toNat = ax := by
        simp [ax, normAxis, rank, firstShape, hInf]
      simp only [hInf] at hS9
      rw [← hInf, hAxDef] at hS9
      cases hMode : classifyConcatMode ax (inInfos.map (·.2.1)) outShape with
      | h1w cO wO =>
        rw [hMode] at hS9
        obtain ⟨hOutSh, hAx3⟩ := classifyConcatMode_h1w hMode
        obtain ⟨⟨nvP, prepVids, prepNds⟩, hPrep, hPure⟩ := except_bind_ok hS9
        let baseName := if nd.name.isEmpty then outName else nd.name
        cases hEmitTr : emitChunkedTransposeHW baseName nvP cO wO 1 (nvP + 1) with
        | mk nvTr pairTr =>
          cases pairTr with
          | mk outVidTr trNds =>
            rw [show (if nd.name.isEmpty then outName else nd.name) = baseName from rfl, hEmitTr] at hPure
            dsimp only at hPure
            cases hPure
            rw [hAx3] at hEvalCat hEachSh
            have hOutPos' : 0 < cO ∧ 0 < wO := by
              rw [hOutSh] at hOutPos; simp at hOutPos; exact hOutPos
            have hNamedLen : ((nd.inputs.toList.zip inInfos).map
                fun (nm, (vid, sh, isC)) => (nm, vid, sh, isC)).length = tsO.length := by
              simp [hLenInf, hLenTs]
            have hAtH1W : ∀ (i : Nat) (hi : i < ((nd.inputs.toList.zip inInfos).map
                  fun (nm, (vid, sh, isC)) => (nm, vid, sh, isC)).length),
                let (nm, vid, sh, isC) := ((nd.inputs.toList.zip inInfos).map
                  fun (nm, (vid, sh, isC)) => (nm, vid, sh, isC))[i]'hi
                let tv := tsO[i]'(hNamedLen ▸ hi)
                vid < nextVid ∧
                onnxValEnvLookup envOnnx nm = some tv ∧
                envCore vid = some (liftFp16Tensor (if isC then tv else liftOnnxToCoreTensorVal tv)) ∧
                tv.shape = sh ∧ sh.getD 1 0 = cO ∧ sh.all (· > 0) = true := by
              intro i hi
              have hi1 : i < nd.inputs.toList.length := by simp [hLenInf] at hi; omega
              have hi2 : i < tsO.length := hLenTs.symm ▸ hi1
              have hi3 : i < inInfos.length := hLenInf.symm ▸ hi1
              obtain ⟨_, hO, hC, hS, hVLt⟩ := hAt i hi1 hi2 hi3
              have hMemSh : tsO[i].shape ∈ tsO.map (·.shape) := List.mem_map_of_mem (List.getElem_mem hi2)
              obtain ⟨_, hPosI, hOtherI, _⟩ := hEachSh tsO[i].shape hMemSh
              have hC1 : tsO[i].shape.getD 1 0 = cO := by
                have := hOtherI 1 (by rw [hOutSh]; simp) (by decide)
                simpa [hOutSh] using this
              simp only [List.getElem_map, List.getElem_zip]
              exact ⟨hVLt, hO, hC, hS, hS ▸ hC1, hS ▸ hPosI⟩
            obtain ⟨envMid1, ts', hLeP, hNoLutP, hEvalP, hLuP, hFrLoP, hFrHiP, hCorresp⟩ :=
              prepareConcatH1WInputs_sim hOutPos'.1 hPrep hNamedLen hAtH1W hInit
            obtain ⟨y2, hCat2, hY2Sh, hRshY⟩ :=
              evalConcat_h1w_reshape_eq cO wO hOutPos'.1 hOutPos'.2 tsO ts' hTsNE hCorresp yOnnx
                hEvalCat (hYOnnxSh.trans hOutSh)
            have hLiftY : liftOnnxToCoreTensorVal yOnnx = yOnnx :=
              liftOnnxToCoreTensorVal_eq_self yOnnx (by rw [hYOnnxSh, hOutSh]; rfl)
            let catNode : IRNode CoreOp := {
              name := s!"{baseName}_cat2"
              op := .concat 2
              inputs := prepVids.toArray
              outputs := #[(nvP, { shape := #[1, cO, wO, 1], dtype := .fp16 })]
            }
            have hTrY : evalTranspose #[0, 1, 3, 2] y2 = some yOnnx := by
              obtain ⟨yT, hTrT, hYTSh, hYTData⟩ :=
                evalTranspose_0132_hw1 hOutPos'.1 hOutPos'.2 y2 hY2Sh
              have hEqY : yT = yOnnx := by
                apply tensorVal_ext_u16 (hYTSh.trans (hYOnnxSh.trans hOutSh).symm)
                intro i h1 h2
                have h1' : i < shapeProd y2.shape := by
                  rw [hY2Sh]; rw [hYTSh] at h1; simpa [shapeProd] using h1
                rw [← hYTData i h1' h1]
                unfold evalReshape at hRshY
                split at hRshY
                · split at hRshY
                  · cases hRshY; rfl
                  · cases hRshY
                · cases hRshY
              rw [← hEqY]; exact hTrT
            let envMid2 := Env.set envMid1 nvP (liftFp16Tensor y2)
            have hNdCat : evalNode onnxCoreQuantSem envMid1 catNode = some envMid2 :=
              evalSingleOutputNode_sem onnxCoreQuantSem envMid1 catNode (ts'.map liftFp16Tensor) nvP _ y2 rfl
                (by simpa [catNode] using hLuP)
                (by simp [catNode, onnxCoreQuantSem, mkCoreSemantics, evalConcat_liftFp16Tensor hCat2])
                (by simpa using hY2Sh)
            obtain ⟨envMid3, hNvTrEq, hLeTr, hNoLutTr, hEvalTrNds, hFrLoTr, hFrHiTr⟩ :=
              emitChunkedTransposeHW_sim (envCore := envMid2) hEmitTr hOutPos'.1 hOutPos'.2 (by decide)
                (by omega) (by simp [envMid2, Env.set]) hY2Sh hTrY
            have hEvalOnnxStep : evalNodes onnxCoreQuantSem envCore (prepNds ++ [catNode] ++ trNds) =
                some (Env.set envMid3 outVidTr (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
              rw [hLiftY, evalNodes_append, evalNodes_append, hEvalP]
              simp only [Option.bind_some, evalNodes, hNdCat]
              exact hEvalTrNds
            have hNoLutAll : ∀ x ∈ prepNds ++ [catNode] ++ trNds, ∀ a, x.op ≠ .lut a := by
              intro x hx a hOp
              rcases List.mem_append.mp hx with h1 | h2
              · rcases List.mem_append.mp h1 with h1a | h1b
                · exact hNoLutP x h1a a hOp
                · rcases List.mem_singleton.mp h1b with rfl; cases hOp
              · exact hNoLutTr x h2 a hOp
            rw [hNvTrEq]
            exact lowerOnnxNodeResult_single (emitted := prepNds ++ [catNode] ++ trNds) (envMid := envMid3) (nvMid := outVidTr)
              hRel (by omega)
              (fun v hv => by
                rw [hFrLoTr v (by omega)]
                simp only [envMid2, Env.set, beq_false_of_ne (by omega : v ≠ nvP)]
                exact hFrLoP v hv)
              (fun v hv => by
                rw [hFrHiTr v hv]
                simp only [envMid2, Env.set, beq_false_of_ne (by omega : v ≠ nvP)]
                exact hFrHiP v (by omega))
              hYOnnxSh hOutDims hNotDupOnnx hEvalNd hEvalOnnxStep
              (fun hNN => ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore _ hNoLutAll]; exact hEvalOnnxStep,
                hYNNFun hNN⟩)
      | lift2D m k =>
        rw [hMode] at hS9
        obtain ⟨hOutSh, h2D⟩ := classifyConcatMode_lift2D hMode
        obtain ⟨⟨nvP, prepVids, prepNds⟩, hPrep, hPure⟩ := except_bind_ok hS9
        cases hPure
        have hD0Ge : 2 ≤ m := (Bool.and_eq_true _ _ |>.mp h2D |> And.left |> of_decide_eq_true)
        have hD1Pos : 0 < k := (Bool.and_eq_true _ _ |>.mp h2D |> And.right |> of_decide_eq_true)
        have hNamedLen : ((nd.inputs.toList.zip inInfos).map
            fun (nm, (vid, sh, isC)) => (nm, vid, sh, isC)).length = tsO.length := by
          simp [hLenInf, hLenTs]
        have hAt2D : ∀ (i : Nat) (hi : i < ((nd.inputs.toList.zip inInfos).map
              fun (nm, (vid, sh, isC)) => (nm, vid, sh, isC)).length),
            let (nm, vid, sh, isC) := ((nd.inputs.toList.zip inInfos).map
              fun (nm, (vid, sh, isC)) => (nm, vid, sh, isC))[i]'hi
            let tv := tsO[i]'(hNamedLen ▸ hi)
            vid < nextVid ∧
            onnxValEnvLookup envOnnx nm = some tv ∧
            envCore vid = some (liftFp16Tensor (if isC then tv else liftOnnxToCoreTensorVal tv)) ∧
            tv.shape = sh ∧ sh.length = 2 ∧ sh.all (· > 0) = true := by
          intro i hi
          have hi1 : i < nd.inputs.toList.length := by simp [hLenInf] at hi; omega
          have hi2 : i < tsO.length := hLenTs.symm ▸ hi1
          have hi3 : i < inInfos.length := hLenInf.symm ▸ hi1
          obtain ⟨_, hO, hC, hS, hVLt⟩ := hAt i hi1 hi2 hi3
          have hMemSh : tsO[i].shape ∈ tsO.map (·.shape) := List.mem_map_of_mem (List.getElem_mem hi2)
          obtain ⟨hLen2, hPosI, _, _⟩ := hEachSh tsO[i].shape hMemSh
          rw [hOutSh] at hLen2
          simp only [List.getElem_map, List.getElem_zip]
          exact ⟨hVLt, hO, hC, hS, hS ▸ hLen2, hS ▸ hPosI⟩
        obtain ⟨envMid, ts', hLeP, hNoLutP, hEvalP, hLuP, hFrLoP, hFrHiP, hCorresp⟩ :=
          prepareConcat2DInputs_sim hPrep hNamedLen hAt2D hInit
        have hAxLt2 : ax < 2 := by rw [hOutSh] at hAxLtOut; exact hAxLtOut
        have hCatLift : evalConcat (ax + 1) ts' = some (liftOnnxToCoreTensorVal yOnnx) :=
          evalConcat_2d_lift_eq ax m k hAxLt2 hD0Ge hD1Pos tsO ts' hTsNE hCorresp yOnnx hEvalCat
            (hYOnnxSh.trans hOutSh)
        let catNode : IRNode CoreOp := {
          name := if nd.name.isEmpty then outName else nd.name
          op := .concat (ax + 1)
          inputs := prepVids.toArray
          outputs := #[(nvP, { shape := #[1, m, k], dtype := .fp16 })]
        }
        have hNdCat : evalNode onnxCoreQuantSem envMid catNode =
            some (Env.set envMid nvP (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) :=
          evalSingleOutputNode_sem onnxCoreQuantSem envMid catNode (ts'.map liftFp16Tensor) nvP _
            (liftOnnxToCoreTensorVal yOnnx) rfl
            (by simpa [catNode] using hLuP)
            (by simp [catNode, onnxCoreQuantSem, mkCoreSemantics, evalConcat_liftFp16Tensor hCatLift])
            (by simp [liftOnnxToCoreTensorVal_shape, hYOnnxSh, hOutSh, onnxShapeToCoreShape, h2D])
        let stP := (CoreMacroState.init hRel).appendNoLut hLeP hNoLutP hEvalP hFrLoP hFrHiP
        exact stP.finishSingleNoLut hRel hYOnnxSh hOutDims hNotDupOnnx hEvalNd catNode
          (fun _ h => by cases h) hNdCat hYNNFun
      | direct =>
        rw [hMode] at hS9
        unfold emitDirectConcat at hS9
        cases hS9
        obtain ⟨hNLIn, hNLOut⟩ := hNoLiftOf (classifyConcatMode_direct_not2D hMode)
        exact lowerConcatDirect_sim hOutDims hNotDupOnnx hCoreIns hNLIn hNLOut
          (hLenTs.trans hLenInf.symm) hEvalNd hEvalCat hYOnnxSh hYNNFun hRel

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
-- 4. `lowerTranspose_sim`
-- ============================================================================

theorem lowerTranspose_sim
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
    (hOpTr : nd.opType = "Transpose")
    (hStep : lowerTranspose nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds deqEnv envOnnx envCore := by
  unfold lowerTranspose at hStep
  obtain ⟨hArity, hS1⟩ := except_ite_throw_ok hStep
  obtain ⟨perm?, hPermAttr, hS2⟩ := except_bind_ok hS1
  obtain ⟨⟨⟩, hFresh, hS3⟩ := except_bind_ok hS2
  obtain ⟨hOutNonEmpty, hNotDup⟩ := checkOutFresh_ok hFresh
  obtain ⟨⟨inVid, inShape⟩, hInAct, hS4⟩ := except_bind_ok hS3
  obtain ⟨hPosNeg, hS5⟩ := except_ite_throw_ok hS4
  have hPos : inShape.all (· > 0) = true := by simpa only [Bool.not_eq_false'] using hPosNeg
  obtain ⟨perm, hResPerm, hS6⟩ := except_bind_ok hS5
  obtain ⟨hOutDimsNone, hS7⟩ := except_ite_throw_ok hS6
  let outShape := transposeShape inShape perm
  have hOutDims : (onnxShapeToDims? outShape).isSome = true := by
    cases h : onnxShapeToDims? outShape with
    | none => rw [h] at hOutDimsNone; cases hOutDimsNone
    | some _ => rfl
  have hLu := lookupActivation_ok hInAct
  obtain ⟨hInVidLt, tvIn, hOnnxIn, hCoreIn, hTvSh, _⟩ := hRel.2.1 nd.inputs[0]! inVid inShape false hLu
  simp only [Bool.false_eq_true, ↓reduceIte] at hCoreIn
  have hResPermO : resolveOnnxTransposePerm tvIn.shape.length perm? = .ok perm := by
    rw [hTvSh]; exact hResPerm
  obtain ⟨hValPerm, hSzPerm, yOnnx, hEvalTr, hYSh, hYNN⟩ :=
    evalTranspose_exists_of_resolve (hTvSh.symm ▸ hPos) hResPermO
  have hYOutSh : yOnnx.shape = outShape := hYSh.trans (by rw [hTvSh])
  let outName := nd.outputs[0]!
  have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
    rw [← hRel.1 outName]; exact hNotDup
  have hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
      .ok (((outName, yOnnx) :: envOnnx), int64Inits, deqEnv) := by
    unfold evalOnnxNode
    simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ, hDisjD, hOpTr]
    unfold evalOnnxTranspose
    simp only [bind, Except.bind, hArity, hPermAttr, outName, hOutNonEmpty, hNotDupOnnx,
      Bool.false_eq_true, ↓reduceIte, hOnnxIn, hResPermO, hEvalTr, pure, Except.pure]
  have hYNNFun : AllNonNaN mp envOnnx → ∀ idx, isF16NaN (yOnnx.data idx) = false :=
    fun hNN => hYNN (allNonNaN_val hNN hLu hOnnxIn)
  have hOutShapeLen : outShape.length = inShape.length := by
    simp [outShape, transposeShape, hSzPerm, hTvSh]
  cases hInSh : inShape with
  | nil => rw [hInSh] at hS7; simp only at hS7; cases hS7
  | cons d0 r0 =>
    cases r0 with
    | nil => rw [hInSh] at hS7; simp only at hS7; cases hS7
    | cons d1 r1 =>
      cases r1 with
      | nil =>
        -- 2D `[d0, d1]`
        rw [hInSh] at hS7 hPos hTvSh
        have hPos2 : 0 < d0 ∧ 0 < d1 := by simp at hPos; exact hPos
        have hSz2 : perm.size = 2 := by simpa [hTvSh] using hSzPerm
        by_cases hFlat : (perm == #[0, 1] || d0 == 1 || d1 == 1) = true
        · simp only [hFlat, ↓reduceIte] at hS7
          cases hS7
          have hCase : perm = #[0, 1] ∨ d0 = 1 ∨ d1 = 1 := by
            simp only [Bool.or_eq_true, beq_iff_eq] at hFlat
            rcases hFlat with (h1 | h2) | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr h3)
          have hEvalRsh := evalTranspose_2d_flat_id hTvSh hPos2.1 hPos2.2 hValPerm hSz2 hCase hEvalTr
          rw [hYOutSh] at hEvalRsh
          let coreOutSh := onnxShapeToCoreShape outShape
          let coreNdDef : IRNode CoreOp := {
            name := if nd.name.isEmpty then outName else nd.name
            op := .reshape coreOutSh.toArray
            inputs := #[inVid]
            outputs := #[(nextVid, { shape := coreOutSh.toArray, dtype := .fp16 })]
          }
          have hNd := evalSingleOutputNode_sem onnxCoreQuantSem envCore coreNdDef
            [liftFp16Tensor (liftOnnxToCoreTensorVal tvIn)] nextVid _ (liftOnnxToCoreTensorVal yOnnx) rfl
            (by simp [coreNdDef, lookupAll, hCoreIn])
            (by simp [coreNdDef, coreOutSh, onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hEvalRsh])
            (by simp [coreOutSh, liftOnnxToCoreTensorVal_shape, hYOutSh])
          simpa [hInSh, outShape, outName, coreOutSh, coreNdDef] using
            (CoreMacroState.init hRel).finishSingleNoLut hRel hYOutSh hOutDims hNotDupOnnx hEvalNd coreNdDef
              (fun _ h => by cases h) hNd hYNNFun
        · have hFlatF : (perm == #[0, 1] || d0 == 1 || d1 == 1) = false := Bool.eq_false_iff.mpr hFlat
          simp only [hFlatF, Bool.false_eq_true, ↓reduceIte] at hS7
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hFlatF
          have hGe : 2 ≤ d0 ∧ 2 ≤ d1 := by omega
          have hEvalTr3 := evalTranspose_2d_lift hTvSh hGe.1 hGe.2 hValPerm hSz2 hFlatF.1.1 hEvalTr
          have hPerm10 : perm = #[1, 0] :=
            (validPerm_size2 hValPerm hSz2).resolve_left hFlatF.1.1
          have hOut2D : outShape = [d1, d0] := by simp [outShape, hInSh, hPerm10, transposeShape]
          by_cases hMLe : d0 ≤ 128
          · simp only [hMLe, ↓reduceIte] at hS7
            cases hS7
            let coreNdDef : IRNode CoreOp := {
              name := if nd.name.isEmpty then outName else nd.name
              op := .transpose #[0, 2, 1]
              inputs := #[inVid]
              outputs := #[(nextVid, { shape := #[1, d1, d0], dtype := .fp16 })]
            }
            have hNd := evalSingleOutputNode_sem onnxCoreQuantSem envCore coreNdDef
              [liftFp16Tensor (liftOnnxToCoreTensorVal tvIn)] nextVid _ (liftOnnxToCoreTensorVal yOnnx) rfl
              (by simp [coreNdDef, lookupAll, hCoreIn])
              (by simp [coreNdDef, onnxCoreQuantSem, mkCoreSemantics, evalTranspose_liftFp16Tensor _ _ _ hEvalTr3])
              (by simp [liftOnnxToCoreTensorVal_shape, hYOutSh, hOut2D, onnxShapeToCoreShape, hGe.2, show 1 ≤ d0 by omega])
            simpa [hInSh, outShape, outName, coreNdDef] using
              (CoreMacroState.init hRel).finishSingleNoLut hRel hYOutSh hOutDims hNotDupOnnx hEvalNd coreNdDef
                (fun _ h => by cases h) hNd hYNNFun
          · simp only [hMLe, ↓reduceIte] at hS7
            let baseName := if nd.name.isEmpty then outName else nd.name
            cases hEmit : emitChunkedTranspose3DCW baseName inVid d0 d1 nextVid with
            | mk nvTr pairTr =>
              cases pairTr with
              | mk outVidTr trNds =>
                rw [hEmit] at hS7; dsimp only at hS7; cases hS7
                have hInCoreSh : (liftOnnxToCoreTensorVal tvIn).shape = [1, d0, d1] := by
                  simp [liftOnnxToCoreTensorVal_shape, hTvSh, onnxShapeToCoreShape, hGe.1, show 1 ≤ d1 by omega]
                obtain ⟨envMid, hNvEq, hLeOut, hNoLut, hEvalOnnxStep, hFrLo, hFrHi⟩ :=
                  emitChunkedTranspose3DCW_sim hEmit (by omega) (by omega) hInVidLt hCoreIn hInCoreSh hEvalTr3
                rw [hNvEq]
                simpa [outShape, hInSh] using
                  lowerOnnxNodeResult_single (emitted := coreNds) (envMid := envMid) (nvMid := outVidTr)
                    hRel hLeOut hFrLo hFrHi (by simpa [outShape, hInSh] using hYOutSh)
                    (by simpa [outShape, hInSh] using hOutDims) hNotDupOnnx hEvalNd hEvalOnnxStep
                    (fun hNN =>
                      ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore coreNds hNoLut]
                          exact hEvalOnnxStep,
                       hYNNFun hNN⟩)
      | cons d2 r2 =>
        cases r2 with
        | nil =>
          -- 3D `[d0, d1, d2]`
          rw [hInSh] at hS7 hPos hTvSh hOutShapeLen
          have hPos3 : 0 < d0 ∧ 0 < d1 ∧ 0 < d2 := by simp at hPos; exact ⟨hPos.1, hPos.2.1, hPos.2.2⟩
          have hLiftIn : liftOnnxToCoreTensorVal tvIn = tvIn :=
            liftOnnxToCoreTensorVal_eq_self tvIn (by rw [hTvSh]; rfl)
          have hLiftY : liftOnnxToCoreTensorVal yOnnx = yOnnx :=
            liftOnnxToCoreTensorVal_eq_self yOnnx (by
              rw [hYOutSh]
              cases hO : outShape with
              | nil => rw [hO] at hOutShapeLen; cases hOutShapeLen
              | cons a t1 =>
                cases t1 with
                | nil => rw [hO] at hOutShapeLen; cases hOutShapeLen
                | cons b t2 =>
                  cases t2 with
                  | nil => rw [hO] at hOutShapeLen; cases hOutShapeLen
                  | cons c t3 => rfl)
          rw [hLiftIn] at hCoreIn
          by_cases hP012 : (perm == #[0, 1, 2]) = true
          · simp only [hP012, ↓reduceIte] at hS7
            cases hS7
            let coreNdDef : IRNode CoreOp := {
              name := if nd.name.isEmpty then outName else nd.name
              op := .transpose perm
              inputs := #[inVid]
              outputs := #[(nextVid, { shape := outShape.toArray, dtype := .fp16 })]
            }
            have hNd := evalSingleOutputNode_sem onnxCoreQuantSem envCore coreNdDef
              [liftFp16Tensor tvIn] nextVid _ yOnnx rfl
              (by simp [coreNdDef, lookupAll, hCoreIn])
              (by simp [coreNdDef, onnxCoreQuantSem, mkCoreSemantics, evalTranspose_liftFp16Tensor _ _ _ hEvalTr])
              (by simpa using hYOutSh)
            simpa [hInSh, outShape, outName, coreNdDef] using
              (CoreMacroState.init hRel).finishSingleNoLut hRel hYOutSh hOutDims hNotDupOnnx hEvalNd coreNdDef
                (fun _ h => by cases h) (by rwa [hLiftY]) hYNNFun
          · have hP012F : (perm == #[0, 1, 2]) = false := Bool.eq_false_iff.mpr hP012
            simp only [hP012F, Bool.false_eq_true, ↓reduceIte] at hS7
            by_cases hP021 : (perm == #[0, 2, 1]) = true
            · simp only [hP021, ↓reduceIte] at hS7
              have hPermEq : perm = #[0, 2, 1] := beq_iff_eq.mp hP021
              by_cases hMLe : d1 ≤ 128
              · simp only [hMLe, ↓reduceIte] at hS7
                cases hS7
                let coreNdDef : IRNode CoreOp := {
                  name := if nd.name.isEmpty then outName else nd.name
                  op := .transpose perm
                  inputs := #[inVid]
                  outputs := #[(nextVid, { shape := outShape.toArray, dtype := .fp16 })]
                }
                have hNd := evalSingleOutputNode_sem onnxCoreQuantSem envCore coreNdDef
                  [liftFp16Tensor tvIn] nextVid _ yOnnx rfl
                  (by simp [coreNdDef, lookupAll, hCoreIn])
                  (by simp [coreNdDef, onnxCoreQuantSem, mkCoreSemantics, evalTranspose_liftFp16Tensor _ _ _ hEvalTr])
                  (by simpa using hYOutSh)
                simpa [hInSh, outShape, outName, coreNdDef] using
                  (CoreMacroState.init hRel).finishSingleNoLut hRel hYOutSh hOutDims hNotDupOnnx hEvalNd coreNdDef
                    (fun _ h => by cases h) (by rwa [hLiftY]) hYNNFun
              · simp only [hMLe, ↓reduceIte] at hS7
                let baseName := if nd.name.isEmpty then outName else nd.name
                by_cases hH1 : (d0 == 1) = true
                · simp only [hH1, ↓reduceIte] at hS7
                  have hD01 : d0 = 1 := beq_iff_eq.mp hH1; subst hD01
                  cases hEmit : emitChunkedTranspose3DCW baseName inVid d1 d2 nextVid with
                  | mk nvTr pairTr =>
                    cases pairTr with
                    | mk outVidTr trNds =>
                      rw [hEmit] at hS7; dsimp only at hS7; cases hS7
                      obtain ⟨envMid, hNvEq, hLeOut, hNoLut, hEvalOnnxStep, hFrLo, hFrHi⟩ :=
                        emitChunkedTranspose3DCW_sim hEmit hPos3.2.1 hPos3.2.2 hInVidLt hCoreIn hTvSh (hPermEq ▸ hEvalTr)
                      rw [← hLiftY] at hEvalOnnxStep; rw [hNvEq]
                      simpa [outShape, hInSh] using
                        lowerOnnxNodeResult_single (emitted := coreNds) (envMid := envMid) (nvMid := outVidTr)
                          hRel hLeOut hFrLo hFrHi (by simpa [outShape, hInSh] using hYOutSh)
                          (by simpa [outShape, hInSh] using hOutDims) hNotDupOnnx hEvalNd hEvalOnnxStep
                          (fun hNN =>
                            ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore coreNds hNoLut]
                                exact hEvalOnnxStep,
                             hYNNFun hNN⟩)
                · simp only [Bool.eq_false_iff.mpr hH1, Bool.false_eq_true, ↓reduceIte] at hS7
                  cases hEmit : emitChunkedTranspose3DBatched baseName inVid d0 d1 d2 nextVid with
                  | mk nvTr pairTr =>
                    cases pairTr with
                    | mk outVidTr trNds =>
                      rw [hEmit] at hS7; dsimp only at hS7; cases hS7
                      obtain ⟨envMid, hNvEq, hLeOut, hNoLut, hEvalOnnxStep, hFrLo, hFrHi⟩ :=
                        emitChunkedTranspose3DBatched_sim hEmit hPos3.1 hPos3.2.1 hPos3.2.2 hInVidLt hCoreIn hTvSh (hPermEq ▸ hEvalTr)
                      rw [← hLiftY] at hEvalOnnxStep; rw [hNvEq]
                      simpa [outShape, hInSh] using
                        lowerOnnxNodeResult_single (emitted := coreNds) (envMid := envMid) (nvMid := outVidTr)
                          hRel hLeOut hFrLo hFrHi (by simpa [outShape, hInSh] using hYOutSh)
                          (by simpa [outShape, hInSh] using hOutDims) hNotDupOnnx hEvalNd hEvalOnnxStep
                          (fun hNN =>
                            ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore coreNds hNoLut]
                                exact hEvalOnnxStep,
                             hYNNFun hNN⟩)
            · have hP021F : (perm == #[0, 2, 1]) = false := Bool.eq_false_iff.mpr hP021
              simp only [hP021F, Bool.false_eq_true, ↓reduceIte] at hS7
              let baseName := if nd.name.isEmpty then outName else nd.name
              have h3DVia4D : ∀ (perm4d trOutSh outSh3d : Array Nat) (t1 t2 : TensorVal UInt16),
                  evalReshape #[1, d1, 1, d2] tvIn = some t1 → t1.shape = [1, d1, 1, d2] →
                  evalTranspose perm4d t1 = some t2 → t2.shape = trOutSh.toList →
                  evalReshape outSh3d t2 = some yOnnx → outShape = outSh3d.toList →
                  (let (nv1', outVid', nds') := emitTranspose3DVia4D baseName inVid d1 d2 perm4d trOutSh outSh3d nextVid
                   (pure (nv1', (outName, outVid', outShape, false) :: mp, nds') : Except String _) = .ok (nv1, mp1, coreNds)) →
                  LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds deqEnv envOnnx envCore := by
                intro perm4d trOutSh outSh3d t1 t2 hRsh1 hT1Sh hTr2 hT2Sh hRshY hOut3d hEq
                unfold emitTranspose3DVia4D at hEq
                dsimp only at hEq
                cases hEq
                let r1Node : IRNode CoreOp := {
                  name := s!"{baseName}_r4d", op := .reshape #[1, d1, 1, d2], inputs := #[inVid]
                  outputs := #[(nextVid, { shape := #[1, d1, 1, d2], dtype := .fp16 })]
                }
                let trNode : IRNode CoreOp := {
                  name := s!"{baseName}_tr", op := .transpose perm4d, inputs := #[nextVid]
                  outputs := #[(nextVid + 1, { shape := trOutSh, dtype := .fp16 })]
                }
                let r2Node : IRNode CoreOp := {
                  name := baseName, op := .reshape outSh3d, inputs := #[nextVid + 1]
                  outputs := #[(nextVid + 2, { shape := outSh3d, dtype := .fp16 })]
                }
                let env1 := Env.set envCore nextVid (liftFp16Tensor t1)
                let env2 := Env.set env1 (nextVid + 1) (liftFp16Tensor t2)
                have hNd1 : evalNode onnxCoreQuantSem envCore r1Node = some env1 :=
                  evalSingleOutputNode_sem onnxCoreQuantSem envCore r1Node [liftFp16Tensor tvIn] nextVid _ t1 rfl
                    (by simp [r1Node, lookupAll, hCoreIn])
                    (by simp [r1Node, onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hRsh1])
                    (by simpa using hT1Sh)
                have hNd2 : evalNode onnxCoreQuantSem env1 trNode = some env2 :=
                  evalSingleOutputNode_sem onnxCoreQuantSem env1 trNode [liftFp16Tensor t1] (nextVid + 1) _ t2 rfl
                    (by simp [trNode, lookupAll, env1, Env.set])
                    (by simp [trNode, onnxCoreQuantSem, mkCoreSemantics, evalTranspose_liftFp16Tensor _ _ _ hTr2])
                    (by simpa using hT2Sh)
                have hNd3 : evalNode onnxCoreQuantSem env2 r2Node =
                    some (Env.set env2 (nextVid + 2) (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
                  rw [hLiftY]
                  exact evalSingleOutputNode_sem onnxCoreQuantSem env2 r2Node [liftFp16Tensor t2] (nextVid + 2) _ yOnnx rfl
                    (by simp [r2Node, lookupAll, env2, Env.set])
                    (by simp [r2Node, onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hRshY])
                    (by simpa [hOut3d] using hYOutSh)
                let st2 := (CoreMacroState.init hRel).stepNoLut r1Node _ (fun _ h => by cases h) hNd1
                  |>.stepNoLut trNode _ (fun _ h => by cases h) hNd2
                exact st2.finishSingleNoLut hRel hYOutSh hOutDims hNotDupOnnx hEvalNd r2Node
                  (fun _ h => by cases h) hNd3 hYNNFun
              by_cases h210 : (d0 == 1 && perm == #[2, 1, 0]) = true
              · simp only [h210, ↓reduceIte] at hS7
                simp only [Bool.and_eq_true, beq_iff_eq] at h210
                rcases h210 with ⟨rfl, rfl⟩
                obtain ⟨t1, t2, hRsh1, hT1Sh, hTr2, hT2Sh, hRshMid⟩ := evalTranspose_3d_h1_210_via4d hTvSh hPos3.2.1 hPos3.2.2
                exact h3DVia4D #[0, 3, 1, 2] #[1, d2, d1, 1] #[d2, d1, 1] t1 t2
                  hRsh1 hT1Sh hTr2 hT2Sh (hRshMid.trans hEvalTr)
                  (by simp [outShape, hInSh, transposeShape])
                  (by simpa [baseName, outName, outShape, hInSh] using hS7)
              · have h210F : (d0 == 1 && perm == #[2, 1, 0]) = false := Bool.eq_false_iff.mpr h210
                simp only [h210F, Bool.false_eq_true, ↓reduceIte] at hS7
                by_cases h120 : (d0 == 1 && perm == #[1, 2, 0]) = true
                · simp only [h120, ↓reduceIte] at hS7
                  simp only [Bool.and_eq_true, beq_iff_eq] at h120
                  rcases h120 with ⟨rfl, rfl⟩
                  obtain ⟨t1, t2, hRsh1, hT1Sh, hTr2, hT2Sh, hRshMid⟩ := evalTranspose_3d_h1_120_via4d hTvSh hPos3.2.1 hPos3.2.2
                  exact h3DVia4D #[0, 1, 3, 2] #[1, d1, d2, 1] #[d1, d2, 1] t1 t2
                    hRsh1 hT1Sh hTr2 hT2Sh (hRshMid.trans hEvalTr)
                    (by simp [outShape, hInSh, transposeShape])
                    (by simpa [baseName, outName, outShape, hInSh] using hS7)
                · have h120F : (d0 == 1 && perm == #[1, 2, 0]) = false := Bool.eq_false_iff.mpr h120
                  simp only [h120F, Bool.false_eq_true, ↓reduceIte] at hS7
                  by_cases hFlat3 : ((d0 == 1 && perm == #[1, 0, 2]) || (d2 == 1 && perm == #[2, 0, 1])) = true
                  · simp only [hFlat3, ↓reduceIte] at hS7
                    cases hS7
                    have hCase3 : (d0 = 1 ∧ (perm = #[1, 0, 2] ∨ perm = #[1, 2, 0])) ∨ (d2 = 1 ∧ perm = #[2, 0, 1]) := by
                      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hFlat3
                      rcases hFlat3 with ⟨h1, h2⟩ | hR
                      · exact Or.inl ⟨h1, Or.inl h2⟩
                      · exact Or.inr hR
                    have hEvalRsh : evalReshape outShape.toArray tvIn = some yOnnx := by
                      have h := evalTranspose_3d_flat_id hTvSh hPos3.1 hPos3.2.1 hPos3.2.2 hCase3
                      rw [hTvSh] at h; simpa [outShape, hInSh] using h.trans hEvalTr
                    let coreNdDef : IRNode CoreOp := {
                      name := if nd.name.isEmpty then outName else nd.name
                      op := .reshape outShape.toArray
                      inputs := #[inVid]
                      outputs := #[(nextVid, { shape := outShape.toArray, dtype := .fp16 })]
                    }
                    have hNd := evalSingleOutputNode_sem onnxCoreQuantSem envCore coreNdDef
                      [liftFp16Tensor tvIn] nextVid _ yOnnx rfl
                      (by simp [coreNdDef, lookupAll, hCoreIn])
                      (by simp [coreNdDef, onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hEvalRsh])
                      (by simpa using hYOutSh)
                    simpa [hInSh, outShape, outName, coreNdDef] using
                      (CoreMacroState.init hRel).finishSingleNoLut hRel hYOutSh hOutDims hNotDupOnnx hEvalNd coreNdDef
                        (fun _ h => by cases h) (by rwa [hLiftY]) hYNNFun
                  · have hFlat3F : ((d0 == 1 && perm == #[1, 0, 2]) || (d2 == 1 && perm == #[2, 0, 1])) = false := Bool.eq_false_iff.mpr hFlat3
                    simp [hFlat3F] at hS7
        | cons d3 r3 =>
          cases r3 with
          | cons _ _ => rw [hInSh] at hS7; simp only at hS7; cases hS7
          | nil =>
            -- 4D `[d0, d1, d2, d3]`
            cases hD0 : d0 with
            | zero => rw [hInSh, hD0] at hS7; simp only at hS7; cases hS7
            | succ d0' =>
              cases d0' with
              | succ _ => rw [hInSh, hD0] at hS7; simp only at hS7; cases hS7
              | zero =>
                rw [hInSh, hD0] at hS7 hPos hTvSh hOutShapeLen
                simp only [Nat.zero_add] at hS7 hPos hTvSh
                have hLiftIn : liftOnnxToCoreTensorVal tvIn = tvIn :=
                  liftOnnxToCoreTensorVal_eq_self tvIn (by rw [hTvSh]; rfl)
                have hLiftY : liftOnnxToCoreTensorVal yOnnx = yOnnx :=
                  liftOnnxToCoreTensorVal_eq_self yOnnx (by
                    rw [hYOutSh]
                    cases hO : outShape with
                    | nil => rw [hO] at hOutShapeLen; cases hOutShapeLen
                    | cons a t1 =>
                      cases t1 with
                      | nil => rw [hO] at hOutShapeLen; cases hOutShapeLen
                      | cons b t2 =>
                        cases t2 with
                        | nil => rw [hO] at hOutShapeLen; cases hOutShapeLen
                        | cons c t3 => rfl)
                rw [hLiftIn] at hCoreIn
                have hPos4 : 0 < d1 ∧ 0 < d2 ∧ 0 < d3 := by simp at hPos; exact ⟨hPos.1, hPos.2.1, hPos.2.2⟩
                let baseName := if nd.name.isEmpty then outName else nd.name
                have hEffExtract : ∃ effPerm : Array Nat,
                    evalTranspose effPerm tvIn = some yOnnx ∧
                    (let (nv1', outVid', nds') := emitTranspose4DCore baseName inVid d1 d2 d3 effPerm outShape nextVid
                     (pure (nv1', (outName, outVid', outShape, false) :: mp, nds') : Except String _) = .ok (nv1, mp1, coreNds)) := by
                  by_cases hP0 : (perm.getD 0 0 == 0) = true
                  · simp only [hP0, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hS7
                    exact ⟨perm, hEvalTr, by simpa [baseName, outName, outShape, hInSh, hD0, pure, Except.pure] using hS7⟩
                  · have hP0F : (perm.getD 0 0 == 0) = false := Bool.eq_false_iff.mpr hP0
                    simp only [hP0F, Bool.false_eq_true, ↓reduceIte] at hS7
                    by_cases hUnit : (([1, d1, d2, d3] : List Nat).getD (perm.getD 0 0) 0 == 1) = true
                    · simp only [hUnit, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hS7
                      have hUnitEq : tvIn.shape.getD (perm.getD 0 0) 0 = 1 := by rw [hTvSh]; exact beq_iff_eq.mp hUnit
                      let perm' := perm.map fun a => if a == perm.getD 0 0 then 0 else if a == 0 then perm.getD 0 0 else a
                      exact ⟨perm',
                        (evalTranspose_4d_swap_axis0 hTvSh (hTvSh.symm ▸ hPos) hValPerm (by simpa [hTvSh] using hSzPerm) hUnitEq).trans hEvalTr,
                        by simpa [perm', baseName, outName, outShape, hInSh, hD0, pure, Except.pure] using hS7⟩
                    · simp only [Bool.eq_false_iff.mpr hUnit, Bool.false_eq_true, ↓reduceIte,
                        throw, throwThe, MonadExceptOf.throw] at hS7
                      cases hS7
                rcases hEffExtract with ⟨effPerm, hEvalEffTr, hS8⟩
                unfold emitTranspose4DCore at hS8
                by_cases hP0132 : (effPerm == #[0, 1, 3, 2]) = true
                · simp only [hP0132, ↓reduceIte] at hS8
                  cases hEmit : emitChunkedTransposeHW baseName inVid d1 d2 d3 nextVid with
                  | mk nvTr pairTr =>
                    cases pairTr with
                    | mk outVidTr trNds =>
                      rw [hEmit] at hS8; dsimp only at hS8; cases hS8
                      have hPermEq : effPerm = #[0, 1, 3, 2] := beq_iff_eq.mp hP0132
                      obtain ⟨envMid, hNvEq, hLeOut, hNoLut, hEvalOnnxStep, hFrLo, hFrHi⟩ :=
                        emitChunkedTransposeHW_sim hEmit hPos4.1 hPos4.2.1 hPos4.2.2
                          hInVidLt hCoreIn hTvSh (hPermEq ▸ hEvalEffTr)
                      rw [← hLiftY] at hEvalOnnxStep
                      rw [hNvEq]
                      exact lowerOnnxNodeResult_single (emitted := coreNds) (envMid := envMid) (nvMid := outVidTr)
                        hRel hLeOut hFrLo hFrHi hYOutSh hOutDims hNotDupOnnx hEvalNd hEvalOnnxStep
                        (fun hNN =>
                          ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore coreNds hNoLut]
                              exact hEvalOnnxStep,
                           hYNNFun hNN⟩)
                · have hP0132F : (effPerm == #[0, 1, 3, 2]) = false := Bool.eq_false_iff.mpr hP0132
                  simp only [hP0132F, Bool.false_eq_true, ↓reduceIte] at hS8
                  by_cases hP0321 : (effPerm == #[0, 3, 2, 1]) = true
                  · simp only [hP0321, ↓reduceIte] at hS8
                    cases hEmit : emitChunkedTransposeC4D baseName inVid d1 d2 d3 d3 d2 #[0, 3, 2, 1] nextVid with
                    | mk nvTr pairTr =>
                      cases pairTr with
                      | mk outVidTr trNds =>
                        rw [hEmit] at hS8; dsimp only at hS8; cases hS8
                        have hPermEq : effPerm = #[0, 3, 2, 1] := beq_iff_eq.mp hP0321
                        obtain ⟨envMid, hNvEq, hLeOut, hNoLut, hEvalOnnxStep, hFrLo, hFrHi⟩ :=
                          emitChunkedTransposeC4D_sim hEmit hPos4.1 hPos4.2.1 hPos4.2.2
                            (Or.inl ⟨rfl, rfl, rfl⟩) hInVidLt hCoreIn hTvSh (hPermEq ▸ hEvalEffTr)
                        rw [← hLiftY] at hEvalOnnxStep; rw [hNvEq]
                        exact lowerOnnxNodeResult_single (emitted := coreNds) (envMid := envMid) (nvMid := outVidTr)
                          hRel hLeOut hFrLo hFrHi hYOutSh hOutDims hNotDupOnnx hEvalNd hEvalOnnxStep
                          (fun hNN =>
                            ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore coreNds hNoLut]
                                exact hEvalOnnxStep,
                             hYNNFun hNN⟩)
                  · have hP0321F : (effPerm == #[0, 3, 2, 1]) = false := Bool.eq_false_iff.mpr hP0321
                    simp only [hP0321F, Bool.false_eq_true, ↓reduceIte] at hS8
                    by_cases hP0231 : (effPerm == #[0, 2, 3, 1]) = true
                    · simp only [hP0231, ↓reduceIte] at hS8
                      cases hEmit : emitChunkedTransposeC4D baseName inVid d1 d2 d3 d2 d3 #[0, 2, 3, 1] nextVid with
                      | mk nvTr pairTr =>
                        cases pairTr with
                        | mk outVidTr trNds =>
                          rw [hEmit] at hS8; dsimp only at hS8; cases hS8
                          have hPermEq : effPerm = #[0, 2, 3, 1] := beq_iff_eq.mp hP0231
                          obtain ⟨envMid, hNvEq, hLeOut, hNoLut, hEvalOnnxStep, hFrLo, hFrHi⟩ :=
                            emitChunkedTransposeC4D_sim hEmit hPos4.1 hPos4.2.1 hPos4.2.2
                              (Or.inr ⟨rfl, rfl, rfl⟩) hInVidLt hCoreIn hTvSh (hPermEq ▸ hEvalEffTr)
                          rw [← hLiftY] at hEvalOnnxStep; rw [hNvEq]
                          exact lowerOnnxNodeResult_single (emitted := coreNds) (envMid := envMid) (nvMid := outVidTr)
                            hRel hLeOut hFrLo hFrHi hYOutSh hOutDims hNotDupOnnx hEvalNd hEvalOnnxStep
                            (fun hNN =>
                              ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore coreNds hNoLut]
                                  exact hEvalOnnxStep,
                               hYNNFun hNN⟩)
                    · have hP0231F : (effPerm == #[0, 2, 3, 1]) = false := Bool.eq_false_iff.mpr hP0231
                      simp only [hP0231F, Bool.false_eq_true, ↓reduceIte] at hS8
                      by_cases hP0312 : (effPerm == #[0, 3, 1, 2]) = true
                      · simp only [hP0312, ↓reduceIte] at hS8
                        cases hEmit : emitChunkedTransposeH312 baseName inVid d1 d2 d3 nextVid with
                        | mk nvTr pairTr =>
                          cases pairTr with
                          | mk outVidTr trNds =>
                            rw [hEmit] at hS8; dsimp only at hS8; cases hS8
                            have hPermEq : effPerm = #[0, 3, 1, 2] := beq_iff_eq.mp hP0312
                            obtain ⟨envMid, hNvEq, hLeOut, hNoLut, hEvalOnnxStep, hFrLo, hFrHi⟩ :=
                              emitChunkedTransposeH312_sim hEmit hPos4.1 hPos4.2.1 hPos4.2.2
                                hInVidLt hCoreIn hTvSh (hPermEq ▸ hEvalEffTr)
                            rw [← hLiftY] at hEvalOnnxStep; rw [hNvEq]
                            exact lowerOnnxNodeResult_single (emitted := coreNds) (envMid := envMid) (nvMid := outVidTr)
                              hRel hLeOut hFrLo hFrHi hYOutSh hOutDims hNotDupOnnx hEvalNd hEvalOnnxStep
                              (fun hNN =>
                                ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore coreNds hNoLut]
                                    exact hEvalOnnxStep,
                                 hYNNFun hNN⟩)
                      · have hP0312F : (effPerm == #[0, 3, 1, 2]) = false := Bool.eq_false_iff.mpr hP0312
                        simp only [hP0312F, Bool.false_eq_true, ↓reduceIte] at hS8
                        cases hS8
                        let coreNdDef : IRNode CoreOp := {
                          name := baseName
                          op := .transpose effPerm
                          inputs := #[inVid]
                          outputs := #[(nextVid, { shape := outShape.toArray, dtype := .fp16 })]
                        }
                        have hNd := evalSingleOutputNode_sem onnxCoreQuantSem envCore coreNdDef
                          [liftFp16Tensor tvIn] nextVid _ yOnnx rfl
                          (by simp [coreNdDef, lookupAll, hCoreIn])
                          (by simp [coreNdDef, onnxCoreQuantSem, mkCoreSemantics, evalTranspose_liftFp16Tensor _ _ _ hEvalEffTr])
                          (by simpa using hYOutSh)
                        simpa [hInSh, outShape, outName, coreNdDef] using
                          (CoreMacroState.init hRel).finishSingleNoLut hRel hYOutSh hOutDims hNotDupOnnx hEvalNd coreNdDef
                            (fun _ h => by cases h) (by rwa [hLiftY]) hYNNFun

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

-- ============================================================================
-- 6. `lowerMatMul_sim`
-- ============================================================================

private theorem validateCoreMatMulShapes_ok
    {aCoreSh bCoreSh outCoreSh aShape bShape outErrSh : List Nat}
    {rankTag : String} {isBcast : Bool}
    (h : validateCoreMatMulShapes aCoreSh bCoreSh outCoreSh aShape bShape rankTag isBcast outErrSh = .ok ()) :
    ∃ aD bD outD,
      logicalToDims? aCoreSh = some aD ∧
      logicalToDims? bCoreSh = some bD ∧
      logicalToDims? outCoreSh = some outD ∧
      (parseCoreMatmulModeLogical? false false 0x3c00 aCoreSh bCoreSh outCoreSh aD bD outD).isSome = true := by
  unfold validateCoreMatMulShapes at h
  cases hAD : logicalToDims? aCoreSh with
  | none => simp [hAD] at h
  | some aD =>
    simp only [hAD] at h
    cases hBD : logicalToDims? bCoreSh with
    | none => simp [hBD] at h
    | some bD =>
      simp only [hBD] at h
      cases hOutD : logicalToDims? outCoreSh with
      | none => simp [hOutD] at h
      | some outD =>
        simp only [hOutD] at h
        obtain ⟨hModeNone, _⟩ := except_ite_throw_ok h
        refine ⟨aD, bD, outD, rfl, rfl, rfl, ?_⟩
        cases hM : parseCoreMatmulModeLogical? false false 0x3c00 aCoreSh bCoreSh outCoreSh aD bD outD with
        | none => rw [hM] at hModeNone; cases hModeNone
        | some _ => rfl

private theorem lowerMatMulSingle_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode}
    {nextVid nv1 nv2 : Nat} {mp : OnnxLowerMap}
    {aNds bNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore env1 env2 : Env CoreQuantScalar}
    {aUse bUse : ValueId} {tvAOut tvBOut yOnnx : TensorVal UInt16}
    {outSh : List Nat} {outD : TensorDims}
    (hOutD : logicalToDims? outSh = some outD)
    (hLe1 : nextVid ≤ nv1) (hLe2 : nv1 ≤ nv2) (hAUseLt : aUse < nv1)
    (hNoLutA : ∀ x ∈ aNds, ∀ a, x.op ≠ .lut a)
    (hNoLutB : ∀ x ∈ bNds, ∀ a, x.op ≠ .lut a)
    (hEvalA : evalNodes onnxCoreQuantSem envCore aNds = some env1)
    (hEvalB : evalNodes onnxCoreQuantSem env1 bNds = some env2)
    (hEnv1A : env1 aUse = some (liftFp16Tensor tvAOut))
    (hEnv2B : env2 bUse = some (liftFp16Tensor tvBOut))
    (hFrLo1 : ∀ v, v < nextVid → env1 v = envCore v)
    (hFrHi1 : ∀ v, nv1 ≤ v → env1 v = envCore v)
    (hFrLo2 : ∀ v, v < nv1 → env2 v = env1 v)
    (hFrHi2 : ∀ v, nv2 ≤ v → env2 v = env1 v)
    (hEvalMm : evalCoreMatmulVal false false 0x3c00 tvAOut tvBOut { shape := outSh.toArray, dtype := .fp16 } = some [yOnnx])
    (hYSh : yOnnx.shape = outSh)
    (hYNN : ∀ idx, isF16NaN (yOnnx.data idx) = false)
    (hNotDupOnnx : (onnxValEnvLookup envOnnx nd.outputs[0]!).isSome = false)
    (hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
      .ok (((nd.outputs[0]!, yOnnx) :: envOnnx), int64Inits, deqEnv))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid (nv2 + 1) mp
      ((nd.outputs[0]!, nv2, outSh, false) :: mp)
      (aNds ++ bNds ++ [({
          name := if nd.name.isEmpty then nd.outputs[0]! else nd.name
          op := .matmul false false 0x3c00
          inputs := #[aUse, bUse]
          outputs := #[(nv2, { shape := outSh.toArray, dtype := .fp16 })]
        } : IRNode CoreOp)]) deqEnv envOnnx envCore := by
  have hEnv2A : env2 aUse = some (liftFp16Tensor tvAOut) := by rw [hFrLo2 aUse hAUseLt]; exact hEnv1A
  have hLiftY : liftOnnxToCoreTensorVal yOnnx = yOnnx :=
    liftOnnxToCoreTensorVal_of_logicalToDims (hYSh.symm ▸ hOutD)
  let outName := nd.outputs[0]!
  let mmNode : IRNode CoreOp := {
    name := if nd.name.isEmpty then outName else nd.name
    op := .matmul false false 0x3c00
    inputs := #[aUse, bUse]
    outputs := #[(nv2, { shape := outSh.toArray, dtype := .fp16 })]
  }
  have hNdMm : evalNode onnxCoreQuantSem env2 mmNode =
      some (Env.set env2 nv2 (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
    rw [hLiftY]
    exact evalSingleOutputNode_sem onnxCoreQuantSem env2 mmNode
      [liftFp16Tensor tvAOut, liftFp16Tensor tvBOut] nv2 _ yOnnx rfl
      (by simp [mmNode, lookupAll, hEnv2A, hEnv2B])
      (by simp [mmNode, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
            coreFp16QuantEvalCompute, unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor,
            coreFp16EvalCompute, hEvalMm])
      (by simpa using hYSh)
  let st2 := (CoreMacroState.init hRel).appendNoLut hLe1 hNoLutA hEvalA hFrLo1 hFrHi1
    |>.appendNoLut hLe2 hNoLutB hEvalB hFrLo2 hFrHi2
  simpa [List.append_assoc, mmNode, outName] using
    st2.finishSingleNoLut hRel hYSh (by rw [onnxShapeToDims?_of_logicalToDims? hOutD]; rfl)
      hNotDupOnnx hEvalNd mmNode (fun _ h => by cases h) hNdMm (fun _ => hYNN)

private theorem lowerMatMulDirect_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode}
    {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    {aVid bVid : ValueId} {aShape bShape outSh : List Nat} {aIsC bIsC : Bool}
    {rankTag : String} {tvA tvB : TensorVal UInt16}
    (hCore : lowerMatMulCore inits nextVid mp
      (if nd.name.isEmpty then nd.outputs[0]! else nd.name) nd.outputs[0]! nd.inputs[0]! nd.inputs[1]!
      aVid bVid aShape bShape aShape bShape outSh outSh aIsC bIsC none none rankTag = .ok (nv1, mp1, coreNds))
    (hALt : aVid < nextVid) (hBLt : bVid < nextVid)
    (hOnnxA : onnxValEnvLookup envOnnx nd.inputs[0]! = some tvA)
    (hOnnxB : onnxValEnvLookup envOnnx nd.inputs[1]! = some tvB)
    (hCoreA : envCore aVid = some (liftFp16Tensor (if aIsC then tvA else liftOnnxToCoreTensorVal tvA)))
    (hCoreB : envCore bVid = some (liftFp16Tensor (if bIsC then tvB else liftOnnxToCoreTensorVal tvB)))
    (hShA : tvA.shape = aShape) (hShB : tvB.shape = bShape)
    (hNotDupOnnx : (onnxValEnvLookup envOnnx nd.outputs[0]!).isSome = false)
    (hEvalOfMm : ∀ yOnnx,
      evalCoreMatmulVal false false 0x3c00 tvA tvB { shape := outSh.toArray, dtype := .fp16 } = some [yOnnx] →
      evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
        .ok (((nd.outputs[0]!, yOnnx) :: envOnnx), int64Inits, deqEnv))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds deqEnv envOnnx envCore := by
  unfold lowerMatMulCore at hCore
  obtain ⟨⟨⟩, hVal, hS1⟩ := except_bind_ok hCore
  obtain ⟨aD, bD, outD, hAD, hBD, hOutD, hMode⟩ := validateCoreMatMulShapes_ok hVal
  obtain ⟨⟨nvA, aUse, aNds⟩, hPrepA, hS2⟩ := except_bind_ok hS1
  obtain ⟨⟨nvB, bUse, bNds⟩, hPrepB, hS3⟩ := except_bind_ok hS2
  cases hS3
  obtain ⟨env1, tvAOut, hLe1, hAUseLt, hNoLutA, hEvalA, hEnv1A, hAShOut, hAData, hFrLo1, hFrHi1⟩ :=
    prepareMatMulOperand_sim hPrepA hALt hOnnxA hCoreA hShA rfl (logicalToDims?_all_pos hAD) hInit
  have hTvAEq : tvAOut = tvA :=
    tensorVal_ext_u16 (hAShOut.trans hShA.symm) (fun i h1 h2 => hAData i h1 h2)
  rw [hTvAEq] at hEnv1A
  have hCoreB1 : env1 bVid = some (liftFp16Tensor (if bIsC then tvB else liftOnnxToCoreTensorVal tvB)) := by
    rw [hFrLo1 bVid hBLt]; exact hCoreB
  obtain ⟨env2, tvBOut, hLe2, _, hNoLutB, hEvalB, hEnv2B, hBShOut, hBData, hFrLo2, hFrHi2⟩ :=
    prepareMatMulOperand_sim hPrepB (Nat.lt_of_lt_of_le hBLt hLe1) hOnnxB hCoreB1 hShB rfl
      (logicalToDims?_all_pos hBD) hInit
  have hTvBEq : tvBOut = tvB :=
    tensorVal_ext_u16 (hBShOut.trans hShB.symm) (fun i h1 h2 => hBData i h1 h2)
  rw [hTvBEq] at hEnv2B
  obtain ⟨yOnnx, hEvalMm, hYSh, hYNN⟩ :=
    evalCoreMatmulVal_exists_of_parse 0x3c00 tvA tvB outSh aD bD outD
      (hShA.symm ▸ hAD) (hShB.symm ▸ hBD) hOutD (by rw [hShA, hShB]; exact hMode)
  exact lowerMatMulSingle_sim hOutD hLe1 hLe2 hAUseLt hNoLutA hNoLutB hEvalA hEvalB
    hEnv1A hEnv2B hFrLo1 hFrHi1 hFrLo2 hFrHi2 hEvalMm hYSh hYNN hNotDupOnnx
    (hEvalOfMm yOnnx hEvalMm) hRel

private theorem lowerMatMulBcast2D_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode}
    {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    {aVid bVid : ValueId} {aShape outSh : List Nat} {aIsC bIsC is4D : Bool}
    {hA k n : Nat} {rankTag : String} {tvA tvB : TensorVal UInt16}
    (hCore : lowerMatMulCore inits nextVid mp
      (if nd.name.isEmpty then nd.outputs[0]! else nd.name) nd.outputs[0]! nd.inputs[0]! nd.inputs[1]!
      aVid bVid aShape [k, n] aShape (if is4D then [1, hA, k, n] else [hA, k, n]) outSh outSh
      aIsC bIsC (some (is4D, hA, k, n)) none rankTag = .ok (nv1, mp1, coreNds))
    (hALt : aVid < nextVid) (hBLt : bVid < nextVid)
    (hOnnxA : onnxValEnvLookup envOnnx nd.inputs[0]! = some tvA)
    (hOnnxB : onnxValEnvLookup envOnnx nd.inputs[1]! = some tvB)
    (hCoreA : envCore aVid = some (liftFp16Tensor (if aIsC then tvA else liftOnnxToCoreTensorVal tvA)))
    (hCoreB : envCore bVid = some (liftFp16Tensor (if bIsC then tvB else liftOnnxToCoreTensorVal tvB)))
    (hShA : tvA.shape = aShape) (hShB : tvB.shape = [k, n])
    (hNotDupOnnx : (onnxValEnvLookup envOnnx nd.outputs[0]!).isSome = false)
    (hEvalOfMm : ∀ (hPosKN : 0 < k * n) yOnnx,
      evalCoreMatmulVal false false 0x3c00 tvA (broadcastMatMulRhs2D is4D hA k n tvB hShB hPosKN)
        { shape := outSh.toArray, dtype := .fp16 } = some [yOnnx] →
      evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
        .ok (((nd.outputs[0]!, yOnnx) :: envOnnx), int64Inits, deqEnv))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds deqEnv envOnnx envCore := by
  unfold lowerMatMulCore at hCore
  obtain ⟨⟨⟩, hVal, hS1⟩ := except_bind_ok hCore
  obtain ⟨aD, bD, outD, hAD, hBD, hOutD, hMode⟩ := validateCoreMatMulShapes_ok hVal
  obtain ⟨⟨nvA, aUse, aNds⟩, hPrepA, hS2⟩ := except_bind_ok hS1
  obtain ⟨⟨nvB, bUse, bNds⟩, hPrepB, hS3⟩ := except_bind_ok hS2
  cases hS3
  have hPosB := logicalToDims?_all_pos hBD
  have hPos3 : 0 < hA ∧ 0 < k ∧ 0 < n := by
    cases is4D <;> simp at hPosB
    · exact ⟨hPosB.1, hPosB.2.1, hPosB.2.2⟩
    · exact ⟨hPosB.1, hPosB.2.1, hPosB.2.2⟩
  obtain ⟨env1, tvAOut, hLe1, hAUseLt, hNoLutA, hEvalA, hEnv1A, hAShOut, hAData, hFrLo1, hFrHi1⟩ :=
    prepareMatMulOperand_sim hPrepA hALt hOnnxA hCoreA hShA rfl (logicalToDims?_all_pos hAD) hInit
  have hTvAEq : tvAOut = tvA :=
    tensorVal_ext_u16 (hAShOut.trans hShA.symm) (fun i h1 h2 => hAData i h1 h2)
  rw [hTvAEq] at hEnv1A
  have hCoreB1 : env1 bVid = some (liftFp16Tensor (if bIsC then tvB else liftOnnxToCoreTensorVal tvB)) := by
    rw [hFrLo1 bVid hBLt]; exact hCoreB
  obtain ⟨env2, hLe2, _, hNoLutB, hEvalB, hEnv2B, hFrLo2, hFrHi2⟩ :=
    prepareMatMulBroadcastRhs2D_sim hPrepB hPos3.1 hPos3.2.1 hPos3.2.2
      (Nat.lt_of_lt_of_le hBLt hLe1) hOnnxB hCoreB1 hShB hInit
  have hPosKN : 0 < k * n := Nat.mul_pos hPos3.2.1 hPos3.2.2
  let bCast := broadcastMatMulRhs2D is4D hA k n tvB hShB hPosKN
  have hBCastSh : bCast.shape = (if is4D then [1, hA, k, n] else [hA, k, n]) := rfl
  obtain ⟨yOnnx, hEvalMm, hYSh, hYNN⟩ :=
    evalCoreMatmulVal_exists_of_parse 0x3c00 tvA bCast outSh aD bD outD
      (hShA.symm ▸ hAD) (hBCastSh.symm ▸ hBD) hOutD (by rw [hShA, hBCastSh]; exact hMode)
  exact lowerMatMulSingle_sim hOutD hLe1 hLe2 hAUseLt hNoLutA hNoLutB hEvalA hEvalB
    hEnv1A hEnv2B hFrLo1 hFrHi1 hFrLo2 hFrHi2 hEvalMm hYSh hYNN hNotDupOnnx
    (hEvalOfMm hPosKN yOnnx hEvalMm) hRel

theorem lowerMatMul_sim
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
    (hOpMm : nd.opType = "MatMul")
    (hStep : lowerMatMul inits nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds deqEnv envOnnx envCore := by
  unfold lowerMatMul at hStep
  obtain ⟨hArity, hS1⟩ := except_ite_throw_ok hStep
  obtain ⟨hAttrs, hS2⟩ := except_ite_throw_ok hS1
  obtain ⟨⟨⟩, hFresh, hS3⟩ := except_bind_ok hS2
  obtain ⟨hOutNonEmpty, hNotDup⟩ := checkOutFresh_ok hFresh
  obtain ⟨⟨aVid, aShape, aIsC⟩, hAAny, hS4⟩ := except_bind_ok hS3
  obtain ⟨⟨bVid, bShape, bIsC⟩, hBAny, hS5⟩ := except_bind_ok hS4
  have hLuA := lookupAnyTensor_ok hAAny
  have hLuB := lookupAnyTensor_ok hBAny
  obtain ⟨hALt, tvA, hOnnxA, hCoreA, hShA, _⟩ := hRel.2.1 nd.inputs[0]! aVid aShape aIsC hLuA
  obtain ⟨hBLt, tvB, hOnnxB, hCoreB, hShB, _⟩ := hRel.2.1 nd.inputs[1]! bVid bShape bIsC hLuB
  let outName := nd.outputs[0]!
  have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
    rw [← hRel.1 outName]; exact hNotDup
  have hEvalWrap : ∀ yOnnx, evalOnnxMatMul envOnnx nd = .ok ((outName, yOnnx) :: envOnnx) →
      evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
        .ok (((outName, yOnnx) :: envOnnx), int64Inits, deqEnv) := by
    intro y h
    unfold evalOnnxNode
    simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ, hDisjD,
      hOpMm, h, pure, Except.pure]
  cases hA : aShape with
  | nil => rw [hA] at hS5; cases hS5
  | cons a0 rA1 =>
    cases rA1 with
    | nil => rw [hA] at hS5; cases hS5
    | cons a1 rA2 =>
      cases rA2 with
      | nil =>
        -- Case 1: 2D `[m, k] × [k, n]`
        cases hB : bShape with
        | nil => rw [hA, hB] at hS5; cases hS5
        | cons b0 rB1 =>
          cases rB1 with
          | nil => rw [hA, hB] at hS5; cases hS5
          | cons b1 rB2 =>
            cases rB2 with
            | cons _ _ => rw [hA, hB] at hS5; cases hS5
            | nil =>
              rw [hA] at hShA; rw [hB] at hShB; rw [hA, hB] at hS5
              obtain ⟨hKNe, hS6⟩ := except_ite_throw_ok hS5
              have hKeq : a1 = b0 := by simpa [bne_eq_false_iff_eq] using hKNe
              subst hKeq
              unfold lowerMatMulCore at hS6
              obtain ⟨⟨⟩, hVal, hS7⟩ := except_bind_ok hS6
              obtain ⟨aD, bD, outD, hAD, hBD, hOutD, hMode⟩ := validateCoreMatMulShapes_ok hVal
              obtain ⟨⟨nvA, aUse, aNds⟩, hPrepA, hS8⟩ := except_bind_ok hS7
              obtain ⟨⟨nvB, bUse, bNds⟩, hPrepB, hS9⟩ := except_bind_ok hS8
              have hPosA := logicalToDims?_all_pos hAD
              have hPosB := logicalToDims?_all_pos hBD
              have hPosOut := logicalToDims?_all_pos hOutD
              obtain ⟨env1, tvAOut, hLe1, hAUseLt, hNoLutA, hEvalA, hEnv1A, hAShOut, hAData, hFrLo1, hFrHi1⟩ :=
                prepareMatMulOperand_sim hPrepA hALt hOnnxA hCoreA hShA (by simp [shapeProd]) hPosA hInit
              have hCoreB1 : env1 bVid = some (liftFp16Tensor (if bIsC then tvB else liftOnnxToCoreTensorVal tvB)) := by
                rw [hFrLo1 bVid hBLt]; exact hCoreB
              obtain ⟨env2, tvBOut, hLe2, hBUseLt, hNoLutB, hEvalB, hEnv2B, hBShOut, hBData, hFrLo2, hFrHi2⟩ :=
                prepareMatMulOperand_sim hPrepB (Nat.lt_of_lt_of_le hBLt hLe1) hOnnxB hCoreB1 hShB
                  (by simp [shapeProd]) hPosB hInit
              obtain ⟨y3, hEvalMm, hY3Sh, hY3NN⟩ :=
                evalCoreMatmulVal_exists_of_parse 0x3c00 tvAOut tvBOut [1, a0, b1] aD bD outD
                  (hAShOut.symm ▸ hAD) (hBShOut.symm ▸ hBD) hOutD (by rw [hAShOut, hBShOut]; exact hMode)
              have hProdY : shapeProd [a0, b1] = shapeProd y3.shape := by rw [hY3Sh]; simp [shapeProd]
              let yOnnx : TensorVal UInt16 := {
                shape := [a0, b1]
                data := fun idx => y3.data ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt hProdY⟩
              }
              have hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
                  .ok (((outName, yOnnx) :: envOnnx), int64Inits, deqEnv) := by
                apply hEvalWrap
                unfold evalOnnxMatMul
                simp only [bind, Except.bind, hArity, hAttrs, outName, hOutNonEmpty, hNotDupOnnx,
                  Bool.false_eq_true, ↓reduceIte, hOnnxA, hOnnxB]
                split
                · rename_i m_o k_o kB_o n_o hAO hBO
                  have hA2 := hAO.symm.trans hShA
                  have hB2 := hBO.symm.trans hShB
                  rcases List.cons.inj hA2 with ⟨rfl, hA3⟩; rcases List.cons.inj hA3 with ⟨rfl, _⟩
                  rcases List.cons.inj hB2 with ⟨rfl, hB3⟩; rcases List.cons.inj hB3 with ⟨rfl, _⟩
                  simp only [↓reduceDIte]
                  have hAEq : ∀ (hP : ∀ idx : Fin (shapeProd [1, m_o, kB_o]), idx.val < shapeProd tvA.shape),
                      (⟨[1, m_o, kB_o], fun idx => tvA.data ⟨idx.val, hP idx⟩⟩ : TensorVal UInt16) = tvAOut := fun hP =>
                    tensorVal_ext_u16 hAShOut.symm (fun i h1 h2 => (hAData i h2 (hP ⟨i, h1⟩)).symm)
                  have hBEq : ∀ (hP : ∀ idx : Fin (shapeProd [1, kB_o, n_o]), idx.val < shapeProd tvB.shape),
                      (⟨[1, kB_o, n_o], fun idx => tvB.data ⟨idx.val, hP idx⟩⟩ : TensorVal UInt16) = tvBOut := fun hP =>
                    tensorVal_ext_u16 hBShOut.symm (fun i h1 h2 => (hBData i h2 (hP ⟨i, h1⟩)).symm)
                  rw [hAEq, hBEq, hEvalMm]; dsimp only; rw [dite_eq_left hY3Sh]; rfl
                · rename_i h1 m k h2 kB n hAO _; rw [hShA] at hAO; cases hAO
                · rename_i h1 m k kB n hAO _; rw [hShA] at hAO; cases hAO
                · rename_i h1 m k h2 kB n hAO _; rw [hShA] at hAO; cases hAO
                · rename_i h1 m k kB n hAO _; rw [hShA] at hAO; cases hAO
                · rename_i hC1 hC2 hC3 hC4 hC5; exact absurd hShB (hC1 _ _ _ _ hShA)
              have hEnv2A : env2 aUse = some (liftFp16Tensor tvAOut) := by rw [hFrLo2 aUse hAUseLt]; exact hEnv1A
              let baseName := if nd.name.isEmpty then outName else nd.name
              let mmNode : IRNode CoreOp := {
                name := if a0 == 1 then s!"{baseName}_mm" else baseName
                op := .matmul false false 0x3c00
                inputs := #[aUse, bUse]
                outputs := #[(nvB, { shape := #[1, a0, b1], dtype := .fp16 })]
              }
              have hNdMm : evalNode onnxCoreQuantSem env2 mmNode = some (Env.set env2 nvB (liftFp16Tensor y3)) :=
                evalSingleOutputNode_sem onnxCoreQuantSem env2 mmNode
                  [liftFp16Tensor tvAOut, liftFp16Tensor tvBOut] nvB _ y3 rfl
                  (by simp [mmNode, lookupAll, hEnv2A, hEnv2B])
                  (by simp [mmNode, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
                        coreFp16QuantEvalCompute, unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor,
                        coreFp16EvalCompute, hEvalMm])
                  (by simpa using hY3Sh)
              have hPosOut2 : 0 < a0 ∧ 0 < b1 := by simp at hPosOut; exact hPosOut
              by_cases hM1 : (a0 == 1) = true
              · simp only [hM1, ↓reduceIte, Option.isSome_some] at hS9
                have hA01 : a0 = 1 := beq_iff_eq.mp hM1
                subst hA01
                cases hEmit : emitReshapeBridged baseName nvB [1, 1, b1] [1, b1] (nvB + 1) with
                | mk nvR pairR =>
                  cases pairR with
                  | mk outVidR rshNds =>
                    rw [show (if nd.name.isEmpty then outName else nd.name) = baseName from rfl, hEmit] at hS9
                    dsimp only at hS9
                    cases hS9
                    have hEvalRsh : evalReshape #[1, b1] y3 = some (liftOnnxToCoreTensorVal yOnnx) := by
                      unfold evalReshape
                      have hPr : shapeProd (#[1, b1] : Array Nat).toList = shapeProd y3.shape := by
                        rw [hY3Sh]; simp [shapeProd]
                      have hPA : (#[1, b1] : Array Nat).all (· > 0) = true := by
                        rw [Array.all_eq_true]; intro i hi; have : i < 2 := hi
                        match i with | 0 => simp | 1 => simp [hPosOut2.2]
                      rw [dite_eq_left hPr, ite_eq_left hPA]
                      apply congrArg some
                      apply tensorVal_ext_u16 (by simp [liftOnnxToCoreTensorVal_shape, yOnnx, onnxShapeToCoreShape])
                      intro i h1 h2; rfl
                    let env3 := Env.set env2 nvB (liftFp16Tensor y3)
                    obtain ⟨env4, hNvEq, hLeOut, hNoLutRsh, hEvalRshNds, hFrLoRsh, hFrHiRsh⟩ :=
                      emitReshapeBridged_sim (envCore := env3) hEmit (by omega) (by simp [env3, Env.set]) hY3Sh hEvalRsh
                    have hEvalOnnxStep : evalNodes onnxCoreQuantSem envCore (aNds ++ bNds ++ [mmNode] ++ rshNds) =
                        some (Env.set env4 outVidR (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
                      rw [evalNodes_append, evalNodes_append, evalNodes_append, hEvalA]
                      simp only [Option.bind_some, hEvalB, evalNodes, hNdMm]
                      exact hEvalRshNds
                    have hNoLutAll : ∀ x ∈ aNds ++ bNds ++ [mmNode] ++ rshNds, ∀ a, x.op ≠ .lut a := by
                      intro x hx a hOp
                      rcases List.mem_append.mp hx with hABM | hR
                      · rcases List.mem_append.mp hABM with hAB | hM
                        · rcases List.mem_append.mp hAB with h1 | h2
                          · exact hNoLutA x h1 a hOp
                          · exact hNoLutB x h2 a hOp
                        · rcases List.mem_singleton.mp hM with rfl; cases hOp
                      · exact hNoLutRsh x hR a hOp
                    have hOutDimsOnnx : (onnxShapeToDims? [1, b1]).isSome = true := by
                      simp [onnxShapeToDims?, logicalToDims?, hPosOut2.2]
                    rw [hNvEq]
                    exact lowerOnnxNodeResult_single (emitted := aNds ++ bNds ++ [mmNode] ++ rshNds) (envMid := env4) (nvMid := outVidR)
                      hRel (by omega)
                      (fun v hv => by
                        rw [hFrLoRsh v (by omega)]
                        simp only [env3, Env.set, beq_false_of_ne (by omega : v ≠ nvB)]
                        exact (hFrLo2 v (Nat.lt_of_lt_of_le hv hLe1)).trans (hFrLo1 v hv))
                      (fun v hv => by
                        rw [hFrHiRsh v hv]
                        simp only [env3, Env.set, beq_false_of_ne (by omega : v ≠ nvB)]
                        exact (hFrHi2 v (by omega)).trans (hFrHi1 v (by omega)))
                      rfl hOutDimsOnnx hNotDupOnnx hEvalNd hEvalOnnxStep
                      (fun _ => ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore _ hNoLutAll]; exact hEvalOnnxStep,
                        fun idx => hY3NN _⟩)
              · have hM1F : (a0 == 1) = false := Bool.eq_false_iff.mpr hM1
                simp only [hM1F, Bool.false_eq_true, ↓reduceIte, Option.isSome_none] at hS9
                cases hS9
                have hA0Ge2 : 2 ≤ a0 := by have := beq_eq_false_iff_ne.mp hM1F; omega
                have hCoreShY : onnxShapeToCoreShape [a0, b1] = [1, a0, b1] := by
                  simp [onnxShapeToCoreShape, hA0Ge2, show 1 ≤ b1 by omega]
                have hY3Eq : y3 = liftOnnxToCoreTensorVal yOnnx := by
                  apply tensorVal_ext_u16
                  · rw [liftOnnxToCoreTensorVal_shape]; exact hY3Sh.trans hCoreShY.symm
                  · intro i h1 h2; rfl
                have hOutDimsOnnx : (onnxShapeToDims? [a0, b1]).isSome = true := by
                  rw [onnxShapeToDims?_eq_logicalToDims?_core, hCoreShY, hOutD]; rfl
                let st2 := (CoreMacroState.init hRel).appendNoLut hLe1 hNoLutA hEvalA hFrLo1 hFrHi1
                  |>.appendNoLut hLe2 hNoLutB hEvalB hFrLo2 hFrHi2
                simpa [List.append_assoc, hM1F, outName, baseName, mmNode] using
                  st2.finishSingleNoLut hRel rfl hOutDimsOnnx hNotDupOnnx hEvalNd mmNode
                    (fun _ h => by cases h) (by rwa [← hY3Eq]) (fun _ _ => hY3NN _)
      | cons a2 rA3 =>
        cases rA3 with
        | nil =>
          -- 3D LHS `[a0, a1, a2]`
          cases hB : bShape with
          | nil => rw [hA, hB] at hS5; cases hS5
          | cons b0 rB1 =>
            cases rB1 with
            | nil => rw [hA, hB] at hS5; cases hS5
            | cons b1 rB2 =>
              cases rB2 with
              | nil =>
                -- Case 3: 3D × 2D broadcast `[hA, m, k] × [k, n]`
                rw [hA] at hShA; rw [hB] at hShB; rw [hA, hB] at hS5
                obtain ⟨hGuard, hS6⟩ := except_ite_throw_ok hS5
                simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne] at hGuard
                obtain ⟨⟨hKeq, _⟩, _⟩ := hGuard
                subst hKeq
                exact lowerMatMulBcast2D_sim (is4D := false) (hA := a0) (k := a2) (n := b1)
                  hS6 hALt hBLt hOnnxA hOnnxB hCoreA hCoreB hShA hShB hNotDupOnnx
                  (fun hP yOnnx hEvalMm => by
                    apply hEvalWrap; unfold evalOnnxMatMul
                    simp only [bind, Except.bind, hArity, hAttrs, outName, hOutNonEmpty, hNotDupOnnx,
                      Bool.false_eq_true, ↓reduceIte, hOnnxA, hOnnxB]
                    split
                    · rename_i m k kB n hAO _; rw [hShA] at hAO; cases hAO
                    · rename_i h1 m k h2 kB n _ hBO; rw [hShB] at hBO; cases hBO
                    · rename_i hA' m' k' kB' n' hAO hBO
                      have hA2 := hAO.symm.trans hShA; have hB2 := hBO.symm.trans hShB
                      rcases List.cons.inj hA2 with ⟨rfl, hA3⟩; rcases List.cons.inj hA3 with ⟨rfl, hA4⟩
                      rcases List.cons.inj hA4 with ⟨rfl, _⟩
                      rcases List.cons.inj hB2 with ⟨rfl, hB3⟩; rcases List.cons.inj hB3 with ⟨rfl, _⟩
                      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hP, ↓reduceDIte]
                      change (match evalCoreMatmulVal false false 0x3c00 tvA
                          (broadcastMatMulRhs2D false hA' kB' n' tvB hShB hP)
                          { shape := #[hA', m', n'], dtype := .fp16 } with
                        | some [y] => pure ((outName, y) :: envOnnx) | _ => _) = _
                      rw [hEvalMm]; rfl
                    · rename_i h1 m k h2 kB n hAO _; rw [hShA] at hAO; cases hAO
                    · rename_i h1 m k kB n hAO _; rw [hShA] at hAO; cases hAO
                    · rename_i hC1 hC2 hC3 hC4 hC5; exact absurd hShB (hC3 _ _ _ _ _ hShA))
                  hRel hInit
              | cons b2 rB3 =>
                cases rB3 with
                | cons _ _ => rw [hA, hB] at hS5; cases hS5
                | nil =>
                  -- Case 2: 3D × 3D `[hA, m, k] × [hA, k, n]`
                  rw [hA] at hShA; rw [hB] at hShB; rw [hA, hB] at hS5
                  obtain ⟨hNe, hS6⟩ := except_ite_throw_ok hS5
                  simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hNe
                  obtain ⟨rfl, rfl⟩ := hNe
                  exact lowerMatMulDirect_sim hS6 hALt hBLt hOnnxA hOnnxB hCoreA hCoreB hShA hShB hNotDupOnnx
                    (fun yOnnx hEvalMm => by
                      apply hEvalWrap; unfold evalOnnxMatMul
                      simp only [bind, Except.bind, hArity, hAttrs, outName, hOutNonEmpty, hNotDupOnnx,
                        Bool.false_eq_true, ↓reduceIte, hOnnxA, hOnnxB]
                      split
                      · rename_i m k kB n hAO _; rw [hShA] at hAO; cases hAO
                      · rename_i hA' m' k' hB' kB' n' hAO hBO
                        have hA2 := hAO.symm.trans hShA; have hB2 := hBO.symm.trans hShB
                        rcases List.cons.inj hA2 with ⟨rfl, hA3⟩; rcases List.cons.inj hA3 with ⟨rfl, hA4⟩
                        rcases List.cons.inj hA4 with ⟨rfl, _⟩
                        rcases List.cons.inj hB2 with ⟨rfl, hB3⟩; rcases List.cons.inj hB3 with ⟨rfl, hB4⟩
                        rcases List.cons.inj hB4 with ⟨rfl, _⟩
                        simp only [bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                        rw [hEvalMm]; rfl
                      · rename_i h1 m k kB n _ hBO; rw [hShB] at hBO; cases hBO
                      · rename_i h1 m k h2 kB n hAO _; rw [hShA] at hAO; cases hAO
                      · rename_i h1 m k kB n hAO _; rw [hShA] at hAO; cases hAO
                      · rename_i hC1 hC2 hC3 hC4 hC5; exact absurd hShB (hC2 _ _ _ _ _ _ hShA))
                    hRel hInit
        | cons a3 rA4 =>
          cases rA4 with
          | cons _ _ => rw [hA] at hS5; cases hS5
          | nil =>
            -- 4D LHS `[a0, a1, a2, a3]`
            cases hA0 : a0 with
            | zero => rw [hA, hA0] at hS5; cases hS5
            | succ a0' =>
              cases a0' with
              | succ _ => rw [hA, hA0] at hS5; cases hS5
              | zero =>
                cases hB : bShape with
                | nil => rw [hA, hA0, hB] at hS5; simp only [Nat.zero_add] at hS5; cases hS5
                | cons b0 rB1 =>
                  cases rB1 with
                  | nil => rw [hA, hA0, hB] at hS5; simp only [Nat.zero_add] at hS5; cases hS5
                  | cons b1 rB2 =>
                    cases rB2 with
                    | nil =>
                      -- Case 5: 4D × 2D broadcast `[1, hA, m, k] × [k, n]`
                      rw [hA, hA0] at hShA; rw [hB] at hShB; rw [hA, hA0, hB] at hS5
                      simp only [Nat.zero_add] at hS5 hShA
                      obtain ⟨hGuard, hS6⟩ := except_ite_throw_ok hS5
                      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne] at hGuard
                      obtain ⟨⟨hKeq, _⟩, _⟩ := hGuard
                      subst hKeq
                      exact lowerMatMulBcast2D_sim (is4D := true) (hA := a1) (k := a3) (n := b1)
                        hS6 hALt hBLt hOnnxA hOnnxB hCoreA hCoreB hShA hShB hNotDupOnnx
                        (fun hP yOnnx hEvalMm => by
                          apply hEvalWrap; unfold evalOnnxMatMul
                          simp only [bind, Except.bind, hArity, hAttrs, outName, hOutNonEmpty, hNotDupOnnx,
                            Bool.false_eq_true, ↓reduceIte, hOnnxA, hOnnxB]
                          split
                          · rename_i m k kB n hAO _; rw [hShA] at hAO; cases hAO
                          · rename_i h1 m k h2 kB n hAO _; rw [hShA] at hAO; cases hAO
                          · rename_i h1 m k kB n hAO _; rw [hShA] at hAO; cases hAO
                          · rename_i h1 m k h2 kB n _ hBO; rw [hShB] at hBO; cases hBO
                          · rename_i hA' m' k' kB' n' hAO hBO
                            have hA2 := hAO.symm.trans hShA; have hB2 := hBO.symm.trans hShB
                            rcases List.cons.inj hA2 with ⟨_, hA3⟩; rcases List.cons.inj hA3 with ⟨rfl, hA4⟩
                            rcases List.cons.inj hA4 with ⟨rfl, hA5⟩; rcases List.cons.inj hA5 with ⟨rfl, _⟩
                            rcases List.cons.inj hB2 with ⟨rfl, hB3⟩; rcases List.cons.inj hB3 with ⟨rfl, _⟩
                            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hP, ↓reduceDIte]
                            change (match evalCoreMatmulVal false false 0x3c00 tvA
                                (broadcastMatMulRhs2D true hA' kB' n' tvB hShB hP)
                                { shape := #[1, hA', m', n'], dtype := .fp16 } with
                              | some [y] => pure ((outName, y) :: envOnnx) | _ => _) = _
                            rw [hEvalMm]; rfl
                          · rename_i hC1 hC2 hC3 hC4 hC5; exact absurd hShB (hC5 _ _ _ _ _ hShA))
                        hRel hInit
                    | cons b2 rB3 =>
                      cases rB3 with
                      | nil => rw [hA, hA0, hB] at hS5; simp only [Nat.zero_add] at hS5; cases hS5
                      | cons b3 rB4 =>
                        cases rB4 with
                        | cons _ _ => rw [hA, hA0, hB] at hS5; simp only [Nat.zero_add] at hS5; cases hS5
                        | nil =>
                          cases hB0 : b0 with
                          | zero => rw [hA, hA0, hB, hB0] at hS5; simp only [Nat.zero_add] at hS5; cases hS5
                          | succ b0' =>
                            cases b0' with
                            | succ _ => rw [hA, hA0, hB, hB0] at hS5; simp only [Nat.zero_add] at hS5; cases hS5
                            | zero =>
                              -- Case 4: 4D × 4D `[1, hA, m, k] × [1, hA, k, n]`
                              rw [hA, hA0] at hShA; rw [hB, hB0] at hShB; rw [hA, hA0, hB, hB0] at hS5
                              simp only [Nat.zero_add] at hS5 hShA hShB
                              obtain ⟨hNe, hS6⟩ := except_ite_throw_ok hS5
                              simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hNe
                              obtain ⟨rfl, rfl⟩ := hNe
                              exact lowerMatMulDirect_sim hS6 hALt hBLt hOnnxA hOnnxB hCoreA hCoreB hShA hShB hNotDupOnnx
                                (fun yOnnx hEvalMm => by
                                  apply hEvalWrap; unfold evalOnnxMatMul
                                  simp only [bind, Except.bind, hArity, hAttrs, outName, hOutNonEmpty, hNotDupOnnx,
                                    Bool.false_eq_true, ↓reduceIte, hOnnxA, hOnnxB]
                                  split
                                  · rename_i m k kB n hAO _; rw [hShA] at hAO; cases hAO
                                  · rename_i h1 m k h2 kB n hAO _; rw [hShA] at hAO; cases hAO
                                  · rename_i h1 m k kB n hAO _; rw [hShA] at hAO; cases hAO
                                  · rename_i hA' m' k' hB' kB' n' hAO hBO
                                    have hA2 := hAO.symm.trans hShA; have hB2 := hBO.symm.trans hShB
                                    rcases List.cons.inj hA2 with ⟨_, hA3⟩; rcases List.cons.inj hA3 with ⟨rfl, hA4⟩
                                    rcases List.cons.inj hA4 with ⟨rfl, hA5⟩; rcases List.cons.inj hA5 with ⟨rfl, _⟩
                                    rcases List.cons.inj hB2 with ⟨_, hB3⟩; rcases List.cons.inj hB3 with ⟨rfl, hB4⟩
                                    rcases List.cons.inj hB4 with ⟨rfl, hB5⟩; rcases List.cons.inj hB5 with ⟨rfl, _⟩
                                    simp only [bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                                    rw [hEvalMm]; rfl
                                  · rename_i h1 m k kB n _ hBO; rw [hShB] at hBO; cases hBO
                                  · rename_i hC1 hC2 hC3 hC4 _; exact absurd hShB (hC4 _ _ _ _ _ _ hShA))
                                hRel hInit

end Vane.Proofs.E2E
