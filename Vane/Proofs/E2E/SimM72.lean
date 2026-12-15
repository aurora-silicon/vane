module

public import Vane.Proofs.E2E.SimHelpersM72
import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers
import Vane.Proofs.CoreToHwx

public section

/-!
# M7.2 ONNX → CoreIR Per-Op Simulation Lemmas (`Vane.Proofs.E2E.SimM72`)

Per-op simulation lemmas for M7.2 operators:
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

private theorem except_ite_prop_throw_ok {β : Type} {P : Prop} [Decidable P]
    {err : String} {k : Unit → Except String β} {res : β}
    (h : (if P then (throw err : Except String Unit) >>= k else k ()) = .ok res) :
    ¬P ∧ k () = .ok res := by
  by_cases hP : P
  · simp [hP, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [hP, ↓reduceIte] at h
    exact ⟨hP, h⟩

private theorem logicalToDims?_all_pos {sh : List Nat} {d : TensorDims}
    (h : logicalToDims? sh = some d) : sh.all (· > 0) = true := by
  unfold logicalToDims? at h
  split at h
  · split at h
    · rename_i hp; simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      simp [hp.1.1, hp.1.2, hp.2]
    · cases h
  · split at h
    · rename_i hp; simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      simp [hp.1.1, hp.1.2, hp.2]
    · cases h
  · split at h
    · rename_i hp; simp [hp]
    · cases h
  · cases h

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

private theorem evalTranspose_liftFp16Tensor (perm : Array Nat) (x y : TensorVal UInt16)
    (h : evalTranspose perm x = some y) :
    evalTranspose perm (liftFp16Tensor x) = some (liftFp16Tensor y) := by
  unfold evalTranspose at h ⊢
  split at h
  · rename_i hCond
    have hCond' : (isValidPerm perm && perm.size == (liftFp16Tensor x).shape.length &&
        (liftFp16Tensor x).shape.all (· > 0)) = true := hCond
    simp only [hCond', ↓reduceIte]
    dsimp only at h ⊢
    split at h
    · rename_i hn
      have hn' : 0 < shapeProd (liftFp16Tensor x).shape := hn
      rw [dite_eq_left hn']
      cases h
      apply congrArg some
      congr 1; funext outIdx; dsimp only [liftFp16Tensor]; split <;> (rename_i hlt; simp only [hlt, ↓reduceDIte])
    · cases h
  · cases h

private theorem evalSlice_liftFp16Tensor (beg en st : Array Nat) (x y : TensorVal UInt16)
    (h : evalSlice beg en st x = some y) :
    evalSlice beg en st (liftFp16Tensor x) = some (liftFp16Tensor y) := by
  unfold evalSlice at h ⊢
  split at h
  · rename_i hCond
    have hCond' : (validSliceParams (liftFp16Tensor x).shape beg en st &&
        (liftFp16Tensor x).shape.all (· > 0)) = true := hCond
    simp only [hCond', ↓reduceIte]
    dsimp only at h ⊢
    split at h
    · rename_i hn
      have hn' : 0 < shapeProd (liftFp16Tensor x).shape := hn
      rw [dite_eq_left hn']
      cases h
      apply congrArg some
      congr 1; funext outIdx; dsimp only [liftFp16Tensor]; split <;> (rename_i hlt; simp only [hlt, ↓reduceDIte])
    · cases h
  · cases h

private theorem except_slice_opt_param_ok {α : Type} {cond : Bool}
    {lookup : Except String (Array Int)} {m : Nat} {errMsg1 errMsg2 : Nat → String}
    {dflt : Array Int} {k : Array Int → Except String α} {res : α}
    (h : (if cond = true then
            lookup >>= fun a =>
              (if (a.size != m) = true then (throw (errMsg1 a.size) : Except String Unit) >>= fun _ => pure a >>= k else pure a >>= k)
          else pure dflt >>= k) = .ok res) :
    ∃ xs : Array Int,
      (if cond = true then do
        let a ← lookup
        if a.size != m then throw (errMsg2 a.size)
        pure a
      else pure dflt) = .ok xs ∧
      k xs = .ok res := by
  by_cases hc : cond = true
  · simp only [hc, ↓reduceIte] at h ⊢
    obtain ⟨a, ha, h1⟩ := except_bind_ok h
    obtain ⟨hsz, h2⟩ := except_ite_throw_ok h1
    exact ⟨a, by simp [bind, Except.bind, ha, hsz, pure, Except.pure],
      by simpa [bind, Except.bind, pure, Except.pure] using h2⟩
  · have hcf : cond = false := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h ⊢
    exact ⟨dflt, rfl, h⟩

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

private theorem checkOutputsDisjointFromInt64_single {int64Inits : OnnxInt64InitMap}
    {outs : Array String} (hSz : outs.size = 1)
    (hDisj : checkOutputsDisjointFromInt64 int64Inits outs.toList = .ok ())
    (hNE : outs[0]!.isEmpty = false) :
    (onnxInt64EnvLookup int64Inits outs[0]!).isSome = false := by
  cases hL : outs.toList with
  | nil =>
    have : outs.toList.length = 1 := by simpa using hSz
    rw [hL] at this; cases this
  | cons nm tl =>
    have h0 : outs[0]! = nm := by
      have hGt : 0 < outs.size := by omega
      have h1 : outs[0]! = outs[0]'hGt := by simp [hGt]
      have h2 : outs[0]'hGt = outs.toList[0]'(by simpa using hGt) := rfl
      rw [h1, h2]; simp [hL]
    rw [hL] at hDisj; rw [h0] at hNE ⊢
    unfold checkOutputsDisjointFromInt64 at hDisj
    simp only [hNE, Bool.not_false, Bool.true_and] at hDisj
    cases hLu : (onnxInt64EnvLookup int64Inits nm).isSome
    · rfl
    · simp [hLu] at hDisj

-- ============================================================================
-- 1. `lowerOnnxPeBinary_sim` (`Sub`, `Add`, `Mul`, `Div`, const operands & 2D lift)
-- ============================================================================

theorem lowerOnnxPeBinary_sim
    {opset : Int} {inits : List OnnxInitSpec} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode} {rest : List OnnxNode}
    {nextVid nv1 nextVid' : Nat} {mp mp1 mp' : OnnxLowerMap}
    {acc coreNds coreNodes : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    {opName : String} {bop : ElemBinaryOp}
    (hBop : IsSupportedPeBin bop)
    (hEvalOnnxEq : evalOnnxNodeWithContext opset int64Inits envOnnx nd = evalOnnxPeBinary opName bop envOnnx nd)
    (hBinOk : lowerOnnxPeBinary opName bop inits nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hTail : lowerOnnxNodes opset inits int64Inits nv1 mp1 rest (coreNds.reverse ++ acc) = .ok (nextVid', mp', coreNodes))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx)
    (ih : ∀ nextVid mp acc envOnnx envCore,
      lowerOnnxNodes opset inits int64Inits nextVid mp rest acc = .ok (nextVid', mp', coreNodes) →
      LowerEnvRel nextVid mp envOnnx envCore →
      InitEnvMatch inits envOnnx →
      LowerNodesSimResult opset int64Inits rest nextVid' mp mp' acc coreNodes envOnnx envCore) :
    LowerNodesSimResult opset int64Inits (nd :: rest) nextVid' mp mp' acc coreNodes envOnnx envCore := by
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
          have hEvalNd : evalOnnxNodeWithContext opset int64Inits envOnnx nd = .ok ((outName, yOnnx) :: envOnnx) := by
            rw [hEvalOnnxEq]; unfold evalOnnxPeBinary
            simp only [hArity, hAttrs, outName, hOutNonEmpty, hNotDupOnnx,
              Bool.false_eq_true, ↓reduceIte, hOnnxL, hOnnxR, hBcastO, hEvalBinO, pure, Except.pure]
          let coreNdDef : IRNode CoreOp := {
            name := if nd.name.isEmpty then outName else nd.name
            op := .elemBinary bop
            inputs := #[lhsVid, rhsVid]
            outputs := #[(nextVid, { shape := outShape.toArray, dtype := .fp16 })]
          }
          have hEvalOnnxStep : evalNodes onnxCoreQuantSem envCore [coreNdDef] =
              some (Env.set envCore nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
            have hNd := evalSingleOutputNode_sem onnxCoreQuantSem envCore coreNdDef
              [liftFp16Tensor (if lhsIsC then tvL else liftOnnxToCoreTensorVal tvL),
               liftFp16Tensor (if rhsIsC then tvR else liftOnnxToCoreTensorVal tvR)]
              nextVid _ (liftOnnxToCoreTensorVal yOnnx) rfl
              (by simp [coreNdDef, lookupAll, hCoreL, hCoreR])
              (by simp [coreNdDef, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
                    coreFp16QuantEvalCompute, unliftFp16Tensors?, unliftFp16Tensor_liftFp16Tensor,
                    coreFp16EvalCompute, hEvalBinCore])
              (by rw [hLiftY]; simpa using hYOnnxSh)
            simp [evalNodes, hNd]
          have hRel1 := lowerEnvRel_step_mid (envMid := envCore) (outName := outName) (yOnnx := yOnnx)
            false hRel (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ => rfl)
            hYOnnxSh (fun _ => by rw [onnxShapeToDims?_of_logicalToDims? hOutD]; rfl)
          exact lowerOnnxNodes_sim_compose (emitted := [coreNdDef]) (envMid := envCore)
            hEvalNd hEvalOnnxStep
            (fun _ =>
              ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore [coreNdDef]
                        (fun x hx a hOp => by simp only [List.mem_singleton] at hx; subst hx; cases hOp)]
                  exact hEvalOnnxStep,
               hYOnnxNN⟩)
            (ih (nextVid + 1) _ _ _ _ hTail hRel1 (initEnvMatch_cons hInit hNotDupOnnx))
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
                  have hEvalNd : evalOnnxNodeWithContext opset int64Inits envOnnx nd =
                      .ok ((outName, yOnnx) :: envOnnx) := by
                    rw [hEvalOnnxEq]; unfold evalOnnxPeBinary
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
                  have hEvalOnnxStep : evalNodes onnxCoreQuantSem envCore (lhsNds ++ rhsNds ++ [coreNdDef]) =
                      some (Env.set envMid2 nvB (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
                    rw [evalNodes_append, evalNodes_append, hEvalL]
                    simp only [Option.bind_some, hEvalR, evalNodes, hNdBin]
                  have hNoLutAll : ∀ x ∈ lhsNds ++ rhsNds ++ [coreNdDef], ∀ a, x.op ≠ .lut a := by
                    intro x hx a hOp
                    rcases List.mem_append.mp hx with hLR | hC
                    · rcases List.mem_append.mp hLR with hL | hR
                      · exact hNoLutL x hL a hOp
                      · exact hNoLutR x hR a hOp
                    · rcases List.mem_singleton.mp hC with rfl; cases hOp
                  have hOutDimsOnnx : (onnxShapeToDims? [m, k]).isSome = true := by
                    rw [onnxShapeToDims?_eq_logicalToDims?_core, hCoreShY, hOutD3]; rfl
                  have hRel1 := lowerEnvRel_step_mid (envMid := envMid2) (outName := outName)
                    (outShape := [m, k]) (yOnnx := yOnnx) false hRel (Nat.le_trans hLe1 hLe2)
                    (fun v hv => (hFrLo2 v (Nat.lt_of_lt_of_le hv hLe1)).trans (hFrLo1 v hv))
                    (fun v hv => (hFrHi2 v hv).trans (hFrHi1 v (Nat.le_trans hLe2 hv)))
                    rfl (fun _ => hOutDimsOnnx)
                  exact lowerOnnxNodes_sim_compose (emitted := lhsNds ++ rhsNds ++ [coreNdDef]) (envMid := envMid2)
                    hEvalNd hEvalOnnxStep
                    (fun _ => ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore _ hNoLutAll]; exact hEvalOnnxStep,
                      fun idx => hY3NN _⟩)
                    (ih (nvB + 1) _ _ _ _ hTail hRel1 (initEnvMatch_cons hInit hNotDupOnnx))

-- ============================================================================
-- 2. `lowerConcat_sim` (general axis, ≥ 1 act/const inputs, H=1 W-axis, 2D lift)
-- ============================================================================

private theorem lowerConcatDirect_sim
    {opset : Int} {inits : List OnnxInitSpec} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode} {rest : List OnnxNode}
    {nextVid nextVid' : Nat} {mp mp' : OnnxLowerMap}
    {acc coreNodes : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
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
    (hEvalNd : evalOnnxNodeWithContext opset int64Inits envOnnx nd = .ok ((nd.outputs[0]!, yOnnx) :: envOnnx))
    (hEvalCat : evalConcat ax tsO = some yOnnx)
    (hYSh : yOnnx.shape = outShape)
    (hYNN : AllNonNaN mp envOnnx → ∀ idx, isF16NaN (yOnnx.data idx) = false)
    (hTail : lowerOnnxNodes opset inits int64Inits (nextVid + 1)
      ((nd.outputs[0]!, nextVid, outShape, false) :: mp) rest
      (([({
          name := if nd.name.isEmpty then nd.outputs[0]! else nd.name
          op := .concat ax
          inputs := (inInfos.map Prod.fst).toArray
          outputs := #[(nextVid, { shape := outShape.toArray, dtype := .fp16 })]
        } : IRNode CoreOp)]).reverse ++ acc) = .ok (nextVid', mp', coreNodes))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx)
    (ih : ∀ nextVid mp acc envOnnx envCore,
      lowerOnnxNodes opset inits int64Inits nextVid mp rest acc = .ok (nextVid', mp', coreNodes) →
      LowerEnvRel nextVid mp envOnnx envCore →
      InitEnvMatch inits envOnnx →
      LowerNodesSimResult opset int64Inits rest nextVid' mp mp' acc coreNodes envOnnx envCore) :
    LowerNodesSimResult opset int64Inits (nd :: rest) nextVid' mp mp' acc coreNodes envOnnx envCore := by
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
  have hEvalOnnxStep : evalNodes onnxCoreQuantSem envCore [coreNdDef] =
      some (Env.set envCore nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
    rw [hLiftY]
    have hNd := evalSingleOutputNode_sem onnxCoreQuantSem envCore coreNdDef (tsO.map liftFp16Tensor) nextVid _ yOnnx rfl
      (by simpa [coreNdDef] using hCoreIns)
      (by simp [coreNdDef, onnxCoreQuantSem, mkCoreSemantics, evalConcat_liftFp16Tensor hEvalCat])
      (by simpa using hYSh)
    simp [evalNodes, hNd]
  have hRel1 := lowerEnvRel_step_mid (envMid := envCore) (outName := outName) (yOnnx := yOnnx) false
    hRel (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ => rfl) hYSh (fun _ => hOutDims)
  exact lowerOnnxNodes_sim_compose (emitted := [coreNdDef]) (envMid := envCore)
    hEvalNd hEvalOnnxStep
    (fun hNN =>
      ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore [coreNdDef]
                (fun x hx a hOp => by simp only [List.mem_singleton] at hx; subst hx; cases hOp)]
          exact hEvalOnnxStep,
       hYNN hNN⟩)
    (ih (nextVid + 1) _ _ _ _ hTail hRel1 (initEnvMatch_cons hInit hNotDupOnnx))

theorem lowerConcat_sim
    {opset : Int} {inits : List OnnxInitSpec} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode} {rest : List OnnxNode}
    {nextVid nv1 nextVid' : Nat} {mp mp1 mp' : OnnxLowerMap}
    {acc coreNds coreNodes : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisj : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hOpCat : nd.opType = "Concat")
    (hStep : lowerConcat inits nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hTail : lowerOnnxNodes opset inits int64Inits nv1 mp1 rest (coreNds.reverse ++ acc) = .ok (nextVid', mp', coreNodes))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx)
    (ih : ∀ nextVid mp acc envOnnx envCore,
      lowerOnnxNodes opset inits int64Inits nextVid mp rest acc = .ok (nextVid', mp', coreNodes) →
      LowerEnvRel nextVid mp envOnnx envCore →
      InitEnvMatch inits envOnnx →
      LowerNodesSimResult opset int64Inits rest nextVid' mp mp' acc coreNodes envOnnx envCore) :
    LowerNodesSimResult opset int64Inits (nd :: rest) nextVid' mp mp' acc coreNodes envOnnx envCore := by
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
  have hEvalNd : evalOnnxNodeWithContext opset int64Inits envOnnx nd = .ok ((outName, yOnnx) :: envOnnx) := by
    apply evalOnnxNodeWithContext_of_node hDomOk hDisj (by rw [hOpCat]; decide) (by rw [hOpCat]; decide)
    unfold evalOnnxNode
    simp only [hDomOk, hOpCat, Bool.false_eq_true, ↓reduceIte]
    apply evalOnnxConcat_of_general
    unfold evalOnnxConcatGeneral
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
          have hRel1 := lowerEnvRel_step_mid (envMid := envMidPre) (outName := outName) (yOnnx := yOnnx) false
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
            hYOnnxSh (fun _ => hOutDims)
          rw [hNvEq] at hTail
          exact lowerOnnxNodes_sim_compose (emitted := ndsM) (envMid := envMidPre) (nvMid := outVidM)
            hEvalNd hEvalStep
            (fun hNN => ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore ndsM hNoLutM]; exact hEvalStep, hYNNFun hNN⟩)
            (ih (outVidM + 1) _ _ _ _ hTail hRel1 (initEnvMatch_cons hInit hNotDupOnnx))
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
        have hRel1 := lowerEnvRel_step_mid (envMid := envCore) (outName := outName) (yOnnx := yOnnx) false
          hRel (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ => rfl) hYOnnxSh (fun _ => hOutDims)
        exact lowerOnnxNodes_sim_compose (emitted := [coreNdDef]) (envMid := envCore)
          hEvalNd hEvalOnnxStep
          (fun hNN =>
            ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore [coreNdDef]
                      (fun x hx a hOp => by simp only [List.mem_singleton] at hx; subst hx; cases hOp)]
                exact hEvalOnnxStep,
             hYNNFun hNN⟩)
          (ih (nextVid + 1) _ _ _ _ hTail hRel1 (initEnvMatch_cons hInit hNotDupOnnx))
    | cons p1 pRest2 =>
      -- 2+ inputs Concat
      have hAxDef : (if rawAxis < 0 then rawAxis + (p0.2.1.length : Int) else rawAxis).toNat = ax := by
        simp [ax, normAxis, rank, firstShape, hInf]
      simp only [hInf] at hS9
      rw [← hInf, hAxDef] at hS9
      cases hOutSh : outShape with
      | cons d0 r0 =>
        cases r0 with
        | cons d1 r1 =>
          cases r1 with
          | nil =>
            -- outShape = [d0, d1]
            rw [hOutSh] at hS9
            by_cases h2D : (d0 >= 2 && d1 >= 1) = true
            · simp only [h2D, ↓reduceIte] at hS9
              obtain ⟨⟨nvP, prepVids, prepNds⟩, hPrep, hPure⟩ := except_bind_ok hS9
              cases hPure
              have hD0Ge : 2 ≤ d0 := (Bool.and_eq_true _ _ |>.mp h2D |> And.left |> of_decide_eq_true)
              have hD1Pos : 0 < d1 := (Bool.and_eq_true _ _ |>.mp h2D |> And.right |> of_decide_eq_true)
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
                evalConcat_2d_lift_eq ax d0 d1 hAxLt2 hD0Ge hD1Pos tsO ts' hTsNE hCorresp yOnnx hEvalCat
                  (hYOnnxSh.trans hOutSh)
              let catNode : IRNode CoreOp := {
                name := if nd.name.isEmpty then outName else nd.name
                op := .concat (ax + 1)
                inputs := prepVids.toArray
                outputs := #[(nvP, { shape := #[1, d0, d1], dtype := .fp16 })]
              }
              have hNdCat : evalNode onnxCoreQuantSem envMid catNode =
                  some (Env.set envMid nvP (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) :=
                evalSingleOutputNode_sem onnxCoreQuantSem envMid catNode (ts'.map liftFp16Tensor) nvP _
                  (liftOnnxToCoreTensorVal yOnnx) rfl
                  (by simpa [catNode] using hLuP)
                  (by simp [catNode, onnxCoreQuantSem, mkCoreSemantics, evalConcat_liftFp16Tensor hCatLift])
                  (by simp [liftOnnxToCoreTensorVal_shape, hYOnnxSh, hOutSh, onnxShapeToCoreShape, h2D])
              have hEvalOnnxStep : evalNodes onnxCoreQuantSem envCore (prepNds ++ [catNode]) =
                  some (Env.set envMid nvP (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
                rw [evalNodes_append, hEvalP]; simp [evalNodes, hNdCat]
              have hNoLutAll : ∀ x ∈ prepNds ++ [catNode], ∀ a, x.op ≠ .lut a := by
                intro x hx a hOp
                rcases List.mem_append.mp hx with h1 | h2
                · exact hNoLutP x h1 a hOp
                · rcases List.mem_singleton.mp h2 with rfl; cases hOp
              have hRel1 := lowerEnvRel_step_mid (envMid := envMid) (outName := outName) (yOnnx := yOnnx) false
                hRel hLeP hFrLoP hFrHiP
                hYOnnxSh (fun _ => hOutDims)
              exact lowerOnnxNodes_sim_compose (emitted := prepNds ++ [catNode]) (envMid := envMid)
                hEvalNd hEvalOnnxStep
                (fun hNN => ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore _ hNoLutAll]; exact hEvalOnnxStep,
                  hYNNFun hNN⟩)
                (ih (nvP + 1) _ _ _ _ (by simpa [hOutSh, outName, catNode] using hTail) hRel1 (initEnvMatch_cons hInit hNotDupOnnx))
            · have h2DF : (d0 >= 2 && d1 >= 1) = false := Bool.eq_false_iff.mpr h2D
              simp only [h2DF, Bool.false_eq_true, ↓reduceIte] at hS9
              cases hS9
              obtain ⟨hNLIn, hNLOut⟩ := hNoLiftOf (fun m k hEq => by
                rw [hOutSh] at hEq
                rcases List.cons.inj hEq with ⟨rfl, hEq2⟩
                rcases List.cons.inj hEq2 with ⟨rfl, _⟩
                intro ⟨h1, h2⟩
                exact h2D (by simp [h1, h2]))
              exact lowerConcatDirect_sim hOutDims hNotDupOnnx hCoreIns hNLIn hNLOut
                (hLenTs.trans hLenInf.symm) hEvalNd hEvalCat hYOnnxSh hYNNFun
                (by simpa [hOutSh] using hTail) hRel hInit ih
          | cons d2 r2 =>
            cases r2 with
            | cons d3 r3 =>
              cases r3 with
              | nil =>
                cases hD0 : d0 with
                | succ d0' =>
                  cases d0' with
                  | zero =>
                    cases hD2 : d2 with
                    | succ d2' =>
                      cases d2' with
                      | zero =>
                        -- outShape = [1, d1, 1, d3]
                        rw [hOutSh, hD0, hD2] at hS9
                        simp only [Nat.zero_add] at hS9
                        by_cases hH1W : (ax == 3 && !concatWPrefixAligned 0 (inInfos.map (·.2.1))) = true
                        · simp only [hH1W, ↓reduceIte] at hS9
                          obtain ⟨⟨nvP, prepVids, prepNds⟩, hPrep, hPure⟩ := except_bind_ok hS9
                          let baseName := if nd.name.isEmpty then outName else nd.name
                          cases hEmitTr : emitChunkedTransposeHW baseName nvP d1 d3 1 (nvP + 1) with
                          | mk nvTr pairTr =>
                            cases pairTr with
                            | mk outVidTr trNds =>
                              rw [show (if nd.name.isEmpty then outName else nd.name) = baseName from rfl, hEmitTr] at hPure
                              dsimp only at hPure
                              cases hPure
                              have hAx3 : ax = 3 := by
                                simp only [Bool.and_eq_true, beq_iff_eq] at hH1W; exact hH1W.1
                              rw [hAx3] at hEvalCat hEachSh
                              have hOutPos' : 0 < d1 ∧ 0 < d3 := by
                                rw [hOutSh, hD0, hD2] at hOutPos; simp at hOutPos; exact hOutPos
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
                                  tv.shape = sh ∧ sh.getD 1 0 = d1 ∧ sh.all (· > 0) = true := by
                                intro i hi
                                have hi1 : i < nd.inputs.toList.length := by simp [hLenInf] at hi; omega
                                have hi2 : i < tsO.length := hLenTs.symm ▸ hi1
                                have hi3 : i < inInfos.length := hLenInf.symm ▸ hi1
                                obtain ⟨_, hO, hC, hS, hVLt⟩ := hAt i hi1 hi2 hi3
                                have hMemSh : tsO[i].shape ∈ tsO.map (·.shape) := List.mem_map_of_mem (List.getElem_mem hi2)
                                obtain ⟨_, hPosI, hOtherI, _⟩ := hEachSh tsO[i].shape hMemSh
                                have hC1 : tsO[i].shape.getD 1 0 = d1 := by
                                  have := hOtherI 1 (by rw [hOutSh]; simp) (by decide)
                                  simpa [hOutSh, hD0, hD2] using this
                                simp only [List.getElem_map, List.getElem_zip]
                                exact ⟨hVLt, hO, hC, hS, hS ▸ hC1, hS ▸ hPosI⟩
                              obtain ⟨envMid1, ts', hLeP, hNoLutP, hEvalP, hLuP, hFrLoP, hFrHiP, hCorresp⟩ :=
                                prepareConcatH1WInputs_sim hOutPos'.1 hPrep hNamedLen hAtH1W hInit
                              obtain ⟨y2, hCat2, hY2Sh, hRshY⟩ :=
                                evalConcat_h1w_reshape_eq d1 d3 hOutPos'.1 hOutPos'.2 tsO ts' hTsNE hCorresp yOnnx
                                  hEvalCat (by rw [hYOnnxSh, hOutSh, hD0, hD2])
                              have hLiftY : liftOnnxToCoreTensorVal yOnnx = yOnnx :=
                                liftOnnxToCoreTensorVal_eq_self yOnnx (by rw [hYOnnxSh, hOutSh, hD0, hD2]; rfl)
                              let catNode : IRNode CoreOp := {
                                name := s!"{baseName}_cat2"
                                op := .concat 2
                                inputs := prepVids.toArray
                                outputs := #[(nvP, { shape := #[1, d1, d3, 1], dtype := .fp16 })]
                              }
                              have hTrY : evalTranspose #[0, 1, 3, 2] y2 = some yOnnx := by
                                obtain ⟨yT, hTrT, hYTSh, hYTData⟩ :=
                                  evalTranspose_0132_hw1 hOutPos'.1 hOutPos'.2 y2 hY2Sh
                                have hEqY : yT = yOnnx := by
                                  apply tensorVal_ext_u16 (hYTSh.trans (hYOnnxSh.trans (by rw [hOutSh, hD0, hD2])).symm)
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
                              have hRel1 := lowerEnvRel_step_mid (envMid := envMid3) (nvMid := outVidTr) (outName := outName)
                                (yOnnx := yOnnx) false hRel (by omega)
                                (fun v hv => by
                                  rw [hFrLoTr v (by omega)]
                                  simp only [envMid2, Env.set, beq_false_of_ne (by omega : v ≠ nvP)]
                                  exact hFrLoP v hv)
                                (fun v hv => by
                                  rw [hFrHiTr v hv]
                                  simp only [envMid2, Env.set, beq_false_of_ne (by omega : v ≠ nvP)]
                                  exact hFrHiP v (by omega))
                                hYOnnxSh (fun _ => hOutDims)
                              exact lowerOnnxNodes_sim_compose (emitted := prepNds ++ [catNode] ++ trNds) (envMid := envMid3)
                                hEvalNd hEvalOnnxStep
                                (fun hNN => ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore _ hNoLutAll]; exact hEvalOnnxStep,
                                  hYNNFun hNN⟩)
                                (ih (outVidTr + 1) _ _ _ _ (by rw [← hNvTrEq]; simpa [hOutSh, hD0, hD2, outName, baseName, catNode] using hTail) hRel1
                                  (initEnvMatch_cons hInit hNotDupOnnx))
                        · have hH1WF : (ax == 3 && !concatWPrefixAligned 0 (inInfos.map (·.2.1))) = false :=
                            Bool.eq_false_iff.mpr hH1W
                          simp only [hH1WF, Bool.false_eq_true, ↓reduceIte] at hS9
                          cases hS9
                          obtain ⟨hNLIn, hNLOut⟩ := hNoLiftOf (fun _ _ hEq => by rw [hOutSh] at hEq; cases hEq)
                          exact lowerConcatDirect_sim hOutDims hNotDupOnnx hCoreIns hNLIn hNLOut
                            (hLenTs.trans hLenInf.symm) hEvalNd hEvalCat hYOnnxSh hYNNFun
                            (by simpa [hOutSh, hD0, hD2] using hTail) hRel hInit ih
                      | succ _ =>
                        rw [hOutSh, hD0, hD2] at hS9; simp only [Nat.zero_add] at hS9; cases hS9
                        obtain ⟨hNLIn, hNLOut⟩ := hNoLiftOf (fun _ _ hEq => by rw [hOutSh] at hEq; cases hEq)
                        exact lowerConcatDirect_sim hOutDims hNotDupOnnx hCoreIns hNLIn hNLOut
                          (hLenTs.trans hLenInf.symm) hEvalNd hEvalCat hYOnnxSh hYNNFun
                          (by simpa [hOutSh, hD0, hD2] using hTail) hRel hInit ih
                    | zero =>
                      rw [hOutSh, hD0, hD2] at hS9; simp only [Nat.zero_add] at hS9; cases hS9
                      obtain ⟨hNLIn, hNLOut⟩ := hNoLiftOf (fun _ _ hEq => by rw [hOutSh] at hEq; cases hEq)
                      exact lowerConcatDirect_sim hOutDims hNotDupOnnx hCoreIns hNLIn hNLOut
                        (hLenTs.trans hLenInf.symm) hEvalNd hEvalCat hYOnnxSh hYNNFun
                        (by simpa [hOutSh, hD0, hD2] using hTail) hRel hInit ih
                  | succ _ =>
                    rw [hOutSh, hD0] at hS9; cases hS9
                    obtain ⟨hNLIn, hNLOut⟩ := hNoLiftOf (fun _ _ hEq => by rw [hOutSh] at hEq; cases hEq)
                    exact lowerConcatDirect_sim hOutDims hNotDupOnnx hCoreIns hNLIn hNLOut
                      (hLenTs.trans hLenInf.symm) hEvalNd hEvalCat hYOnnxSh hYNNFun
                      (by simpa [hOutSh, hD0] using hTail) hRel hInit ih
                | zero =>
                  rw [hOutSh, hD0] at hS9; cases hS9
                  obtain ⟨hNLIn, hNLOut⟩ := hNoLiftOf (fun _ _ hEq => by rw [hOutSh] at hEq; cases hEq)
                  exact lowerConcatDirect_sim hOutDims hNotDupOnnx hCoreIns hNLIn hNLOut
                    (hLenTs.trans hLenInf.symm) hEvalNd hEvalCat hYOnnxSh hYNNFun
                    (by simpa [hOutSh, hD0] using hTail) hRel hInit ih
              | cons _ _ =>
                rw [hOutSh] at hS9; simp only at hS9; cases hS9
                obtain ⟨hNLIn, hNLOut⟩ := hNoLiftOf (fun _ _ hEq => by rw [hOutSh] at hEq; cases hEq)
                exact lowerConcatDirect_sim hOutDims hNotDupOnnx hCoreIns hNLIn hNLOut
                  (hLenTs.trans hLenInf.symm) hEvalNd hEvalCat hYOnnxSh hYNNFun
                  (by simpa [hOutSh] using hTail) hRel hInit ih
            | nil =>
              rw [hOutSh] at hS9; simp only at hS9; cases hS9
              obtain ⟨hNLIn, hNLOut⟩ := hNoLiftOf (fun _ _ hEq => by rw [hOutSh] at hEq; cases hEq)
              exact lowerConcatDirect_sim hOutDims hNotDupOnnx hCoreIns hNLIn hNLOut
                (hLenTs.trans hLenInf.symm) hEvalNd hEvalCat hYOnnxSh hYNNFun
                (by simpa [hOutSh] using hTail) hRel hInit ih
        | nil =>
          rw [hOutSh] at hS9; simp only at hS9; cases hS9
          obtain ⟨hNLIn, hNLOut⟩ := hNoLiftOf (fun _ _ hEq => by rw [hOutSh] at hEq; cases hEq)
          exact lowerConcatDirect_sim hOutDims hNotDupOnnx hCoreIns hNLIn hNLOut
            (hLenTs.trans hLenInf.symm) hEvalNd hEvalCat hYOnnxSh hYNNFun
            (by simpa [hOutSh] using hTail) hRel hInit ih
      | nil =>
        rw [hOutSh] at hS9; dsimp only at hS9; cases hS9
        obtain ⟨hNLIn, hNLOut⟩ := hNoLiftOf (fun _ _ hEq => by rw [hOutSh] at hEq; cases hEq)
        exact lowerConcatDirect_sim hOutDims hNotDupOnnx hCoreIns hNLIn hNLOut
          (hLenTs.trans hLenInf.symm) hEvalNd hEvalCat hYOnnxSh hYNNFun
          (by simpa [hOutSh] using hTail) hRel hInit ih

-- ============================================================================
-- 3. `lowerReshape_sim`
-- ============================================================================

theorem lowerReshape_sim
    {opset : Int} {inits : List OnnxInitSpec} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode} {rest : List OnnxNode}
    {nextVid nv1 nextVid' : Nat} {mp mp1 mp' : OnnxLowerMap}
    {acc coreNds coreNodes : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisj : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hOpRsh : nd.opType = "Reshape")
    (hStep : lowerReshape opset int64Inits nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hTail : lowerOnnxNodes opset inits int64Inits nv1 mp1 rest (coreNds.reverse ++ acc) = .ok (nextVid', mp', coreNodes))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx)
    (ih : ∀ nextVid mp acc envOnnx envCore,
      lowerOnnxNodes opset inits int64Inits nextVid mp rest acc = .ok (nextVid', mp', coreNodes) →
      LowerEnvRel nextVid mp envOnnx envCore →
      InitEnvMatch inits envOnnx →
      LowerNodesSimResult opset int64Inits rest nextVid' mp mp' acc coreNodes envOnnx envCore) :
    LowerNodesSimResult opset int64Inits (nd :: rest) nextVid' mp mp' acc coreNodes envOnnx envCore := by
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
          checkOutputsDisjointFromInt64_single hOutSz1 hDisj hOutNonEmpty
        have hEvalNd : evalOnnxNodeWithContext opset int64Inits envOnnx nd = .ok ((outName, yOnnx) :: envOnnx) := by
          unfold evalOnnxNodeWithContext
          simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisj, hOpRsh]
          unfold evalOnnxReshape
          simp only [bind, Except.bind, hOpsetGe, hArity, hAllowZero, outName, hOutNonEmpty,
            hNotDupOnnx, hNotI64, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hOnnxIn, hShSpec,
            h1D, hResShO, hEvalRsh, pure, Except.pure]
        have hCoreInSh : (liftOnnxToCoreTensorVal tvIn).shape = coreInSh := by
          rw [liftOnnxToCoreTensorVal_shape, hTvSh]
        obtain ⟨envMid, hNvEq, hLeOut, hNoLut, hEvalOnnxStep, hFrLo, hFrHi⟩ :=
          emitReshapeBridged_sim hEmit hInVidLt hCoreIn hCoreInSh hEvalRshCore
        have hRel1 := lowerEnvRel_step_mid (envMid := envMid) (nvMid := outVidR) (outName := outName) (yOnnx := yOnnx) false
          hRel hLeOut hFrLo hFrHi hYSh (fun _ => hOutDims)
        exact lowerOnnxNodes_sim_compose (emitted := coreNds) (envMid := envMid)
          hEvalNd hEvalOnnxStep
          (fun hNN =>
            ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore coreNds hNoLut]
                exact hEvalOnnxStep,
             hYNN (allNonNaN_val hNN hLu hOnnxIn)⟩)
          (ih (outVidR + 1) _ _ _ _ (by rw [← hNvEq]; exact hTail) hRel1 (initEnvMatch_cons hInit hNotDupOnnx))

-- ============================================================================
-- 4. `lowerTranspose_sim`
-- ============================================================================

theorem lowerTranspose_sim
    {opset : Int} {inits : List OnnxInitSpec} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode} {rest : List OnnxNode}
    {nextVid nv1 nextVid' : Nat} {mp mp1 mp' : OnnxLowerMap}
    {acc coreNds coreNodes : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisj : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hOpTr : nd.opType = "Transpose")
    (hStep : lowerTranspose nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hTail : lowerOnnxNodes opset inits int64Inits nv1 mp1 rest (coreNds.reverse ++ acc) = .ok (nextVid', mp', coreNodes))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx)
    (ih : ∀ nextVid mp acc envOnnx envCore,
      lowerOnnxNodes opset inits int64Inits nextVid mp rest acc = .ok (nextVid', mp', coreNodes) →
      LowerEnvRel nextVid mp envOnnx envCore →
      InitEnvMatch inits envOnnx →
      LowerNodesSimResult opset int64Inits rest nextVid' mp mp' acc coreNodes envOnnx envCore) :
    LowerNodesSimResult opset int64Inits (nd :: rest) nextVid' mp mp' acc coreNodes envOnnx envCore := by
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
  have hEvalNd : evalOnnxNodeWithContext opset int64Inits envOnnx nd = .ok ((outName, yOnnx) :: envOnnx) := by
    apply evalOnnxNodeWithContext_of_node hDomOk hDisj (by rw [hOpTr]; decide) (by rw [hOpTr]; decide)
    unfold evalOnnxNode
    simp only [hDomOk, hOpTr, Bool.false_eq_true, ↓reduceIte]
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
          have hEvalOnnxStep : evalNodes onnxCoreQuantSem envCore [coreNdDef] =
              some (Env.set envCore nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
            have hNd := evalSingleOutputNode_sem onnxCoreQuantSem envCore coreNdDef
              [liftFp16Tensor (liftOnnxToCoreTensorVal tvIn)] nextVid _ (liftOnnxToCoreTensorVal yOnnx) rfl
              (by simp [coreNdDef, lookupAll, hCoreIn])
              (by simp [coreNdDef, coreOutSh, onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hEvalRsh])
              (by simp [coreOutSh, liftOnnxToCoreTensorVal_shape, hYOutSh])
            simp [evalNodes, hNd]
          have hRel1 := lowerEnvRel_step_mid (envMid := envCore) (outName := outName) (yOnnx := yOnnx) false
            hRel (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ => rfl) hYOutSh (fun _ => hOutDims)
          exact lowerOnnxNodes_sim_compose (emitted := [coreNdDef]) (envMid := envCore)
            hEvalNd hEvalOnnxStep
            (fun hNN =>
              ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore [coreNdDef]
                        (fun x hx a hOp => by simp only [List.mem_singleton] at hx; subst hx; cases hOp)]
                  exact hEvalOnnxStep,
               hYNNFun hNN⟩)
            (ih (nextVid + 1) _ _ _ _ (by simpa [hInSh, outShape, outName, coreOutSh, coreNdDef] using hTail) hRel1 (initEnvMatch_cons hInit hNotDupOnnx))
        · have hFlatF : (perm == #[0, 1] || d0 == 1 || d1 == 1) = false := Bool.eq_false_iff.mpr hFlat
          simp only [hFlatF, Bool.false_eq_true, ↓reduceIte] at hS7
          cases hS7
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hFlatF
          have hGe : 2 ≤ d0 ∧ 2 ≤ d1 := by omega
          have hEvalTr3 := evalTranspose_2d_lift hTvSh hGe.1 hGe.2 hValPerm hSz2 hFlatF.1.1 hEvalTr
          have hPerm10 : perm = #[1, 0] := by
            have hSub : perm.size = 2 := hSz2
            have hVal := hValPerm
            have hNe := hFlatF.1.1
            have h0Lt : 0 < perm.size := by omega
            have h1Lt : 1 < perm.size := by omega
            have hAll := (Bool.and_eq_true _ _ |>.mp hVal).1
            have hNd := (Bool.and_eq_true _ _ |>.mp hVal).2
            have ha0 : perm[0]'h0Lt < 2 := hSub ▸ of_decide_eq_true (Array.all_eq_true.mp hAll 0 h0Lt)
            have ha1 : perm[1]'h1Lt < 2 := hSub ▸ of_decide_eq_true (Array.all_eq_true.mp hAll 1 h1Lt)
            have hEqA : perm = #[perm[0]'h0Lt, perm[1]'h1Lt] := by
              apply Array.ext; · simp [hSub]
              · intro i hi1 _; match i with | 0 => rfl | 1 => rfl
            have hNe01 : perm[0]'h0Lt ≠ perm[1]'h1Lt := by
              rw [hEqA] at hNd; intro hEq; simp [listNodupB, hEq] at hNd
            have : perm[0]'h0Lt = 1 ∧ perm[1]'h1Lt = 0 := by
              by_cases h0 : perm[0]'h0Lt = 0
              · exfalso; exact hNe (by rw [hEqA, h0, show perm[1]'h1Lt = 1 by omega])
              · omega
            rw [hEqA, this.1, this.2]
          have hOut2D : outShape = [d1, d0] := by simp [outShape, hInSh, hPerm10, transposeShape]
          let coreNdDef : IRNode CoreOp := {
            name := if nd.name.isEmpty then outName else nd.name
            op := .transpose #[0, 2, 1]
            inputs := #[inVid]
            outputs := #[(nextVid, { shape := #[1, d1, d0], dtype := .fp16 })]
          }
          have hEvalOnnxStep : evalNodes onnxCoreQuantSem envCore [coreNdDef] =
              some (Env.set envCore nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
            have hNd := evalSingleOutputNode_sem onnxCoreQuantSem envCore coreNdDef
              [liftFp16Tensor (liftOnnxToCoreTensorVal tvIn)] nextVid _ (liftOnnxToCoreTensorVal yOnnx) rfl
              (by simp [coreNdDef, lookupAll, hCoreIn])
              (by simp [coreNdDef, onnxCoreQuantSem, mkCoreSemantics, evalTranspose_liftFp16Tensor _ _ _ hEvalTr3])
              (by simp [liftOnnxToCoreTensorVal_shape, hYOutSh, hOut2D, onnxShapeToCoreShape, hGe.2, show 1 ≤ d0 by omega])
            simp [evalNodes, hNd]
          have hRel1 := lowerEnvRel_step_mid (envMid := envCore) (outName := outName) (yOnnx := yOnnx) false
            hRel (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ => rfl) hYOutSh (fun _ => hOutDims)
          exact lowerOnnxNodes_sim_compose (emitted := [coreNdDef]) (envMid := envCore)
            hEvalNd hEvalOnnxStep
            (fun hNN =>
              ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore [coreNdDef]
                        (fun x hx a hOp => by simp only [List.mem_singleton] at hx; subst hx; cases hOp)]
                  exact hEvalOnnxStep,
               hYNNFun hNN⟩)
            (ih (nextVid + 1) _ _ _ _ (by simpa [hInSh, outShape, outName, coreNdDef] using hTail) hRel1 (initEnvMatch_cons hInit hNotDupOnnx))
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
          by_cases hDir : (perm == #[0, 1, 2] || perm == #[0, 2, 1]) = true
          · simp only [hDir, ↓reduceIte] at hS7
            cases hS7
            let coreNdDef : IRNode CoreOp := {
              name := if nd.name.isEmpty then outName else nd.name
              op := .transpose perm
              inputs := #[inVid]
              outputs := #[(nextVid, { shape := outShape.toArray, dtype := .fp16 })]
            }
            have hEvalOnnxStep : evalNodes onnxCoreQuantSem envCore [coreNdDef] =
                some (Env.set envCore nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
              rw [hLiftY]
              have hNd := evalSingleOutputNode_sem onnxCoreQuantSem envCore coreNdDef
                [liftFp16Tensor tvIn] nextVid _ yOnnx rfl
                (by simp [coreNdDef, lookupAll, hCoreIn])
                (by simp [coreNdDef, onnxCoreQuantSem, mkCoreSemantics, evalTranspose_liftFp16Tensor _ _ _ hEvalTr])
                (by simpa using hYOutSh)
              simp [evalNodes, hNd]
            have hRel1 := lowerEnvRel_step_mid (envMid := envCore) (outName := outName) (yOnnx := yOnnx) false
              hRel (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ => rfl) hYOutSh (fun _ => hOutDims)
            exact lowerOnnxNodes_sim_compose (emitted := [coreNdDef]) (envMid := envCore)
              hEvalNd hEvalOnnxStep
              (fun hNN =>
                ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore [coreNdDef]
                          (fun x hx a hOp => by simp only [List.mem_singleton] at hx; subst hx; cases hOp)]
                    exact hEvalOnnxStep,
                 hYNNFun hNN⟩)
              (ih (nextVid + 1) _ _ _ _ (by simpa [hInSh, outShape, outName, coreNdDef] using hTail) hRel1 (initEnvMatch_cons hInit hNotDupOnnx))
          · have hDirF : (perm == #[0, 1, 2] || perm == #[0, 2, 1]) = false := Bool.eq_false_iff.mpr hDir
            simp only [hDirF, Bool.false_eq_true, ↓reduceIte] at hS7
            by_cases h210 : (d0 == 1 && perm == #[2, 1, 0]) = true
            · simp only [h210, ↓reduceIte] at hS7
              cases hS7
              simp only [Bool.and_eq_true, beq_iff_eq] at h210
              rcases h210 with ⟨rfl, rfl⟩
              obtain ⟨t1, t2, hRsh1, hT1Sh, hTr2, hT2Sh, hRshMid⟩ := evalTranspose_3d_h1_210_via4d hTvSh hPos3.2.1 hPos3.2.2
              have hRshY : evalReshape #[d2, d1, 1] t2 = some yOnnx := hRshMid.trans hEvalTr
              let baseName := if nd.name.isEmpty then outName else nd.name
              let r1Node : IRNode CoreOp := {
                name := s!"{baseName}_r4d"
                op := .reshape #[1, d1, 1, d2]
                inputs := #[inVid]
                outputs := #[(nextVid, { shape := #[1, d1, 1, d2], dtype := .fp16 })]
              }
              let trNode : IRNode CoreOp := {
                name := s!"{baseName}_tr"
                op := .transpose #[0, 3, 1, 2]
                inputs := #[nextVid]
                outputs := #[(nextVid + 1, { shape := #[1, d2, d1, 1], dtype := .fp16 })]
              }
              let r2Node : IRNode CoreOp := {
                name := baseName
                op := .reshape #[d2, d1, 1]
                inputs := #[nextVid + 1]
                outputs := #[(nextVid + 2, { shape := #[d2, d1, 1], dtype := .fp16 })]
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
                  (by have : outShape = [d2, d1, 1] := by simp [outShape, hInSh, transposeShape]
                      simpa [this] using hYOutSh)
              have hEvalOnnxStep : evalNodes onnxCoreQuantSem envCore [r1Node, trNode, r2Node] =
                  some (Env.set env2 (nextVid + 2) (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
                simp [evalNodes, hNd1, hNd2, hNd3]
              have hRel1 := lowerEnvRel_step_mid (envMid := env2) (nvMid := nextVid + 2) (outName := outName) (yOnnx := yOnnx) false
                hRel (by omega)
                (fun v hv => by
                  simp [env2, env1, Env.set, beq_false_of_ne (by omega : v ≠ nextVid + 1),
                    beq_false_of_ne (by omega : v ≠ nextVid)])
                (fun v hv => by
                  simp [env2, env1, Env.set, beq_false_of_ne (by omega : v ≠ nextVid + 1),
                    beq_false_of_ne (by omega : v ≠ nextVid)])
                hYOutSh (fun _ => hOutDims)
              exact lowerOnnxNodes_sim_compose (emitted := [r1Node, trNode, r2Node]) (envMid := env2)
                hEvalNd hEvalOnnxStep
                (fun hNN =>
                  ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore [r1Node, trNode, r2Node]
                            (fun x hx a hOp => by
                              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                              rcases hx with rfl | rfl | rfl <;> cases hOp)]
                      exact hEvalOnnxStep,
                   hYNNFun hNN⟩)
                (ih (nextVid + 3) _ _ _ _ (by simpa [hInSh, outShape, outName, baseName, r1Node, trNode, r2Node] using hTail) hRel1 (initEnvMatch_cons hInit hNotDupOnnx))
            · have h210F : (d0 == 1 && perm == #[2, 1, 0]) = false := Bool.eq_false_iff.mpr h210
              simp only [h210F, Bool.false_eq_true, ↓reduceIte] at hS7
              by_cases h120 : (d0 == 1 && perm == #[1, 2, 0]) = true
              · simp only [h120, ↓reduceIte] at hS7
                cases hS7
                simp only [Bool.and_eq_true, beq_iff_eq] at h120
                rcases h120 with ⟨rfl, rfl⟩
                obtain ⟨t1, t2, hRsh1, hT1Sh, hTr2, hT2Sh, hRshMid⟩ := evalTranspose_3d_h1_120_via4d hTvSh hPos3.2.1 hPos3.2.2
                have hRshY : evalReshape #[d1, d2, 1] t2 = some yOnnx := hRshMid.trans hEvalTr
                let baseName := if nd.name.isEmpty then outName else nd.name
                let r1Node : IRNode CoreOp := {
                  name := s!"{baseName}_r4d"
                  op := .reshape #[1, d1, 1, d2]
                  inputs := #[inVid]
                  outputs := #[(nextVid, { shape := #[1, d1, 1, d2], dtype := .fp16 })]
                }
                let trNode : IRNode CoreOp := {
                  name := s!"{baseName}_tr"
                  op := .transpose #[0, 1, 3, 2]
                  inputs := #[nextVid]
                  outputs := #[(nextVid + 1, { shape := #[1, d1, d2, 1], dtype := .fp16 })]
                }
                let r2Node : IRNode CoreOp := {
                  name := baseName
                  op := .reshape #[d1, d2, 1]
                  inputs := #[nextVid + 1]
                  outputs := #[(nextVid + 2, { shape := #[d1, d2, 1], dtype := .fp16 })]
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
                    (by have : outShape = [d1, d2, 1] := by simp [outShape, hInSh, transposeShape]
                        simpa [this] using hYOutSh)
                have hEvalOnnxStep : evalNodes onnxCoreQuantSem envCore [r1Node, trNode, r2Node] =
                    some (Env.set env2 (nextVid + 2) (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
                  simp [evalNodes, hNd1, hNd2, hNd3]
                have hRel1 := lowerEnvRel_step_mid (envMid := env2) (nvMid := nextVid + 2) (outName := outName) (yOnnx := yOnnx) false
                  hRel (by omega)
                  (fun v hv => by
                    simp [env2, env1, Env.set, beq_false_of_ne (by omega : v ≠ nextVid + 1),
                      beq_false_of_ne (by omega : v ≠ nextVid)])
                  (fun v hv => by
                    simp [env2, env1, Env.set, beq_false_of_ne (by omega : v ≠ nextVid + 1),
                      beq_false_of_ne (by omega : v ≠ nextVid)])
                  hYOutSh (fun _ => hOutDims)
                exact lowerOnnxNodes_sim_compose (emitted := [r1Node, trNode, r2Node]) (envMid := env2)
                  hEvalNd hEvalOnnxStep
                  (fun hNN =>
                    ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore [r1Node, trNode, r2Node]
                              (fun x hx a hOp => by
                                simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                                rcases hx with rfl | rfl | rfl <;> cases hOp)]
                        exact hEvalOnnxStep,
                     hYNNFun hNN⟩)
                  (ih (nextVid + 3) _ _ _ _ (by simpa [hInSh, outShape, outName, baseName, r1Node, trNode, r2Node] using hTail) hRel1 (initEnvMatch_cons hInit hNotDupOnnx))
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
                  have hEvalOnnxStep : evalNodes onnxCoreQuantSem envCore [coreNdDef] =
                      some (Env.set envCore nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
                    rw [hLiftY]
                    have hNd := evalSingleOutputNode_sem onnxCoreQuantSem envCore coreNdDef
                      [liftFp16Tensor tvIn] nextVid _ yOnnx rfl
                      (by simp [coreNdDef, lookupAll, hCoreIn])
                      (by simp [coreNdDef, onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hEvalRsh])
                      (by simpa using hYOutSh)
                    simp [evalNodes, hNd]
                  have hRel1 := lowerEnvRel_step_mid (envMid := envCore) (outName := outName) (yOnnx := yOnnx) false
                    hRel (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ => rfl) hYOutSh (fun _ => hOutDims)
                  exact lowerOnnxNodes_sim_compose (emitted := [coreNdDef]) (envMid := envCore)
                    hEvalNd hEvalOnnxStep
                    (fun hNN =>
                      ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore [coreNdDef]
                                (fun x hx a hOp => by simp only [List.mem_singleton] at hx; subst hx; cases hOp)]
                          exact hEvalOnnxStep,
                       hYNNFun hNN⟩)
                    (ih (nextVid + 1) _ _ _ _ (by simpa [hInSh, outShape, outName, coreNdDef] using hTail) hRel1 (initEnvMatch_cons hInit hNotDupOnnx))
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
                by_cases hP0 : (perm.getD 0 0 == 0) = true
                · simp only [hP0, ↓reduceIte] at hS7
                  by_cases hP0132 : (perm == #[0, 1, 3, 2]) = true
                  · simp only [hP0132, ↓reduceIte] at hS7
                    let baseName := if nd.name.isEmpty then outName else nd.name
                    cases hEmit : emitChunkedTransposeHW baseName inVid d1 d2 d3 nextVid with
                    | mk nvTr pairTr =>
                      cases pairTr with
                      | mk outVidTr trNds =>
                        rw [show (if nd.name.isEmpty then outName else nd.name) = baseName from rfl, hEmit] at hS7
                        dsimp only at hS7
                        cases hS7
                        have hPermEq : perm = #[0, 1, 3, 2] := beq_iff_eq.mp hP0132
                        obtain ⟨envMid, hNvEq, hLeOut, hNoLut, hEvalOnnxStep, hFrLo, hFrHi⟩ :=
                          emitChunkedTransposeHW_sim hEmit hPos4.1 hPos4.2.1 hPos4.2.2
                            hInVidLt hCoreIn hTvSh (hPermEq ▸ hEvalTr)
                        rw [← hLiftY] at hEvalOnnxStep
                        have hRel1 := lowerEnvRel_step_mid (envMid := envMid) (nvMid := outVidTr) (outName := outName) (yOnnx := yOnnx) false
                          hRel hLeOut hFrLo hFrHi hYOutSh (fun _ => hOutDims)
                        exact lowerOnnxNodes_sim_compose (emitted := coreNds) (envMid := envMid)
                          hEvalNd hEvalOnnxStep
                          (fun hNN =>
                            ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore coreNds hNoLut]
                                exact hEvalOnnxStep,
                             hYNNFun hNN⟩)
                          (ih (outVidTr + 1) _ _ _ _ (by rw [← hNvEq]; simpa [hInSh, hD0, outShape, outName] using hTail) hRel1 (initEnvMatch_cons hInit hNotDupOnnx))
                  · have hP0132F : (perm == #[0, 1, 3, 2]) = false := Bool.eq_false_iff.mpr hP0132
                    simp only [hP0132F, Bool.false_eq_true, ↓reduceIte] at hS7
                    cases hS7
                    let coreNdDef : IRNode CoreOp := {
                      name := if nd.name.isEmpty then outName else nd.name
                      op := .transpose perm
                      inputs := #[inVid]
                      outputs := #[(nextVid, { shape := outShape.toArray, dtype := .fp16 })]
                    }
                    have hEvalOnnxStep : evalNodes onnxCoreQuantSem envCore [coreNdDef] =
                        some (Env.set envCore nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
                      rw [hLiftY]
                      have hNd := evalSingleOutputNode_sem onnxCoreQuantSem envCore coreNdDef
                        [liftFp16Tensor tvIn] nextVid _ yOnnx rfl
                        (by simp [coreNdDef, lookupAll, hCoreIn])
                        (by simp [coreNdDef, onnxCoreQuantSem, mkCoreSemantics, evalTranspose_liftFp16Tensor _ _ _ hEvalTr])
                        (by simpa using hYOutSh)
                      simp [evalNodes, hNd]
                    have hRel1 := lowerEnvRel_step_mid (envMid := envCore) (outName := outName) (yOnnx := yOnnx) false
                      hRel (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ => rfl) hYOutSh (fun _ => hOutDims)
                    exact lowerOnnxNodes_sim_compose (emitted := [coreNdDef]) (envMid := envCore)
                      hEvalNd hEvalOnnxStep
                      (fun hNN =>
                        ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore [coreNdDef]
                                  (fun x hx a hOp => by simp only [List.mem_singleton] at hx; subst hx; cases hOp)]
                            exact hEvalOnnxStep,
                         hYNNFun hNN⟩)
                      (ih (nextVid + 1) _ _ _ _ (by simpa [hInSh, hD0, outShape, outName, coreNdDef] using hTail) hRel1 (initEnvMatch_cons hInit hNotDupOnnx))
                · have hP0F : (perm.getD 0 0 == 0) = false := Bool.eq_false_iff.mpr hP0
                  simp only [hP0F, Bool.false_eq_true, ↓reduceIte] at hS7
                  by_cases hUnit : (([1, d1, d2, d3] : List Nat).getD (perm.getD 0 0) 0 == 1) = true
                  · simp only [hUnit, ↓reduceIte] at hS7
                    have hUnitEq : tvIn.shape.getD (perm.getD 0 0) 0 = 1 := by
                      rw [hTvSh]; exact beq_iff_eq.mp hUnit
                    let perm' := perm.map fun a => if a == perm.getD 0 0 then 0 else if a == 0 then perm.getD 0 0 else a
                    have hEvalTr' : evalTranspose perm' tvIn = some yOnnx :=
                      (evalTranspose_4d_swap_axis0 hTvSh (hTvSh.symm ▸ hPos) hValPerm (by simpa [hTvSh] using hSzPerm) hUnitEq).trans hEvalTr
                    by_cases hP0132' : (perm' == #[0, 1, 3, 2]) = true
                    · simp only [show (perm.map fun a => if a == perm.getD 0 0 then 0 else if a == 0 then perm.getD 0 0 else a) = perm' from rfl,
                        hP0132', ↓reduceIte] at hS7
                      let baseName := if nd.name.isEmpty then outName else nd.name
                      cases hEmit : emitChunkedTransposeHW baseName inVid d1 d2 d3 nextVid with
                      | mk nvTr pairTr =>
                        cases pairTr with
                        | mk outVidTr trNds =>
                          rw [show (if nd.name.isEmpty then outName else nd.name) = baseName from rfl, hEmit] at hS7
                          dsimp only at hS7
                          cases hS7
                          have hPermEq' : perm' = #[0, 1, 3, 2] := beq_iff_eq.mp hP0132'
                          obtain ⟨envMid, hNvEq, hLeOut, hNoLut, hEvalOnnxStep, hFrLo, hFrHi⟩ :=
                            emitChunkedTransposeHW_sim hEmit hPos4.1 hPos4.2.1 hPos4.2.2
                              hInVidLt hCoreIn hTvSh (hPermEq' ▸ hEvalTr')
                          rw [← hLiftY] at hEvalOnnxStep
                          have hRel1 := lowerEnvRel_step_mid (envMid := envMid) (nvMid := outVidTr) (outName := outName) (yOnnx := yOnnx) false
                            hRel hLeOut hFrLo hFrHi hYOutSh (fun _ => hOutDims)
                          exact lowerOnnxNodes_sim_compose (emitted := coreNds) (envMid := envMid)
                            hEvalNd hEvalOnnxStep
                            (fun hNN =>
                              ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore coreNds hNoLut]
                                  exact hEvalOnnxStep,
                               hYNNFun hNN⟩)
                            (ih (outVidTr + 1) _ _ _ _ (by rw [← hNvEq]; simpa [hInSh, hD0, outShape, outName] using hTail) hRel1 (initEnvMatch_cons hInit hNotDupOnnx))
                    · have hP0132F' : (perm' == #[0, 1, 3, 2]) = false := Bool.eq_false_iff.mpr hP0132'
                      simp only [show (perm.map fun a => if a == perm.getD 0 0 then 0 else if a == 0 then perm.getD 0 0 else a) = perm' from rfl,
                        hP0132F', Bool.false_eq_true, ↓reduceIte] at hS7
                      cases hS7
                      let coreNdDef : IRNode CoreOp := {
                        name := if nd.name.isEmpty then outName else nd.name
                        op := .transpose perm'
                        inputs := #[inVid]
                        outputs := #[(nextVid, { shape := outShape.toArray, dtype := .fp16 })]
                      }
                      have hEvalOnnxStep : evalNodes onnxCoreQuantSem envCore [coreNdDef] =
                          some (Env.set envCore nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
                        rw [hLiftY]
                        have hNd := evalSingleOutputNode_sem onnxCoreQuantSem envCore coreNdDef
                          [liftFp16Tensor tvIn] nextVid _ yOnnx rfl
                          (by simp [coreNdDef, lookupAll, hCoreIn])
                          (by simp [coreNdDef, onnxCoreQuantSem, mkCoreSemantics, evalTranspose_liftFp16Tensor _ _ _ hEvalTr'])
                          (by simpa using hYOutSh)
                        simp [evalNodes, hNd]
                      have hRel1 := lowerEnvRel_step_mid (envMid := envCore) (outName := outName) (yOnnx := yOnnx) false
                        hRel (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ => rfl) hYOutSh (fun _ => hOutDims)
                      exact lowerOnnxNodes_sim_compose (emitted := [coreNdDef]) (envMid := envCore)
                        hEvalNd hEvalOnnxStep
                        (fun hNN =>
                          ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore [coreNdDef]
                                    (fun x hx a hOp => by simp only [List.mem_singleton] at hx; subst hx; cases hOp)]
                              exact hEvalOnnxStep,
                           hYNNFun hNN⟩)
                        (ih (nextVid + 1) _ _ _ _ (by simpa [hInSh, hD0, outShape, outName, perm', coreNdDef] using hTail) hRel1 (initEnvMatch_cons hInit hNotDupOnnx))
                  · have hUnitF : (([1, d1, d2, d3] : List Nat).getD (perm.getD 0 0) 0 == 1) = false :=
                      Bool.eq_false_iff.mpr hUnit
                    simp only [hUnitF, Bool.false_eq_true, ↓reduceIte] at hS7; cases hS7

-- ============================================================================
-- 5. `lowerSlice_sim`
-- ============================================================================

theorem lowerSlice_sim
    {opset : Int} {inits : List OnnxInitSpec} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode} {rest : List OnnxNode}
    {nextVid nv1 nextVid' : Nat} {mp mp1 mp' : OnnxLowerMap}
    {acc coreNds coreNodes : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisj : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hOpSl : nd.opType = "Slice")
    (hStep : lowerSlice opset int64Inits nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hTail : lowerOnnxNodes opset inits int64Inits nv1 mp1 rest (coreNds.reverse ++ acc) = .ok (nextVid', mp', coreNodes))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx)
    (ih : ∀ nextVid mp acc envOnnx envCore,
      lowerOnnxNodes opset inits int64Inits nextVid mp rest acc = .ok (nextVid', mp', coreNodes) →
      LowerEnvRel nextVid mp envOnnx envCore →
      InitEnvMatch inits envOnnx →
      LowerNodesSimResult opset int64Inits rest nextVid' mp mp' acc coreNodes envOnnx envCore) :
    LowerNodesSimResult opset int64Inits (nd :: rest) nextVid' mp mp' acc coreNodes envOnnx envCore := by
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
    (errMsg1 := fun sz => s!"lowerOnnxToCore: Slice axes length {sz} != starts length {starts.size}")
    (errMsg2 := fun sz => s!"evalOnnxNode: Slice axes length {sz} != starts length {starts.size}") hS10
  obtain ⟨steps, hSteps, hS12⟩ := except_slice_opt_param_ok
    (errMsg1 := fun sz => s!"lowerOnnxToCore: Slice steps length {sz} != starts length {starts.size}")
    (errMsg2 := fun sz => s!"evalOnnxNode: Slice steps length {sz} != starts length {starts.size}") hS11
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
    checkOutputsDisjointFromInt64_single hOutSz1 hDisj hOutNonEmpty
  have hEvalNd : evalOnnxNodeWithContext opset int64Inits envOnnx nd = .ok ((outName, yOnnx) :: envOnnx) := by
    unfold evalOnnxNodeWithContext
    simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisj, hOpSl]
    unfold evalOnnxSlice
    simp only [bind, Except.bind, pure, Except.pure, hOpsetGe, hArity, hAttrs, outName, hOutNonEmpty,
      hNotDupOnnx, hNotI64, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hOnnxIn,
      hStarts, hEnds, hStEnSz, hTvSh, hMLt]
    by_cases hC4 : (decide (nd.inputs.size ≥ 4) && !nd.inputs[3]!.isEmpty) = true
    · simp only [hC4, ↓reduceIte] at hAxes ⊢
      obtain ⟨a, ha, hAsz⟩ := except_bind_ok hAxes
      obtain ⟨hAszF, hAEq⟩ := except_ite_throw_ok hAsz
      have hAxEq : a = axes := by simpa [pure, Except.pure] using hAEq
      rw [ha]; simp only [hAszF, Bool.false_eq_true, ↓reduceIte]
      by_cases hC5 : (decide (nd.inputs.size ≥ 5) && !nd.inputs[4]!.isEmpty) = true
      · simp only [hC5, ↓reduceIte] at hSteps ⊢
        obtain ⟨s, hs, hSsz⟩ := except_bind_ok hSteps
        obtain ⟨hSszF, hSEq⟩ := except_ite_throw_ok hSsz
        have hStEq : s = steps := by simpa [pure, Except.pure] using hSEq
        rw [hs]; simp only [hSszF, Bool.false_eq_true, ↓reduceIte]
        rw [hAxEq, hStEq, hApply]; dsimp only; rw [hEvalSl]
      · have hC5F : (decide (nd.inputs.size ≥ 5) && !nd.inputs[4]!.isEmpty) = false := Bool.eq_false_iff.mpr hC5
        simp only [hC5F, Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at hSteps ⊢
        rw [hAxEq, Except.ok.inj hSteps, hApply]; dsimp only; rw [hEvalSl]
    · have hC4F : (decide (nd.inputs.size ≥ 4) && !nd.inputs[3]!.isEmpty) = false := Bool.eq_false_iff.mpr hC4
      simp only [hC4F, Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at hAxes ⊢
      have hAxL : List.map Int.ofNat (List.range starts.size) = axes.toList := by
        rw [← Except.ok.inj hAxes]
      by_cases hC5 : (decide (nd.inputs.size ≥ 5) && !nd.inputs[4]!.isEmpty) = true
      · simp only [hC5, ↓reduceIte] at hSteps ⊢
        obtain ⟨s, hs, hSsz⟩ := except_bind_ok hSteps
        obtain ⟨hSszF, hSEq⟩ := except_ite_throw_ok hSsz
        have hStEq : s = steps := by simpa [pure, Except.pure] using hSEq
        rw [hs]; simp only [hSszF, Bool.false_eq_true, ↓reduceIte]
        rw [hAxL, hStEq, hApply]; dsimp only; rw [hEvalSl]
      · have hC5F : (decide (nd.inputs.size ≥ 5) && !nd.inputs[4]!.isEmpty) = false := Bool.eq_false_iff.mpr hC5
        simp only [hC5F, Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at hSteps ⊢
        rw [hAxL, Except.ok.inj hSteps, hApply]; dsimp only; rw [hEvalSl]
  have hYNNFun : AllNonNaN mp envOnnx → ∀ idx, isF16NaN (yOnnx.data idx) = false :=
    fun hNN => hYNN (allNonNaN_val hNN hLu hOnnxIn)
  have hDirect : ∀ (_ : onnxShapeToCoreShape inShape = inShape)
      (_ : onnxShapeToCoreShape outShape = outShape)
      (_ : (nv1, mp1, coreNds) = (nextVid + 1, (outName, nextVid, outShape, false) :: mp, [{
        name := if nd.name.isEmpty then outName else nd.name
        op := .slice beg en st
        inputs := #[inVid]
        outputs := #[(nextVid, { shape := outShape.toArray, dtype := .fp16 })]
      }])),
      LowerNodesSimResult opset int64Inits (nd :: rest) nextVid' mp mp' acc coreNodes envOnnx envCore := by
    intro hInNL hOutNL hEqT
    rcases Prod.mk.inj hEqT with ⟨rfl, hEqT2⟩
    rcases Prod.mk.inj hEqT2 with ⟨rfl, rfl⟩
    have hLiftIn : liftOnnxToCoreTensorVal tvIn = tvIn :=
      liftOnnxToCoreTensorVal_eq_self tvIn (by rw [hTvSh, hInNL])
    have hLiftY : liftOnnxToCoreTensorVal yOnnx = yOnnx :=
      liftOnnxToCoreTensorVal_eq_self yOnnx (by rw [hYOutSh, hOutNL])
    rw [hLiftIn] at hCoreIn
    let coreNdDef : IRNode CoreOp := {
      name := if nd.name.isEmpty then outName else nd.name
      op := .slice beg en st
      inputs := #[inVid]
      outputs := #[(nextVid, { shape := outShape.toArray, dtype := .fp16 })]
    }
    have hEvalOnnxStep : evalNodes onnxCoreQuantSem envCore [coreNdDef] =
        some (Env.set envCore nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
      rw [hLiftY]
      have hNd := evalSingleOutputNode_sem onnxCoreQuantSem envCore coreNdDef
        [liftFp16Tensor tvIn] nextVid _ yOnnx rfl
        (by simp [coreNdDef, lookupAll, hCoreIn])
        (by simp [coreNdDef, onnxCoreQuantSem, mkCoreSemantics, evalSlice_liftFp16Tensor _ _ _ _ _ hEvalSl])
        (by simpa using hYOutSh)
      simp [evalNodes, hNd]
    have hRel1 := lowerEnvRel_step_mid (envMid := envCore) (outName := outName) (yOnnx := yOnnx) false
      hRel (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ => rfl) hYOutSh (fun _ => hOutDims)
    exact lowerOnnxNodes_sim_compose (emitted := [coreNdDef]) (envMid := envCore)
      hEvalNd hEvalOnnxStep
      (fun hNN =>
        ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore [coreNdDef]
                  (fun x hx a hOp => by simp only [List.mem_singleton] at hx; subst hx; cases hOp)]
            exact hEvalOnnxStep,
         hYNNFun hNN⟩)
      (ih (nextVid + 1) _ _ _ _ hTail hRel1 (initEnvMatch_cons hInit hNotDupOnnx))
  have hOutLen : outShape.length = inShape.length := by simp [outShape, sliceShape]
  cases hInSh : inShape with
  | nil =>
    rw [hInSh] at hS15 hOutLen
    have hO0 : outShape = [] := List.eq_nil_of_length_eq_zero hOutLen
    exact hDirect (by simp [hInSh, onnxShapeToCoreShape]) (by simp [hO0, onnxShapeToCoreShape])
      (by simpa [outName, outShape, hInSh] using (Except.ok.inj hS15).symm)
  | cons mIn r0 =>
    cases r0 with
    | nil =>
      rw [hInSh] at hS15 hOutLen
      cases hO : outShape with
      | nil => rw [hO] at hOutLen; cases hOutLen
      | cons a t1 =>
        cases t1 with
        | cons _ _ => rw [hO] at hOutLen; cases hOutLen
        | nil =>
          exact hDirect (by simp [hInSh, onnxShapeToCoreShape]) (by simp [hO, onnxShapeToCoreShape])
            (by simpa [outName, outShape, hInSh] using (Except.ok.inj hS15).symm)
    | cons kIn r1 =>
      cases r1 with
      | cons _ _ =>
        rw [hInSh] at hS15 hOutLen
        cases hO : outShape with
        | nil => rw [hO] at hOutLen; cases hOutLen
        | cons a t1 =>
          cases t1 with
          | nil => rw [hO] at hOutLen; cases hOutLen
          | cons b t2 =>
            cases t2 with
            | nil => rw [hO] at hOutLen; cases hOutLen
            | cons c t3 =>
              exact hDirect (by simp [hInSh, onnxShapeToCoreShape]) (by simp [hO, onnxShapeToCoreShape])
                (by simpa [outName, outShape, hInSh] using (Except.ok.inj hS15).symm)
      | nil =>
        -- 2D `[mIn, kIn]`
        rw [hInSh] at hS15 hPos hTvSh
        have hPos2 : 0 < mIn ∧ 0 < kIn := by simp at hPos; exact hPos
        by_cases hM2 : mIn ≥ 2
        · simp only [hM2, ↓reduceIte] at hS15
          have hMGe2 : 2 ≤ mIn := hM2
          obtain ⟨hY2Sh, hO0Pos, hO1Pos, y3, hEvalSl3, hY3Sh, hEq1, hNe1⟩ :=
            evalSlice_2d_lift hTvSh hMGe2 hPos2.2 (hTvSh.symm ▸ hInSh ▸ hVal) hEvalSl
          let o0 := outShape.getD 0 0
          let o1 := outShape.getD 1 0
          have hSlEq : sliceShape [mIn, kIn] beg en st = outShape := by simp [outShape, hInSh]
          rw [hSlEq] at hS15
          have hO0Eq : yOnnx.shape.getD 0 0 = o0 := by rw [hYOutSh]
          have hO1Eq : yOnnx.shape.getD 1 0 = o1 := by rw [hYOutSh]
          rw [hO0Eq] at hY2Sh hO0Pos hY3Sh hEq1 hNe1
          rw [hO1Eq] at hY2Sh hO1Pos hY3Sh hEq1
          let beg3 := #[0, beg.getD 0 0, beg.getD 1 0]
          let en3 := #[1, en.getD 0 0, en.getD 1 0]
          let st3 := #[1, st.getD 0 0, st.getD 1 0]
          let baseName := if nd.name.isEmpty then outName else nd.name
          by_cases hO01 : (o0 == 1) = true
          · have hO01S : (outShape.getD 0 0 == 1) = true := hO01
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
                have hRel1 := lowerEnvRel_step_mid (envMid := envMid2) (nvMid := outVidR) (outName := outName) (yOnnx := yOnnx) false
                  hRel (by omega)
                  (fun v hv => by
                    rw [hFrLoRsh v (by omega)]
                    simp [envMid1, Env.set, beq_false_of_ne (by omega : v ≠ nextVid)])
                  (fun v hv => by
                    rw [hFrHiRsh v hv]
                    simp [envMid1, Env.set, beq_false_of_ne (by omega : v ≠ nextVid)])
                  hYOutSh (fun _ => hOutDims)
                exact lowerOnnxNodes_sim_compose (emitted := slNode :: rshNds) (envMid := envMid2)
                  hEvalNd hEvalOnnxStep
                  (fun hNN =>
                    ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore (slNode :: rshNds) hNoLutAll]
                        exact hEvalOnnxStep,
                     hYNNFun hNN⟩)
                  (ih (outVidR + 1) _ _ _ _ (by rw [← hNvEq]; simpa [slNode, baseName, outName, beg3, en3, st3, o0, o1] using hTail) hRel1
                    (initEnvMatch_cons hInit hNotDupOnnx))
          · have hO01F : (o0 == 1) = false := Bool.eq_false_iff.mpr hO01
            have hO01FS : (outShape.getD 0 0 == 1) = false := hO01F
            simp only [hO01FS, Bool.false_eq_true, ↓reduceIte] at hS15
            cases hS15
            have hY3Eq : y3 = liftOnnxToCoreTensorVal yOnnx := hNe1 (beq_eq_false_iff_ne.mp hO01F)
            let slNode : IRNode CoreOp := {
              name := baseName
              op := .slice beg3 en3 st3
              inputs := #[inVid]
              outputs := #[(nextVid, { shape := #[1, o0, o1], dtype := .fp16 })]
            }
            have hEvalOnnxStep : evalNodes onnxCoreQuantSem envCore [slNode] =
                some (Env.set envCore nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
              rw [← hY3Eq]
              have hNd := evalSingleOutputNode_sem onnxCoreQuantSem envCore slNode
                [liftFp16Tensor (liftOnnxToCoreTensorVal tvIn)] nextVid _ y3 rfl
                (by simp [slNode, lookupAll, hCoreIn])
                (by simp only [slNode, onnxCoreQuantSem, mkCoreSemantics]
                    exact congrArg (Option.map fun r => [r]) (evalSlice_liftFp16Tensor _ _ _ _ _ hEvalSl3))
                (by simpa using hY3Sh)
              simp [evalNodes, hNd]
            have hRel1 := lowerEnvRel_step_mid (envMid := envCore) (outName := outName) (yOnnx := yOnnx) false
              hRel (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ => rfl) hYOutSh (fun _ => hOutDims)
            exact lowerOnnxNodes_sim_compose (emitted := [slNode]) (envMid := envCore)
              hEvalNd hEvalOnnxStep
              (fun hNN =>
                ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore [slNode]
                          (fun x hx a hOp => by simp only [List.mem_singleton] at hx; subst hx; cases hOp)]
                    exact hEvalOnnxStep,
                 hYNNFun hNN⟩)
              (ih (nextVid + 1) _ _ _ _ (by simpa [slNode, baseName, outName, beg3, en3, st3, o0, o1] using hTail) hRel1
                (initEnvMatch_cons hInit hNotDupOnnx))
        · simp only [hM2, ↓reduceIte] at hS15
          have hM1 : mIn = 1 := by omega
          have hOut1 : outShape = [1, sliceAxisDim (beg.getD 1 0) (en.getD 1 0) (st.getD 1 0)] := by
            have hV := hVal
            rw [hInSh, hM1] at hV
            unfold validSliceParams at hV
            simp only [List.length_cons, List.length_nil, List.range, List.range.loop,
              List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
              decide_eq_true_eq, beq_iff_eq, List.getD_cons_zero] at hV
            obtain ⟨_, ⟨⟨⟨hs0, hb0⟩, he0⟩, _⟩⟩ := hV
            have hb0z : beg.getD 0 0 = 0 := by omega
            have he01 : en.getD 0 0 = 1 := by omega
            have hDim0 : sliceAxisDim (beg.getD 0 0) (en.getD 0 0) (st.getD 0 0) = 1 := by
              rw [hb0z, he01]; unfold sliceAxisDim
              have hF : (st.getD 0 0 == 0 || decide (1 ≤ 0)) = false := by
                rw [beq_false_of_ne (by omega)]; rfl
              simp only [hF, Bool.false_eq_true, ↓reduceIte]
              have : (1 - 0 + st.getD 0 0 - 1) / st.getD 0 0 = st.getD 0 0 / st.getD 0 0 := by
                congr 1; omega
              rw [this, Nat.div_self hs0]
            simp only [outShape, sliceShape, hInSh, hM1, List.length_cons, List.length_nil,
              List.range, List.range.loop, List.map_cons, List.map_nil, hDim0]
          exact hDirect
            (by simp [hInSh, hM1, onnxShapeToCoreShape])
            (by simp [hOut1, onnxShapeToCoreShape])
            (by simpa [outName, outShape, hInSh] using (Except.ok.inj hS15).symm)

-- ============================================================================
-- 6. `lowerMatMul_sim`
-- ============================================================================

private theorem lowerMatMulSingle_sim
    {opset : Int} {inits : List OnnxInitSpec} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode} {rest : List OnnxNode}
    {nextVid nv1 nv2 nextVid' : Nat} {mp mp' : OnnxLowerMap}
    {acc coreNodes aNds bNds : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore env1 env2 : Env CoreQuantScalar}
    {aUse bUse : ValueId} {tvAOut tvBOut yOnnx : TensorVal UInt16}
    {outSh : List Nat} {aD bD outD : TensorDims}
    (hAD : logicalToDims? tvAOut.shape = some aD)
    (hBD : logicalToDims? tvBOut.shape = some bD)
    (hOutD : logicalToDims? outSh = some outD)
    (hMode : (parseCoreMatmulModeLogical? false false 0x3c00 tvAOut.shape tvBOut.shape outSh aD bD outD).isSome = true)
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
    (hEvalNd : evalOnnxNodeWithContext opset int64Inits envOnnx nd = .ok ((nd.outputs[0]!, yOnnx) :: envOnnx))
    (hTail : lowerOnnxNodes opset inits int64Inits (nv2 + 1)
      ((nd.outputs[0]!, nv2, outSh, false) :: mp) rest
      ((aNds ++ bNds ++ [({
          name := if nd.name.isEmpty then nd.outputs[0]! else nd.name
          op := .matmul false false 0x3c00
          inputs := #[aUse, bUse]
          outputs := #[(nv2, { shape := outSh.toArray, dtype := .fp16 })]
        } : IRNode CoreOp)]).reverse ++ acc) = .ok (nextVid', mp', coreNodes))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx)
    (ih : ∀ nextVid mp acc envOnnx envCore,
      lowerOnnxNodes opset inits int64Inits nextVid mp rest acc = .ok (nextVid', mp', coreNodes) →
      LowerEnvRel nextVid mp envOnnx envCore →
      InitEnvMatch inits envOnnx →
      LowerNodesSimResult opset int64Inits rest nextVid' mp mp' acc coreNodes envOnnx envCore) :
    LowerNodesSimResult opset int64Inits (nd :: rest) nextVid' mp mp' acc coreNodes envOnnx envCore := by
  have _ := hAD; have _ := hBD; have _ := hMode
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
  have hEvalOnnxStep : evalNodes onnxCoreQuantSem envCore (aNds ++ bNds ++ [mmNode]) =
      some (Env.set env2 nv2 (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
    rw [evalNodes_append, evalNodes_append, hEvalA]
    simp only [Option.bind_some, hEvalB, evalNodes, hNdMm]
  have hNoLutAll : ∀ x ∈ aNds ++ bNds ++ [mmNode], ∀ a, x.op ≠ .lut a := by
    intro x hx a hOp
    rcases List.mem_append.mp hx with hAB | hM
    · rcases List.mem_append.mp hAB with hA | hB
      · exact hNoLutA x hA a hOp
      · exact hNoLutB x hB a hOp
    · rcases List.mem_singleton.mp hM with rfl; cases hOp
  have hRel1 := lowerEnvRel_step_mid (envMid := env2) (outName := outName) (yOnnx := yOnnx) false
    hRel (Nat.le_trans hLe1 hLe2)
    (fun v hv => (hFrLo2 v (Nat.lt_of_lt_of_le hv hLe1)).trans (hFrLo1 v hv))
    (fun v hv => (hFrHi2 v hv).trans (hFrHi1 v (Nat.le_trans hLe2 hv)))
    hYSh (fun _ => by rw [onnxShapeToDims?_of_logicalToDims? hOutD]; rfl)
  exact lowerOnnxNodes_sim_compose (emitted := aNds ++ bNds ++ [mmNode]) (envMid := env2)
    hEvalNd hEvalOnnxStep
    (fun _ => ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore _ hNoLutAll]; exact hEvalOnnxStep, hYNN⟩)
    (ih (nv2 + 1) _ _ _ _ hTail hRel1 (initEnvMatch_cons hInit hNotDupOnnx))

theorem lowerMatMul_sim
    {opset : Int} {inits : List OnnxInitSpec} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode} {rest : List OnnxNode}
    {nextVid nv1 nextVid' : Nat} {mp mp1 mp' : OnnxLowerMap}
    {acc coreNds coreNodes : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisj : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hOpMm : nd.opType = "MatMul")
    (hStep : lowerMatMul inits nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hTail : lowerOnnxNodes opset inits int64Inits nv1 mp1 rest (coreNds.reverse ++ acc) = .ok (nextVid', mp', coreNodes))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx)
    (ih : ∀ nextVid mp acc envOnnx envCore,
      lowerOnnxNodes opset inits int64Inits nextVid mp rest acc = .ok (nextVid', mp', coreNodes) →
      LowerEnvRel nextVid mp envOnnx envCore →
      InitEnvMatch inits envOnnx →
      LowerNodesSimResult opset int64Inits rest nextVid' mp mp' acc coreNodes envOnnx envCore) :
    LowerNodesSimResult opset int64Inits (nd :: rest) nextVid' mp mp' acc coreNodes envOnnx envCore := by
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
      evalOnnxNodeWithContext opset int64Inits envOnnx nd = .ok ((outName, yOnnx) :: envOnnx) := by
    intro y h
    apply evalOnnxNodeWithContext_of_node hDomOk hDisj (by rw [hOpMm]; decide) (by rw [hOpMm]; decide)
    unfold evalOnnxNode; simp only [hDomOk, hOpMm, Bool.false_eq_true, ↓reduceIte]; exact h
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
              cases hAD : logicalToDims? [1, a0, a1] with
              | none => simp [hAD] at hS6
              | some aD =>
                simp only [hAD] at hS6
                cases hBD : logicalToDims? [1, a1, b1] with
                | none => simp [hBD] at hS6
                | some bD =>
                  simp only [hBD] at hS6
                  cases hOutD : logicalToDims? [1, a0, b1] with
                  | none => simp [hOutD] at hS6
                  | some outD =>
                    simp only [hOutD] at hS6
                    obtain ⟨hModeNone, hS7⟩ := except_ite_throw_ok hS6
                    have hMode : (parseCoreMatmulModeLogical? false false 0x3c00
                        [1, a0, a1] [1, a1, b1] [1, a0, b1] aD bD outD).isSome = true := by
                      cases h : parseCoreMatmulModeLogical? false false 0x3c00 [1, a0, a1] [1, a1, b1] [1, a0, b1] aD bD outD with
                      | none => rw [h] at hModeNone; cases hModeNone
                      | some _ => rfl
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
                    have hEvalNd : evalOnnxNodeWithContext opset int64Inits envOnnx nd =
                        .ok ((outName, yOnnx) :: envOnnx) := by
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
                    · simp only [hM1, ↓reduceIte] at hS9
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
                          have hRel1 := lowerEnvRel_step_mid (envMid := env4) (nvMid := outVidR) (outName := outName)
                            (outShape := [1, b1]) (yOnnx := yOnnx) false hRel (by omega)
                            (fun v hv => by
                              rw [hFrLoRsh v (by omega)]
                              simp only [env3, Env.set, beq_false_of_ne (by omega : v ≠ nvB)]
                              exact (hFrLo2 v (Nat.lt_of_lt_of_le hv hLe1)).trans (hFrLo1 v hv))
                            (fun v hv => by
                              rw [hFrHiRsh v hv]
                              simp only [env3, Env.set, beq_false_of_ne (by omega : v ≠ nvB)]
                              exact (hFrHi2 v (by omega)).trans (hFrHi1 v (by omega)))
                            rfl (fun _ => hOutDimsOnnx)
                          exact lowerOnnxNodes_sim_compose (emitted := aNds ++ bNds ++ [mmNode] ++ rshNds) (envMid := env4)
                            hEvalNd hEvalOnnxStep
                            (fun _ => ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore _ hNoLutAll]; exact hEvalOnnxStep,
                              fun idx => hY3NN _⟩)
                            (ih (outVidR + 1) _ _ _ _ (by rw [← hNvEq]; simpa [hA, hB, outName, baseName, mmNode] using hTail) hRel1 (initEnvMatch_cons hInit hNotDupOnnx))
                    · have hM1F : (a0 == 1) = false := Bool.eq_false_iff.mpr hM1
                      simp only [hM1F, Bool.false_eq_true, ↓reduceIte] at hS9
                      cases hS9
                      have hA0Ge2 : 2 ≤ a0 := by have := beq_eq_false_iff_ne.mp hM1F; omega
                      have hCoreShY : onnxShapeToCoreShape [a0, b1] = [1, a0, b1] := by
                        simp [onnxShapeToCoreShape, hA0Ge2, show 1 ≤ b1 by omega]
                      have hY3Eq : y3 = liftOnnxToCoreTensorVal yOnnx := by
                        apply tensorVal_ext_u16
                        · rw [liftOnnxToCoreTensorVal_shape]; exact hY3Sh.trans hCoreShY.symm
                        · intro i h1 h2; rfl
                      have hEvalOnnxStep : evalNodes onnxCoreQuantSem envCore (aNds ++ bNds ++ [mmNode]) =
                          some (Env.set env2 nvB (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
                        rw [evalNodes_append, evalNodes_append, hEvalA]
                        simp only [Option.bind_some, hEvalB, evalNodes, hNdMm, hY3Eq]
                      have hNoLutAll : ∀ x ∈ aNds ++ bNds ++ [mmNode], ∀ a, x.op ≠ .lut a := by
                        intro x hx a hOp
                        rcases List.mem_append.mp hx with hAB | hM
                        · rcases List.mem_append.mp hAB with h1 | h2
                          · exact hNoLutA x h1 a hOp
                          · exact hNoLutB x h2 a hOp
                        · rcases List.mem_singleton.mp hM with rfl; cases hOp
                      have hOutDimsOnnx : (onnxShapeToDims? [a0, b1]).isSome = true := by
                        rw [onnxShapeToDims?_eq_logicalToDims?_core, hCoreShY, hOutD]; rfl
                      have hRel1 := lowerEnvRel_step_mid (envMid := env2) (outName := outName)
                        (outShape := [a0, b1]) (yOnnx := yOnnx) false hRel (Nat.le_trans hLe1 hLe2)
                        (fun v hv => (hFrLo2 v (Nat.lt_of_lt_of_le hv hLe1)).trans (hFrLo1 v hv))
                        (fun v hv => (hFrHi2 v hv).trans (hFrHi1 v (Nat.le_trans hLe2 hv)))
                        rfl (fun _ => hOutDimsOnnx)
                      exact lowerOnnxNodes_sim_compose (emitted := aNds ++ bNds ++ [mmNode]) (envMid := env2)
                        hEvalNd hEvalOnnxStep
                        (fun _ => ⟨by rw [evalNodes_onnx_eq_core_of_no_lut envCore _ hNoLutAll]; exact hEvalOnnxStep,
                          fun idx => hY3NN _⟩)
                        (ih (nvB + 1) _ _ _ _ (by simpa [hA, hB, hM1F, outName, baseName, mmNode] using hTail) hRel1 (initEnvMatch_cons hInit hNotDupOnnx))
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
                obtain ⟨⟨hKeq, hKNz⟩, hNNz⟩ := hGuard
                subst hKeq
                cases hAD : logicalToDims? [a0, a1, a2] with
                | none => simp [hAD] at hS6
                | some aD =>
                  simp only [hAD] at hS6
                  cases hBD : logicalToDims? [a0, a2, b1] with
                  | none => simp [hBD] at hS6
                  | some bD =>
                    simp only [hBD] at hS6
                    cases hOutD : logicalToDims? [a0, a1, b1] with
                    | none => simp [hOutD] at hS6
                    | some outD =>
                      simp only [hOutD] at hS6
                      obtain ⟨hModeNone, hS7⟩ := except_ite_throw_ok hS6
                      have hMode : (parseCoreMatmulModeLogical? false false 0x3c00
                          [a0, a1, a2] [a0, a2, b1] [a0, a1, b1] aD bD outD).isSome = true := by
                        cases h : parseCoreMatmulModeLogical? false false 0x3c00 [a0, a1, a2] [a0, a2, b1] [a0, a1, b1] aD bD outD with
                        | none => rw [h] at hModeNone; cases hModeNone
                        | some _ => rfl
                      obtain ⟨⟨nvA, aUse, aNds⟩, hPrepA, hS8⟩ := except_bind_ok hS7
                      obtain ⟨⟨nvB, bUse, bNds⟩, hPrepB, hS9⟩ := except_bind_ok hS8
                      cases hS9
                      have hPosA := logicalToDims?_all_pos hAD
                      have hPosB3 := logicalToDims?_all_pos hBD
                      have hPosB3' : 0 < a0 ∧ 0 < a2 ∧ 0 < b1 := by simp at hPosB3; exact ⟨hPosB3.1, hPosB3.2.1, hPosB3.2.2⟩
                      obtain ⟨env1, tvAOut, hLe1, hAUseLt, hNoLutA, hEvalA, hEnv1A, hAShOut, hAData, hFrLo1, hFrHi1⟩ :=
                        prepareMatMulOperand_sim hPrepA hALt hOnnxA hCoreA hShA rfl hPosA hInit
                      have hTvAEq : tvAOut = tvA :=
                        tensorVal_ext_u16 (hAShOut.trans hShA.symm) (fun i h1 h2 => hAData i h1 h2)
                      rw [hTvAEq] at hEnv1A
                      have hCoreB1 : env1 bVid = some (liftFp16Tensor (if bIsC then tvB else liftOnnxToCoreTensorVal tvB)) := by
                        rw [hFrLo1 bVid hBLt]; exact hCoreB
                      obtain ⟨env2, hLe2, _, hNoLutB, hEvalB, hEnv2B, hFrLo2, hFrHi2⟩ :=
                        prepareMatMulBroadcastRhs2D_sim hPrepB hPosB3'.1 hPosB3'.2.1 hPosB3'.2.2
                          (Nat.lt_of_lt_of_le hBLt hLe1) hOnnxB hCoreB1 hShB hInit
                      let b3 := broadcastMatMulRhs2D false a0 a2 b1 tvB hShB (Nat.mul_pos hPosB3'.2.1 hPosB3'.2.2)
                      have hB3Sh : b3.shape = [a0, a2, b1] := rfl
                      obtain ⟨yOnnx, hEvalMm, hYSh, hYNN⟩ :=
                        evalCoreMatmulVal_exists_of_parse 0x3c00 tvA b3 [a0, a1, b1] aD bD outD
                          (hShA.symm ▸ hAD) (hB3Sh.symm ▸ hBD) hOutD (by rw [hShA, hB3Sh]; exact hMode)
                      have hEvalNd : evalOnnxNodeWithContext opset int64Inits envOnnx nd =
                          .ok ((outName, yOnnx) :: envOnnx) := by
                        apply hEvalWrap
                        unfold evalOnnxMatMul
                        simp only [bind, Except.bind, hArity, hAttrs, outName, hOutNonEmpty, hNotDupOnnx,
                          Bool.false_eq_true, ↓reduceIte, hOnnxA, hOnnxB]
                        split
                        · rename_i m k kB n hAO _; rw [hShA] at hAO; cases hAO
                        · rename_i h1 m k h2 kB n _ hBO; rw [hShB] at hBO; cases hBO
                        · rename_i hA' m' k' kB' n' hAO hBO
                          have hA2 := hAO.symm.trans hShA
                          have hB2 := hBO.symm.trans hShB
                          rcases List.cons.inj hA2 with ⟨rfl, hA3⟩; rcases List.cons.inj hA3 with ⟨rfl, hA4⟩
                          rcases List.cons.inj hA4 with ⟨rfl, _⟩
                          rcases List.cons.inj hB2 with ⟨rfl, hB3⟩; rcases List.cons.inj hB3 with ⟨rfl, _⟩
                          have hP : 0 < kB' * n' := Nat.mul_pos hPosB3'.2.1 hPosB3'.2.2
                          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hP, ↓reduceDIte]
                          change (match evalCoreMatmulVal false false 0x3c00 tvA b3 { shape := #[hA', m', n'], dtype := .fp16 } with
                            | some [y] => pure ((outName, y) :: envOnnx) | _ => _) = _
                          rw [hEvalMm]; rfl
                        · rename_i h1 m k h2 kB n hAO _; rw [hShA] at hAO; cases hAO
                        · rename_i h1 m k kB n hAO _; rw [hShA] at hAO; cases hAO
                        · rename_i hC1 hC2 hC3 hC4 hC5; exact absurd hShB (hC3 _ _ _ _ _ hShA)
                      exact lowerMatMulSingle_sim (hShA.symm ▸ hAD) (hB3Sh.symm ▸ hBD) hOutD
                        (by rw [hShA, hB3Sh]; exact hMode) hLe1 hLe2 hAUseLt hNoLutA hNoLutB hEvalA hEvalB
                        hEnv1A hEnv2B hFrLo1 hFrHi1 hFrLo2 hFrHi2 hEvalMm hYSh hYNN hNotDupOnnx hEvalNd
                        (by simpa [hA, hB] using hTail) hRel hInit ih
              | cons b2 rB3 =>
                cases rB3 with
                | cons _ _ => rw [hA, hB] at hS5; cases hS5
                | nil =>
                  -- Case 2: 3D × 3D `[hA, m, k] × [hA, k, n]`
                  rw [hA] at hShA; rw [hB] at hShB; rw [hA, hB] at hS5
                  obtain ⟨hNe, hS6⟩ := except_ite_throw_ok hS5
                  simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hNe
                  obtain ⟨rfl, rfl⟩ := hNe
                  cases hAD : logicalToDims? [a0, a1, a2] with
                  | none => simp [hAD] at hS6
                  | some aD =>
                    simp only [hAD] at hS6
                    cases hBD : logicalToDims? [a0, a2, b2] with
                    | none => simp [hBD] at hS6
                    | some bD =>
                      simp only [hBD] at hS6
                      cases hOutD : logicalToDims? [a0, a1, b2] with
                      | none => simp [hOutD] at hS6
                      | some outD =>
                        simp only [hOutD] at hS6
                        obtain ⟨hModeNone, hS7⟩ := except_ite_throw_ok hS6
                        have hMode : (parseCoreMatmulModeLogical? false false 0x3c00
                            [a0, a1, a2] [a0, a2, b2] [a0, a1, b2] aD bD outD).isSome = true := by
                          cases h : parseCoreMatmulModeLogical? false false 0x3c00 [a0, a1, a2] [a0, a2, b2] [a0, a1, b2] aD bD outD with
                          | none => rw [h] at hModeNone; cases hModeNone
                          | some _ => rfl
                        obtain ⟨⟨nvA, aUse, aNds⟩, hPrepA, hS8⟩ := except_bind_ok hS7
                        obtain ⟨⟨nvB, bUse, bNds⟩, hPrepB, hS9⟩ := except_bind_ok hS8
                        cases hS9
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
                          evalCoreMatmulVal_exists_of_parse 0x3c00 tvA tvB [a0, a1, b2] aD bD outD
                            (hShA.symm ▸ hAD) (hShB.symm ▸ hBD) hOutD (by rw [hShA, hShB]; exact hMode)
                        have hEvalNd : evalOnnxNodeWithContext opset int64Inits envOnnx nd =
                            .ok ((outName, yOnnx) :: envOnnx) := by
                          apply hEvalWrap
                          unfold evalOnnxMatMul
                          simp only [bind, Except.bind, hArity, hAttrs, outName, hOutNonEmpty, hNotDupOnnx,
                            Bool.false_eq_true, ↓reduceIte, hOnnxA, hOnnxB]
                          split
                          · rename_i m k kB n hAO _; rw [hShA] at hAO; cases hAO
                          · rename_i hA' m' k' hB' kB' n' hAO hBO
                            have hA2 := hAO.symm.trans hShA
                            have hB2 := hBO.symm.trans hShB
                            rcases List.cons.inj hA2 with ⟨rfl, hA3⟩; rcases List.cons.inj hA3 with ⟨rfl, hA4⟩
                            rcases List.cons.inj hA4 with ⟨rfl, _⟩
                            rcases List.cons.inj hB2 with ⟨rfl, hB3⟩; rcases List.cons.inj hB3 with ⟨rfl, hB4⟩
                            rcases List.cons.inj hB4 with ⟨rfl, _⟩
                            simp only [bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                            rw [hEvalMm]; rfl
                          · rename_i h1 m k kB n _ hBO; rw [hShB] at hBO; cases hBO
                          · rename_i h1 m k h2 kB n hAO _; rw [hShA] at hAO; cases hAO
                          · rename_i h1 m k kB n hAO _; rw [hShA] at hAO; cases hAO
                          · rename_i hC1 hC2 hC3 hC4 hC5; exact absurd hShB (hC2 _ _ _ _ _ _ hShA)
                        exact lowerMatMulSingle_sim (hShA.symm ▸ hAD) (hShB.symm ▸ hBD) hOutD
                          (by rw [hShA, hShB]; exact hMode) hLe1 hLe2 hAUseLt hNoLutA hNoLutB hEvalA hEvalB
                          hEnv1A hEnv2B hFrLo1 hFrHi1 hFrLo2 hFrHi2 hEvalMm hYSh hYNN hNotDupOnnx hEvalNd
                          (by simpa [hA, hB] using hTail) hRel hInit ih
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
                      obtain ⟨⟨hKeq, hKNz⟩, hNNz⟩ := hGuard
                      subst hKeq
                      cases hAD : logicalToDims? [1, a1, a2, a3] with
                      | none => simp [hAD] at hS6
                      | some aD =>
                        simp only [hAD] at hS6
                        cases hBD : logicalToDims? [1, a1, a3, b1] with
                        | none => simp [hBD] at hS6
                        | some bD =>
                          simp only [hBD] at hS6
                          cases hOutD : logicalToDims? [1, a1, a2, b1] with
                          | none => simp [hOutD] at hS6
                          | some outD =>
                            simp only [hOutD] at hS6
                            obtain ⟨hModeNone, hS7⟩ := except_ite_throw_ok hS6
                            have hMode : (parseCoreMatmulModeLogical? false false 0x3c00
                                [1, a1, a2, a3] [1, a1, a3, b1] [1, a1, a2, b1] aD bD outD).isSome = true := by
                              cases h : parseCoreMatmulModeLogical? false false 0x3c00 [1, a1, a2, a3] [1, a1, a3, b1] [1, a1, a2, b1] aD bD outD with
                              | none => rw [h] at hModeNone; cases hModeNone
                              | some _ => rfl
                            obtain ⟨⟨nvA, aUse, aNds⟩, hPrepA, hS8⟩ := except_bind_ok hS7
                            obtain ⟨⟨nvB, bUse, bNds⟩, hPrepB, hS9⟩ := except_bind_ok hS8
                            cases hS9
                            have hPosA := logicalToDims?_all_pos hAD
                            have hPosB4 := logicalToDims?_all_pos hBD
                            have hPosB4' : 0 < a1 ∧ 0 < a3 ∧ 0 < b1 := by
                              simp at hPosB4; exact ⟨hPosB4.1, hPosB4.2.1, hPosB4.2.2⟩
                            obtain ⟨env1, tvAOut, hLe1, hAUseLt, hNoLutA, hEvalA, hEnv1A, hAShOut, hAData, hFrLo1, hFrHi1⟩ :=
                              prepareMatMulOperand_sim hPrepA hALt hOnnxA hCoreA hShA rfl hPosA hInit
                            have hTvAEq : tvAOut = tvA :=
                              tensorVal_ext_u16 (hAShOut.trans hShA.symm) (fun i h1 h2 => hAData i h1 h2)
                            rw [hTvAEq] at hEnv1A
                            have hCoreB1 : env1 bVid = some (liftFp16Tensor (if bIsC then tvB else liftOnnxToCoreTensorVal tvB)) := by
                              rw [hFrLo1 bVid hBLt]; exact hCoreB
                            obtain ⟨env2, hLe2, _, hNoLutB, hEvalB, hEnv2B, hFrLo2, hFrHi2⟩ :=
                              prepareMatMulBroadcastRhs2D_sim hPrepB hPosB4'.1 hPosB4'.2.1 hPosB4'.2.2
                                (Nat.lt_of_lt_of_le hBLt hLe1) hOnnxB hCoreB1 hShB hInit
                            let b4 := broadcastMatMulRhs2D true a1 a3 b1 tvB hShB (Nat.mul_pos hPosB4'.2.1 hPosB4'.2.2)
                            have hB4Sh : b4.shape = [1, a1, a3, b1] := rfl
                            obtain ⟨yOnnx, hEvalMm, hYSh, hYNN⟩ :=
                              evalCoreMatmulVal_exists_of_parse 0x3c00 tvA b4 [1, a1, a2, b1] aD bD outD
                                (hShA.symm ▸ hAD) (hB4Sh.symm ▸ hBD) hOutD (by rw [hShA, hB4Sh]; exact hMode)
                            have hEvalNd : evalOnnxNodeWithContext opset int64Inits envOnnx nd =
                                .ok ((outName, yOnnx) :: envOnnx) := by
                              apply hEvalWrap
                              unfold evalOnnxMatMul
                              simp only [bind, Except.bind, hArity, hAttrs, outName, hOutNonEmpty, hNotDupOnnx,
                                Bool.false_eq_true, ↓reduceIte, hOnnxA, hOnnxB]
                              split
                              · rename_i m k kB n hAO _; rw [hShA] at hAO; cases hAO
                              · rename_i h1 m k h2 kB n hAO _; rw [hShA] at hAO; cases hAO
                              · rename_i h1 m k kB n hAO _; rw [hShA] at hAO; cases hAO
                              · rename_i h1 m k h2 kB n _ hBO; rw [hShB] at hBO; cases hBO
                              · rename_i hA' m' k' kB' n' hAO hBO
                                have hA2 := hAO.symm.trans hShA
                                have hB2 := hBO.symm.trans hShB
                                rcases List.cons.inj hA2 with ⟨_, hA3⟩; rcases List.cons.inj hA3 with ⟨rfl, hA4⟩
                                rcases List.cons.inj hA4 with ⟨rfl, hA5⟩; rcases List.cons.inj hA5 with ⟨rfl, _⟩
                                rcases List.cons.inj hB2 with ⟨rfl, hB3⟩; rcases List.cons.inj hB3 with ⟨rfl, _⟩
                                have hP : 0 < kB' * n' := Nat.mul_pos hPosB4'.2.1 hPosB4'.2.2
                                simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hP, ↓reduceDIte]
                                change (match evalCoreMatmulVal false false 0x3c00 tvA b4 { shape := #[1, hA', m', n'], dtype := .fp16 } with
                                  | some [y] => pure ((outName, y) :: envOnnx) | _ => _) = _
                                rw [hEvalMm]; rfl
                              · rename_i hC1 hC2 hC3 hC4 hC5; exact absurd hShB (hC5 _ _ _ _ _ hShA)
                            exact lowerMatMulSingle_sim (hShA.symm ▸ hAD) (hB4Sh.symm ▸ hBD) hOutD
                              (by rw [hShA, hB4Sh]; exact hMode) hLe1 hLe2 hAUseLt hNoLutA hNoLutB hEvalA hEvalB
                              hEnv1A hEnv2B hFrLo1 hFrHi1 hFrLo2 hFrHi2 hEvalMm hYSh hYNN hNotDupOnnx hEvalNd
                              (by simpa [hA, hA0, hB] using hTail) hRel hInit ih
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
                              cases hAD : logicalToDims? [1, a1, a2, a3] with
                              | none => simp [hAD] at hS6
                              | some aD =>
                                simp only [hAD] at hS6
                                cases hBD : logicalToDims? [1, a1, a3, b3] with
                                | none => simp [hBD] at hS6
                                | some bD =>
                                  simp only [hBD] at hS6
                                  cases hOutD : logicalToDims? [1, a1, a2, b3] with
                                  | none => simp [hOutD] at hS6
                                  | some outD =>
                                    simp only [hOutD] at hS6
                                    obtain ⟨hModeNone, hS7⟩ := except_ite_throw_ok hS6
                                    have hMode : (parseCoreMatmulModeLogical? false false 0x3c00
                                        [1, a1, a2, a3] [1, a1, a3, b3] [1, a1, a2, b3] aD bD outD).isSome = true := by
                                      cases h : parseCoreMatmulModeLogical? false false 0x3c00 [1, a1, a2, a3] [1, a1, a3, b3] [1, a1, a2, b3] aD bD outD with
                                      | none => rw [h] at hModeNone; cases hModeNone
                                      | some _ => rfl
                                    obtain ⟨⟨nvA, aUse, aNds⟩, hPrepA, hS8⟩ := except_bind_ok hS7
                                    obtain ⟨⟨nvB, bUse, bNds⟩, hPrepB, hS9⟩ := except_bind_ok hS8
                                    cases hS9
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
                                      evalCoreMatmulVal_exists_of_parse 0x3c00 tvA tvB [1, a1, a2, b3] aD bD outD
                                        (hShA.symm ▸ hAD) (hShB.symm ▸ hBD) hOutD (by rw [hShA, hShB]; exact hMode)
                                    have hEvalNd : evalOnnxNodeWithContext opset int64Inits envOnnx nd =
                                        .ok ((outName, yOnnx) :: envOnnx) := by
                                      apply hEvalWrap
                                      unfold evalOnnxMatMul
                                      simp only [bind, Except.bind, hArity, hAttrs, outName, hOutNonEmpty, hNotDupOnnx,
                                        Bool.false_eq_true, ↓reduceIte, hOnnxA, hOnnxB]
                                      split
                                      · rename_i m k kB n hAO _; rw [hShA] at hAO; cases hAO
                                      · rename_i h1 m k h2 kB n hAO _; rw [hShA] at hAO; cases hAO
                                      · rename_i h1 m k kB n hAO _; rw [hShA] at hAO; cases hAO
                                      · rename_i hA' m' k' hB' kB' n' hAO hBO
                                        have hA2 := hAO.symm.trans hShA
                                        have hB2 := hBO.symm.trans hShB
                                        rcases List.cons.inj hA2 with ⟨_, hA3⟩; rcases List.cons.inj hA3 with ⟨rfl, hA4⟩
                                        rcases List.cons.inj hA4 with ⟨rfl, hA5⟩; rcases List.cons.inj hA5 with ⟨rfl, _⟩
                                        rcases List.cons.inj hB2 with ⟨_, hB3⟩; rcases List.cons.inj hB3 with ⟨rfl, hB4⟩
                                        rcases List.cons.inj hB4 with ⟨rfl, hB5⟩; rcases List.cons.inj hB5 with ⟨rfl, _⟩
                                        simp only [bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                                        rw [hEvalMm]; rfl
                                      · rename_i h1 m k kB n _ hBO; rw [hShB] at hBO; cases hBO
                                      · rename_i hC1 hC2 hC3 hC4 _; exact absurd hShB (hC4 _ _ _ _ _ _ hShA)
                                    exact lowerMatMulSingle_sim (hShA.symm ▸ hAD) (hShB.symm ▸ hBD) hOutD
                                      (by rw [hShA, hShB]; exact hMode) hLe1 hLe2 hAUseLt hNoLutA hNoLutB hEvalA hEvalB
                                      hEnv1A hEnv2B hFrLo1 hFrHi1 hFrLo2 hFrHi2 hEvalMm hYSh hYNN hNotDupOnnx hEvalNd
                                      (by simpa [hA, hA0, hB, hB0] using hTail) hRel hInit ih

end Vane.Proofs.E2E
