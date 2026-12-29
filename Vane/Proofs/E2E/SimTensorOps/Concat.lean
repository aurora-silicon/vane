module

import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers
public import Vane.Proofs.E2E.SimHelpers.LookupConcat
import Vane.Proofs.E2E.SimHelpers
import Vane.Proofs.E2E.SimTensorOpsHelpers.Concat2D
import Vane.Proofs.E2E.SimTensorOpsHelpers.Materialize
import Vane.Proofs.E2E.SimTensorOpsHelpers.ChannelRow
import Vane.Proofs.E2E.SimTensorOpsHelpers.Const

public section

/-!
# ONNX → CoreIR `lowerConcat_sim`

`lowerConcat_sim` (general normalized `axis`, `≥ 1` activation/const inputs, 4D H=1 W-axis, 2D lift) and its direct/classification helpers. Split from `Vane.Proofs.E2E.SimTensorOps`.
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

end Vane.Proofs.E2E
