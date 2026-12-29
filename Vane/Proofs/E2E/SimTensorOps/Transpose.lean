module

import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimTensorOpsHelpers
public import Vane.Proofs.E2E.SimHelpers.LookupConcat
import Vane.Proofs.E2E.SimHelpers

public section

/-!
# ONNX → CoreIR `lowerTranspose_sim` (`Vane.Proofs.E2E.SimTensorOps.Transpose`)

`lowerTranspose_sim` (4D/3D/2D explicit or default reverse `perm`). Split from `Vane.Proofs.E2E.SimTensorOps`.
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

end Vane.Proofs.E2E
