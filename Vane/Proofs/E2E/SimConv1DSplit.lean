module

import all Vane.Frontend.Lower
import Vane.Proofs.E2E.SimQuant
import Vane.Proofs.ProofHelpers
public import Vane.Proofs.E2E.SimConv1DSplit.Conv1D
import Vane.Proofs.E2E.SimExtendedBase
import Vane.Proofs.E2E.SimConv1DSplit.SplitHelpers
import Vane.Proofs.E2E.SimConv1DSplit.UnsqueezeHelpers
import Vane.Proofs.E2E.SimConv1DSplit.PadHelpers

public section

/-!
# ONNX → CoreIR 1D-Conv, Split, Unsqueeze & Squeeze Simulation (`Vane.Proofs.E2E.SimConv1DSplit`)

Proves bit-exact ONNX → CoreIR simulation for:
- `lowerConv1D_sim`: FP16 3D 1D-`Conv` (`[1, Cin, Win] * [Cout, CinW, K] -> [1, Cout, Wout]`)
  lifted via `.reshape` + `.const` + `.conv` + `.reshape`.
- `lowerConvQuant1D_sim`: 3D pointwise quantized/palettized 1D-`Conv` lifted via `.reshape` +
  quantized `.conv` + `.reshape`.
- `lowerSplit_sim`: multi-output `Split` (opset ≥ 13 & ≥ 18) via induction over the `K` slice
  outputs (including 2D `[M, K]` lifting and `[1, 1, o1] -> [1, o1]` unlifting).
- `lowerUnsqueeze_sim` & `lowerSqueeze_sim`: opset ≥ 13 unit-axis insertion/removal via
  `emitReshapeBridged`.
- `lowerPad_sim`: opset ≥ 11 constant `Pad` over 4D `[1, C, H, W]` and 3D `[1, C, T]` inputs
  (zero-task all-zero alias fast path and sequential C/H/W `.const` + `.concat` with 3D↔4D
  `CoreOp.reshape` lift/unlift).
-/

namespace Vane.Proofs.E2E

open Vane.Float16
open Vane.Pe
open Vane.Quant
open Vane.Conv
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 2. Quantized / Palettized 3D 1D-`Conv` (`lowerConvQuant1D_sim`)
-- ============================================================================

theorem lowerConvQuant1D_sim
    {opset : Int} {inits : List OnnxInitSpec} {int64Inits int64Inits' : OnnxInt64InitMap}
    {quantInits : OnnxQuantInitMap} {nd : OnnxNode} {rest : List OnnxNode}
    {nextVid nv1 nextVid' : Nat} {mp mp1 mp' : OnnxLowerMap}
    {deqMp deqMp' : OnnxDeqLowerMap}
    {acc coreNds coreNodes : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {deqEnv : OnnxDeqWeightMap} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeqLower deqMp nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Conv")
    (hIsQuantW : (nd.inputs.size >= 2 && (lookupDeqLowerMap deqMp nd.inputs[1]!).isSome) = true)
    (hIs3D : ∃ wEntry, lookupDeqLowerMap deqMp nd.inputs[1]! = some wEntry ∧ wEntry.shape.length = 3)
    (hStep : lowerConvQuant inits nextVid mp deqMp nd = .ok (nv1, mp1, coreNds))
    (hTail : lowerOnnxNodes opset inits int64Inits quantInits nv1 mp1 deqMp rest
      (coreNds.reverse ++ acc) = .ok (nextVid', mp', int64Inits', deqMp', coreNodes))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hDeqRel : DeqEnvRel nextVid deqMp deqEnv envCore)
    (hInit : InitEnvMatch inits envOnnx)
    (ih : ∀ int64Inits nextVid mp deqMp acc envOnnx deqEnv envCore,
      lowerOnnxNodes opset inits int64Inits quantInits nextVid mp deqMp rest acc =
        .ok (nextVid', mp', int64Inits', deqMp', coreNodes) →
      LowerEnvRel nextVid mp envOnnx envCore →
      DeqEnvRel nextVid deqMp deqEnv envCore →
      InitEnvMatch inits envOnnx →
      LowerNodesQuantSimResult opset inits int64Inits int64Inits' quantInits rest
        nextVid' mp mp' deqMp' acc coreNodes envOnnx deqEnv envCore) :
    LowerNodesQuantSimResult opset inits int64Inits int64Inits' quantInits (nd :: rest)
      nextVid' mp mp' deqMp' acc coreNodes envOnnx deqEnv envCore := by
  unfold lowerConvQuant at hStep
  obtain ⟨hArity, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨⟨⟩, hFresh, hStep⟩ := except_bind_ok hStep
  obtain ⟨hOutNe, hNotDupMp⟩ := checkOutFresh_ok hFresh
  obtain ⟨hNotDupDeqMp, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨⟨xVid, xShape⟩, hXAct, hStep⟩ := except_bind_ok hStep
  rcases hIs3D with ⟨wEntry, hWLu, hWLen3⟩
  simp only [hWLu] at hStep
  obtain ⟨hWLt, hWOnnx, coutE, cinE, khE, kwE, wDeq, hWShCase, hcoE, hciE, hkhE, hkwE,
    hQWV, hDeqVal, hCoreW, hUnliftW⟩ := hDeqRel.2 nd.inputs[1]! wEntry hWLu
  have hWSh3 : wEntry.shape = [coutE, cinE, 1] ∧ khE = 1 ∧ kwE = 1 := by
    rcases hWShCase with ⟨h4, _⟩ | h3 | ⟨h2, _, _⟩
    · rw [h4] at hWLen3; cases hWLen3
    · exact h3
    · rw [h2] at hWLen3; cases hWLen3
  rcases hWSh3 with ⟨hWSh, rfl, rfl⟩
  rw [hWSh] at hStep
  rcases hXSh3 : xShape with _ | ⟨b0, _ | ⟨cin, _ | ⟨win, _ | _⟩⟩⟩
  · simp [hXSh3] at hStep
  · simp [hXSh3] at hStep
  · simp [hXSh3] at hStep
  · cases b0 with
    | zero => simp [hXSh3] at hStep
    | succ b0' =>
      cases b0' with
      | succ _ => simp [hXSh3] at hStep
      | zero =>
        simp only [hXSh3, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hStep
        obtain ⟨⟨bInfo?, bWords?⟩, hBRes, hStep⟩ := except_bind_ok hStep
        obtain ⟨attrs, hAttrs, hStep⟩ := except_bind_ok hStep
        obtain ⟨rc, hRc, hStep⟩ := except_bind_ok hStep
        obtain ⟨hGrpNe, hStep⟩ := except_ite_throw_ok hStep
        obtain ⟨hSxNe, hStep⟩ := except_ite_throw_ok hStep
        obtain ⟨hPadsNe, hStep⟩ := except_ite_throw_ok hStep
        obtain ⟨hBiasNeg, hStep⟩ := except_ite_throw_ok hStep
        cases hStep
        have hGrp1 : rc.groups = 1 := by simpa [bne_eq_false_iff_eq] using hGrpNe
        have hSx1 : rc.sx = 1 := by simpa [bne_eq_false_iff_eq] using hSxNe
        have hPads0 : rc.pads = #[0, 0, 0, 0] := by simpa [bne_eq_false_iff_eq] using hPadsNe
        have hBiasOk : neConvQuantBiasOk wEntry.qWeights coutE bWords? = true := by
          simpa [Bool.not_eq_false'] using hBiasNeg
        obtain ⟨hCin, hWin, _, _, _, _, _, hOutShEq, hWoutPos,
          hInD4, hOutD4, hOutD3, ⟨pt', pl', isDw, hGeom, _, hGrp1Imp⟩, hBiasShOk⟩ :=
          resolveOnnxConv1D_props hRc
        obtain ⟨hNotDw, hCinEq⟩ := hGrp1Imp hGrp1
        subst hNotDw; subst hCinEq
        rw [hGrp1, hSx1, hPads0] at hGeom
        have hLuX := lookupActivation_ok hXAct
        obtain ⟨_, tvX, hOnnxX, hCoreX, hShX, _⟩ := hRel.2.1 nd.inputs[0]! xVid xShape false hLuX
        simp only [Bool.false_eq_true, ↓reduceIte] at hCoreX
        have hLiftX : liftOnnxToCoreTensorVal tvX = tvX :=
          liftOnnxToCoreTensorVal_eq_self tvX (by rw [hShX, hXSh3]; rfl)
        rw [hLiftX] at hCoreX
        have hTvXSh : tvX.shape = [1, cinE, win] := hShX.trans hXSh3
        obtain ⟨tvB?, hBiasRel, hBMatch, hBiasCore⟩ :=
          resolveQuantBias_extract hBRes hRel hInit (fun _ bSh h => hBiasShOk bSh (by simp [h]))
        have hBShEq : tvB?.map TensorVal.shape = bInfo?.map Prod.snd := by
          rcases hBiasRel with ⟨_, rfl, rfl, _⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl, _, _, _, _, hSh, _⟩
          · rfl
          · simp [hSh]
        have hBiasLt : ∀ bVid bSh, bInfo? = some (bVid, bSh) → bVid < nextVid := by
          intro bVid bSh hB
          unfold resolveQuantBias at hBRes
          cases hBN : optionalInputName nd with
          | none => rw [hBN] at hBRes; cases hBRes; cases hB
          | some bn =>
            rw [hBN] at hBRes; dsimp only at hBRes
            cases hBSp : onnxFp16InitLookup inits bn with
            | none => simp [hBSp] at hBRes
            | some bSpec =>
              rw [hBSp] at hBRes
              obtain ⟨⟨v', s'⟩, hBC, hBP⟩ := except_bind_ok hBRes
              cases hBP; cases hB
              exact (hRel.2.1 bn v' s' true (lookupConstTensor_ok hBC)).1
        let x4 := liftOnnxTensorVal1DTo4D cinE win tvX hTvXSh
        have hPair4 : convShapePairOk x4.shape [1, coutE, 1, rc.wout] 1 1 1 1 #[0, 0, 0, 0] 1 = true := rfl
        obtain ⟨y4, hEvalConv4, hY4Sh, hY4NN⟩ :=
          evalCoreConvQuantVal_exists_of_geom hInD4 hOutD4 hPair4 (by decide) hGeom
            ⟨hcoE, hciE, Nat.zero_lt_one, Nat.zero_lt_one⟩ hQWV hDeqVal hBMatch hBiasOk
        obtain ⟨yOnnx, hUnlY, hRshY, hYSh, hYNNImp⟩ :=
          evalReshape_1D_unlift coutE rc.wout hcoE hWoutPos y4 hY4Sh
        have hYNN : ∀ idx, isF16NaN (yOnnx.data idx) = false := hYNNImp hY4NN
        have hLiftY : liftOnnxToCoreTensorVal yOnnx = yOnnx :=
          liftOnnxToCoreTensorVal_eq_self yOnnx (by rw [hYSh]; rfl)
        let outName := nd.outputs[0]!
        let baseName := if nd.name.isEmpty then outName else nd.name
        have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
          rw [← hRel.1 outName]; exact hNotDupMp
        have hNotDupDeq : (onnxDeqWeightLookup deqEnv outName).isSome = false := by
          rw [← hDeqRel.1 outName]; exact hNotDupDeqMp
        have hDisjDeq := checkOutputsDisjointFromDeq_of_lower hDeqRel hDisjD
        have hInGe1 : nd.inputs.size >= 1 := by
          simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hArity
          rcases hArity.1 with h2 | h3 <;> omega
        have hIsQuantOnnx : (nd.inputs.size >= 2 && (onnxDeqWeightLookup deqEnv nd.inputs[1]!).isSome) = true := by
          rw [← hDeqRel.1]; exact hIsQuantW
        have hEvalConvQ1DNd : evalOnnxConvQuant1D inits envOnnx deqEnv nd = .ok ((outName, yOnnx) :: envOnnx) := by
          have hRcO : resolveOnnxConv1D attrs [1, cinE, win] [coutE, cinE, 1] (tvB?.map TensorVal.shape) = .ok rc := by
            rw [hBShEq]; exact hRc
          have hDeqVal' : deqEntryToCoreTensorVal coutE cinE 1 1
              { shape := [coutE, cinE, 1], qSpec := wEntry.qSpec, qWeights := wEntry.qWeights } = some wDeq := by
            rw [← hWSh]; exact hDeqVal
          unfold evalOnnxConvQuant1D
          simp only [hArity, outName, hOutNe, hNotDupOnnx, hNotDupDeq, Bool.or_self,
            Bool.false_eq_true, ↓reduceIte, hOnnxX, hWOnnx, hWSh,
            bind, Except.bind, pure, Except.pure]
          split
          · rename_i cin1 win1 cout1 cinW1 k1 hX1 hW1
            have h1 : [1, cinE, win] = [1, cin1, win1] := hTvXSh.symm.trans hX1
            have h2 : [coutE, cinE, 1] = [cout1, cinW1, k1] := hW1
            injection h1 with _ h1'; injection h1' with hCinE h1''; injection h1'' with hWinE _
            injection h2 with hCoutE h2'; injection h2' with hCinWE h2''; injection h2'' with hKE _
            subst hCinE; subst hWinE; subst hCoutE; subst hCinWE; subst hKE
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            rcases hBiasRel with ⟨hBN, _, rfl, rfl⟩ | ⟨bn, bSpec, _, _, tvB, hBS, hBSp, _, rfl, rfl, hOnnxB, _, _, _, _⟩ <;>
            (first
              | (dsimp only [optionalInputName] at hBN; rw [hBN]; dsimp only)
              | (dsimp only [optionalInputName] at hBS; rw [hBS]; dsimp only
                 rw [hBSp]; dsimp only; rw [hOnnxB]; dsimp only)) <;>
            (simp only [hAttrs, hTvXSh, hRcO, hGrp1, hSx1, hPads0, hBiasOk, bne_self_eq_false,
               Bool.not_true, Bool.false_eq_true, ↓reduceIte, hDeqVal']
             have hEqC : evalCoreConvQuantVal 1 1 1 1 #[0, 0, 0, 0] 1 .none
                 (liftOnnxTensorVal1DTo4D cinE win tvX hX1) wDeq _
                 { shape := #[1, coutE, 1, rc.wout], dtype := .fp16 } =
                 some [liftFp16Tensor y4] := hEvalConv4
             rw [hEqC]; dsimp only
             simp only [unliftFp16Tensor_liftFp16Tensor, hUnlY])
          · rename_i hNe
            exact absurd rfl (hNe cinE win coutE cinE 1 hTvXSh)
        have hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
            .ok (((outName, yOnnx) :: envOnnx), int64Inits, deqEnv) := by
          unfold evalOnnxNode
          simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ,
            hDisjDeq, hOp, hInGe1, hOnnxX, hTvXSh, List.length_cons, List.length_nil,
            beq_self_eq_true, hIsQuantOnnx, hEvalConvQ1DNd, pure, Except.pure]
        let x4Node : IRNode CoreOp := {
          name := s!"{baseName}_x4d"
          op := .reshape #[1, cinE, 1, win]
          inputs := #[xVid]
          outputs := #[(nextVid, { shape := #[1, cinE, 1, win], dtype := .fp16 })]
        }
        let convNode : IRNode CoreOp := {
          name := s!"{baseName}_conv"
          op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 bInfo?.isSome .none
          inputs := match bInfo? with
            | none => #[nextVid, wEntry.vid]
            | some (bVid, _) => #[nextVid, wEntry.vid, bVid]
          outputs := #[(nextVid + 1, { shape := #[1, coutE, 1, rc.wout], dtype := .fp16 })]
        }
        let outNode : IRNode CoreOp := {
          name := baseName
          op := .reshape #[1, coutE, rc.wout]
          inputs := #[nextVid + 1]
          outputs := #[(nextVid + 2, { shape := #[1, coutE, rc.wout], dtype := .fp16 })]
        }
        have hSt0 := CoreMacroState.init hRel
        have hNd1 : evalNode onnxCoreQuantSem envCore x4Node =
            some (Env.set envCore nextVid (liftFp16Tensor x4)) :=
          evalSingleOutputNode_sem onnxCoreQuantSem envCore x4Node [liftFp16Tensor tvX] nextVid _ x4 rfl
            (by simp [x4Node, lookupAll, hCoreX])
            (by simp [x4Node, x4, onnxCoreQuantSem, mkCoreSemantics,
                  evalReshape_liftFp16Tensor _ _ _ (evalReshape_1D_lift cinE win hCin hWin tvX hTvXSh)])
            rfl
        have hSt1 := hSt0.stepNoLut x4Node (liftFp16Tensor x4) (fun _ h => by cases h) hNd1
        let env1 := Env.set envCore nextVid (liftFp16Tensor x4)
        have hEnv1X4 : env1 nextVid = some (liftFp16Tensor x4) := by simp [env1, Env.set]
        have hEnv1W : env1 wEntry.vid = some wDeq := by
          simp [env1, Env.set, beq_false_of_ne (Nat.ne_of_lt hWLt), hCoreW]
        have hNd2 : evalNode onnxCoreQuantSem env1 convNode =
            some (Env.set env1 (nextVid + 1) (liftFp16Tensor y4)) := by
          rcases hBiasCore with ⟨rfl, rfl⟩ | ⟨bVid, bSh, tvB, rfl, rfl, hCoreB⟩
          · exact evalSingleOutputNode_sem onnxCoreQuantSem env1 convNode
              [liftFp16Tensor x4, wDeq] (nextVid + 1) _ y4 rfl
              (by simp [convNode, lookupAll, hEnv1X4, hEnv1W])
              (by simp [convNode, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
                    coreFp16QuantEvalCompute, unliftFp16Tensor_liftFp16Tensor, hUnliftW, hEvalConv4])
              (by simpa using hY4Sh)
          · have hBLt := hBiasLt bVid bSh rfl
            have hEnv1B : env1 bVid = some (liftFp16Tensor tvB) := by
              simp [env1, Env.set, beq_false_of_ne (Nat.ne_of_lt hBLt), hCoreB]
            exact evalSingleOutputNode_sem onnxCoreQuantSem env1 convNode
              [liftFp16Tensor x4, wDeq, liftFp16Tensor tvB] (nextVid + 1) _ y4 rfl
              (by simp [convNode, lookupAll, hEnv1X4, hEnv1W, hEnv1B])
              (by simp [convNode, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
                    coreFp16QuantEvalCompute, unliftFp16Tensor_liftFp16Tensor, hUnliftW, hEvalConv4])
              (by simpa using hY4Sh)
        have hSt2 := hSt1.stepNoLut convNode (liftFp16Tensor y4) (fun _ h => by cases h) hNd2
        let env2 := Env.set env1 (nextVid + 1) (liftFp16Tensor y4)
        have hEnv2Y4 : env2 (nextVid + 1) = some (liftFp16Tensor y4) := by simp [env2, Env.set]
        have hNd3 : evalNode onnxCoreQuantSem env2 outNode =
            some (Env.set env2 (nextVid + 2) (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
          rw [hLiftY]
          exact evalSingleOutputNode_sem onnxCoreQuantSem env2 outNode [liftFp16Tensor y4] (nextVid + 2) _ yOnnx rfl
            (by simp [outNode, lookupAll, hEnv2Y4])
            (by simp [outNode, onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hRshY])
            (by simpa using hYSh)
        have hEvalOnnx3 : evalNodes onnxCoreQuantSem envCore [x4Node, convNode, outNode] =
            some (Env.set env2 (nextVid + 2) (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
          have hSeq := hSt2.hOnnx
          simp only [List.nil_append, List.cons_append] at hSeq
          have hApp : [x4Node, convNode, outNode] = [x4Node, convNode] ++ [outNode] := rfl
          rw [hApp, evalNodes_append, hSeq]
          dsimp only [env2, env1] at hNd3 ⊢
          simp only [evalNodes, Option.bind_some, hNd3]
        have hNoLut : ∀ n ∈ [x4Node, convNode, outNode], ∀ a, n.op ≠ .lut a := by
          intro n hn a hEq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
          rcases hn with rfl | rfl | rfl <;> cases hEq
        have hStepRes : LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid
            (nextVid + 3) mp ((outName, nextVid + 2, rc.outShape, false) :: mp)
            [x4Node, convNode, outNode] deqEnv envOnnx envCore :=
          lowerOnnxNodeResult_single
            (emitted := [x4Node, convNode, outNode]) (envMid := env2) (nvMid := nextVid + 2)
            hRel (by omega) hSt2.hFrameLow
            (fun v hv => (hSt2.hFrameHigh v hv).trans (hRel.2.2 v (by omega)).symm)
            (hYSh.trans hOutShEq.symm)
            (by rw [hOutShEq, onnxShapeToDims?_of_logicalToDims? hOutD3]; rfl)
            hNotDupOnnx hEvalNd hEvalOnnx3
            (fun _ => ⟨by rw [evalNodes_onnx_eq_core_of_no_lut _ _ hNoLut]; exact hEvalOnnx3, hYNN⟩)
        exact lowerNodesQuantSim_of_step hStepRes hDeqRel hInit
          (by cases bInfo? <;> exact hTail) ih
  · simp [hXSh3] at hStep


theorem lowerSplit_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {int64Inits : OnnxInt64InitMap} {quantInits : OnnxQuantInitMap}
    {nd : OnnxNode} {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {deqMp : OnnxDeqLowerMap} {coreNds : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {deqEnv : OnnxDeqWeightMap} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeqLower deqMp nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Split")
    (hStep : lowerSplit opset int64Inits quantInits nextVid mp deqMp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hDeqRel : DeqEnvRel nextVid deqMp deqEnv envCore) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds
      deqEnv envOnnx envCore := by
  unfold lowerSplit at hStep
  obtain ⟨hOpset13, hStep⟩ := except_ite_prop_throw_ok hStep
  obtain ⟨hArityIn, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨hOutsNe, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨attrs, hAttrs, hStep⟩ := except_bind_ok hStep
  obtain ⟨⟨⟩, hFreshL, hStep⟩ := except_bind_ok hStep
  obtain ⟨⟨inVid, inShape⟩, hXAct, hStep⟩ := except_bind_ok hStep
  obtain ⟨hInDimsNone, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨hAxRange, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨hBatch4D, hStep⟩ := except_ite_throw_ok hStep
  have hSplitBranch :
      ∃ splitVals? : Option (Array Int),
        (((nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty) = false ∧ splitVals? = none) ∨
         ∃ splitSpec,
           (nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty) = true ∧
           onnxInt64EnvLookup int64Inits nd.inputs[1]! = some splitSpec ∧
           (splitSpec.shape.length != 1) = false ∧
           splitVals? = some splitSpec.values) ∧
        (do
          let dim := inShape.getD (if attrs.axis < 0 then attrs.axis + (inShape.length : Int) else attrs.axis).toNat 0
          let sizes ← resolveOnnxSplitSizes opset dim nd.outputs.size attrs.numOutputs? splitVals?
          let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
          lowerSplitOutputsAux baseName inVid inShape
            (if attrs.axis < 0 then attrs.axis + (inShape.length : Int) else attrs.axis).toNat 0 nextVid mp
            nd.outputs.toList sizes) = .ok (nv1, mp1, coreNds) := by
    by_cases hHasSplit : (nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty) = true
    · simp only [hHasSplit, ↓reduceIte] at hStep
      cases hSp : onnxInt64EnvLookup int64Inits nd.inputs[1]! with
      | none =>
        simp only [hSp, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hStep
        cases hStep
      | some splitSpec =>
        rw [hSp] at hStep
        obtain ⟨h1D, hStep⟩ := except_ite_throw_ok hStep
        exact ⟨some splitSpec.values, Or.inr ⟨splitSpec, hHasSplit, rfl, h1D, rfl⟩,
          by simpa [bind, Except.bind, pure, Except.pure] using hStep⟩
    · have hHasSplitF : (nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty) = false :=
        Bool.eq_false_iff.mpr hHasSplit
      simp only [hHasSplitF, Bool.false_eq_true, ↓reduceIte] at hStep
      exact ⟨none, Or.inl ⟨hHasSplitF, rfl⟩,
        by simpa [bind, Except.bind, pure, Except.pure] using hStep⟩
  obtain ⟨splitVals?, hSplitCases, hStep⟩ := hSplitBranch
  obtain ⟨sizes, hSizes, hStep⟩ := except_bind_ok hStep
  have hLuX := lookupActivation_ok hXAct
  obtain ⟨hInLt, tvX, hOnnxX, hCoreX, hTvXSh, _⟩ := hRel.2.1 nd.inputs[0]! inVid inShape false hLuX
  simp only [Bool.false_eq_true, ↓reduceIte] at hCoreX
  obtain ⟨dIn, hDIn⟩ : ∃ d, onnxShapeToDims? inShape = some d := by
    cases h : onnxShapeToDims? inShape with
    | none => rw [h] at hInDimsNone; cases hInDimsNone
    | some d => exact ⟨d, rfl⟩
  have hPos : inShape.all (· > 0) = true := onnxShapeToDims?_all_pos hDIn
  obtain ⟨hFreshOnnx, hNodup, _, hFreshAll⟩ := checkSplitOutputsFresh_of_lower hRel hDeqRel hFreshL
  obtain ⟨envOnnxF, envCoreF, hLeF, hPresF, hInitF, hEvalOuts, hEvalCoreOnnx, hRelF, hNNF⟩ :=
    lowerSplitOutputsAux_sim (inits := inits) hInLt hCoreX hTvXSh hPos hNodup hFreshAll hStep hRel
  have hDisjDeq := checkOutputsDisjointFromDeq_of_lower hDeqRel hDisjD
  have hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
      .ok (envOnnxF, int64Inits, deqEnv) := by
    unfold evalOnnxNode
    simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ,
      hDisjDeq, hOp]
    unfold evalOnnxSplit
    simp only [hOpset13, hArityIn, hOutsNe, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
      hAttrs, hFreshOnnx, hOnnxX, hTvXSh, hInDimsNone, hAxRange, hBatch4D]
    rcases hSplitCases with ⟨hF, rfl⟩ | ⟨splitSpec, hT, hSp, h1D, rfl⟩
    · simp only [hF, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, hSizes, hEvalOuts]
    · simp only [hT, ↓reduceIte, hSp, h1D, Bool.false_eq_true, pure, Except.pure, hSizes, hEvalOuts]
  exact ⟨envOnnxF, envCoreF, hLeF, hPresF, hInitF, hEvalNd, hEvalCoreOnnx, hRelF,
    fun hNN => hNNF hNN (allNonNaN_val hNN hLuX hOnnxX)⟩


theorem lowerUnsqueeze_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode} {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {deqMp : OnnxDeqLowerMap} {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeqLower deqMp nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Unsqueeze")
    (hStep : lowerUnsqueeze opset int64Inits nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hDeqRel : DeqEnvRel nextVid deqMp deqEnv envCore) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds
      deqEnv envOnnx envCore := by
  unfold lowerUnsqueeze at hStep
  obtain ⟨hOpset13, hStep⟩ := except_ite_prop_throw_ok hStep
  obtain ⟨hArity, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨hAttrs, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨⟨⟩, hFresh, hStep⟩ := except_bind_ok hStep
  obtain ⟨hOutNe, hNotDupMp⟩ := checkOutFresh_ok hFresh
  obtain ⟨⟨inVid, inShape⟩, hInAct, hStep⟩ := except_bind_ok hStep
  cases hAxSpec : onnxInt64EnvLookup int64Inits nd.inputs[1]! with
  | none => simp [hAxSpec] at hStep
  | some axesSpec =>
    simp only [hAxSpec] at hStep
    obtain ⟨h1D, hStep⟩ := except_ite_throw_ok hStep
    obtain ⟨outShape, hResSh, hStep⟩ := except_bind_ok hStep
    obtain ⟨_, hStep⟩ := except_ite_throw_ok hStep
    have hOutSz1 : nd.outputs.size = 1 := by
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hArity; exact hArity.2
    have hNotI64 : (onnxInt64EnvLookup int64Inits nd.outputs[0]!).isSome = false :=
      checkOutputsDisjoint_single hOutSz1 hOutNe hDisjI64
    have hDisjDeq := checkOutputsDisjointFromDeq_of_lower hDeqRel hDisjD
    exact lowerReshapeBridged_sim hInAct hNotDupMp
      (resolveOnnxUnsqueezeShape_props hResSh) hStep hRel fun tvIn yOnnx hOnnxIn hTvSh hEvalRsh hNotDupOnnx => by
        unfold evalOnnxNode
        simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ,
          hDisjDeq, hOp]
        unfold evalOnnxUnsqueeze
        simp only [bind, Except.bind, pure, Except.pure, hOpset13, hArity, hAttrs,
          hOutNe, hNotDupOnnx, hNotI64, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
          hOnnxIn, hAxSpec, h1D, hTvSh, hResSh, hEvalRsh]


theorem lowerSqueeze_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode} {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {deqMp : OnnxDeqLowerMap} {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeqLower deqMp nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Squeeze")
    (hStep : lowerSqueeze opset int64Inits nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hDeqRel : DeqEnvRel nextVid deqMp deqEnv envCore) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds
      deqEnv envOnnx envCore := by
  unfold lowerSqueeze at hStep
  obtain ⟨hOpset13, hStep⟩ := except_ite_prop_throw_ok hStep
  obtain ⟨hArity, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨hAttrs, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨⟨⟩, hFresh, hStep⟩ := except_bind_ok hStep
  obtain ⟨hOutNe, hNotDupMp⟩ := checkOutFresh_ok hFresh
  obtain ⟨⟨inVid, inShape⟩, hInAct, hStep⟩ := except_bind_ok hStep
  have hAxBranch :
      ∃ axesVals? : Option (Array Int),
        (((nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty) = false ∧ axesVals? = none) ∨
         ∃ axesSpec,
           (nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty) = true ∧
           onnxInt64EnvLookup int64Inits nd.inputs[1]! = some axesSpec ∧
           (axesSpec.shape.length != 1) = false ∧
           axesVals? = some axesSpec.values) ∧
        (do
          let outShape ← resolveOnnxSqueezeShape inShape axesVals?
          if (onnxShapeToDims? outShape).isNone then
            throw s!"lowerOnnxToCore: Squeeze unsupported output shape {outShape}"
          let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
          let coreInSh := onnxShapeToCoreShape inShape
          let coreOutSh := onnxShapeToCoreShape outShape
          let (nv1, outVid, nds) := emitReshapeBridged baseName inVid coreInSh coreOutSh nextVid
          pure (nv1, (nd.outputs[0]!, outVid, outShape, false) :: mp, nds)) = .ok (nv1, mp1, coreNds) := by
    by_cases hHasAx : (nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty) = true
    · simp only [hHasAx, ↓reduceIte] at hStep
      cases hSp : onnxInt64EnvLookup int64Inits nd.inputs[1]! with
      | none =>
        simp only [hSp, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hStep
        cases hStep
      | some axesSpec =>
        rw [hSp] at hStep
        obtain ⟨h1D, hStep⟩ := except_ite_throw_ok hStep
        exact ⟨some axesSpec.values, Or.inr ⟨axesSpec, hHasAx, rfl, h1D, rfl⟩,
          by simpa [bind, Except.bind, pure, Except.pure] using hStep⟩
    · have hHasAxF : (nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty) = false :=
        Bool.eq_false_iff.mpr hHasAx
      simp only [hHasAxF, Bool.false_eq_true, ↓reduceIte] at hStep
      exact ⟨none, Or.inl ⟨hHasAxF, rfl⟩,
        by simpa [bind, Except.bind, pure, Except.pure] using hStep⟩
  obtain ⟨axesVals?, hAxCases, hStep⟩ := hAxBranch
  obtain ⟨outShape, hResSh, hStep⟩ := except_bind_ok hStep
  obtain ⟨_, hStep⟩ := except_ite_throw_ok hStep
  have hOutSz1 : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hArity; exact hArity.2
  have hNotI64 : (onnxInt64EnvLookup int64Inits nd.outputs[0]!).isSome = false :=
    checkOutputsDisjoint_single hOutSz1 hOutNe hDisjI64
  have hDisjDeq := checkOutputsDisjointFromDeq_of_lower hDeqRel hDisjD
  exact lowerReshapeBridged_sim hInAct hNotDupMp
    (resolveOnnxSqueezeShape_props hResSh) hStep hRel fun tvIn yOnnx hOnnxIn hTvSh hEvalRsh hNotDupOnnx => by
      unfold evalOnnxNode
      simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ,
        hDisjDeq, hOp]
      unfold evalOnnxSqueeze
      simp only [bind, Except.bind, pure, Except.pure, hOpset13, hArity, hAttrs,
        hOutNe, hNotDupOnnx, hNotI64, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hOnnxIn]
      rcases hAxCases with ⟨hF, rfl⟩ | ⟨axesSpec, hT, hSp, h1D, rfl⟩
      · simp only [hF, Bool.false_eq_true, ↓reduceIte, hTvSh, hResSh, hEvalRsh]
      · simp only [hT, ↓reduceIte, hSp, h1D, Bool.false_eq_true, hTvSh, hResSh, hEvalRsh]


/-- Simulation for ONNX constant `Pad` (opset ≥ 11, 2 or 3 inputs `[data, pads, constant_value?]`,
    1 output) over 4D `[1, C, H, W]` or 3D `[1, C, T]` inputs. -/
theorem lowerPad_sim
    {opset : Int} {inits : List OnnxInitSpec}
    {quantInits : OnnxQuantInitMap} {int64Inits : OnnxInt64InitMap}
    {nd : OnnxNode} {nextVid nv1 : Nat} {mp mp1 : OnnxLowerMap}
    {deqMp : OnnxDeqLowerMap} {coreNds : List (IRNode CoreOp)}
    {deqEnv : OnnxDeqWeightMap} {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeqLower deqMp nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Pad")
    (hStep : lowerPad opset inits int64Inits nextVid mp nd = .ok (nv1, mp1, coreNds))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hDeqRel : DeqEnvRel nextVid deqMp deqEnv envCore)
    (hInit : InitEnvMatch inits envOnnx) :
    LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds
      deqEnv envOnnx envCore := by
  unfold lowerPad at hStep
  obtain ⟨hOpset11, hS1⟩ := except_ite_prop_throw_ok hStep
  obtain ⟨hArity, hS2⟩ := except_ite_throw_ok hS1
  obtain ⟨padAttrs, hPadAttrs, hS3⟩ := except_bind_ok hS2
  obtain ⟨⟨⟩, hFresh, hS4⟩ := except_bind_ok hS3
  obtain ⟨hOutNe, hNotDupMp⟩ := checkOutFresh_ok hFresh
  obtain ⟨⟨xVid, xShape⟩, hXAct, hS5⟩ := except_bind_ok hS4
  cases hPadsSp : onnxInt64EnvLookup int64Inits nd.inputs[1]! with
  | none => simp [hPadsSp] at hS5
  | some padsSpec =>
    rw [hPadsSp] at hS5
    obtain ⟨hPads1D, hS6⟩ := except_ite_throw_ok hS5
    obtain ⟨⟨is3D, c, h, w⟩, hShapeRes, hS7⟩ := except_bind_ok hS6
    obtain ⟨padsNat, hPadsNat, hS8⟩ := except_bind_ok hS7
    obtain ⟨⟨pC0, pH0, pW0, pC1, pH1, pW1⟩, hUnpackPads, hS9⟩ := except_bind_ok hS8
    obtain ⟨fillWord, hFillRes, hS10⟩ := except_bind_ok hS9
    obtain ⟨hOutBnd, hS11⟩ := except_ite_throw_ok hS10
    obtain ⟨hAlignL, hS12⟩ := except_ite_throw_ok hS11
    obtain ⟨hAlignR, hBodyStep⟩ := except_ite_throw_ok hS12
    obtain ⟨hcB, hhB, hwB, hShCase⟩ :=
      resolveShape1CHWOr1CT_ok (by unfold resolvePadInputShape at hShapeRes; exact hShapeRes)
    have hOutBounds : (0 < c + pC0 + pC1 ∧ c + pC0 + pC1 ≤ 65535) ∧
        (0 < h + pH0 + pH1 ∧ h + pH0 + pH1 ≤ 65535) ∧
        (0 < w + pW0 + pW1 ∧ w + pW0 + pW1 ≤ 65535) := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hOutBnd
      omega
    have hOutSz1 : nd.outputs.size = 1 := by
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hArity; exact hArity.2
    have hNotI64 : (onnxInt64EnvLookup int64Inits nd.outputs[0]!).isSome = false :=
      checkOutputsDisjoint_single hOutSz1 hOutNe hDisjI64
    have hDisjDeq := checkOutputsDisjointFromDeq_of_lower hDeqRel hDisjD
    have hXLu := lookupActivation_ok hXAct
    obtain ⟨hXLt, xOnnx, hXOnnx, hXCore, hXSh, _⟩ := hRel.2.1 nd.inputs[0]! xVid xShape false hXLu
    simp only [Bool.false_eq_true, ↓reduceIte] at hXCore
    have hNotDupOnnx : (onnxValEnvLookup envOnnx nd.outputs[0]!).isSome = false := by
      rw [← hRel.1]; exact hNotDupMp
    have hLiftX : liftOnnxToCoreTensorVal xOnnx = xOnnx :=
      liftOnnxToCoreTensorVal_eq_self xOnnx (by
        rw [hXSh]; rcases hShCase with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    rw [hLiftX] at hXCore
    -- Extract fillWord properties (non-NaN + spec agreement)
    have hFillProps : isF16NaN fillWord = false ∧ PadFillSpec inits envOnnx nd fillWord := by
      let constValName? : Option String :=
        if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none
      cases hCvN : constValName? with
      | none =>
        unfold resolvePadFillWord at hFillRes
        rw [show (if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none) = constValName? from rfl, hCvN] at hFillRes
        cases hFillRes
        exact ⟨by decide, Or.inl ⟨hCvN, rfl⟩⟩
      | some cvName =>
        unfold resolvePadFillWord at hFillRes
        rw [show (if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none) = constValName? from rfl, hCvN] at hFillRes; dsimp only at hFillRes
        cases hCvSp : lookupOnnxInitSpec inits cvName with
        | none => rw [hCvSp] at hFillRes; cases hFillRes
        | some cvSpec =>
          rw [hCvSp] at hFillRes; dsimp only at hFillRes
          split at hFillRes
          · cases hFillRes
          · rename_i hScalarNeg
            have hScalar : (cvSpec.shape != [] && cvSpec.shape != [1]) = false :=
              Bool.eq_false_iff.mpr hScalarNeg
            split at hFillRes
            · cases hFillRes
            · rename_i hNanNeg
              have hNotNan : isF16NaN ((f16BytesToWords cvSpec.fp16Bytes).getD 0 0x0000) = false :=
                Bool.eq_false_iff.mpr hNanNeg
              cases hFillRes
              have hCvFp16 : onnxFp16InitLookup inits cvName = some cvSpec := by
                rw [onnxFp16InitLookup_eq_lookupOnnxInitSpec]; exact hCvSp
              have hCvOnnx := hInit cvName cvSpec hCvSp
              have hCanonNN : isF16NaN (canonicalZeroF16 ((f16BytesToWords cvSpec.fp16Bytes).getD 0 0x0000)) = false := by
                unfold canonicalZeroF16
                split
                · decide
                · exact hNotNan
              simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hScalar
              exact ⟨hCanonNN, Or.inr ⟨cvName, cvSpec, hCvN, hCvFp16, hCvOnnx, hScalar, hNotNan, rfl⟩⟩
    rcases hFillProps with ⟨hFillNN, hFillCase⟩
    -- Helper to discharge evalOnnxNode from the body of evalOnnxPad after validation
    have hMkEvalNd : ∀ (yOnnx : TensorVal UInt16),
        PadBodySpec xOnnx yOnnx is3D c h w pC0 pH0 pW0 pC1 pH1 pW1 fillWord →
        evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
          .ok (((nd.outputs[0]!, yOnnx) :: envOnnx), int64Inits, deqEnv) := by
      intro yOnnx hBody
      have hShOnnxCase : (is3D = false ∧ xOnnx.shape = [1, c, h, w]) ∨ (is3D = true ∧ h = 1 ∧ xOnnx.shape = [1, c, w]) := by
        rw [hXSh]; exact hShCase
      have hPadOk := evalOnnxPad_eval_ok hOpset11 hArity hPadAttrs hOutNe hNotDupOnnx hNotI64
        hXOnnx hPadsSp hPads1D hcB hhB hwB hShOnnxCase hPadsNat hUnpackPads hFillCase
        hOutBnd hAlignL hAlignR hBody
      unfold evalOnnxNode
      simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ,
        hDisjDeq, hOp, hPadOk, pure, Except.pure]
    -- Branch on all-zero fast path vs non-zero pads
    by_cases hAllZero : (pC0 == 0 && pH0 == 0 && pW0 == 0 && pC1 == 0 && pH1 == 0 && pW1 == 0) = true
    · simp only [hAllZero, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hBodyStep
      rcases hBodyStep with ⟨rfl, rfl, rfl⟩
      have hOutDims : (onnxShapeToDims? xShape).isSome = true := by
        rcases hShCase with ⟨_, rfl⟩ | ⟨_, _, rfl⟩
        · simp [onnxShapeToDims?, logicalToDims?, hcB.1, hhB.1, hwB.1]
        · simp [onnxShapeToDims?, logicalToDims?, hcB.1, hwB.1]
      have hEvalNd := hMkEvalNd xOnnx (Or.inl ⟨hAllZero, rfl⟩)
      exact (CoreMacroState.init hRel).finishExisting hRel hXLt (by rw [hLiftX]; exact hXCore)
        hXSh hOutDims hNotDupOnnx hEvalNd (fun hNN => allNonNaN_val hNN hXLu hXOnnx)
    · have hAllZeroF : (pC0 == 0 && pH0 == 0 && pW0 == 0 && pC1 == 0 && pH1 == 0 && pW1 == 0) = false :=
        Bool.eq_false_iff.mpr hAllZero
      simp only [hAllZeroF, Bool.false_eq_true, ↓reduceIte] at hBodyStep
      let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
      let cOut := c + pC0 + pC1
      let hOut := h + pH0 + pH1
      let wOut := w + pW0 + pW1
      -- Step 0: optional 3D -> 4D lift
      let stInit := CoreMacroState.init hRel
      let liftRes :=
        if is3D then
          let liftNd : IRNode CoreOp := {
            name := s!"{baseName}_x4d"
            op := .reshape #[1, c, 1, w]
            inputs := #[xVid]
            outputs := #[(nextVid, { shape := #[1, c, 1, w], dtype := .fp16 })]
          }
          (nextVid + 1, nextVid, [liftNd])
        else (nextVid, xVid, [])
      have hLiftStep :
          ∃ (x4 : TensorVal UInt16) (env0 : Env CoreQuantScalar),
            x4.shape = [1, c, h, w] ∧
            (is3D = false → x4 = xOnnx) ∧
            (is3D = true → evalReshape #[1, c, 1, w] xOnnx = some x4) ∧
            liftRes.2.1 < liftRes.1 ∧
            env0 liftRes.2.1 = some (liftFp16Tensor x4) ∧
            ((∀ idx, isF16NaN (xOnnx.data idx) = false) → ∀ idx, isF16NaN (x4.data idx) = false) ∧
            CoreMacroState nextVid mp envOnnx envCore liftRes.1 env0 liftRes.2.2 := by
        dsimp only [liftRes]
        rcases hShCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨xOnnx, envCore, hXSh, (fun _ => rfl), (fun hF => by cases hF), hXLt, hXCore, id, stInit⟩
        · simp only [↓reduceIte]
          have hProd4 : shapeProd [1, c, 1, w] = shapeProd xOnnx.shape := by
            rw [hXSh]; simp [shapeProd, Nat.one_mul, Nat.mul_one]
          obtain ⟨x4, hRsh4, hX4Sh, _, hX4NN⟩ :=
            evalReshape_of_shapeProd (by simp [hcB.1, hwB.1]) hProd4
          have hLiftNd : evalNode onnxCoreQuantSem envCore {
              name := s!"{baseName}_x4d", op := .reshape #[1, c, 1, w],
              inputs := #[xVid], outputs := #[(nextVid, { shape := #[1, c, 1, w], dtype := .fp16 })]
            } = some (Env.set envCore nextVid (liftFp16Tensor x4)) :=
            evalSingleOutputNode_sem onnxCoreQuantSem envCore _ [liftFp16Tensor xOnnx] nextVid _ x4 rfl
              (by simp [lookupAll, hXCore])
              (by simp [onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hRsh4])
              (by simpa using hX4Sh)
          refine ⟨x4, Env.set envCore nextVid (liftFp16Tensor x4), hX4Sh,
            (fun hF => by cases hF), (fun _ => hRsh4), Nat.lt_succ_self _,
            by simp [Env.set], hX4NN,
            by simpa using stInit.stepNoLut _ _ (fun _ h => by cases h) hLiftNd⟩
      obtain ⟨x4, env0, hX4Sh, hX4_4D, hX4_3D, hX4Lt, hEnv0, hX4NN, st0⟩ := hLiftStep
      -- Step 1: C-axis pad
      let resC := emitPadAxis baseName "pad_c" 1 liftRes.2.1 [1, pC0, h, w] [1, pC1, h, w]
        [1, cOut, h, w] pC0 pC1 fillWord liftRes.1
      obtain ⟨curC, envC, hCatC, hCurCSh, hCLt, hEnvC, hCurCNN, stC⟩ :=
        emitPadAxis_sim (baseName := baseName) (tag := "pad_c") (axis := 1)
          (shPre := [1, pC0, h, w]) (shPost := [1, pC1, h, w]) (shOut := [1, cOut, h, w])
          st0 hX4Lt hEnv0 hX4Sh hFillNN
          (fun hp0 => by simp [hp0, hhB.1, hwB.1])
          (fun hp1 => by simp [hp1, hhB.1, hwB.1])
          (fun hZ => by
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hZ
            have : cOut = c := by dsimp only [cOut]; omega
            rw [this])
          (fun hAny => resolveOnnxConcatGeneralShape_padAxis (Or.inl rfl) hcB.1 hhB.1 hwB.1 hAny)
      -- Step 2: H-axis pad
      let resH := emitPadAxis baseName "pad_h" 2 resC.2.1 [1, cOut, pH0, w] [1, cOut, pH1, w]
        [1, cOut, hOut, w] pH0 pH1 fillWord resC.1
      obtain ⟨curH, envH, hCatH, hCurHSh, hHLt, hEnvH, hCurHNN, stH⟩ :=
        emitPadAxis_sim (baseName := baseName) (tag := "pad_h") (axis := 2)
          (shPre := [1, cOut, pH0, w]) (shPost := [1, cOut, pH1, w]) (shOut := [1, cOut, hOut, w])
          stC hCLt hEnvC hCurCSh hFillNN
          (fun hp0 => by simp [cOut, hOutBounds.1.1, hp0, hwB.1])
          (fun hp1 => by simp [cOut, hOutBounds.1.1, hp1, hwB.1])
          (fun hZ => by
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hZ
            have : hOut = h := by dsimp only [hOut]; omega
            rw [this])
          (fun hAny => resolveOnnxConcatGeneralShape_padAxis (Or.inr (Or.inl rfl)) hOutBounds.1.1 hhB.1 hwB.1 hAny)
      -- Step 3: W-axis pad
      let resW := emitPadAxis baseName "pad_w" 3 resH.2.1 [1, cOut, hOut, pW0] [1, cOut, hOut, pW1]
        [1, cOut, hOut, wOut] pW0 pW1 fillWord resH.1
      obtain ⟨curW, envW, hCatW, hCurWSh, hWLt, hEnvW, hCurWNN, stW⟩ :=
        emitPadAxis_sim (baseName := baseName) (tag := "pad_w") (axis := 3)
          (shPre := [1, cOut, hOut, pW0]) (shPost := [1, cOut, hOut, pW1]) (shOut := [1, cOut, hOut, wOut])
          stH hHLt hEnvH hCurHSh hFillNN
          (fun hp0 => by simp [cOut, hOut, hOutBounds.1.1, hOutBounds.2.1.1, hp0])
          (fun hp1 => by simp [cOut, hOut, hOutBounds.1.1, hOutBounds.2.1.1, hp1])
          (fun hZ => by
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hZ
            have : wOut = w := by dsimp only [wOut]; omega
            rw [this])
          (fun hAny => resolveOnnxConcatGeneralShape_padAxis (Or.inr (Or.inr rfl)) hOutBounds.1.1 hOutBounds.2.1.1 hwB.1 hAny)
      -- Close 4D vs 3D
      rcases hShCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at hBodyStep
        obtain ⟨hNvEq, hMpEq, hNdsEq⟩ :
            resW.1 = nv1 ∧
            ((nd.outputs[0]!, resW.2.1, [1, cOut, hOut, wOut], false) :: mp) = mp1 ∧
            (liftRes.2.2 ++ resC.2.2 ++ resH.2.2 ++ resW.2.2) = coreNds := by
          simpa [baseName, liftRes, resC, resH, resW, cOut, hOut, wOut,
            Except.ok.injEq, Prod.mk.injEq] using hBodyStep
        subst hNvEq; subst hMpEq; subst hNdsEq
        have hLiftY : liftOnnxToCoreTensorVal curW = curW :=
          liftOnnxToCoreTensorVal_eq_self curW (by rw [hCurWSh]; rfl)
        have hOutDims : (onnxShapeToDims? [1, cOut, hOut, wOut]).isSome = true := by
          simp [onnxShapeToDims?, logicalToDims?, cOut, hOut, wOut,
            hOutBounds.1.1, hOutBounds.2.1.1, hOutBounds.2.2.1]
        have hEvalNd := hMkEvalNd curW
          (Or.inr ⟨hAllZeroF, x4, curC, curH, curW, hX4_4D rfl, hCatC, hCatH, hCatW, rfl⟩)
        have hFin := stW.finishExisting hRel hWLt (by rw [hLiftY]; exact hEnvW)
          hCurWSh hOutDims hNotDupOnnx hEvalNd
          (fun hNN => hCurWNN (hCurHNN (hCurCNN (hX4NN (allNonNaN_val hNN hXLu hXOnnx)))))
        simpa [List.append_assoc, baseName, liftRes, resC, resH, resW, cOut, hOut, wOut] using hFin
      · simp only [↓reduceIte, pure, Except.pure] at hBodyStep
        obtain ⟨hNvEq, hMpEq, hNdsEq⟩ :
            resW.1 + 1 = nv1 ∧
            ((nd.outputs[0]!, resW.1, [1, cOut, wOut], false) :: mp) = mp1 ∧
            (liftRes.2.2 ++ resC.2.2 ++ resH.2.2 ++ resW.2.2 ++ [{
              name := baseName
              op := .reshape #[1, cOut, wOut]
              inputs := #[resW.2.1]
              outputs := #[(resW.1, { shape := #[1, cOut, wOut], dtype := .fp16 })]
            }]) = coreNds := by
          simpa [baseName, liftRes, resC, resH, resW, cOut, hOut, wOut,
            Except.ok.injEq, Prod.mk.injEq] using hBodyStep
        subst hNvEq; subst hMpEq; subst hNdsEq
        -- For 3D, pH0 = 0 and pH1 = 0, so hOut = 1
        have hH01 : pH0 = 0 ∧ pH1 = 0 := by
          unfold unpackPadTuple at hUnpackPads
          simp only [↓reduceIte] at hUnpackPads
          split at hUnpackPads
          · split at hUnpackPads
            · cases hUnpackPads
            · cases hUnpackPads; exact ⟨rfl, rfl⟩
          · cases hUnpackPads
        have hHOut1 : hOut = 1 := by dsimp only [hOut]; omega
        have hProd3 : shapeProd [1, cOut, wOut] = shapeProd curW.shape := by
          rw [hCurWSh, hHOut1]; simp [shapeProd, Nat.one_mul, Nat.mul_one]
        obtain ⟨y3, hRsh3, hY3Sh, _, hY3NNImp⟩ :=
          evalReshape_of_shapeProd (by simp [cOut, wOut, hOutBounds.1.1, hOutBounds.2.2.1]) hProd3
        have hLiftY : liftOnnxToCoreTensorVal y3 = y3 :=
          liftOnnxToCoreTensorVal_eq_self y3 (by rw [hY3Sh]; rfl)
        have hOutDims : (onnxShapeToDims? [1, cOut, wOut]).isSome = true := by
          simp [onnxShapeToDims?, logicalToDims?, cOut, wOut, hOutBounds.1.1, hOutBounds.2.2.1]
        have hUnliftNd : evalNode onnxCoreQuantSem envW {
            name := baseName, op := .reshape #[1, cOut, wOut],
            inputs := #[resW.2.1],
            outputs := #[(resW.1, { shape := #[1, cOut, wOut], dtype := .fp16 })]
          } = some (Env.set envW resW.1 (liftFp16Tensor (liftOnnxToCoreTensorVal y3))) := by
          rw [hLiftY]
          exact evalSingleOutputNode_sem onnxCoreQuantSem envW _ [liftFp16Tensor curW] resW.1 _ y3 rfl
            (by simp only [lookupAll]; rw [hEnvW])
            (by simp [onnxCoreQuantSem, mkCoreSemantics, evalReshape_liftFp16Tensor _ _ _ hRsh3])
            (by simpa using hY3Sh)
        have hEvalNd := hMkEvalNd y3
          (Or.inr ⟨hAllZeroF, x4, curC, curH, curW, hX4_3D rfl, hCatC, hCatH, hCatW, hRsh3⟩)
        have hY3NN : AllNonNaN mp envOnnx → ∀ idx, isF16NaN (y3.data idx) = false := fun hNN =>
          hY3NNImp (hCurWNN (hCurHNN (hCurCNN (hX4NN (allNonNaN_val hNN hXLu hXOnnx)))))
        have hFin := stW.finishSingleNoLut hRel hY3Sh hOutDims hNotDupOnnx hEvalNd _
          (fun _ h => by cases h) hUnliftNd hY3NN
        simpa [List.append_assoc, baseName, liftRes, resC, resH, resW, cOut, hOut, wOut] using hFin

end Vane.Proofs.E2E
