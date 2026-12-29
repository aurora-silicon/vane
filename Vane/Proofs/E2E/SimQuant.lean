module

public import Vane.Proofs.E2E.SimQuant.Core
public import Vane.Proofs.E2E.SimQuant.Dequantize
import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers
public import Vane.Proofs.E2E.SimHelpers.LookupConcat
import Vane.Proofs.E2E.SimHelpers

public section

/-!
# ONNX → CoreIR Quantized & Palettized Weight Simulation (`Vane.Proofs.E2E.SimQuant`)

Proves bit-exact ONNX → CoreIR simulation for:
- `lowerConvQuant_sim`: quantized/palettized 4D `Conv` (`1×1` / `3×3`, stride-1, `group = 1`,
  optional bias).
- `lowerGemmQuant_sim`: quantized/palettized static `Gemm` (`transA = 0`, `transB = 1`,
  `alpha = beta = 1`, optional bias).

Bridge/core helpers live in `SimQuant.Core` and dequantize-weight simulation in
`SimQuant.Dequantize`; `lowerNodesQuantSim_of_step`, `lowerDequantizeLinear_sim`,
`lowerCastQuantToInt64_sim`, and `lowerGatherPal_sim` are re-exported from those submodules.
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
open Vane.Spec.Machine
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 4. `lowerConvQuant_sim`
-- ============================================================================

theorem resolveQuantBias_extract
    {opName : String} {inits : List OnnxInitSpec} {nextVid cout : Nat}
    {mp : OnnxLowerMap} {optBiasName : Option String}
    {bInfo? : Option (ValueId × List Nat)} {bWords? : Option (Array UInt16)}
    {envOnnx : OnnxValEnv} {envCore : Env CoreQuantScalar}
    (hBRes : resolveQuantBias opName inits mp optBiasName = .ok (bInfo?, bWords?))
    (hRel : LowerEnvRel nextVid mp envOnnx envCore)
    (hInit : InitEnvMatch inits envOnnx)
    (hBShapeOk : ∀ bVid bSh, bInfo? = some (bVid, bSh) → bSh = [cout]) :
    ∃ tvB? : Option (TensorVal UInt16),
      ((optBiasName = none ∧ bInfo? = none ∧ tvB? = none ∧ bWords? = none) ∨
       ∃ bn bSpec bVid bSh tvB,
         optBiasName = some bn ∧
         onnxFp16InitLookup inits bn = some bSpec ∧
         bInfo? = some (bVid, bSh) ∧
         tvB? = some tvB ∧
         bWords? = some (f16BytesToWords bSpec.fp16Bytes) ∧
         onnxValEnvLookup envOnnx bn = some tvB ∧
         envCore bVid = some (liftFp16Tensor tvB) ∧
         tvB = { shape := bSpec.shape, data := fun idx => (f16BytesToWords bSpec.fp16Bytes).getD idx.val 0x0000 } ∧
         tvB.shape = bSh ∧ bSh = [cout]) ∧
      ((tvB? = none ∧ bWords? = none) ∨
       ∃ (b : TensorVal UInt16) (bSpec : OnnxInitSpec),
         tvB? = some b ∧ bWords? = some (f16BytesToWords bSpec.fp16Bytes) ∧
         b = { shape := bSpec.shape, data := fun idx => (f16BytesToWords bSpec.fp16Bytes).getD idx.val 0x0000 } ∧
         b.shape = [cout]) ∧
      ((bInfo? = none ∧ tvB? = none) ∨
       ∃ bVid bSh tvB, bInfo? = some (bVid, bSh) ∧ tvB? = some tvB ∧
         envCore bVid = some (liftFp16Tensor tvB)) := by
  unfold resolveQuantBias at hBRes
  cases hBNm : optBiasName with
  | none =>
    rw [hBNm] at hBRes; cases hBRes
    exact ⟨none, Or.inl ⟨rfl, rfl, rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
  | some bn =>
    rw [hBNm] at hBRes; dsimp only at hBRes
    cases hBSp : onnxFp16InitLookup inits bn with
    | none => simp [hBSp] at hBRes
    | some bSpec =>
      simp only [hBSp] at hBRes
      obtain ⟨⟨bVid, bSh⟩, hBC, hPure⟩ := except_bind_ok hBRes
      cases hPure
      have hLuB := lookupConstTensor_ok hBC
      obtain ⟨_, tvB, hOnnxB, hCoreB, hShB, _⟩ := hRel.2.1 bn bVid bSh true hLuB
      simp only [↓reduceIte] at hCoreB
      have hInitB := hInit bn bSpec ((onnxFp16InitLookup_eq_lookupOnnxInitSpec inits bn).symm.trans hBSp)
      have hTvBEq : tvB = { shape := bSpec.shape, data := fun idx => (f16BytesToWords bSpec.fp16Bytes).getD idx.val 0x0000 } :=
        Option.some.inj (hOnnxB.symm.trans hInitB)
      have hShC : bSh = [cout] := hBShapeOk bVid bSh rfl
      exact ⟨some tvB,
        Or.inr ⟨bn, bSpec, bVid, bSh, tvB, rfl, hBSp, rfl, rfl, rfl, hOnnxB, hCoreB, hTvBEq, hShB, hShC⟩,
        Or.inr ⟨tvB, bSpec, rfl, rfl, hTvBEq, hShB.trans hShC⟩,
        Or.inr ⟨bVid, bSh, tvB, rfl, rfl, hCoreB⟩⟩

/-- Shared single-node CoreIR `.conv` evaluation and inductive-tail closure for both
    `lowerConvQuant_sim` and `lowerGemmQuant_sim`. -/
private theorem lowerQuantConvNode_sim
    {opset : Int} {inits : List OnnxInitSpec} {int64Inits int64Inits' : OnnxInt64InitMap}
    {quantInits : OnnxQuantInitMap} {nd : OnnxNode} {rest : List OnnxNode}
    {nextVid nextVid' kh kw : Nat} {pads : Array Nat} {outShape : List Nat}
    {xVid wVid : ValueId} {bInfo? : Option (ValueId × List Nat)}
    {mp mp' : OnnxLowerMap} {deqMp deqMp' : OnnxDeqLowerMap}
    {acc coreNodes : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {deqEnv : OnnxDeqWeightMap} {envCore : Env CoreQuantScalar}
    {tvX yOnnx : TensorVal UInt16} {wDeq : TensorVal CoreQuantScalar}
    {tvB? : Option (TensorVal UInt16)} {outD : TensorDims}
    (hCoreX : envCore xVid = some (liftFp16Tensor tvX))
    (hCoreW : envCore wVid = some wDeq)
    (hUnliftW : unliftFp16Tensor? wDeq = none)
    (hBiasCore : (bInfo? = none ∧ tvB? = none) ∨
      ∃ bVid bSh tvB, bInfo? = some (bVid, bSh) ∧ tvB? = some tvB ∧
        envCore bVid = some (liftFp16Tensor tvB))
    (hEvalConv : evalCoreConvQuantVal kh kw 1 1 pads 1 .none tvX wDeq tvB?
      { shape := outShape.toArray, dtype := .fp16 } = some [liftFp16Tensor yOnnx])
    (hOutD : logicalToDims? outShape = some outD)
    (hYSh : yOnnx.shape = outShape)
    (hYNN : ∀ idx, isF16NaN (yOnnx.data idx) = false)
    (hNotDupOnnx : (onnxValEnvLookup envOnnx nd.outputs[0]!).isSome = false)
    (hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
      .ok ((nd.outputs[0]!, yOnnx) :: envOnnx, int64Inits, deqEnv))
    (hTail : lowerOnnxNodes opset inits int64Inits quantInits (nextVid + 1)
      ((nd.outputs[0]!, nextVid, outShape, false) :: mp) deqMp rest
      (([({ name := if nd.name.isEmpty then nd.outputs[0]! else nd.name
            op := .conv kh kw 1 1 pads 1 bInfo?.isSome .none
            inputs := match bInfo? with
              | none => #[xVid, wVid]
              | some (bVid, _) => #[xVid, wVid, bVid]
            outputs := #[(nextVid, { shape := outShape.toArray, dtype := .fp16 })] } : IRNode CoreOp)]).reverse ++ acc) =
      .ok (nextVid', mp', int64Inits', deqMp', coreNodes))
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
  let outName := nd.outputs[0]!
  let coreNdDef : IRNode CoreOp := {
    name := if nd.name.isEmpty then outName else nd.name
    op := .conv kh kw 1 1 pads 1 bInfo?.isSome .none
    inputs := match bInfo? with
      | none => #[xVid, wVid]
      | some (bVid, _) => #[xVid, wVid, bVid]
    outputs := #[(nextVid, { shape := outShape.toArray, dtype := .fp16 })]
  }
  have hLiftY : liftOnnxToCoreTensorVal yOnnx = yOnnx :=
    liftOnnxToCoreTensorVal_of_logicalToDims (hYSh.symm ▸ hOutD)
  have hEvalCoreNd : evalNode onnxCoreQuantSem envCore coreNdDef =
      some (Env.set envCore nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
    rw [hLiftY]
    rcases hBiasCore with ⟨rfl, rfl⟩ | ⟨bVid, bSh, tvB, rfl, rfl, hCoreB⟩
    · exact evalSingleOutputNode_sem onnxCoreQuantSem envCore coreNdDef
        [liftFp16Tensor tvX, wDeq] nextVid _ yOnnx rfl
        (by simp [coreNdDef, lookupAll, hCoreX, hCoreW])
        (by simp [coreNdDef, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
              coreFp16QuantEvalCompute, unliftFp16Tensor_liftFp16Tensor, hUnliftW, hEvalConv])
        (by simpa using hYSh)
    · exact evalSingleOutputNode_sem onnxCoreQuantSem envCore coreNdDef
        [liftFp16Tensor tvX, wDeq, liftFp16Tensor tvB] nextVid _ yOnnx rfl
        (by simp [coreNdDef, lookupAll, hCoreX, hCoreW, hCoreB])
        (by simp [coreNdDef, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
              coreFp16QuantEvalCompute, unliftFp16Tensor_liftFp16Tensor, hUnliftW, hEvalConv])
        (by simpa using hYSh)
  have hEvalOnnxStep : evalNodes onnxCoreQuantSem envCore [coreNdDef] =
      some (Env.set envCore nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
    simp [evalNodes, hEvalCoreNd]
  have hRel1 := lowerEnvRel_step_mid (envMid := envCore) (outName := outName) (yOnnx := yOnnx) false
    hRel (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ => rfl) hYSh
    (fun _ => by rw [onnxShapeToDims?_of_logicalToDims? hOutD]; rfl)
  have hDeqRel1 : DeqEnvRel (nextVid + 1) deqMp deqEnv
      (Env.set envCore nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) :=
    hDeqRel.mono (Nat.le_succ _) (fun v hv => by
      simp [Env.set, beq_false_of_ne (Nat.ne_of_lt hv)])
  obtain ⟨envOnnx', deqEnv', envCore', restNew, hEqAcc, hEvalRest, hOnnxRest, hRel', hDeqRel', hNNRest⟩ :=
    ih int64Inits (nextVid + 1) _ deqMp _ _ deqEnv _ hTail hRel1 hDeqRel1 (initEnvMatch_cons hInit hNotDupOnnx)
  refine ⟨envOnnx', deqEnv', envCore', [coreNdDef] ++ restNew, ?_, ?_, ?_, hRel', hDeqRel', ?_⟩
  · cases bInfo? <;> simpa [List.reverse_append, List.reverse_reverse, List.append_assoc, coreNdDef] using hEqAcc
  · unfold evalOnnxNodes
    simp only [bind, Except.bind, hEvalNd]
    exact hEvalRest
  · rw [evalNodes_append, hEvalOnnxStep]
    exact hOnnxRest
  · intro hNN
    obtain ⟨hCoreRest, hAllNN'⟩ := hNNRest (allNonNaN_step false hNN (fun _ => hYNN))
    refine ⟨?_, hAllNN'⟩
    rw [evalNodes_append,
      evalNodes_onnx_eq_core_of_no_lut envCore [coreNdDef]
        (fun x hx a hEq => by simp only [List.mem_singleton] at hx; subst hx; cases hEq),
      hEvalOnnxStep]
    exact hCoreRest

theorem lowerConvQuant_sim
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
    (hNot3D : ∀ wEntry, lookupDeqLowerMap deqMp nd.inputs[1]! = some wEntry → wEntry.shape.length ≠ 3)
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
  cases hWLu : lookupDeqLowerMap deqMp nd.inputs[1]! with
  | none => simp [hWLu] at hStep
  | some wEntry =>
    simp only [hWLu] at hStep
    obtain ⟨_, hWOnnx, coutE, cinE, khE, kwE, wDeq, hWShCase, hcoE, hciE, hkhE, hkwE,
      hQWV, hDeqVal, hCoreW, hUnliftW⟩ := hDeqRel.2 nd.inputs[1]! wEntry hWLu
    cases hWSh : wEntry.shape with
    | nil => rw [hWSh] at hStep; cases hStep
    | cons cout ws1 =>
      cases ws1 with
      | nil => rw [hWSh] at hStep; cases hStep
      | cons cinW ws2 =>
        cases ws2 with
        | nil => rw [hWSh] at hStep; cases hStep
        | cons kh ws3 =>
          cases ws3 with
          | nil => exact absurd (by rw [hWSh]; rfl) (hNot3D wEntry hWLu)
          | cons kw ws4 =>
            cases ws4 with
            | cons _ _ => rw [hWSh] at hStep; cases hStep
            | nil =>
              rw [hWSh] at hStep hWShCase
              have hDimsEq : coutE = cout ∧ cinE = cinW ∧ khE = kh ∧ kwE = kw := by
                rcases hWShCase with ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨hEq, _⟩
                · rcases List.cons.inj hEq with ⟨rfl, h1⟩
                  rcases List.cons.inj h1 with ⟨rfl, h2⟩
                  rcases List.cons.inj h2 with ⟨rfl, h3⟩
                  rcases List.cons.inj h3 with ⟨rfl, _⟩
                  exact ⟨rfl, rfl, rfl, rfl⟩
                · cases hEq
                · cases hEq
              rcases hDimsEq with ⟨hCEq, hCiEq, hKhEq, hKwEq⟩
              subst coutE cinE khE kwE
              obtain ⟨hKhKwNeg, hStep⟩ := except_ite_throw_ok hStep
              have hKhKw : ((kh == 1 && kw == 1) || (kh == 3 && kw == 3)) = true := by
                cases h : ((kh == 1 && kw == 1) || (kh == 3 && kw == 3)) <;> simp [h] at hKhKwNeg ⊢
              obtain ⟨⟨bInfo?, bWords?⟩, hBRes, hStep⟩ := except_bind_ok hStep
              obtain ⟨attrs, hAttrs, hStep⟩ := except_bind_ok hStep
              obtain ⟨rc, hRc, hStep⟩ := except_bind_ok hStep
              obtain ⟨hGrpNe, hStep⟩ := except_ite_throw_ok hStep
              obtain ⟨hStrNe, hStep⟩ := except_ite_throw_ok hStep
              obtain ⟨hBiasNeg, hStep⟩ := except_ite_throw_ok hStep
              cases hStep
              have hGrp1 : rc.groups = 1 := by simpa [bne_eq_false_iff_eq] using hGrpNe
              have hSy1 : rc.sy = 1 ∧ rc.sx = 1 := by
                simpa [Bool.or_eq_false_iff, bne_eq_false_iff_eq] using hStrNe
              have hBiasOk : neConvQuantBiasOk wEntry.qWeights cout bWords? = true := by
                simpa [Bool.not_eq_false'] using hBiasNeg
              have hLuX := lookupActivation_ok hXAct
              obtain ⟨_, tvX, hOnnxX, hCoreX, hShX, _⟩ := hRel.2.1 nd.inputs[0]! xVid xShape false hLuX
              simp only [Bool.false_eq_true, ↓reduceIte] at hCoreX
              obtain ⟨cin, hin, win, cout', cinW', kh', kw', _, _, _, _, pt, pl, isDw, outD,
                hXSh4D, hWShEq, _, _, _, _, hRcKh, hRcKw, _, hInD, hOutD, hOutDC, hPair, hGeom,
                _, hGrp1Imp, hBShapeOk⟩ := resolveOnnxConv_props hRc
              rcases List.cons.inj hWShEq with ⟨rfl, hW1⟩
              rcases List.cons.inj hW1 with ⟨rfl, hW2⟩
              rcases List.cons.inj hW2 with ⟨rfl, hW3⟩
              rcases List.cons.inj hW3 with ⟨rfl, _⟩
              obtain ⟨hNotDw, hCinWEq⟩ := hGrp1Imp hGrp1
              subst hNotDw; subst hCinWEq
              rw [hGrp1, hSy1.1, hSy1.2] at hPair hGeom
              have hLiftX : liftOnnxToCoreTensorVal tvX = tvX :=
                liftOnnxToCoreTensorVal_eq_self tvX (by rw [hShX, hXSh4D]; rfl)
              rw [hLiftX] at hCoreX
              obtain ⟨tvB?, hBiasRel, hBMatch, hBiasCore⟩ :=
                resolveQuantBias_extract hBRes hRel hInit (fun _ bSh h => hBShapeOk bSh (by simp [h]))
              have hBShEq : tvB?.map TensorVal.shape = bInfo?.map Prod.snd := by
                rcases hBiasRel with ⟨_, rfl, rfl, _⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl, _, _, _, _, hSh, _⟩
                · rfl
                · simp [hSh]
              obtain ⟨yOnnx, hEvalConv, hYSh, hYNN⟩ :=
                evalCoreConvQuantVal_exists_of_geom
                  (hShX.symm ▸ hInD) hOutD (hShX.symm ▸ hPair) hKhKw hGeom
                  ⟨hOutDC.symm ▸ hcoE, hciE, hkhE, hkwE⟩ (hOutDC.symm ▸ hQWV) (hOutDC.symm ▸ hDeqVal)
                  (hOutDC.symm ▸ hBMatch) (hOutDC.symm ▸ hBiasOk)
              let outName := nd.outputs[0]!
              have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
                rw [← hRel.1 outName]; exact hNotDupMp
              have hNotDupDeq : (onnxDeqWeightLookup deqEnv outName).isSome = false := by
                rw [← hDeqRel.1 outName]; exact hNotDupDeqMp
              have hDisjDeq := checkOutputsDisjointFromDeq_of_lower hDeqRel hDisjD
              have hIsQuantOnnx : (nd.inputs.size >= 2 && (onnxDeqWeightLookup deqEnv nd.inputs[1]!).isSome) = true := by
                rw [← hDeqRel.1]; exact hIsQuantW
              have hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
                  .ok ((outName, yOnnx) :: envOnnx, int64Inits, deqEnv) := by
                have hRcO : resolveOnnxConv attrs tvX.shape [cout, cinW, kh, kw] (tvB?.map TensorVal.shape) = .ok rc := by
                  rw [hShX, hBShEq]; exact hRc
                have hDeqVal' : deqEntryToCoreTensorVal cout cinW kh kw
                    { shape := [cout, cinW, kh, kw], qSpec := wEntry.qSpec, qWeights := wEntry.qWeights } = some wDeq := by
                  rw [← hWSh]; exact hDeqVal
                have hInGe1 : nd.inputs.size >= 1 := by
                  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hArity
                  rcases hArity.1 with h2 | h3 <;> omega
                have hNot3DX : (tvX.shape.length == 3) = false := by
                  rw [hShX, hXSh4D]; rfl
                unfold evalOnnxNode
                simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ,
                  hDisjDeq, hOp, hInGe1, hOnnxX, hNot3DX, hIsQuantOnnx]
                unfold evalOnnxConvQuant
                simp only [hArity, outName, hOutNe, hNotDupOnnx, hNotDupDeq, Bool.or_self,
                  Bool.false_eq_true, ↓reduceIte, hOnnxX, hWOnnx, hWSh, hKhKw, Bool.not_true,
                  bind, Except.bind, pure, Except.pure]
                rcases hBiasRel with ⟨hBN, _, rfl, rfl⟩ | ⟨bn, bSpec, _, _, tvB, hBN, hBSp, _, rfl, rfl, hOnnxB, _, _, _, _⟩
                · dsimp only [optionalInputName] at hBN
                  rw [hBN]; dsimp only
                  simp only [hAttrs, hRcO, hGrp1, hSy1.1, hSy1.2, bne_self_eq_false, Bool.or_self,
                    Bool.false_eq_true, ↓reduceIte, hBiasOk, Bool.not_true, hDeqVal', hRcKh, hRcKw,
                    hEvalConv, unliftFp16Tensor_liftFp16Tensor]
                · dsimp only [optionalInputName] at hBN
                  rw [hBN]; dsimp only; rw [hBSp]; dsimp only; rw [hOnnxB]; dsimp only
                  simp only [hAttrs, hRcO, hGrp1, hSy1.1, hSy1.2, bne_self_eq_false, Bool.or_self,
                    Bool.false_eq_true, ↓reduceIte, hBiasOk, Bool.not_true, hDeqVal', hRcKh, hRcKw,
                    hEvalConv, unliftFp16Tensor_liftFp16Tensor]
              exact lowerQuantConvNode_sim hCoreX hCoreW hUnliftW hBiasCore
                (hRcKh.symm ▸ hRcKw.symm ▸ hEvalConv) hOutD hYSh hYNN hNotDupOnnx hEvalNd
                (by cases bInfo? <;> exact hTail) hRel hDeqRel hInit ih

-- ============================================================================
-- 5. `lowerGemmQuant_sim`
-- ============================================================================

theorem lowerGemmQuant_sim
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
    (hOp : nd.opType = "Gemm")
    (hIsQuantW : (nd.inputs.size >= 2 && (lookupDeqLowerMap deqMp nd.inputs[1]!).isSome) = true)
    (hStep : lowerGemmQuant inits nextVid mp deqMp nd = .ok (nv1, mp1, coreNds))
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
  unfold lowerGemmQuant at hStep
  obtain ⟨hArity, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨⟨⟩, hGemmAttrs, hStep⟩ := except_bind_ok hStep
  obtain ⟨⟨⟩, hFresh, hStep⟩ := except_bind_ok hStep
  obtain ⟨hOutNe, hNotDupMp⟩ := checkOutFresh_ok hFresh
  obtain ⟨hNotDupDeqMp, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨⟨aVid, aShape⟩, hAAct, hStep⟩ := except_bind_ok hStep
  cases hWLu : lookupDeqLowerMap deqMp nd.inputs[1]! with
  | none => simp [hWLu] at hStep
  | some wEntry =>
    simp only [hWLu] at hStep
    obtain ⟨_, hWOnnx, coutE, cinE, khE, kwE, wDeq, hWShCase, hcoE, hciE, hkhE, hkwE,
      hQWV, hDeqVal, hCoreW, hUnliftW⟩ := hDeqRel.2 nd.inputs[1]! wEntry hWLu
    obtain ⟨⟨cInfo?, cWords?⟩, hCRes, hStep⟩ := except_bind_ok hStep
    obtain ⟨cin, hAShOk, hStep⟩ := except_bind_ok hStep
    obtain ⟨⟨cout, cinB⟩, hWShOk, hStep⟩ := except_bind_ok hStep
    obtain ⟨hCinNe, hStep⟩ := except_ite_throw_ok hStep
    obtain ⟨hDimsBounds, hStep⟩ := except_ite_throw_ok hStep
    obtain ⟨⟨⟩, hBiasShOk, hStep⟩ := except_bind_ok hStep
    obtain ⟨hBiasNeg, hStep⟩ := except_ite_throw_ok hStep
    cases hStep
    have hASh : aShape = [1, cin] := expectShape1C_ok hAShOk
    have hWSh : wEntry.shape = [cout, cinB] := expectShape2D_ok hWShOk
    have hCinEq : cinB = cin := by simpa [bne_eq_false_iff_eq] using hCinNe
    subst cinB
    have hDimsEq : coutE = cout ∧ cinE = cin ∧ khE = 1 ∧ kwE = 1 := by
      rw [hWSh] at hWShCase
      rcases hWShCase with ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨hEq, rfl, rfl⟩
      · cases hEq
      · cases hEq
      · rcases List.cons.inj hEq with ⟨rfl, h1⟩
        rcases List.cons.inj h1 with ⟨rfl, _⟩
        exact ⟨rfl, rfl, rfl, rfl⟩
    rcases hDimsEq with ⟨hCEq, hCiEq, hKhEq, hKwEq⟩
    subst coutE cinE khE kwE
    have hBiasOk : neConvQuantBiasOk wEntry.qWeights cout cWords? = true := by
      simpa [Bool.not_eq_false'] using hBiasNeg
    have hLuA := lookupActivation_ok hAAct
    obtain ⟨_, tvA, hOnnxA, hCoreA, hShA, _⟩ := hRel.2.1 nd.inputs[0]! aVid aShape false hLuA
    simp only [Bool.false_eq_true, ↓reduceIte] at hCoreA
    have hLiftA : liftOnnxToCoreTensorVal tvA = tvA :=
      liftOnnxToCoreTensorVal_eq_self tvA (by rw [hShA, hASh]; simp [onnxShapeToCoreShape])
    rw [hLiftA] at hCoreA
    obtain ⟨tvC?, hBiasRel, hBMatch, hBiasCore⟩ :=
      resolveQuantBias_extract hCRes hRel hInit (fun cVid cSh h => checkGemmBiasShape_ok hBiasShOk (cVid, cSh) h)
    let inD : TensorDims := { c := cin, h := 1, w := 1 }
    let outD : TensorDims := { c := cout, h := 1, w := 1 }
    have hInD : logicalToDims? tvA.shape = some inD := by
      rw [hShA, hASh]; unfold logicalToDims?; simp [hciE, inD]
    have hOutD : logicalToDims? [1, cout] = some outD := by
      unfold logicalToDims?; simp [hcoE, outD]
    have hPair : convShapePairOk tvA.shape [1, cout] 1 1 1 1 #[0, 0, 0, 0] 1 = true := by
      rw [hShA, hASh]; rfl
    have hGeom : checkCoreConvGeom? inD outD 1 1 1 1 #[0, 0, 0, 0] 1 = some (0, 0, false) := by
      unfold checkCoreConvGeom?; simp [inD, outD]
    obtain ⟨yOnnx, hEvalConv, hYSh, hYNN⟩ :=
      evalCoreConvQuantVal_exists_of_geom hInD hOutD hPair (by decide) hGeom
        ⟨hcoE, hciE, Nat.zero_lt_one, Nat.zero_lt_one⟩ hQWV hDeqVal hBMatch hBiasOk
    let outName := nd.outputs[0]!
    have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
      rw [← hRel.1 outName]; exact hNotDupMp
    have hNotDupDeq : (onnxDeqWeightLookup deqEnv outName).isSome = false := by
      rw [← hDeqRel.1 outName]; exact hNotDupDeqMp
    have hDisjDeq := checkOutputsDisjointFromDeq_of_lower hDeqRel hDisjD
    have hIsQuantOnnx : (nd.inputs.size >= 2 && (onnxDeqWeightLookup deqEnv nd.inputs[1]!).isSome) = true := by
      rw [← hDeqRel.1]; exact hIsQuantW
    have hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
        .ok ((outName, yOnnx) :: envOnnx, int64Inits, deqEnv) := by
      unfold evalOnnxNode
      simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ,
        hDisjDeq, hOp, hIsQuantOnnx]
      have hDeqVal' : deqEntryToCoreTensorVal cout cin 1 1
          { shape := [cout, cin], qSpec := wEntry.qSpec, qWeights := wEntry.qWeights } = some wDeq := by
        rw [← hWSh]; exact hDeqVal
      unfold evalOnnxGemmQuant
      simp only [hArity, hGemmAttrs, outName, hOutNe, hNotDupOnnx, hNotDupDeq, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte, hOnnxA, hWOnnx, bind, Except.bind, pure, Except.pure]
      rcases hBiasRel with ⟨hCN, _, rfl, rfl⟩ | ⟨cn, cSpec, _, _, tvC, hCN, hCSp, _, rfl, rfl, hOnnxC, _, _, hShC, hCC⟩
      · dsimp only [optionalInputName] at hCN
        rw [hCN]; dsimp only
        simp only [hShA, hASh, hWSh, bne_self_eq_false, hDimsBounds, Bool.false_eq_true, ↓reduceIte,
          hBiasOk, Bool.not_true, hDeqVal', hEvalConv, unliftFp16Tensor_liftFp16Tensor]
      · dsimp only [optionalInputName] at hCN
        rw [hCN]; dsimp only; rw [hCSp]; dsimp only; rw [hOnnxC]; dsimp only
        have hCShNe : (tvC.shape != [cout]) = false := by rw [hShC, hCC]; simp
        simp only [hShA, hASh, hWSh, bne_self_eq_false, hDimsBounds, hCShNe, Bool.false_eq_true, ↓reduceIte,
          hBiasOk, Bool.not_true, hDeqVal', hEvalConv, unliftFp16Tensor_liftFp16Tensor]
    exact lowerQuantConvNode_sim hCoreA hCoreW hUnliftW hBiasCore hEvalConv hOutD hYSh hYNN
      hNotDupOnnx hEvalNd (by cases cInfo? <;> exact hTail) hRel hDeqRel hInit ih


end Vane.Proofs.E2E
