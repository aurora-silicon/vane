module

import all Vane.Frontend.Lower
import Vane.Proofs.CoreToHwx.Extract
import Vane.Proofs.BackendDag.Conv
import Vane.Proofs.E2E.Surface
public import Vane.Proofs.E2E.SimHelpers.LookupConcat

public section

/-!
# ONNX → CoreIR Quantized & Palettized Weight Simulation — Core (`Vane.Proofs.E2E.SimQuant.Core`)

Disjointness / standard-and-extended op bridge into `LowerNodesQuantSimResult`
(`checkOutputsDisjointFromDeq_of_lower`, `lowerNodesQuantSim_of_step`) and CoreIR quantized
dequantize & conv helpers (`evalCoreConvQuantVal_exists_of_geom`). First submodule of
`Vane.Proofs.E2E.SimQuant`.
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

-- ============================================================================
-- 1. Disjointness & Standard/Extended Op Bridge into `LowerNodesQuantSimResult`
-- ============================================================================

theorem checkOutputsDisjointFromDeq_of_lower
    {nextVid : Nat} {deqMp : OnnxDeqLowerMap} {deqEnv : OnnxDeqWeightMap}
    {envCore : Env CoreQuantScalar} {outs : List String}
    (hDeqRel : DeqEnvRel nextVid deqMp deqEnv envCore)
    (hDisj : checkOutputsDisjointFromDeqLower deqMp outs = .ok ()) :
    checkOutputsDisjointFromDeq deqEnv outs = .ok () := by
  induction outs with
  | nil => rfl
  | cons name rest ih =>
    unfold checkOutputsDisjointFromDeqLower at hDisj
    unfold checkOutputsDisjointFromDeq
    rw [← hDeqRel.1 name]
    split at hDisj
    · cases hDisj
    · rename_i hF
      simp only [hF]
      exact ih hDisj

/-- Lift any `LowerOnnxNodeResult` (single-output or multi-output `Split`, leaving `int64Inits`
    and `deqMp` / `deqEnv` unchanged) into `LowerNodesQuantSimResult`. -/
theorem lowerNodesQuantSim_of_step
    {opset : Int} {inits : List OnnxInitSpec} {int64Inits int64Inits' : OnnxInt64InitMap}
    {quantInits : OnnxQuantInitMap} {nd : OnnxNode} {rest : List OnnxNode}
    {nextVid nv1 nextVid' : Nat} {mp mp1 mp' : OnnxLowerMap}
    {deqMp deqMp' : OnnxDeqLowerMap}
    {acc coreNds coreNodes : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {deqEnv : OnnxDeqWeightMap} {envCore : Env CoreQuantScalar}
    (hStep : LowerOnnxNodeResult opset inits quantInits int64Inits nd nextVid nv1 mp mp1 coreNds
      deqEnv envOnnx envCore)
    (hDeqRel : DeqEnvRel nextVid deqMp deqEnv envCore)
    (hInit : InitEnvMatch inits envOnnx)
    (hTail : lowerOnnxNodes opset inits int64Inits quantInits nv1 mp1 deqMp rest
      (coreNds.reverse ++ acc) = .ok (nextVid', mp', int64Inits', deqMp', coreNodes))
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
  obtain ⟨envOnnx1, envCore1, hLe, hPres, hInit1, hEvalNd, hEvalOnnx1, hRel1, hNN1⟩ := hStep
  have hDeqRel1 := hDeqRel.mono hLe hPres
  obtain ⟨envOnnx', deqEnv', envCore', restNew, hEqAcc, hEvalRest, hOnnxRest, hRel', hDeqRel', hNNRest⟩ :=
    ih int64Inits nv1 mp1 deqMp (coreNds.reverse ++ acc) envOnnx1 deqEnv envCore1
      hTail hRel1 hDeqRel1 (hInit1 hInit)
  refine ⟨envOnnx', deqEnv', envCore', coreNds ++ restNew, ?_, ?_, ?_, hRel', hDeqRel', ?_⟩
  · simpa [List.reverse_append, List.reverse_reverse, List.append_assoc] using hEqAcc
  · unfold evalOnnxNodes
    simp only [bind, Except.bind, hEvalNd]
    exact hEvalRest
  · rw [evalNodes_append, hEvalOnnx1]
    exact hOnnxRest
  · intro hNN
    obtain ⟨hCore1, hAllNN1⟩ := hNN1 hNN
    obtain ⟨hCoreRest, hAllNN'⟩ := hNNRest hAllNN1
    exact ⟨by rw [evalNodes_append, hCore1]; exact hCoreRest, hAllNN'⟩

-- ============================================================================
-- 2. CoreIR Quantized Dequantize & Conv Helpers
-- ============================================================================

private theorem deqEntryToCoreTensorVal_data
    {cout cin kh kw : Nat} {entry : OnnxDeqWeightEntry} {wDeq : TensorVal CoreQuantScalar}
    (hDeq : deqEntryToCoreTensorVal cout cin kh kw entry = some wDeq) :
    wDeq.shape = [cout, cin, kh, kw] ∧
    ∀ i : Fin (shapeProd wDeq.shape),
      wDeq.data i = Vane.Proofs.deqWeightAt cin kh kw entry.qWeights i.val := by
  unfold deqEntryToCoreTensorVal at hDeq
  dsimp only at hDeq
  cases hEv : evalCoreDeqVal entry.qSpec.format
      (quantWeightsToTensorVal cout cin kh kw entry.qWeights)
      { shape := #[cout, cin, kh, kw], dtype := .fp16 } with
  | none => rw [hEv] at hDeq; cases hDeq
  | some ys =>
    rw [hEv] at hDeq
    cases ys with
    | nil => cases hDeq
    | cons y ys' =>
      cases ys' with
      | cons _ _ => cases hDeq
      | nil =>
        cases hDeq
        unfold evalCoreDeqVal at hEv
        split at hEv
        · cases hEv
        · simp only [Option.some.injEq, List.cons.injEq, and_true] at hEv
          subst hEv
          refine ⟨rfl, fun i => ?_⟩
          dsimp only [quantWeightsToTensorVal, Vane.Proofs.deqWeightAt]
          cases entry.qWeights with
          | pal _ _ _ => rfl
          | int _ _ _ _ _ _ =>
            have hStr : cin * (kh * kw) = cin * kh * kw := (Nat.mul_assoc _ _ _).symm
            simp only [hStr]

theorem deqEntryToCoreTensorVal_of_extract
    {cout cin kh kw : Nat} {sh : List Nat} {qSpec : QuantWeightSpec} {qWeights : QuantConvWeights}
    (hPos : 0 < cout ∧ 0 < cin ∧ 0 < kh ∧ 0 < kw)
    (hExt : extractQuantConvWeights? qSpec cout cin (kh * kw) = some qWeights) :
    ∃ wDeq : TensorVal CoreQuantScalar,
      deqEntryToCoreTensorVal cout cin kh kw
        { shape := sh, qSpec := qSpec, qWeights := qWeights } = some wDeq ∧
      evalCoreDeqVal qSpec.format (quantWeightsToTensorVal cout cin kh kw qWeights)
        { shape := #[cout, cin, kh, kw], dtype := .fp16 } = some [wDeq] ∧
      wDeq.shape = [cout, cin, kh, kw] ∧
      unliftFp16Tensor? wDeq = none := by
  have hExtUnf := hExt
  unfold extractQuantConvWeights? at hExtUnf
  split at hExtUnf
  · cases hExtUnf
  · rename_i hCond1
    simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, not_or] at hCond1
    have hFmtV : qSpec.format.isValid = true := by
      cases h : qSpec.format.isValid <;> simp [h] at hCond1 ⊢
    have hIsQ : isQuantTensorOfFormat qSpec.format (quantWeightsToTensorVal cout cin kh kw qWeights) = true := by
      unfold isQuantTensorOfFormat
      rw [hFmtV, Bool.true_and, List.all_eq_true]
      intro i hi
      rw [List.mem_range] at hi
      rw [dite_eq_left hi]
      dsimp only [quantWeightsToTensorVal]
      by_cases hPal : qSpec.format.isPalette = true
      · simp only [hPal, ↓reduceIte] at hExtUnf
        split at hExtUnf
        · cases hExtUnf
          cases hf : qSpec.format with
          | pal b => unfold QuantFormat.wWidth; exact beq_self_eq_true b
          | int8 | uint8 | int4 | uint4 => rw [hf] at hPal; cases hPal
        · cases hExtUnf
      · have hPalF : qSpec.format.isPalette = false := Bool.eq_false_iff.mpr hPal
        simp only [hPalF, Bool.false_eq_true, ↓reduceIte] at hExtUnf
        split at hExtUnf
        · rename_i hInt
          split at hExtUnf
          · cases hExtUnf
            simp [hInt]
          · cases hExtUnf
        · cases hExtUnf
    have hEvalDeq :
        evalCoreDeqVal qSpec.format (quantWeightsToTensorVal cout cin kh kw qWeights)
          { shape := #[cout, cin, kh, kw], dtype := .fp16 } =
        some [{
          shape := [cout, cin, kh, kw]
          data := fun idx =>
            match (quantWeightsToTensorVal cout cin kh kw qWeights).data idx with
            | .quantPal wWidth c v => .deqPal wWidth c v
            | .quantInt wKind c zp? sc pexp fbs? => .deqInt wKind c zp? sc pexp fbs?
            | other => other
        }] := by
      unfold evalCoreDeqVal
      have hDtF : (DType.fp16 != DType.fp16) = false := rfl
      have hShF : (#[cout, cin, kh, kw].toList != (quantWeightsToTensorVal cout cin kh kw qWeights).shape) = false := by
        simp [quantWeightsToTensorVal]
      simp only [hDtF, hShF, hIsQ, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      rfl
    let wDeq : TensorVal CoreQuantScalar := {
      shape := [cout, cin, kh, kw]
      data := fun idx =>
        match (quantWeightsToTensorVal cout cin kh kw qWeights).data idx with
        | .quantPal wWidth c v => .deqPal wWidth c v
        | .quantInt wKind c zp? sc pexp fbs? => .deqInt wKind c zp? sc pexp fbs?
        | other => other
    }
    have hDeqEntry : deqEntryToCoreTensorVal cout cin kh kw
        { shape := sh, qSpec := qSpec, qWeights := qWeights } = some wDeq := by
      unfold deqEntryToCoreTensorVal
      dsimp only
      rw [hEvalDeq]
    have hUnlift : unliftFp16Tensor? wDeq = none := by
      unfold unliftFp16Tensor?
      have hProdPos : 0 < shapeProd wDeq.shape := by
        dsimp only [wDeq, shapeProd]
        exact Nat.mul_pos hPos.1 (Nat.mul_pos hPos.2.1 (Nat.mul_pos hPos.2.2.1 (Nat.mul_pos hPos.2.2.2 Nat.zero_lt_one)))
      have hNotAll : isAllFp16Tensor wDeq = false := by
        unfold isAllFp16Tensor
        rw [List.all_eq_false]
        refine ⟨0, List.mem_range.mpr hProdPos, ?_⟩
        rw [dite_eq_left hProdPos]
        dsimp only [wDeq, quantWeightsToTensorVal]
        cases qWeights <;> simp
      simp [hNotAll]
    exact ⟨wDeq, hDeqEntry, hEvalDeq, rfl, hUnlift⟩

private theorem evalNeConvQuantTensor_none_exists
    {inD outD : TensorDims} {kh kw pt pl : Nat}
    {qWeights : QuantConvWeights} {bWords? : Option (Array UInt16)}
    {tx : Tensor UInt16 inD}
    (hBiasOk : neConvQuantBiasOk qWeights outD.c bWords? = true) :
    ∃ outT : Tensor UInt16 outD,
      evalNeConvQuantTensor inD outD kh kw pt pl qWeights bWords? .none tx = some outT ∧
      ∀ ch r col, isF16NaN (outT ch r col) = false := by
  unfold evalNeConvQuantTensor
  cases qWeights with
  | pal wWidth pal codes =>
    refine ⟨_, rfl, fun ch r col => ?_⟩
    dsimp only [ConvActDesc.eval]
    exact isF16NaN_q15ToFp16 _
  | int wKind codes storedScales scalePexp zeroPoints? forcedBiasShift? =>
    cases hB : bWords? with
    | none =>
      refine ⟨_, rfl, fun ch r col => ?_⟩
      dsimp only [ConvActDesc.eval]
      exact isF16NaN_false_of_neNorm (Vane.Proofs.neNorm_evalNeConvQuantIntPixel ..)
    | some b =>
      rw [hB] at hBiasOk
      unfold neConvQuantBiasOk at hBiasOk
      simp only [Bool.and_eq_true] at hBiasOk
      cases hFold : foldQuantBiasesExact storedScales scalePexp b forcedBiasShift? with
      | error _ => rw [hFold] at hBiasOk; simp [Except.toBool] at hBiasOk
      | ok bf =>
        refine ⟨_, by dsimp only; rw [hFold], fun ch r col => ?_⟩
        dsimp only [ConvActDesc.eval]
        exact isF16NaN_false_of_neNorm (Vane.Proofs.neNorm_evalNeConvQuantIntPixel ..)

private theorem biasOfFn_eq_f16BytesToWords
    {bSpec : OnnxInitSpec} {cout : Nat} {b : TensorVal UInt16}
    (hB : b = { shape := bSpec.shape, data := fun idx => (f16BytesToWords bSpec.fp16Bytes).getD idx.val 0x0000 })
    (hSh : b.shape = [cout]) :
    Array.ofFn (n := cout) (fun i =>
      if hi : i.val < shapeProd b.shape then b.data ⟨i.val, hi⟩ else 0x0000) =
      f16BytesToWords bSpec.fp16Bytes := by
  subst hB
  have hSpecSh : bSpec.shape = [cout] := hSh
  have hWordsSz : (f16BytesToWords bSpec.fp16Bytes).size = cout := by
    have h1 := bSpec.bytesSize
    rw [hSpecSh] at h1
    simp [f16BytesToWords, shapeProd, h1]
  apply Array.ext
  · simp [hWordsSz]
  · intro i hi1 hi2
    rw [Array.size_ofFn] at hi1
    have hProd : shapeProd bSpec.shape = cout := by rw [hSpecSh]; simp [shapeProd]
    have hiB : i < shapeProd bSpec.shape := hProd.symm ▸ hi1
    simp [Array.getD, hiB, hi2]

theorem evalCoreConvQuantVal_exists_of_geom
    {kh kw pt pl : Nat} {pads : Array Nat} {outShape : List Nat}
    {inD outD : TensorDims} {x : TensorVal UInt16}
    {entry : OnnxDeqWeightEntry} {wDeq : TensorVal CoreQuantScalar}
    {b? : Option (TensorVal UInt16)} {bWords? : Option (Array UInt16)}
    (hIn : logicalToDims? x.shape = some inD)
    (hOut : logicalToDims? outShape = some outD)
    (hPair : convShapePairOk x.shape outShape kh kw 1 1 pads 1 = true)
    (hKhKw : ((kh == 1 && kw == 1) || (kh == 3 && kw == 3)) = true)
    (hGeom : checkCoreConvGeom? inD outD kh kw 1 1 pads 1 = some (pt, pl, false))
    (hPosW : 0 < outD.c ∧ 0 < inD.c ∧ 0 < kh ∧ 0 < kw)
    (hQWV : entry.qWeights.Valid outD.c inD.c (kh * kw))
    (hDeq : deqEntryToCoreTensorVal outD.c inD.c kh kw entry = some wDeq)
    (hBMatch : (b? = none ∧ bWords? = none) ∨
      ∃ (b : TensorVal UInt16) (bSpec : OnnxInitSpec),
        b? = some b ∧ bWords? = some (f16BytesToWords bSpec.fp16Bytes) ∧
        b = { shape := bSpec.shape, data := fun idx => (f16BytesToWords bSpec.fp16Bytes).getD idx.val 0x0000 } ∧
        b.shape = [outD.c])
    (hBiasOk : neConvQuantBiasOk entry.qWeights outD.c bWords? = true) :
    ∃ y : TensorVal UInt16,
      evalCoreConvQuantVal kh kw 1 1 pads 1 .none x wDeq b?
        { shape := outShape.toArray, dtype := .fp16 } = some [liftFp16Tensor y] ∧
      y.shape = outShape ∧
      ∀ idx, isF16NaN (y.data idx) = false := by
  obtain ⟨hWSh, hWData⟩ := deqEntryToCoreTensorVal_data hDeq
  have hBWordsEq :
      (b?.map fun b =>
        Array.ofFn (n := outD.c) fun i =>
          if hi : i.val < shapeProd b.shape then b.data ⟨i.val, hi⟩ else 0x0000) = bWords? := by
    rcases hBMatch with ⟨rfl, rfl⟩ | ⟨b, bSpec, rfl, rfl, hBEq, hSh⟩
    · rfl
    · simp only [Option.map_some, Option.some.injEq]
      exact biasOfFn_eq_f16BytesToWords hBEq hSh
  have hActSup : ConvActDesc.none.quantSupported entry.qWeights.isPalette = true := by
    cases entry.qWeights <;> rfl
  obtain ⟨outT, hNeEval, hOutNN⟩ :=
    evalNeConvQuantTensor_none_exists (inD := inD) (outD := outD) (kh := kh) (kw := kw)
      (pt := pt) (pl := pl) (tx := tensorValToTensorLogical inD x hIn) hBiasOk
  have hCoreOut :=
    (Vane.Proofs.evalCoreConvQuantOutTensor_eq_evalNeConvQuantTensor
      (act := .none) (tx := tensorValToTensorLogical inD x hIn)
      hPosW hQWV hWSh hWData hBiasOk hActSup).trans hNeEval
  let y : TensorVal UInt16 := tensorToTensorValLogical outShape outD hOut outT
  refine ⟨y, ?_, rfl, fun idx => hOutNN _ _ _⟩
  unfold evalCoreConvQuantVal
  have hDtF : (DType.fp16 != DType.fp16) = false := rfl
  simp only [hDtF, bne_self_eq_false, hKhKw, Bool.not_true, List.toList_toArray, hPair, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i inD' outD' actD' hIn' hOut' hAct'
    have hInEq : inD' = inD := Option.some.inj (hIn'.symm.trans hIn)
    have hOutEq : outD' = outD := Option.some.inj (hOut'.symm.trans hOut)
    have hActEq : actD' = .none := (Option.some.inj hAct').symm
    subst inD' outD' actD'
    rw [hGeom]; dsimp only
    simp only [hWSh, beq_self_eq_true, Bool.true_and]
    rcases hBMatch with ⟨rfl, rfl⟩ | ⟨b, _, rfl, _, _, hSh⟩
    · simp only [↓reduceIte]; rw [hBWordsEq, hCoreOut]; rfl
    · simp only [hSh, beq_self_eq_true, ↓reduceIte]; rw [hBWordsEq, hCoreOut]; rfl
  · rename_i hContra
    exact False.elim (hContra inD outD .none hIn hOut rfl)


end Vane.Proofs.E2E
