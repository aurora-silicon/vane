module

public import Vane.Proofs.E2E.SimHelpers
import all Vane.Frontend.Lower
import Vane.Proofs.CoreToHwx.Extract
import Vane.Proofs.BackendDag.Conv
import Vane.Proofs.E2E.Surface
import Vane.Proofs.ProofHelpers

public section

/-!
# ONNX → CoreIR Quantized & Palettized Weight Simulation (`Vane.Proofs.E2E.SimQuant`)

Proves bit-exact ONNX → CoreIR simulation for:
- `lowerNodesQuantSim_of_extStep`: lifts any standard/extended FP16 op `LowerExtNodeResult`
  into `LowerNodesQuantSimResult` while preserving `int64Inits` and `DeqEnvRel`.
- `lowerCastQuantToInt64_sim`: static `Cast` (`UINT8`/`UINT4` → `INT64`, 0 CoreIR nodes).
- `lowerGatherPal_sim`: static palettized `Gather` (`pal1`–`pal8`) into
  `CoreOp.const (.quant qSpec)` → `CoreOp.dequantize (.pal wBits)` via shared
  `lowerDeqWeightStep_sim`.
- `lowerDequantizeLinear_sim`: static `DequantizeLinear` (`UINT8`/`INT8`/`UINT4`/`INT4`) into
  `CoreOp.const (.quant qSpec)` → `CoreOp.dequantize fmt` via shared `lowerDeqWeightStep_sim`.
- `lowerConvQuant_sim`: quantized/palettized 4D `Conv` (`1×1` / `3×3`, stride-1, `group = 1`,
  optional bias).
- `lowerGemmQuant_sim`: quantized/palettized static `Gemm` (`transA = 0`, `transB = 1`,
  `alpha = beta = 1`, optional bias).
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

theorem lowerNodesQuantSim_of_extStep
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
    (hNotDeq : nd.opType ≠ "DequantizeLinear")
    (hNotQuantCG : (nd.opType = "Conv" ∨ nd.opType = "Gemm") →
      (nd.inputs.size >= 2 && (lookupDeqLowerMap deqMp nd.inputs[1]!).isSome) = false)
    (hStep : LowerExtNodeResult opset int64Inits nd nextVid nv1 mp mp1 coreNds envOnnx envCore)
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
  obtain ⟨outName, yOnnx, envCore1, hLe, hPres, hNotDup, hEvalExt, hEvalOnnx1, hRel1, hNN1⟩ := hStep
  have hDisjDeq := checkOutputsDisjointFromDeq_of_lower hDeqRel hDisjD
  have hEvalQuantNd : evalOnnxNodeQuant opset inits int64Inits quantInits envOnnx deqEnv nd =
      .ok ((outName, yOnnx) :: envOnnx, deqEnv) := by
    unfold evalOnnxNodeQuant
    simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ, hDisjDeq]
    split
    · rename_i hOp; exact absurd hOp hNotDeq
    · rename_i hOp
      have hNoQ := hNotQuantCG (Or.inl hOp)
      rw [hDeqRel.1] at hNoQ
      simp only [hNoQ, Bool.false_eq_true, ↓reduceIte, hEvalExt, pure, Except.pure]
    · rename_i hOp
      have hNoQ := hNotQuantCG (Or.inr hOp)
      rw [hDeqRel.1] at hNoQ
      simp only [hNoQ, Bool.false_eq_true, ↓reduceIte, hEvalExt, pure, Except.pure]
    · simp only [hEvalExt, pure, Except.pure]
  have hEvalPalNd := evalOnnxNodeQuant_imp_quantPal hEvalQuantNd
  have hDeqRel1 := hDeqRel.mono hLe hPres
  obtain ⟨envOnnx', deqEnv', envCore', restNew, hEqAcc, hEvalRest, hOnnxRest, hRel', hDeqRel', hNNRest⟩ :=
    ih int64Inits nv1 mp1 deqMp (coreNds.reverse ++ acc) ((outName, yOnnx) :: envOnnx) deqEnv envCore1
      hTail hRel1 hDeqRel1 (initEnvMatch_cons hInit hNotDup)
  refine ⟨envOnnx', deqEnv', envCore', coreNds ++ restNew, ?_, ?_, ?_, hRel', hDeqRel', ?_⟩
  · simpa [List.reverse_append, List.reverse_reverse, List.append_assoc] using hEqAcc
  · unfold evalOnnxNodesQuantPal
    simp only [bind, Except.bind, hEvalPalNd]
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

private theorem deqEntryToCoreTensorVal_of_extract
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

private theorem onnxFp16InitLookup_eq_lookupOnnxInitSpec (inits : List OnnxInitSpec) (name : String) :
    onnxFp16InitLookup inits name = lookupOnnxInitSpec inits name := by
  induction inits with
  | nil => rfl
  | cons sp rest ih =>
    unfold onnxFp16InitLookup lookupOnnxInitSpec
    split <;> simp [ih]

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

private theorem evalCoreConvQuantVal_exists_of_geom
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

private theorem resolveOnnxConv_quant_props
    {attrs : OnnxConvAttrs} {xShape : List Nat} {cout cinW kh kw : Nat}
    {bShape? : Option (List Nat)} {rc : ResolvedOnnxConv}
    (hRes : resolveOnnxConv attrs xShape [cout, cinW, kh, kw] bShape? = .ok rc)
    (hGrp1 : rc.groups = 1) (hSy1 : rc.sy = 1) (hSx1 : rc.sx = 1) :
    ∃ (hin win pt pl : Nat) (outD : TensorDims),
      xShape = [1, cinW, hin, win] ∧
      0 < cinW ∧ 0 < hin ∧ 0 < win ∧ 0 < cout ∧
      rc.kh = kh ∧ rc.kw = kw ∧
      logicalToDims? xShape = some { c := cinW, h := hin, w := win } ∧
      logicalToDims? rc.outShape = some outD ∧
      outD.c = cout ∧
      convShapePairOk xShape rc.outShape kh kw 1 1 rc.pads 1 = true ∧
      checkCoreConvGeom? { c := cinW, h := hin, w := win } outD kh kw 1 1 rc.pads 1 =
        some (pt, pl, false) ∧
      (∀ bSh, bShape? = some bSh → bSh = [cout]) := by
  unfold resolveOnnxConv at hRes
  cases hX : xShape with
  | nil => rw [hX] at hRes; cases hRes
  | cons x0 xs1 =>
    cases x0 with
    | zero => rw [hX] at hRes; cases hRes
    | succ x0' =>
      cases x0' with
      | succ _ => rw [hX] at hRes; cases hRes
      | zero =>
        cases xs1 with
        | nil => rw [hX] at hRes; cases hRes
        | cons cin xs2 =>
          cases xs2 with
          | nil => rw [hX] at hRes; cases hRes
          | cons hin xs3 =>
            cases xs3 with
            | nil => rw [hX] at hRes; cases hRes
            | cons win xs4 =>
              cases xs4 with
              | cons _ _ => rw [hX] at hRes; cases hRes
              | nil =>
                rw [hX] at hRes; dsimp only at hRes
                obtain ⟨_, h1⟩ := except_ite_throw_ok hRes
                have hAfterKS :
                    (do
                      let groups := attrs.group?.getD 1
                      if groups == 0 || cin % groups != 0 || cout % groups != 0 || cinW != cin / groups then
                        throw s!"Conv: invalid channel/group geometry cin={cin} cout={cout} cinW={cinW} group={groups}"
                      if let some bSh := bShape? then
                        if bSh != [cout] then
                          throw s!"Conv: bias shape {bSh} != expected [{cout}]"
                      let (sy, sx) := attrs.strides?.getD (1, 1)
                      let (pt, pl, pb, pr) ←
                        if attrs.autoPad == "NOTSET" then
                          pure (attrs.pads?.getD (0, 0, 0, 0))
                        else if attrs.pads?.isSome then
                          throw s!"Conv: cannot specify both auto_pad='{attrs.autoPad}' and explicit pads"
                        else if attrs.autoPad == "VALID" then
                          pure (0, 0, 0, 0)
                        else
                          let oh := (hin + sy - 1) / sy
                          let ow := (win + sx - 1) / sx
                          let padH := ((oh - 1) * sy + kh) - hin
                          let padW := ((ow - 1) * sx + kw) - win
                          if attrs.autoPad == "SAME_UPPER" then
                            let pt := padH / 2
                            let pl := padW / 2
                            pure (pt, pl, padH - pt, padW - pl)
                          else
                            let pb := padH / 2
                            let pr := padW / 2
                            pure (padH - pb, padW - pr, pb, pr)
                      if hin + pt + pb < kh || win + pl + pr < kw then
                        throw s!"Conv: padded input ({hin}+{pt}+{pb}, {win}+{pl}+{pr}) smaller than kernel ({kh}, {kw})"
                      let hout := (hin + pt + pb - kh) / sy + 1
                      let wout := (win + pl + pr - kw) / sx + 1
                      let outSh := [1, cout, hout, wout]
                      let pads := #[pt, pl, pb, pr]
                      let some inD := logicalToDims? [1, cin, hin, win]
                        | throw s!"Conv: unsupported input shape {[1, cin, hin, win]}"
                      let some outD := logicalToDims? outSh
                        | throw s!"Conv: unsupported output shape {outSh}"
                      let some (_, _, isDw) := checkCoreConvGeom? inD outD kh kw sy sx pads groups
                        | throw s!"Conv: unsupported ANE NE conv geometry in={[1, cin, hin, win]} out={outSh} k=({kh},{kw}) s=({sy},{sx}) pads={pads.toList} group={groups}"
                      let expectedCinW := if isDw then 1 else cin
                      if cinW != expectedCinW then
                        throw s!"Conv: weight input channels {cinW} != expected {expectedCinW} (isDw={isDw})"
                      pure ({ kh := kh, kw := kw, sy := sy, sx := sx, pads := pads, groups := groups, outShape := outSh } : ResolvedOnnxConv) :
                      Except String ResolvedOnnxConv) =
                    Except.ok rc := by
                  cases hKS : attrs.kernelShape? with
                  | none => rw [hKS] at h1; exact h1
                  | some ks =>
                    rcases ks with ⟨khA, kwA⟩
                    rw [hKS] at h1; dsimp only at h1
                    exact (except_ite_throw_ok h1).2
                obtain ⟨hGrpBad, h3⟩ := except_ite_throw_ok hAfterKS
                have hAfterBias :
                    (∀ bSh, bShape? = some bSh → bSh = [cout]) ∧
                    (do
                      let groups := attrs.group?.getD 1
                      let (sy, sx) := attrs.strides?.getD (1, 1)
                      let (pt, pl, pb, pr) ←
                        if attrs.autoPad == "NOTSET" then
                          pure (attrs.pads?.getD (0, 0, 0, 0))
                        else if attrs.pads?.isSome then
                          throw s!"Conv: cannot specify both auto_pad='{attrs.autoPad}' and explicit pads"
                        else if attrs.autoPad == "VALID" then
                          pure (0, 0, 0, 0)
                        else
                          let oh := (hin + sy - 1) / sy
                          let ow := (win + sx - 1) / sx
                          let padH := ((oh - 1) * sy + kh) - hin
                          let padW := ((ow - 1) * sx + kw) - win
                          if attrs.autoPad == "SAME_UPPER" then
                            let pt := padH / 2
                            let pl := padW / 2
                            pure (pt, pl, padH - pt, padW - pl)
                          else
                            let pb := padH / 2
                            let pr := padW / 2
                            pure (padH - pb, padW - pr, pb, pr)
                      if hin + pt + pb < kh || win + pl + pr < kw then
                        throw s!"Conv: padded input ({hin}+{pt}+{pb}, {win}+{pl}+{pr}) smaller than kernel ({kh}, {kw})"
                      let hout := (hin + pt + pb - kh) / sy + 1
                      let wout := (win + pl + pr - kw) / sx + 1
                      let outSh := [1, cout, hout, wout]
                      let pads := #[pt, pl, pb, pr]
                      let some inD := logicalToDims? [1, cin, hin, win]
                        | throw s!"Conv: unsupported input shape {[1, cin, hin, win]}"
                      let some outD := logicalToDims? outSh
                        | throw s!"Conv: unsupported output shape {outSh}"
                      let some (_, _, isDw) := checkCoreConvGeom? inD outD kh kw sy sx pads groups
                        | throw s!"Conv: unsupported ANE NE conv geometry in={[1, cin, hin, win]} out={outSh} k=({kh},{kw}) s=({sy},{sx}) pads={pads.toList} group={groups}"
                      let expectedCinW := if isDw then 1 else cin
                      if cinW != expectedCinW then
                        throw s!"Conv: weight input channels {cinW} != expected {expectedCinW} (isDw={isDw})"
                      pure ({ kh := kh, kw := kw, sy := sy, sx := sx, pads := pads, groups := groups, outShape := outSh } : ResolvedOnnxConv) :
                      Except String ResolvedOnnxConv) =
                    Except.ok rc := by
                  cases bShape? with
                  | none => exact ⟨(fun _ h => by cases h), by simpa using h3⟩
                  | some bSh =>
                    obtain ⟨hBNe, h3'⟩ := except_ite_throw_ok h3
                    exact ⟨(fun bSh' hEq => by cases hEq; simpa [bne_eq_false_iff_eq] using hBNe), h3'⟩
                have hPads :
                    ∃ pt pl pb pr : Nat,
                      (do
                        let groups := attrs.group?.getD 1
                        let (sy, sx) := attrs.strides?.getD (1, 1)
                        if hin + pt + pb < kh || win + pl + pr < kw then
                          throw s!"Conv: padded input ({hin}+{pt}+{pb}, {win}+{pl}+{pr}) smaller than kernel ({kh}, {kw})"
                        let hout := (hin + pt + pb - kh) / sy + 1
                        let wout := (win + pl + pr - kw) / sx + 1
                        let outSh := [1, cout, hout, wout]
                        let pads := #[pt, pl, pb, pr]
                        let some inD := logicalToDims? [1, cin, hin, win]
                          | throw s!"Conv: unsupported input shape {[1, cin, hin, win]}"
                        let some outD := logicalToDims? outSh
                          | throw s!"Conv: unsupported output shape {outSh}"
                        let some (_, _, isDw) := checkCoreConvGeom? inD outD kh kw sy sx pads groups
                          | throw s!"Conv: unsupported ANE NE conv geometry in={[1, cin, hin, win]} out={outSh} k=({kh},{kw}) s=({sy},{sx}) pads={pads.toList} group={groups}"
                        let expectedCinW := if isDw then 1 else cin
                        if cinW != expectedCinW then
                          throw s!"Conv: weight input channels {cinW} != expected {expectedCinW} (isDw={isDw})"
                        pure ({ kh := kh, kw := kw, sy := sy, sx := sx, pads := pads, groups := groups, outShape := outSh } : ResolvedOnnxConv) :
                        Except String ResolvedOnnxConv) =
                      Except.ok rc := by
                  have hP := hAfterBias.2
                  by_cases hNS : (attrs.autoPad == "NOTSET") = true
                  · simp only [hNS, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hP
                    exact ⟨_, _, _, _, hP⟩
                  · have hNSF : (attrs.autoPad == "NOTSET") = false := Bool.eq_false_iff.mpr hNS
                    simp only [hNSF, Bool.false_eq_true, ↓reduceIte] at hP
                    by_cases hPS : attrs.pads?.isSome = true
                    · simp [hPS, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hP
                    · have hPSF : attrs.pads?.isSome = false := Bool.eq_false_iff.mpr hPS
                      simp only [hPSF, Bool.false_eq_true, ↓reduceIte] at hP
                      by_cases hVal : (attrs.autoPad == "VALID") = true
                      · simp only [hVal, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hP
                        exact ⟨0, 0, 0, 0, hP⟩
                      · have hValF : (attrs.autoPad == "VALID") = false := Bool.eq_false_iff.mpr hVal
                        simp only [hValF, Bool.false_eq_true, ↓reduceIte] at hP
                        by_cases hSU : (attrs.autoPad == "SAME_UPPER") = true
                        · simp only [hSU, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hP
                          exact ⟨_, _, _, _, hP⟩
                        · have hSUF : (attrs.autoPad == "SAME_UPPER") = false := Bool.eq_false_iff.mpr hSU
                          simp only [hSUF, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hP
                          exact ⟨_, _, _, _, hP⟩
                obtain ⟨pt, pl, pb, pr, h5⟩ := hPads
                rcases hSt : attrs.strides?.getD (1, 1) with ⟨sy, sx⟩
                rw [hSt] at h5; dsimp only at h5
                obtain ⟨_, h6⟩ := except_ite_throw_ok h5
                cases hInD : logicalToDims? [1, cin, hin, win] with
                | none => rw [hInD] at h6; cases h6
                | some inD =>
                  rw [hInD] at h6; dsimp only at h6
                  cases hOutD : logicalToDims? [1, cout, (hin + pt + pb - kh) / sy + 1,
                      (win + pl + pr - kw) / sx + 1] with
                  | none => rw [hOutD] at h6; cases h6
                  | some outD =>
                    rw [hOutD] at h6; dsimp only at h6
                    cases hGeom : checkCoreConvGeom? inD outD kh kw sy sx
                        #[pt, pl, pb, pr] (attrs.group?.getD 1) with
                    | none => rw [hGeom] at h6; cases h6
                    | some cg =>
                      rcases cg with ⟨pt', pl', isDw⟩
                      rw [hGeom] at h6; dsimp only at h6
                      obtain ⟨_, hPure⟩ := except_ite_throw_ok h6
                      cases hPure
                      dsimp only at hGrp1 hSy1 hSx1
                      have hCinW : cinW = cin := by
                        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, hGrp1, Nat.div_one] at hGrpBad
                        exact hGrpBad.2
                      subst hCinW
                      have hInDEq : inD = { c := cinW, h := hin, w := win } := by
                        simp only [logicalToDims?] at hInD
                        split at hInD
                        · exact (Option.some.inj hInD).symm
                        · cases hInD
                      subst hInDEq
                      have hInPos := logicalToDims_pos hInD
                      have hOutDC : outD.c = cout := by
                        simp only [logicalToDims?] at hOutD
                        split at hOutD
                        · rw [← Option.some.inj hOutD]
                        · cases hOutD
                      have hOutPos : 0 < cout := hOutDC ▸ (logicalToDims_pos hOutD).1
                      rw [hGrp1, hSy1, hSx1] at hGeom
                      have hNotDw : isDw = false := by
                        have hG := hGeom
                        unfold checkCoreConvGeom? at hG
                        have hL : (#[pt, pl, pb, pr] : Array Nat).toList = [pt, pl, pb, pr] := rfl
                        rw [hL] at hG; dsimp only at hG
                        split at hG <;> split at hG
                        · simp only [Option.some.injEq, Prod.mk.injEq] at hG
                          rw [← hG.2.2]
                          by_cases hc : cinW > 1
                          · have hNe : (1 == cinW) = false := beq_false_of_ne (by omega)
                            simp [hNe]
                          · have hF : decide (cinW > 1) = false := decide_eq_false hc
                            simp [hF]
                        · cases hG
                        · simp only [Option.some.injEq, Prod.mk.injEq] at hG
                          rw [← hG.2.2]
                          by_cases hc : cinW > 1
                          · have hNe : (1 == cinW) = false := beq_false_of_ne (by omega)
                            simp [hNe]
                          · have hF : decide (cinW > 1) = false := decide_eq_false hc
                            simp [hF]
                        · cases hG
                      subst hNotDw
                      exact ⟨hin, win, pt', pl', outD, rfl, hInPos.1, hInPos.2.1, hInPos.2.2, hOutPos,
                        rfl, rfl, rfl, hOutD, hOutDC, rfl, hGeom, hAfterBias.1⟩

-- ============================================================================
-- 3. Shared 2-Node Dequantized Weight Step + `lowerDequantizeLinear_sim`
--    + `lowerCastQuantToInt64_sim` + `lowerGatherPal_sim`
-- ============================================================================

/-- Shared CoreIR evaluation & `DeqEnvRel` extension proof for both `DequantizeLinear` and
    palettized `Gather`, which emit the exact same 2-node `emitDeqWeightNodes` sequence
    (`const (.quant qSpec)` → `dequantize qSpec.format`). -/
private theorem lowerDeqWeightStep_sim
    {opset : Int} {inits : List OnnxInitSpec} {int64Inits int64Inits' : OnnxInt64InitMap}
    {quantInits : OnnxQuantInitMap} {nd : OnnxNode} {rest : List OnnxNode}
    {nextVid nextVid' cout cin kh kw : Nat}
    {mp mp' : OnnxLowerMap} {deqMp deqMp' : OnnxDeqLowerMap}
    {acc coreNodes : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {deqEnv : OnnxDeqWeightMap} {envCore : Env CoreQuantScalar}
    {baseName outName : String} {wShape : List Nat}
    {qSpec : QuantWeightSpec} {qWeights : QuantConvWeights}
    (hShShape :
      (wShape = [cout, cin, kh, kw] ∧ ((kh = 1 ∧ kw = 1) ∨ (kh = 3 ∧ kw = 3))) ∨
      (wShape = [cout, cin] ∧ kh = 1 ∧ kw = 1))
    (hPos : 0 < cout ∧ 0 < cin ∧ 0 < kh ∧ 0 < kw)
    (hExt : extractQuantConvWeights? qSpec cout cin (kh * kw) = some qWeights)
    (hEvalPalNd : evalOnnxNodeQuantPal opset inits int64Inits quantInits envOnnx deqEnv nd =
      .ok (envOnnx, int64Inits, (outName, { shape := wShape, qSpec := qSpec, qWeights := qWeights }) :: deqEnv))
    (hTail : lowerOnnxNodes opset inits int64Inits quantInits (nextVid + 2) mp
      ((outName, { vid := nextVid + 1, shape := wShape, qSpec := qSpec, qWeights := qWeights }) :: deqMp)
      rest ((emitDeqWeightNodes baseName nextVid cout cin kh kw qSpec).reverse ++ acc) =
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
  let shape4D : Array Nat := #[cout, cin, kh, kw]
  let qNode : IRNode CoreOp := {
    name := s!"{baseName}_qconst"
    op := .const (.quant qSpec)
    inputs := #[]
    outputs := #[(nextVid, { shape := shape4D, dtype := DType.ofQuantFormat qSpec.format })]
  }
  let deqNode : IRNode CoreOp := {
    name := baseName
    op := .dequantize qSpec.format
    inputs := #[nextVid]
    outputs := #[(nextVid + 1, { shape := shape4D, dtype := .fp16 })]
  }
  let deqEntry : OnnxDeqWeightEntry := { shape := wShape, qSpec := qSpec, qWeights := qWeights }
  let lowEntry : OnnxDeqLowerEntry := { vid := nextVid + 1, shape := wShape, qSpec := qSpec, qWeights := qWeights }
  obtain ⟨hco, hci, hkh, hkw⟩ := hPos
  obtain ⟨wDeq, hDeqVal, hEvalDeq, hWDeqSh, hUnlift⟩ :=
    deqEntryToCoreTensorVal_of_extract (sh := wShape) ⟨hco, hci, hkh, hkw⟩ hExt
  let qVal := quantWeightsToTensorVal cout cin kh kw qWeights
  let envMid := Env.set envCore nextVid qVal
  let envCore2 := Env.set envMid (nextVid + 1) wDeq
  have hPos4 : ({ shape := #[cout, cin, kh, kw], dtype := DType.ofQuantFormat qSpec.format } : TensorType).hasPositiveDims = true := by
    simp [TensorType.hasPositiveDims, hco, hci, hkh, hkw]
  have hDtF : (DType.ofQuantFormat qSpec.format != DType.ofQuantFormat qSpec.format) = false := by
    cases qSpec.format with
    | pal b => change (!(b == b)) = false; simp
    | int8 | uint8 | int4 | uint4 => rfl
  have hQNode : evalNode onnxCoreQuantSem envCore qNode = some envMid := by
    unfold evalNode
    simp only [qNode, shape4D, lookupAll, List.map_cons, List.map_nil, onnxCoreQuantSem, mkCoreSemantics,
      onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute, hPos4, hDtF,
      Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hExt]
    have hSm : shapesMatch [(nextVid, { shape := #[cout, cin, kh, kw], dtype := DType.ofQuantFormat qSpec.format })] [qVal] = true := by
      simp [shapesMatch, qVal, quantWeightsToTensorVal]
    simp [hSm, bindOutputs, envMid, qVal]
  have hDeqNode : evalNode onnxCoreQuantSem envMid deqNode = some envCore2 := by
    unfold evalNode
    simp only [deqNode, shape4D, lookupAll, envMid, Env.set, beq_self_eq_true, ↓reduceIte,
      List.map_cons, List.map_nil, onnxCoreQuantSem, mkCoreSemantics,
      onnxCoreQuantEvalCompute, coreFp16QuantEvalCompute]
    rw [hEvalDeq]
    have hSm : shapesMatch [(nextVid + 1, { shape := #[cout, cin, kh, kw], dtype := .fp16 })] [wDeq] = true := by
      simp [shapesMatch, hWDeqSh]
    simp [hSm, bindOutputs, envCore2, envMid]
  have hEvalOnnxStep : evalNodes onnxCoreQuantSem envCore [qNode, deqNode] = some envCore2 := by
    simp [evalNodes, hQNode, hDeqNode]
  have hNoLut : ∀ n ∈ [qNode, deqNode], ∀ a, n.op ≠ .lut a := by
    intro n hn a hEq
    rcases List.mem_cons.mp hn with rfl | hn2
    · cases hEq
    · rcases List.mem_singleton.mp hn2 with rfl; cases hEq
  have hPresLo : ∀ v, v < nextVid → envCore2 v = envCore v := by
    intro v hv
    simp [envCore2, envMid, Env.set, beq_false_of_ne (by omega : v ≠ nextVid + 1),
      beq_false_of_ne (by omega : v ≠ nextVid)]
  have hRel2 : LowerEnvRel (nextVid + 2) mp envOnnx envCore2 := by
    refine ⟨hRel.1, fun nm vid sh isC hLu => ?_, fun v hv => ?_⟩
    · obtain ⟨hLt, tv, hO, hC, hS, hD⟩ := hRel.2.1 nm vid sh isC hLu
      exact ⟨Nat.lt_of_lt_of_le hLt (Nat.le_add_right _ 2), tv, hO, (hPresLo vid hLt).trans hC, hS, hD⟩
    · simp only [envCore2, envMid, Env.set,
        beq_false_of_ne (by omega : v ≠ nextVid + 1),
        beq_false_of_ne (by omega : v ≠ nextVid), Bool.false_eq_true, ↓reduceIte]
      exact hRel.2.2 v (Nat.le_trans (Nat.le_add_right _ 2) hv)
  have hDeqRel2 : DeqEnvRel (nextVid + 2) ((outName, lowEntry) :: deqMp)
      ((outName, deqEntry) :: deqEnv) envCore2 := by
    refine ⟨fun nm => ?_, fun nm e hLu => ?_⟩
    · unfold lookupDeqLowerMap onnxDeqWeightLookup
      by_cases hEq : (outName == nm) = true
      · simp [hEq]
      · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
        simp [hF, hDeqRel.1 nm]
    · unfold lookupDeqLowerMap at hLu
      by_cases hEq : (outName == nm) = true
      · simp only [hEq, ↓reduceIte, Option.some.injEq] at hLu
        subst hLu
        refine ⟨by simp [lowEntry], ?_, cout, cin, kh, kw, wDeq, hShShape, hco, hci, hkh, hkw,
          Vane.Proofs.extractQuantConvWeights?_valid hExt, hDeqVal, ?_, hUnlift⟩
        · unfold onnxDeqWeightLookup; simp [hEq, deqEntry, lowEntry]
        · simp [lowEntry, envCore2, Env.set]
      · have hF : (outName == nm) = false := Bool.eq_false_iff.mpr hEq
        simp only [hF, Bool.false_eq_true, ↓reduceIte] at hLu
        obtain ⟨hLt, hO, cout', cin', kh', kw', wD', hSh', hco', hci', hkh', hkw', hVal', hDeq', hCore', hUnl'⟩ :=
          hDeqRel.2 nm e hLu
        refine ⟨Nat.lt_of_lt_of_le hLt (Nat.le_add_right _ 2), ?_, cout', cin', kh', kw', wD', hSh', hco', hci', hkh', hkw',
          hVal', hDeq', (hPresLo e.vid hLt).trans hCore', hUnl'⟩
        unfold onnxDeqWeightLookup; simp [hF, hO]
  obtain ⟨envOnnx', deqEnv', envCore', restNew, hEqAcc, hEvalRest, hOnnxRest, hRel', hDeqRel', hNNRest⟩ :=
    ih int64Inits (nextVid + 2) mp ((outName, lowEntry) :: deqMp) ([qNode, deqNode].reverse ++ acc)
      envOnnx ((outName, deqEntry) :: deqEnv) envCore2
      (by simpa [emitDeqWeightNodes, qNode, deqNode, lowEntry, shape4D] using hTail)
      hRel2 hDeqRel2 hInit
  refine ⟨envOnnx', deqEnv', envCore', [qNode, deqNode] ++ restNew, ?_, ?_, ?_, hRel', hDeqRel', ?_⟩
  · simpa [List.reverse_append, List.reverse_reverse, List.append_assoc] using hEqAcc
  · unfold evalOnnxNodesQuantPal
    simp only [bind, Except.bind, hEvalPalNd]
    exact hEvalRest
  · rw [evalNodes_append, hEvalOnnxStep]
    exact hOnnxRest
  · intro hNN
    obtain ⟨hCoreRest, hAllNN'⟩ := hNNRest hNN
    refine ⟨?_, hAllNN'⟩
    rw [evalNodes_append, evalNodes_onnx_eq_core_of_no_lut envCore [qNode, deqNode] hNoLut,
      hEvalOnnxStep]
    exact hCoreRest

theorem lowerDequantizeLinear_sim
    {opset : Int} {inits : List OnnxInitSpec} {int64Inits int64Inits' : OnnxInt64InitMap}
    {quantInits : OnnxQuantInitMap} {nd : OnnxNode} {rest : List OnnxNode}
    {nextVid nv1 nextVid' : Nat} {mp mp1 mp' : OnnxLowerMap}
    {deqMp deqMp1 deqMp' : OnnxDeqLowerMap}
    {acc coreNds coreNodes : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {deqEnv : OnnxDeqWeightMap} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeqLower deqMp nd.outputs.toList = .ok ())
    (hOp : nd.opType = "DequantizeLinear")
    (hStep : lowerDequantizeLinear opset inits quantInits nextVid mp deqMp nd =
      .ok (nv1, mp1, deqMp1, coreNds))
    (hTail : lowerOnnxNodes opset inits int64Inits quantInits nv1 mp1 deqMp1 rest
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
  unfold lowerDequantizeLinear at hStep
  obtain ⟨hOpset19, hStep⟩ := except_ite_prop_throw_ok hStep
  obtain ⟨hArity, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨attrs, hAttrs, hStep⟩ := except_bind_ok hStep
  obtain ⟨⟨⟩, hFresh, hStep⟩ := except_bind_ok hStep
  obtain ⟨hOutNe, hNotDupMp⟩ := checkOutFresh_ok hFresh
  obtain ⟨hNotDupQD, hStep⟩ := except_ite_throw_ok hStep
  simp only [Bool.or_eq_false_iff] at hNotDupQD
  cases hXSpec : onnxQuantInitLookup quantInits nd.inputs[0]! with
  | none => simp [hXSpec] at hStep
  | some xSpec =>
    simp only [hXSpec] at hStep
    obtain ⟨hOpset4, hStep⟩ := except_ite_throw_ok hStep
    obtain ⟨⟨cout, cin, kh, kw⟩, hShRes, hStep⟩ := except_bind_ok hStep
    have hShapeProps :
        ((xSpec.shape = [cout, cin, kh, kw] ∧ ((kh = 1 ∧ kw = 1) ∨ (kh = 3 ∧ kw = 3))) ∨
         (xSpec.shape = [cout, cin] ∧ kh = 1 ∧ kw = 1)) ∧
        0 < cout ∧ 0 < cin ∧ 0 < kh ∧ 0 < kw := by
      have hPos := xSpec.posDims
      unfold resolveDeqWeightShape at hShRes
      cases hSh : xSpec.shape with
      | nil => rw [hSh] at hShRes; cases hShRes
      | cons a r1 =>
        cases r1 with
        | nil => rw [hSh] at hShRes; cases hShRes
        | cons b r2 =>
          cases r2 with
          | nil =>
            rw [hSh] at hShRes hPos
            cases hShRes
            simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hPos
            exact ⟨Or.inr ⟨rfl, rfl, rfl⟩, hPos.1, hPos.2, Nat.zero_lt_one, Nat.zero_lt_one⟩
          | cons c r3 =>
            cases r3 with
            | nil => rw [hSh] at hShRes; cases hShRes
            | cons d r4 =>
              cases r4 with
              | cons _ _ => rw [hSh] at hShRes; cases hShRes
              | nil =>
                rw [hSh] at hShRes hPos
                simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hPos
                by_cases hK : ((c == 1 && d == 1) || (c == 3 && d == 3)) = true
                · simp only [hK, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hShRes
                  rcases hShRes with ⟨rfl, rfl, rfl, rfl⟩
                  have hKProp : (c = 1 ∧ d = 1) ∨ (c = 3 ∧ d = 3) := by
                    simpa [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] using hK
                  exact ⟨Or.inl ⟨rfl, hKProp⟩, hPos.1, hPos.2.1, hPos.2.2.1, hPos.2.2.2⟩
                · have hKF : ((c == 1 && d == 1) || (c == 3 && d == 3)) = false := Bool.eq_false_iff.mpr hK
                  simp [hKF, throw, throwThe, MonadExceptOf.throw] at hShRes
    rcases hShapeProps with ⟨hShShape, hco, hci, hkh, hkw⟩
    obtain ⟨hAxRange, hStep⟩ := except_ite_throw_ok hStep
    cases hScaleSpec : onnxFp16InitLookup inits nd.inputs[1]! with
    | none => simp [hScaleSpec] at hStep
    | some scaleSpec =>
      simp only [hScaleSpec] at hStep
      obtain ⟨isPerTensor, hPTLower, hStep⟩ := except_bind_ok hStep
      obtain ⟨⟨storedScales, scalePexp⟩, hNormSc, hStep⟩ := except_bind_ok hStep
      obtain ⟨zpOpt, hZpLower, hStep⟩ := except_bind_ok hStep
      let qSpec : QuantWeightSpec := {
        format := xSpec.format, codes := xSpec.codes, scales := #[],
        zeroPoints := zpOpt, palette := #[], scalePexp := scalePexp,
        storedScales := storedScales, forcedBiasShift? := none
      }
      cases hExt : extractQuantConvWeights? qSpec cout cin (kh * kw) with
      | none => simp [qSpec, hExt] at hStep
      | some qWeights =>
        simp only [qSpec, hExt] at hStep
        cases hStep
        let outName := nd.outputs[0]!
        let baseName := if nd.name.isEmpty then outName else nd.name
        let deqEntry : OnnxDeqWeightEntry := { shape := xSpec.shape, qSpec := qSpec, qWeights := qWeights }
        have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
          rw [← hRel.1 outName]; exact hNotDupMp
        have hNotDupDeq : (onnxDeqWeightLookup deqEnv outName).isSome = false := by
          rw [← hDeqRel.1 outName]; exact hNotDupQD.2
        have hDisjDeq := checkOutputsDisjointFromDeq_of_lower hDeqRel hDisjD
        have hEvalQuantNd : evalOnnxNodeQuant opset inits int64Inits quantInits envOnnx deqEnv nd =
            .ok (envOnnx, (outName, deqEntry) :: deqEnv) := by
          have hPTCases :
              ((scaleSpec.shape == [] || scaleSpec.shape == [1]) = true ∧ isPerTensor = true) ∨
              ((scaleSpec.shape == [] || scaleSpec.shape == [1]) = false ∧
               (scaleSpec.shape == [cout]) = true ∧
               ((if attrs.axis < 0 then attrs.axis + (xSpec.shape.length : Int) else attrs.axis) != 0) = false ∧
               isPerTensor = false) := by
            unfold checkDeqScaleMode at hPTLower
            by_cases h1 : (scaleSpec.shape == [] || scaleSpec.shape == [1]) = true
            · simp only [h1, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hPTLower
              exact Or.inl ⟨h1, hPTLower.symm⟩
            · have h1F : (scaleSpec.shape == [] || scaleSpec.shape == [1]) = false := Bool.eq_false_iff.mpr h1
              simp only [h1F, Bool.false_eq_true, ↓reduceIte] at hPTLower
              by_cases h2 : (scaleSpec.shape == [cout]) = true
              · simp only [h2, ↓reduceIte] at hPTLower
                by_cases h3 : ((if attrs.axis < 0 then attrs.axis + (xSpec.shape.length : Int) else attrs.axis) != 0) = true
                · simp [h3, throw, throwThe, MonadExceptOf.throw] at hPTLower
                · have h3F : ((if attrs.axis < 0 then attrs.axis + (xSpec.shape.length : Int) else attrs.axis) != 0) = false :=
                    Bool.eq_false_iff.mpr h3
                  simp only [h3F, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hPTLower
                  exact Or.inr ⟨h1F, h2, h3F, hPTLower.symm⟩
              · have h2F : (scaleSpec.shape == [cout]) = false := Bool.eq_false_iff.mpr h2
                simp [h2F, throw, throwThe, MonadExceptOf.throw] at hPTLower
          have hZpCases :
              ((if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none) = none ∧ zpOpt = none) ∨
              (∃ zpName zpSpec,
                (if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none) = some zpName ∧
                onnxQuantInitLookup quantInits zpName = some zpSpec ∧
                (zpSpec.format != xSpec.format) = false ∧
                ((isPerTensor = true ∧ (zpSpec.shape != [] && zpSpec.shape != [1]) = false ∧
                  (if (Array.replicate cout (decodeOnnxQuantZpByte xSpec.format (zpSpec.codes.get! 0))).all (· == 0) then none
                   else some (Array.replicate cout (decodeOnnxQuantZpByte xSpec.format (zpSpec.codes.get! 0)))) = zpOpt) ∨
                 (isPerTensor = false ∧ (zpSpec.shape != [cout]) = false ∧
                  (if (Array.ofFn (n := cout) fun i => decodeOnnxQuantZpByte xSpec.format (zpSpec.codes.get! i.val)).all (· == 0) then none
                   else some (Array.ofFn (n := cout) fun i => decodeOnnxQuantZpByte xSpec.format (zpSpec.codes.get! i.val))) = zpOpt))) := by
            unfold resolveDeqZeroPoint at hZpLower
            dsimp only [optionalInputName] at hZpLower
            cases hZpNm : (if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none) with
            | none =>
              rw [hZpNm] at hZpLower; cases hZpLower
              exact Or.inl ⟨rfl, rfl⟩
            | some zpName =>
              rw [hZpNm] at hZpLower; dsimp only at hZpLower
              cases hZpSp : onnxQuantInitLookup quantInits zpName with
              | none => simp [hZpSp] at hZpLower
              | some zpSpec =>
                simp only [hZpSp] at hZpLower
                by_cases hFmt : (zpSpec.format != xSpec.format) = true
                · simp [hFmt, throw, throwThe, MonadExceptOf.throw] at hZpLower
                · have hFmtF : (zpSpec.format != xSpec.format) = false := Bool.eq_false_iff.mpr hFmt
                  simp only [hFmtF, Bool.false_eq_true, ↓reduceIte] at hZpLower
                  cases hIPT : isPerTensor with
                  | true =>
                    simp only [hIPT, ↓reduceIte] at hZpLower
                    by_cases hZSh : (zpSpec.shape != [] && zpSpec.shape != [1]) = true
                    · simp [hZSh, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hZpLower
                    · have hZShF : (zpSpec.shape != [] && zpSpec.shape != [1]) = false := Bool.eq_false_iff.mpr hZSh
                      simp only [hZShF, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hZpLower
                      refine Or.inr ⟨zpName, zpSpec, rfl, hZpSp, hFmtF, Or.inl ⟨rfl, hZShF, ?_⟩⟩
                      split at hZpLower <;> rename_i hAll <;> simp only [hAll, ↓reduceIte] <;> cases hZpLower <;> rfl
                  | false =>
                    simp only [hIPT, Bool.false_eq_true, ↓reduceIte] at hZpLower
                    by_cases hZSh : (zpSpec.shape != [cout]) = true
                    · simp [hZSh, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hZpLower
                    · have hZShF : (zpSpec.shape != [cout]) = false := Bool.eq_false_iff.mpr hZSh
                      simp only [hZShF, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hZpLower
                      refine Or.inr ⟨zpName, zpSpec, rfl, hZpSp, hFmtF, Or.inr ⟨rfl, hZShF, ?_⟩⟩
                      split at hZpLower <;> rename_i hAll <;> simp only [hAll, ↓reduceIte] <;> cases hZpLower <;> rfl
          unfold evalOnnxNodeQuant
          simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ,
            hDisjDeq, hOp]
          unfold evalOnnxDequantizeLinear
          simp only [hOpset19, hArity, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hAttrs,
            outName, hOutNe, hNotDupOnnx, hNotDupQD.1, hNotDupDeq, Bool.or_self,
            hXSpec, hOpset4]
          rcases hShShape with ⟨hSh4, hKProp⟩ | ⟨hSh2, rfl, rfl⟩
          · have hKBool : ((kh == 1 && kw == 1) || (kh == 3 && kw == 3)) = true := by
              rcases hKProp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
            rw [hSh4] at hAxRange hPTCases ⊢
            simp only [hKBool, ↓reduceIte, pure, Except.pure,
              hAxRange, Bool.false_eq_true, hScaleSpec]
            rcases hPTCases with ⟨h1, rfl⟩ | ⟨h1F, h2, h3F, rfl⟩
            · simp only [h1, ↓reduceIte, hNormSc]
              rcases hZpCases with ⟨hZpNone, rfl⟩ | ⟨zpName, zpSpec, hZpSome, hZpSp, hFmtF, hZpBranch⟩
              · rw [hZpNone]; dsimp only
                dsimp only [qSpec] at hExt; rw [hExt]; simp [deqEntry, qSpec, hSh4]
              · rw [hZpSome]; dsimp only; rw [hZpSp]; dsimp only
                simp only [hFmtF, Bool.false_eq_true, ↓reduceIte]
                rcases hZpBranch with ⟨_, hZShF, hZpVal⟩ | ⟨hContra, _, _⟩
                · simp only [hZShF, Bool.false_eq_true, ↓reduceIte]
                  split at hZpVal <;> rename_i hAll <;> simp only [hAll, ↓reduceIte] <;> subst hZpVal <;>
                    (dsimp only [qSpec] at hExt; rw [hExt]; simp [deqEntry, qSpec, hSh4])
                · cases hContra
            · simp only [h1F, h2, h3F, Bool.false_eq_true, ↓reduceIte, hNormSc]
              rcases hZpCases with ⟨hZpNone, rfl⟩ | ⟨zpName, zpSpec, hZpSome, hZpSp, hFmtF, hZpBranch⟩
              · rw [hZpNone]; dsimp only
                dsimp only [qSpec] at hExt; rw [hExt]; simp [deqEntry, qSpec, hSh4]
              · rw [hZpSome]; dsimp only; rw [hZpSp]; dsimp only
                simp only [hFmtF, Bool.false_eq_true, ↓reduceIte]
                rcases hZpBranch with ⟨hContra, _, _⟩ | ⟨_, hZShF, hZpVal⟩
                · cases hContra
                · simp only [hZShF, Bool.false_eq_true, ↓reduceIte]
                  split at hZpVal <;> rename_i hAll <;> simp only [hAll, ↓reduceIte] <;> subst hZpVal <;>
                    (dsimp only [qSpec] at hExt; rw [hExt]; simp [deqEntry, qSpec, hSh4])
          · rw [hSh2] at hAxRange hPTCases ⊢
            simp only [pure, Except.pure,
              hAxRange, Bool.false_eq_true, ↓reduceIte, hScaleSpec]
            rcases hPTCases with ⟨h1, rfl⟩ | ⟨h1F, h2, h3F, rfl⟩
            · simp only [h1, ↓reduceIte, hNormSc]
              rcases hZpCases with ⟨hZpNone, rfl⟩ | ⟨zpName, zpSpec, hZpSome, hZpSp, hFmtF, hZpBranch⟩
              · rw [hZpNone]; dsimp only
                dsimp only [qSpec] at hExt; rw [hExt]; simp [deqEntry, qSpec, hSh2]
              · rw [hZpSome]; dsimp only; rw [hZpSp]; dsimp only
                simp only [hFmtF, Bool.false_eq_true, ↓reduceIte]
                rcases hZpBranch with ⟨_, hZShF, hZpVal⟩ | ⟨hContra, _, _⟩
                · simp only [hZShF, Bool.false_eq_true, ↓reduceIte]
                  split at hZpVal <;> rename_i hAll <;> simp only [hAll, ↓reduceIte] <;> subst hZpVal <;>
                    (dsimp only [qSpec] at hExt; rw [hExt]; simp [deqEntry, qSpec, hSh2])
                · cases hContra
            · simp only [h1F, h2, h3F, Bool.false_eq_true, ↓reduceIte, hNormSc]
              rcases hZpCases with ⟨hZpNone, rfl⟩ | ⟨zpName, zpSpec, hZpSome, hZpSp, hFmtF, hZpBranch⟩
              · rw [hZpNone]; dsimp only
                dsimp only [qSpec] at hExt; rw [hExt]; simp [deqEntry, qSpec, hSh2]
              · rw [hZpSome]; dsimp only; rw [hZpSp]; dsimp only
                simp only [hFmtF, Bool.false_eq_true, ↓reduceIte]
                rcases hZpBranch with ⟨hContra, _, _⟩ | ⟨_, hZShF, hZpVal⟩
                · cases hContra
                · simp only [hZShF, Bool.false_eq_true, ↓reduceIte]
                  split at hZpVal <;> rename_i hAll <;> simp only [hAll, ↓reduceIte] <;> subst hZpVal <;>
                    (dsimp only [qSpec] at hExt; rw [hExt]; simp [deqEntry, qSpec, hSh2])
        exact lowerDeqWeightStep_sim (baseName := baseName) (outName := outName) (wShape := xSpec.shape)
          hShShape ⟨hco, hci, hkh, hkw⟩ hExt (evalOnnxNodeQuant_imp_quantPal hEvalQuantNd)
          hTail hRel hDeqRel hInit ih

theorem lowerCastQuantToInt64_sim
    {opset : Int} {inits : List OnnxInitSpec} {int64Inits int64Inits1 int64Inits' : OnnxInt64InitMap}
    {quantInits : OnnxQuantInitMap} {nd : OnnxNode} {rest : List OnnxNode}
    {nextVid nv1 nextVid' : Nat} {mp mp1 mp' : OnnxLowerMap}
    {deqMp deqMp1 deqMp' : OnnxDeqLowerMap}
    {acc coreNds coreNodes : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {deqEnv : OnnxDeqWeightMap} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeqLower deqMp nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Cast")
    (hStep : lowerCastQuantToInt64 opset int64Inits quantInits nextVid mp deqMp nd =
      .ok (nv1, mp1, int64Inits1, deqMp1, coreNds))
    (hTail : lowerOnnxNodes opset inits int64Inits1 quantInits nv1 mp1 deqMp1 rest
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
  unfold lowerCastQuantToInt64 at hStep
  obtain ⟨hArity, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨⟨⟩, hAttrs, hStep⟩ := except_bind_ok hStep
  obtain ⟨⟨⟩, hFresh, hStep⟩ := except_bind_ok hStep
  obtain ⟨hOutNe, hNotDupMp⟩ := checkOutFresh_ok hFresh
  obtain ⟨hNotDupIQD, hStep⟩ := except_ite_throw_ok hStep
  simp only [Bool.or_eq_false_iff] at hNotDupIQD
  cases hQInit : onnxQuantInitLookup quantInits nd.inputs[0]! with
  | none => simp [hQInit] at hStep
  | some qInit =>
    simp only [hQInit] at hStep
    obtain ⟨hFmt, hStep⟩ := except_ite_throw_ok hStep
    obtain ⟨hOpset4, hStep⟩ := except_ite_throw_ok hStep
    cases hStep
    let outName := nd.outputs[0]!
    let vals : Array Int :=
      Array.ofFn (n := shapeProd qInit.shape) fun i => ((qInit.codes.data.getD i.val 0).toNat : Int)
    let spec : OnnxInt64InitSpec := {
      name := outName
      shape := qInit.shape
      values := vals
      valuesSize := Array.size_ofFn
    }
    have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
      rw [← hRel.1 outName]; exact hNotDupMp
    have hNotDupDeq : (onnxDeqWeightLookup deqEnv outName).isSome = false := by
      rw [← hDeqRel.1 outName]; exact hNotDupIQD.2
    have hDisjDeq := checkOutputsDisjointFromDeq_of_lower hDeqRel hDisjD
    have hEvalPalNd : evalOnnxNodeQuantPal opset inits int64Inits quantInits envOnnx deqEnv nd =
        .ok (envOnnx, (outName, spec) :: int64Inits, deqEnv) := by
      unfold evalOnnxNodeQuantPal
      simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ,
        hDisjDeq, hOp]
      unfold evalOnnxCastQuantToInt64
      simp only [hArity, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hAttrs,
        outName, hOutNe, hNotDupOnnx, hNotDupIQD.1.1, hNotDupIQD.1.2, hNotDupDeq, Bool.or_self,
        hQInit, hFmt, hOpset4, pure, Except.pure, spec, vals]
    obtain ⟨envOnnx', deqEnv', envCore', restNew, hEqAcc, hEvalRest, hOnnxRest, hRel', hDeqRel', hNNRest⟩ :=
      ih ((outName, spec) :: int64Inits) nextVid mp deqMp acc envOnnx deqEnv envCore
        (by simpa [outName, spec, vals] using hTail) hRel hDeqRel hInit
    refine ⟨envOnnx', deqEnv', envCore', restNew, hEqAcc, ?_, hOnnxRest, hRel', hDeqRel', hNNRest⟩
    unfold evalOnnxNodesQuantPal
    simp only [bind, Except.bind, hEvalPalNd]
    exact hEvalRest

theorem lowerGatherPal_sim
    {opset : Int} {inits : List OnnxInitSpec} {int64Inits int64Inits1 int64Inits' : OnnxInt64InitMap}
    {quantInits : OnnxQuantInitMap} {nd : OnnxNode} {rest : List OnnxNode}
    {nextVid nv1 nextVid' : Nat} {mp mp1 mp' : OnnxLowerMap}
    {deqMp deqMp1 deqMp' : OnnxDeqLowerMap}
    {acc coreNds coreNodes : List (IRNode CoreOp)}
    {envOnnx : OnnxValEnv} {deqEnv : OnnxDeqWeightMap} {envCore : Env CoreQuantScalar}
    (hDomOk : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hDisjI64 : checkOutputsDisjointFromInt64 int64Inits nd.outputs.toList = .ok ())
    (hDisjQ : checkOutputsDisjointFromQuant quantInits nd.outputs.toList = .ok ())
    (hDisjD : checkOutputsDisjointFromDeqLower deqMp nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Gather")
    (hStep : lowerGatherPal inits int64Inits quantInits nextVid mp deqMp nd =
      .ok (nv1, mp1, int64Inits1, deqMp1, coreNds))
    (hTail : lowerOnnxNodes opset inits int64Inits1 quantInits nv1 mp1 deqMp1 rest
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
  unfold lowerGatherPal at hStep
  obtain ⟨hArity, hStep⟩ := except_ite_throw_ok hStep
  obtain ⟨⟨⟩, hAxis, hStep⟩ := except_bind_ok hStep
  obtain ⟨⟨⟩, hFresh, hStep⟩ := except_bind_ok hStep
  obtain ⟨hOutNe, hNotDupMp⟩ := checkOutFresh_ok hFresh
  obtain ⟨hNotDupIQD, hStep⟩ := except_ite_throw_ok hStep
  simp only [Bool.or_eq_false_iff] at hNotDupIQD
  cases hDataSpec : onnxFp16InitLookup inits nd.inputs[0]! with
  | none => simp [hDataSpec] at hStep
  | some dataSpec =>
    simp only [hDataSpec] at hStep
    obtain ⟨⟨numEntries, wBits⟩, hCb, hStep⟩ := except_bind_ok hStep
    have hCbProps : dataSpec.shape = [numEntries] ∧ palBitsOfCodebookLen? numEntries = some wBits := by
      unfold resolveGatherPalCodebook at hCb
      cases hDSh : dataSpec.shape with
      | nil => rw [hDSh] at hCb; cases hCb
      | cons n rs =>
        cases rs with
        | cons _ _ => rw [hDSh] at hCb; cases hCb
        | nil =>
          rw [hDSh] at hCb
          cases hPB : palBitsOfCodebookLen? n with
          | none => simp [hPB] at hCb
          | some b =>
            simp only [hPB, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hCb
            rcases hCb with ⟨rfl, rfl⟩
            exact ⟨rfl, hPB⟩
    obtain ⟨hPalSz, hStep⟩ := except_ite_throw_ok hStep
    obtain ⟨hPalFin, hStep⟩ := except_ite_throw_ok hStep
    cases hIdxSpec : onnxInt64EnvLookup int64Inits nd.inputs[1]! with
    | none => simp [hIdxSpec] at hStep
    | some idxSpec =>
      simp only [hIdxSpec] at hStep
      obtain ⟨⟨cout, cin, kh, kw⟩, hIdxSh, hStep⟩ := except_bind_ok hStep
      have hShapeProps :
          ((idxSpec.shape = [cout, cin, kh, kw] ∧ ((kh = 1 ∧ kw = 1) ∨ (kh = 3 ∧ kw = 3))) ∨
           (idxSpec.shape = [cout, cin] ∧ kh = 1 ∧ kw = 1)) ∧
          0 < cout ∧ 0 < cin ∧ 0 < kh ∧ 0 < kw := by
        unfold resolveGatherPalShape at hIdxSh
        cases hSh : idxSpec.shape with
        | nil => rw [hSh] at hIdxSh; cases hIdxSh
        | cons a r1 =>
          cases r1 with
          | nil => rw [hSh] at hIdxSh; cases hIdxSh
          | cons b r2 =>
            cases r2 with
            | nil =>
              rw [hSh] at hIdxSh; dsimp only at hIdxSh
              by_cases hPosAB : (a == 0 || b == 0) = true
              · simp [hPosAB, throw, throwThe, MonadExceptOf.throw] at hIdxSh
              · have hPosF : (a == 0 || b == 0) = false := Bool.eq_false_iff.mpr hPosAB
                simp only [hPosF, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
                  Except.ok.injEq, Prod.mk.injEq] at hIdxSh
                rcases hIdxSh with ⟨rfl, rfl, rfl, rfl⟩
                simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hPosF
                exact ⟨Or.inr ⟨rfl, rfl, rfl⟩,
                  Nat.pos_of_ne_zero hPosF.1, Nat.pos_of_ne_zero hPosF.2,
                  Nat.zero_lt_one, Nat.zero_lt_one⟩
            | cons c r3 =>
              cases r3 with
              | nil => rw [hSh] at hIdxSh; cases hIdxSh
              | cons d r4 =>
                cases r4 with
                | cons _ _ => rw [hSh] at hIdxSh; cases hIdxSh
                | nil =>
                  rw [hSh] at hIdxSh; dsimp only at hIdxSh
                  by_cases hPosAB : (a == 0 || b == 0) = true
                  · simp [hPosAB, throw, throwThe, MonadExceptOf.throw] at hIdxSh
                  · have hPosF : (a == 0 || b == 0) = false := Bool.eq_false_iff.mpr hPosAB
                    simp only [hPosF, Bool.false_eq_true, ↓reduceIte] at hIdxSh
                    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hPosF
                    by_cases hK : ((c == 1 && d == 1) || (c == 3 && d == 3)) = true
                    · simp only [hK, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hIdxSh
                      rcases hIdxSh with ⟨rfl, rfl, rfl, rfl⟩
                      have hKProp : (c = 1 ∧ d = 1) ∨ (c = 3 ∧ d = 3) := by
                        simpa [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] using hK
                      have hCPos : 0 < c ∧ 0 < d := by
                        rcases hKProp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
                      exact ⟨Or.inl ⟨rfl, hKProp⟩,
                        Nat.pos_of_ne_zero hPosF.1, Nat.pos_of_ne_zero hPosF.2,
                        hCPos.1, hCPos.2⟩
                    · have hKF : ((c == 1 && d == 1) || (c == 3 && d == 3)) = false := Bool.eq_false_iff.mpr hK
                      simp [hKF, throw, throwThe, MonadExceptOf.throw] at hIdxSh
      rcases hShapeProps with ⟨hShShape, hco, hci, hkh, hkw⟩
      obtain ⟨hIdxRange, hStep⟩ := except_ite_throw_ok hStep
      let palWords := f16BytesToWords dataSpec.fp16Bytes
      let codes : ByteArray := ByteArray.mk (idxSpec.values.map fun v => v.toNat.toUInt8)
      let qSpec : QuantWeightSpec := {
        format := .pal wBits
        codes := codes
        scales := #[]
        zeroPoints := none
        palette := palWords
        scalePexp := 0
        storedScales := #[]
        forcedBiasShift? := none
      }
      cases hExt : extractQuantConvWeights? qSpec cout cin (kh * kw) with
      | none => simp [qSpec, codes, palWords, hExt] at hStep
      | some qWeights =>
        simp only [qSpec, codes, palWords, hExt] at hStep
        cases hStep
        let outName := nd.outputs[0]!
        let baseName := if nd.name.isEmpty then outName else nd.name
        have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
          rw [← hRel.1 outName]; exact hNotDupMp
        have hNotDupDeq : (onnxDeqWeightLookup deqEnv outName).isSome = false := by
          rw [← hDeqRel.1 outName]; exact hNotDupIQD.2
        have hDisjDeq := checkOutputsDisjointFromDeq_of_lower hDeqRel hDisjD
        have hEvalPalNd : evalOnnxNodeQuantPal opset inits int64Inits quantInits envOnnx deqEnv nd =
            .ok (envOnnx, int64Inits,
              (outName, { shape := idxSpec.shape, qSpec := qSpec, qWeights := qWeights }) :: deqEnv) := by
          unfold evalOnnxNodeQuantPal
          simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ,
            hDisjDeq, hOp]
          unfold evalOnnxGatherPal
          simp only [hArity, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hAxis,
            outName, hOutNe, hNotDupOnnx, hNotDupIQD.1.1, hNotDupIQD.1.2, hNotDupDeq, Bool.or_self,
            hDataSpec, hCbProps.1, hCbProps.2, pure, Except.pure, hPalSz, hPalFin, hIdxSpec]
          have hPosCC : (cout == 0 || cin == 0) = false := by
            simp [beq_false_of_ne (Nat.ne_of_gt hco), beq_false_of_ne (Nat.ne_of_gt hci)]
          rcases hShShape with ⟨hSh4, hKProp⟩ | ⟨hSh2, rfl, rfl⟩
          · have hKBool : ((kh == 1 && kw == 1) || (kh == 3 && kw == 3)) = true := by
              rcases hKProp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
            rw [hSh4]
            simp only [hPosCC, Bool.false_eq_true, ↓reduceIte, hKBool, hIdxRange]
            dsimp only [qSpec, codes, palWords] at hExt
            rw [hExt]
          · rw [hSh2]
            simp only [hPosCC, Bool.false_eq_true, ↓reduceIte, hIdxRange]
            dsimp only [qSpec, codes, palWords] at hExt
            rw [hExt]
        exact lowerDeqWeightStep_sim (baseName := baseName) (outName := outName) (wShape := idxSpec.shape)
          hShShape ⟨hco, hci, hkh, hkw⟩ hExt hEvalPalNd hTail hRel hDeqRel hInit ih

-- ============================================================================
-- 4. `lowerConvQuant_sim`
-- ============================================================================

private theorem resolveQuantBias_extract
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
         tvB.shape = bSh ∧ bSh = [cout]) := by
  unfold resolveQuantBias at hBRes
  cases hBNm : optBiasName with
  | none =>
    rw [hBNm] at hBRes; cases hBRes
    exact ⟨none, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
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
      exact ⟨some tvB, Or.inr ⟨bn, bSpec, bVid, bSh, tvB, rfl, hBSp, rfl, rfl, rfl,
        hOnnxB, hCoreB, hTvBEq, hShB, hBShapeOk bVid bSh rfl⟩⟩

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
          | nil => rw [hWSh] at hStep; cases hStep
          | cons kw ws4 =>
            cases ws4 with
            | cons _ _ => rw [hWSh] at hStep; cases hStep
            | nil =>
              rw [hWSh] at hStep hWShCase
              have hDimsEq : coutE = cout ∧ cinE = cinW ∧ khE = kh ∧ kwE = kw := by
                rcases hWShCase with ⟨hEq, _⟩ | ⟨hEq, _⟩
                · rcases List.cons.inj hEq with ⟨rfl, h1⟩
                  rcases List.cons.inj h1 with ⟨rfl, h2⟩
                  rcases List.cons.inj h2 with ⟨rfl, h3⟩
                  rcases List.cons.inj h3 with ⟨rfl, _⟩
                  exact ⟨rfl, rfl, rfl, rfl⟩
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
              obtain ⟨hin, win, pt, pl, outD, hXSh4D, _, _, _, _, hRcKh, hRcKw,
                hInD, hOutD, hOutDC, hPair, hGeom, hBShapeOk⟩ :=
                resolveOnnxConv_quant_props hRc hGrp1 hSy1.1 hSy1.2
              have hLiftX : liftOnnxToCoreTensorVal tvX = tvX :=
                liftOnnxToCoreTensorVal_eq_self tvX (by rw [hShX, hXSh4D]; rfl)
              rw [hLiftX] at hCoreX
              obtain ⟨tvB?, hBiasRel⟩ :=
                resolveQuantBias_extract hBRes hRel hInit (fun _ bSh h => hBShapeOk bSh (by simp [h]))
              have hBMatch : (tvB? = none ∧ bWords? = none) ∨
                  ∃ (b : TensorVal UInt16) (bSpec : OnnxInitSpec),
                    tvB? = some b ∧ bWords? = some (f16BytesToWords bSpec.fp16Bytes) ∧
                    b = { shape := bSpec.shape, data := fun idx => (f16BytesToWords bSpec.fp16Bytes).getD idx.val 0x0000 } ∧
                    b.shape = [outD.c] := by
                rcases hBiasRel with ⟨_, _, rfl, rfl⟩ | ⟨_, bSpec, _, _, tvB, _, _, _, rfl, rfl, _, _, hEq, hSh, hC⟩
                · exact Or.inl ⟨rfl, rfl⟩
                · exact Or.inr ⟨tvB, bSpec, rfl, rfl, hEq, hSh.trans (hOutDC.symm ▸ hC)⟩
              have hBShEq : tvB?.map TensorVal.shape = bInfo?.map Prod.snd := by
                rcases hBiasRel with ⟨_, rfl, rfl, _⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl, _, _, _, _, hSh, _⟩
                · rfl
                · simp [hSh]
              obtain ⟨yOnnx, hEvalConv, hYSh, hYNN⟩ :=
                evalCoreConvQuantVal_exists_of_geom
                  (hShX.symm ▸ hInD) hOutD (hShX.symm ▸ hPair) hKhKw hGeom
                  ⟨hOutDC.symm ▸ hcoE, hciE, hkhE, hkwE⟩ (hOutDC.symm ▸ hQWV) (hOutDC.symm ▸ hDeqVal)
                  hBMatch (hOutDC.symm ▸ hBiasOk)
              have hLiftY : liftOnnxToCoreTensorVal yOnnx = yOnnx :=
                liftOnnxToCoreTensorVal_of_logicalToDims (hYSh.symm ▸ hOutD)
              let outName := nd.outputs[0]!
              have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
                rw [← hRel.1 outName]; exact hNotDupMp
              have hNotDupDeq : (onnxDeqWeightLookup deqEnv outName).isSome = false := by
                rw [← hDeqRel.1 outName]; exact hNotDupDeqMp
              have hDisjDeq := checkOutputsDisjointFromDeq_of_lower hDeqRel hDisjD
              have hIsQuantOnnx : (nd.inputs.size >= 2 && (onnxDeqWeightLookup deqEnv nd.inputs[1]!).isSome) = true := by
                rw [← hDeqRel.1]; exact hIsQuantW
              have hEvalQuantNd : evalOnnxNodeQuant opset inits int64Inits quantInits envOnnx deqEnv nd =
                  .ok ((outName, yOnnx) :: envOnnx, deqEnv) := by
                have hRcO : resolveOnnxConv attrs tvX.shape [cout, cinW, kh, kw] (tvB?.map TensorVal.shape) = .ok rc := by
                  rw [hShX, hBShEq]; exact hRc
                have hDeqVal' : deqEntryToCoreTensorVal cout cinW kh kw
                    { shape := [cout, cinW, kh, kw], qSpec := wEntry.qSpec, qWeights := wEntry.qWeights } = some wDeq := by
                  rw [← hWSh]; exact hDeqVal
                unfold evalOnnxNodeQuant
                simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ,
                  hDisjDeq, hOp, hIsQuantOnnx]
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
              let coreNdDef : IRNode CoreOp := {
                name := if nd.name.isEmpty then outName else nd.name
                op := .conv rc.kh rc.kw 1 1 rc.pads 1 bInfo?.isSome .none
                inputs := match bInfo? with
                  | none => #[xVid, wEntry.vid]
                  | some (bVid, _) => #[xVid, wEntry.vid, bVid]
                outputs := #[(nextVid, { shape := rc.outShape.toArray, dtype := .fp16 })]
              }
              have hEvalCoreNd : evalNode onnxCoreQuantSem envCore coreNdDef =
                  some (Env.set envCore nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
                rw [hLiftY]
                rcases hBiasRel with ⟨_, rfl, rfl, _⟩ | ⟨_, _, bVid, bSh, tvB, _, _, rfl, rfl, _, _, hCoreB, _, _, _⟩
                · exact evalSingleOutputNode_sem onnxCoreQuantSem envCore coreNdDef
                    [liftFp16Tensor tvX, wDeq] nextVid _ yOnnx rfl
                    (by simp [coreNdDef, lookupAll, hCoreX, hCoreW])
                    (by simp [coreNdDef, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
                          coreFp16QuantEvalCompute, unliftFp16Tensor_liftFp16Tensor, hUnliftW,
                          hRcKh, hRcKw, hEvalConv])
                    (by simpa using hYSh)
                · exact evalSingleOutputNode_sem onnxCoreQuantSem envCore coreNdDef
                    [liftFp16Tensor tvX, wDeq, liftFp16Tensor tvB] nextVid _ yOnnx rfl
                    (by simp [coreNdDef, lookupAll, hCoreX, hCoreW, hCoreB])
                    (by simp [coreNdDef, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
                          coreFp16QuantEvalCompute, unliftFp16Tensor_liftFp16Tensor, hUnliftW,
                          hRcKh, hRcKw, hEvalConv])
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
              have hTail' : lowerOnnxNodes opset inits int64Inits quantInits (nextVid + 1)
                  ((outName, nextVid, rc.outShape, false) :: mp) deqMp rest
                  ([coreNdDef].reverse ++ acc) = .ok (nextVid', mp', int64Inits', deqMp', coreNodes) := by
                cases bInfo? <;> exact hTail
              obtain ⟨envOnnx', deqEnv', envCore', restNew, hEqAcc, hEvalRest, hOnnxRest, hRel', hDeqRel', hNNRest⟩ :=
                ih int64Inits (nextVid + 1) _ deqMp _ _ deqEnv _ hTail' hRel1 hDeqRel1 (initEnvMatch_cons hInit hNotDupOnnx)
              refine ⟨envOnnx', deqEnv', envCore', [coreNdDef] ++ restNew, ?_, ?_, ?_, hRel', hDeqRel', ?_⟩
              · simpa [List.reverse_append, List.reverse_reverse, List.append_assoc] using hEqAcc
              · unfold evalOnnxNodesQuantPal
                simp only [bind, Except.bind, evalOnnxNodeQuant_imp_quantPal hEvalQuantNd]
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
      rcases hWShCase with ⟨hEq, _⟩ | ⟨hEq, rfl, rfl⟩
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
    obtain ⟨tvC?, hBiasRel⟩ :=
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
    have hBMatch : (tvC? = none ∧ cWords? = none) ∨
        ∃ (b : TensorVal UInt16) (bSpec : OnnxInitSpec),
          tvC? = some b ∧ cWords? = some (f16BytesToWords bSpec.fp16Bytes) ∧
          b = { shape := bSpec.shape, data := fun idx => (f16BytesToWords bSpec.fp16Bytes).getD idx.val 0x0000 } ∧
          b.shape = [outD.c] := by
      rcases hBiasRel with ⟨_, _, rfl, rfl⟩ | ⟨_, cSpec, _, _, tvC, _, _, _, rfl, rfl, _, _, hEq, hSh, hC⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨tvC, cSpec, rfl, rfl, hEq, hSh.trans hC⟩
    obtain ⟨yOnnx, hEvalConv, hYSh, hYNN⟩ :=
      evalCoreConvQuantVal_exists_of_geom hInD hOutD hPair (by decide) hGeom
        ⟨hcoE, hciE, Nat.zero_lt_one, Nat.zero_lt_one⟩ hQWV hDeqVal hBMatch hBiasOk
    have hLiftY : liftOnnxToCoreTensorVal yOnnx = yOnnx :=
      liftOnnxToCoreTensorVal_of_logicalToDims (hYSh.symm ▸ hOutD)
    let outName := nd.outputs[0]!
    have hNotDupOnnx : (onnxValEnvLookup envOnnx outName).isSome = false := by
      rw [← hRel.1 outName]; exact hNotDupMp
    have hNotDupDeq : (onnxDeqWeightLookup deqEnv outName).isSome = false := by
      rw [← hDeqRel.1 outName]; exact hNotDupDeqMp
    have hDisjDeq := checkOutputsDisjointFromDeq_of_lower hDeqRel hDisjD
    have hIsQuantOnnx : (nd.inputs.size >= 2 && (onnxDeqWeightLookup deqEnv nd.inputs[1]!).isSome) = true := by
      rw [← hDeqRel.1]; exact hIsQuantW
    have hEvalQuantNd : evalOnnxNodeQuant opset inits int64Inits quantInits envOnnx deqEnv nd =
        .ok ((outName, yOnnx) :: envOnnx, deqEnv) := by
      unfold evalOnnxNodeQuant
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
    let convNode : IRNode CoreOp := {
      name := if nd.name.isEmpty then outName else nd.name
      op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 cInfo?.isSome .none
      inputs := match cInfo? with
        | none => #[aVid, wEntry.vid]
        | some (cVid, _) => #[aVid, wEntry.vid, cVid]
      outputs := #[(nextVid, { shape := #[1, cout], dtype := .fp16 })]
    }
    have hEvalCoreNd : evalNode onnxCoreQuantSem envCore convNode =
        some (Env.set envCore nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
      rw [hLiftY]
      rcases hBiasRel with ⟨_, rfl, rfl, _⟩ | ⟨_, _, cVid, cSh, tvC, _, _, rfl, rfl, _, _, hCoreC, _, _, _⟩
      · exact evalSingleOutputNode_sem onnxCoreQuantSem envCore convNode
          [liftFp16Tensor tvA, wDeq] nextVid _ yOnnx rfl
          (by simp [convNode, lookupAll, hCoreA, hCoreW])
          (by simp [convNode, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
                coreFp16QuantEvalCompute, unliftFp16Tensor_liftFp16Tensor, hUnliftW, hEvalConv])
          (by simpa using hYSh)
      · exact evalSingleOutputNode_sem onnxCoreQuantSem envCore convNode
          [liftFp16Tensor tvA, wDeq, liftFp16Tensor tvC] nextVid _ yOnnx rfl
          (by simp [convNode, lookupAll, hCoreA, hCoreW, hCoreC])
          (by simp [convNode, onnxCoreQuantSem, mkCoreSemantics, onnxCoreQuantEvalCompute,
                coreFp16QuantEvalCompute, unliftFp16Tensor_liftFp16Tensor, hUnliftW, hEvalConv])
          (by simpa using hYSh)
    have hEvalOnnxStep : evalNodes onnxCoreQuantSem envCore [convNode] =
        some (Env.set envCore nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) := by
      simp [evalNodes, hEvalCoreNd]
    have hRel1 := lowerEnvRel_step_mid (envMid := envCore) (outName := outName) (yOnnx := yOnnx) false
      hRel (Nat.le_refl _) (fun _ _ => rfl) (fun _ _ => rfl) hYSh
      (fun _ => by rw [onnxShapeToDims?_of_logicalToDims? hOutD]; rfl)
    have hDeqRel1 : DeqEnvRel (nextVid + 1) deqMp deqEnv
        (Env.set envCore nextVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx))) :=
      hDeqRel.mono (Nat.le_succ _) (fun v hv => by
        simp [Env.set, beq_false_of_ne (Nat.ne_of_lt hv)])
    have hTail' : lowerOnnxNodes opset inits int64Inits quantInits (nextVid + 1)
        ((outName, nextVid, [1, cout], false) :: mp) deqMp rest
        ([convNode].reverse ++ acc) = .ok (nextVid', mp', int64Inits', deqMp', coreNodes) := by
      cases cInfo? <;> exact hTail
    obtain ⟨envOnnx', deqEnv', envCore', restNew, hEqAcc, hEvalRest, hOnnxRest, hRel', hDeqRel', hNNRest⟩ :=
      ih int64Inits (nextVid + 1) _ deqMp _ _ deqEnv _ hTail' hRel1 hDeqRel1 (initEnvMatch_cons hInit hNotDupOnnx)
    refine ⟨envOnnx', deqEnv', envCore', [convNode] ++ restNew, ?_, ?_, ?_, hRel', hDeqRel', ?_⟩
    · simpa [List.reverse_append, List.reverse_reverse, List.append_assoc] using hEqAcc
    · unfold evalOnnxNodesQuantPal
      simp only [bind, Except.bind, evalOnnxNodeQuant_imp_quantPal hEvalQuantNd]
      exact hEvalRest
    · rw [evalNodes_append, hEvalOnnxStep]
      exact hOnnxRest
    · intro hNN
      obtain ⟨hCoreRest, hAllNN'⟩ := hNNRest (allNonNaN_step false hNN (fun _ => hYNN))
      refine ⟨?_, hAllNN'⟩
      rw [evalNodes_append,
        evalNodes_onnx_eq_core_of_no_lut envCore [convNode]
          (fun x hx a hEq => by simp only [List.mem_singleton] at hx; subst hx; cases hEq),
        hEvalOnnxStep]
      exact hCoreRest

end Vane.Proofs.E2E
