module

import all Vane.Frontend.Lower
import Vane.Proofs.CoreToHwx.Extract
import Vane.Proofs.ProofHelpers
public import Vane.Proofs.E2E.SimHelpers.LookupConcat
import Vane.Proofs.E2E.SimQuant.Core

public section

/-!
# ONNX → CoreIR Quantized & Palettized Weight Simulation — Dequantize (`Vane.Proofs.E2E.SimQuant.Dequantize`)

Shared weight-shape inversion and the 2-node dequantized weight step
(`lowerDeqWeightStep_sim`), plus `lowerDequantizeLinear_sim`, `lowerCastQuantToInt64_sim`,
and `lowerGatherPal_sim`. Second submodule of `Vane.Proofs.E2E.SimQuant`.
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
-- 3. Shared Weight-Shape Inversion & 2-Node Dequantized Weight Step +
--    `lowerDequantizeLinear_sim` + `lowerCastQuantToInt64_sim` + `lowerGatherPal_sim`
-- ============================================================================

theorem resolveQuantWeightShape_props {opName : String} {sh : List Nat}
    {cout cin kh kw : Nat}
    (h : resolveQuantWeightShape opName sh = .ok (cout, cin, kh, kw)) :
    ((sh = [cout, cin, kh, kw] ∧ ((kh = 1 ∧ kw = 1) ∨ (kh = 3 ∧ kw = 3))) ∨
     (sh = [cout, cin, 1] ∧ kh = 1 ∧ kw = 1) ∨
     (sh = [cout, cin] ∧ kh = 1 ∧ kw = 1)) ∧
    0 < cout ∧ 0 < cin ∧ 0 < kh ∧ 0 < kw := by
  unfold resolveQuantWeightShape at h
  split at h
  · rename_i a b c d
    by_cases hPosAB : (a == 0 || b == 0) = true
    · simp [hPosAB, throw, throwThe, MonadExceptOf.throw] at h
    · have hPosF : (a == 0 || b == 0) = false := Bool.eq_false_iff.mpr hPosAB
      simp only [hPosF, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hPosF
      by_cases hK : ((c == 1 && d == 1) || (c == 3 && d == 3)) = true
      · simp only [hK, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl⟩
        have hKProp : (c = 1 ∧ d = 1) ∨ (c = 3 ∧ d = 3) := by
          simpa [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] using hK
        have hCDPos : 0 < c ∧ 0 < d := by rcases hKProp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        exact ⟨Or.inl ⟨rfl, hKProp⟩,
          Nat.pos_of_ne_zero hPosF.1, Nat.pos_of_ne_zero hPosF.2, hCDPos.1, hCDPos.2⟩
      · have hKF : ((c == 1 && d == 1) || (c == 3 && d == 3)) = false := Bool.eq_false_iff.mpr hK
        simp [hKF, throw, throwThe, MonadExceptOf.throw] at h
  · rename_i a b k
    by_cases hPosAB : (a == 0 || b == 0) = true
    · simp [hPosAB, throw, throwThe, MonadExceptOf.throw] at h
    · have hPosF : (a == 0 || b == 0) = false := Bool.eq_false_iff.mpr hPosAB
      simp only [hPosF, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hPosF
      by_cases hK : (k == 1) = true
      · simp only [hK, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl⟩
        have hK1 : k = 1 := beq_iff_eq.mp hK
        subst hK1
        exact ⟨Or.inr (Or.inl ⟨rfl, rfl, rfl⟩),
          Nat.pos_of_ne_zero hPosF.1, Nat.pos_of_ne_zero hPosF.2, Nat.zero_lt_one, Nat.zero_lt_one⟩
      · have hKF : (k == 1) = false := Bool.eq_false_iff.mpr hK
        simp [hKF, throw, throwThe, MonadExceptOf.throw] at h
  · rename_i a b
    by_cases hPosAB : (a == 0 || b == 0) = true
    · simp [hPosAB, throw, throwThe, MonadExceptOf.throw] at h
    · have hPosF : (a == 0 || b == 0) = false := Bool.eq_false_iff.mpr hPosAB
      simp only [hPosF, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hPosF
      exact ⟨Or.inr (Or.inr ⟨rfl, rfl, rfl⟩),
        Nat.pos_of_ne_zero hPosF.1, Nat.pos_of_ne_zero hPosF.2, Nat.zero_lt_one, Nat.zero_lt_one⟩
  · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- Shared CoreIR evaluation & `DeqEnvRel` extension proof for both `DequantizeLinear` and
    palettized `Gather` (4D, 3D pointwise 1D-`Conv`, and 2D `Gemm`), which emit the exact same
    2-node `emitDeqWeightNodes` sequence (`const (.quant qSpec)` → `dequantize qSpec.format`). -/
theorem lowerDeqWeightStep_sim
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
      (wShape = [cout, cin, 1] ∧ kh = 1 ∧ kw = 1) ∨
      (wShape = [cout, cin] ∧ kh = 1 ∧ kw = 1))
    (hPos : 0 < cout ∧ 0 < cin ∧ 0 < kh ∧ 0 < kw)
    (hExt : extractQuantConvWeights? qSpec cout cin (kh * kw) = some qWeights)
    (hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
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
  · unfold evalOnnxNodes
    simp only [bind, Except.bind, hEvalNd]
    exact hEvalRest
  · rw [evalNodes_append, hEvalOnnxStep]
    exact hOnnxRest
  · intro hNN
    obtain ⟨hCoreRest, hAllNN'⟩ := hNNRest hNN
    refine ⟨?_, hAllNN'⟩
    rw [evalNodes_append, evalNodes_onnx_eq_core_of_no_lut envCore [qNode, deqNode] hNoLut,
      hEvalOnnxStep]
    exact hCoreRest

theorem checkDeqScaleMode_cases {xShape scaleShape : List Nat} {cout : Nat} {axNorm : Int}
    {isPerTensor : Bool}
    (hPTLower : checkDeqScaleMode xShape scaleShape cout axNorm = .ok isPerTensor) :
    ((scaleShape == [] || scaleShape == [1]) = true ∧ isPerTensor = true) ∨
    ((scaleShape == [] || scaleShape == [1]) = false ∧
     (scaleShape == [cout]) = true ∧
     (axNorm != 0) = false ∧
     isPerTensor = false) := by
  unfold checkDeqScaleMode at hPTLower
  by_cases h1 : (scaleShape == [] || scaleShape == [1]) = true
  · simp only [h1, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hPTLower
    exact Or.inl ⟨h1, hPTLower.symm⟩
  · have h1F : (scaleShape == [] || scaleShape == [1]) = false := Bool.eq_false_iff.mpr h1
    simp only [h1F, Bool.false_eq_true, ↓reduceIte] at hPTLower
    by_cases h2 : (scaleShape == [cout]) = true
    · simp only [h2, ↓reduceIte] at hPTLower
      by_cases h3 : (axNorm != 0) = true
      · simp [h3, throw, throwThe, MonadExceptOf.throw] at hPTLower
      · have h3F : (axNorm != 0) = false := Bool.eq_false_iff.mpr h3
        simp only [h3F, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hPTLower
        exact Or.inr ⟨h1F, h2, h3F, hPTLower.symm⟩
    · have h2F : (scaleShape == [cout]) = false := Bool.eq_false_iff.mpr h2
      simp [h2F, throw, throwThe, MonadExceptOf.throw] at hPTLower

theorem resolveDeqZeroPoint_cases {quantInits : OnnxQuantInitMap} {xFmt : QuantFormat} {cout : Nat}
    {isPerTensor : Bool} {nd : OnnxNode} {zpOpt : Option (Array UInt8)}
    (hZpLower : resolveDeqZeroPoint quantInits xFmt cout isPerTensor (optionalInputName nd) = .ok zpOpt) :
    ((if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none) = none ∧ zpOpt = none) ∨
    (∃ zpName zpSpec,
      (if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none) = some zpName ∧
      onnxQuantInitLookup quantInits zpName = some zpSpec ∧
      (zpSpec.format != xFmt) = false ∧
      ((isPerTensor = true ∧ (zpSpec.shape != [] && zpSpec.shape != [1]) = false ∧
        (if (Array.replicate cout (decodeOnnxQuantZpByte xFmt (zpSpec.codes.get! 0))).all (· == 0) then none
         else some (Array.replicate cout (decodeOnnxQuantZpByte xFmt (zpSpec.codes.get! 0)))) = zpOpt) ∨
       (isPerTensor = false ∧ (zpSpec.shape != [cout]) = false ∧
        (if (Array.ofFn (n := cout) fun i => decodeOnnxQuantZpByte xFmt (zpSpec.codes.get! i.val)).all (· == 0) then none
         else some (Array.ofFn (n := cout) fun i => decodeOnnxQuantZpByte xFmt (zpSpec.codes.get! i.val))) = zpOpt))) := by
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
      by_cases hFmt : (zpSpec.format != xFmt) = true
      · simp [hFmt, throw, throwThe, MonadExceptOf.throw] at hZpLower
      · have hFmtF : (zpSpec.format != xFmt) = false := Bool.eq_false_iff.mpr hFmt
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

/-- Unified simulation for `DequantizeLinear` covering 4D `[Cout, Cin, Kh, Kw]`, 3D pointwise
    `[Cout, Cin, 1]`, and 2D `[Cout, Cin]` quantized weights under `evalOnnxNode`. -/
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
    obtain ⟨hShShape, hco, hci, hkh, hkw⟩ := resolveQuantWeightShape_props hShRes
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
        have hPTCases := checkDeqScaleMode_cases hPTLower
        have hZpCases := resolveDeqZeroPoint_cases hZpLower
        have hEvalDeq : evalOnnxDequantizeLinear opset inits quantInits envOnnx deqEnv nd =
            .ok ((outName, deqEntry) :: deqEnv) := by
          unfold evalOnnxDequantizeLinear
          simp only [hOpset19, hArity, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hAttrs,
            outName, hOutNe, hNotDupOnnx, hNotDupQD.1, hNotDupDeq, Bool.or_self,
            hXSpec, hOpset4]
          rcases hShShape with ⟨hShEq, hKProp⟩ | ⟨hShEq, rfl, rfl⟩ | ⟨hShEq, rfl, rfl⟩ <;>
          (first
            | (have hKBool : ((kh == 1 && kw == 1) || (kh == 3 && kw == 3)) = true := by
                 rcases hKProp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
               rw [hShEq] at hAxRange hPTCases ⊢
               simp only [hKBool, ↓reduceIte, pure, Except.pure, hAxRange, Bool.false_eq_true, hScaleSpec])
            | (rw [hShEq] at hAxRange hPTCases ⊢
               simp only [beq_self_eq_true, ↓reduceIte, pure, Except.pure, hAxRange, Bool.false_eq_true, hScaleSpec])
            | (rw [hShEq] at hAxRange hPTCases ⊢
               simp only [pure, Except.pure, hAxRange, Bool.false_eq_true, ↓reduceIte, hScaleSpec])) <;>
          (rcases hPTCases with ⟨h1, rfl⟩ | ⟨h1F, h2, h3F, rfl⟩ <;>
           (first
             | simp only [h1, ↓reduceIte, hNormSc]
             | simp only [h1F, h2, h3F, Bool.false_eq_true, ↓reduceIte, hNormSc]) <;>
           (rcases hZpCases with ⟨hZpNone, rfl⟩ | ⟨zpName, zpSpec, hZpSome, hZpSp, hFmtF, hZpBranch⟩
            · rw [hZpNone]; dsimp only
              dsimp only [qSpec] at hExt
              rw [hExt]
              simp only [deqEntry, qSpec, hShEq]
            · rw [hZpSome]; dsimp only; rw [hZpSp]; dsimp only
              simp only [hFmtF, Bool.false_eq_true, ↓reduceIte]
              rcases hZpBranch with ⟨hIpt, hZShF, hZpVal⟩ | ⟨hIpt, hZShF, hZpVal⟩ <;> first
                | (cases hIpt; done)
                | (simp only [hZShF, Bool.false_eq_true, ↓reduceIte]
                   split at hZpVal <;> rename_i hAll <;>
                     simp only [hAll, Bool.false_eq_true, ↓reduceIte] <;> subst hZpVal <;>
                     (dsimp only [qSpec] at hExt
                      rw [hExt]
                      simp only [deqEntry, qSpec, hShEq]))))
        have hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
            .ok (envOnnx, int64Inits, (outName, deqEntry) :: deqEnv) := by
          unfold evalOnnxNode
          simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ,
            hDisjDeq, hOp, hEvalDeq, pure, Except.pure]
        exact lowerDeqWeightStep_sim (baseName := baseName) (outName := outName) (wShape := xSpec.shape)
          hShShape ⟨hco, hci, hkh, hkw⟩ hExt hEvalNd hTail hRel hDeqRel hInit ih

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
    have hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
        .ok (envOnnx, (outName, spec) :: int64Inits, deqEnv) := by
      unfold evalOnnxNode
      simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ,
        hDisjDeq, hOp]
      unfold evalOnnxCastQuantToInt64
      simp only [hArity, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hAttrs,
        outName, hOutNe, hNotDupOnnx, hNotDupIQD.1.1, hNotDupIQD.1.2, hNotDupDeq, Bool.or_self,
        hQInit, hFmt, hOpset4, pure, Except.pure, spec, vals]
    obtain ⟨envOnnx', deqEnv', envCore', restNew, hEqAcc, hEvalRest, hOnnxRest, hRel', hDeqRel', hNNRest⟩ :=
      ih ((outName, spec) :: int64Inits) nextVid mp deqMp acc envOnnx deqEnv envCore
        hTail hRel hDeqRel hInit
    refine ⟨envOnnx', deqEnv', envCore', restNew, hEqAcc, ?_, hOnnxRest, hRel', hDeqRel', hNNRest⟩
    unfold evalOnnxNodes
    simp only [bind, Except.bind, hEvalNd]
    exact hEvalRest

/-- Unified simulation for palettized `Gather` covering 4D `[Cout, Cin, Kh, Kw]`, 3D pointwise
    `[Cout, Cin, 1]`, and 2D `[Cout, Cin]` indices under `evalOnnxNode`. -/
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
      obtain ⟨hShShape, hco, hci, hkh, hkw⟩ := resolveQuantWeightShape_props hIdxSh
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
        have hPosCC : (cout == 0 || cin == 0) = false := by
          simp [beq_false_of_ne (Nat.ne_of_gt hco), beq_false_of_ne (Nat.ne_of_gt hci)]
        have hEvalGather : evalOnnxGatherPal inits int64Inits quantInits envOnnx deqEnv nd =
            .ok ((outName, { shape := idxSpec.shape, qSpec := qSpec, qWeights := qWeights }) :: deqEnv) := by
          unfold evalOnnxGatherPal
          simp only [hArity, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hAxis,
            outName, hOutNe, hNotDupOnnx, hNotDupIQD.1.1, hNotDupIQD.1.2, hNotDupDeq, Bool.or_self,
            hDataSpec, hCbProps.1, hCbProps.2, pure, Except.pure, hPalSz, hPalFin, hIdxSpec]
          rcases hShShape with ⟨hSh4, hKProp⟩ | ⟨hSh3, rfl, rfl⟩ | ⟨hSh2, rfl, rfl⟩
          · have hKBool : ((kh == 1 && kw == 1) || (kh == 3 && kw == 3)) = true := by
              rcases hKProp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
            simp only [hSh4, hPosCC, hKBool, Bool.false_eq_true, ↓reduceIte, hIdxRange]
            dsimp only [qSpec, codes, palWords] at hExt
            rw [hExt]
          · simp only [hSh3, hPosCC, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hIdxRange]
            dsimp only [qSpec, codes, palWords] at hExt
            rw [hExt]
          · simp only [hSh2, hPosCC, Bool.false_eq_true, ↓reduceIte, hIdxRange]
            dsimp only [qSpec, codes, palWords] at hExt
            rw [hExt]
        have hEvalNd : evalOnnxNode opset inits quantInits int64Inits deqEnv envOnnx nd =
            .ok (envOnnx, int64Inits,
              (outName, { shape := idxSpec.shape, qSpec := qSpec, qWeights := qWeights }) :: deqEnv) := by
          unfold evalOnnxNode
          simp only [hDomOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hDisjI64, hDisjQ,
            hDisjDeq, hOp, hEvalGather, pure, Except.pure]
        exact lowerDeqWeightStep_sim (baseName := baseName) (outName := outName) (wShape := idxSpec.shape)
          hShShape ⟨hco, hci, hkh, hkw⟩ hExt hEvalNd hTail hRel hDeqRel hInit ih


end Vane.Proofs.E2E
