module
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimExtendedBase
import Vane.Proofs.E2E.SimExtendedBaseOutNorm
public import Vane.Proofs.E2E.SimExtendedBaseLift
import Vane.Proofs.E2E.SimExtendedBaseLiftConv
import Vane.Proofs.E2E.SimExtendedBaseLiftNorm

public section

/-!
# Split submodule of `SimExtendedBase`/`SimDenseConvT1D` (Vane/Proofs/E2E/SimExtendedBaseLiftFinal.lean)

Content moved verbatim from the original monolithic module.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Spec
open Vane.Proofs.ProofHelpers

private theorem evalOnnxMatMul_lift {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hM : evalOnnxMatMul envSub nd = .ok envSub') :
    ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxMatMul envFull nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  unfold evalOnnxMatMul at hM ⊢
  (obtain ⟨hIO, h5⟩ := except_ite_throw_any hM); (obtain ⟨hAt, h6⟩ := except_ite_throw_any h5); (obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); (obtain ⟨_, h8⟩ := except_ite_throw_any h7)
  cases hA : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hA] at h8 | some a =>
  rw [hA] at h8
  cases hB : onnxValEnvLookup envSub nd.inputs[1]! with | none => simp [hB] at h8 | some b =>
  rw [hB] at h8
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hFr0 : (onnxValEnvLookup envFull nd.outputs[0]!).isSome = false :=
    hFrOut _ (by rw [array_toList_singleton hOut]; simp)
  simp only [hIO, hAt, hNe, hFr0, Bool.false_eq_true, ↓reduceIte, hEnv _ _ hA, hEnv _ _ hB]
  rcases a with ⟨aSh, aData⟩; rcases b with ⟨bSh, bData⟩; dsimp only at h8 ⊢
  split at h8
  · split at h8
    · rename_i hKeq; simp only [hKeq, ↓reduceDIte]
      split at h8
      · rename_i y3 hEv; simp only [hEv]
        split at h8
        · rename_i hYSh; cases h8; exact ⟨_, rfl, by simp only [hYSh, ↓reduceDIte]; rfl⟩
        · cases h8
      · cases h8
    · cases h8
  · (obtain ⟨hC, h9⟩ := except_ite_throw_any h8); simp only [hC, Bool.false_eq_true, ↓reduceIte]
    split at h9
    · rename_i y _; cases h9; exact ⟨y, rfl, rfl⟩
    · cases h9
  · (obtain ⟨hC, h9⟩ := except_ite_throw_any h8); simp only [hC, Bool.false_eq_true, ↓reduceIte]
    split at h9
    · rename_i hPos; simp only [hPos, ↓reduceDIte]
      split at h9
      · rename_i y hEv; cases h9; exact ⟨y, rfl, by simp only [hEv]; rfl⟩
      · cases h9
    · cases h9
  · (obtain ⟨hC, h9⟩ := except_ite_throw_any h8); simp only [hC, Bool.false_eq_true, ↓reduceIte]
    split at h9
    · rename_i y _; cases h9; exact ⟨y, rfl, rfl⟩
    · cases h9
  · (obtain ⟨hC, h9⟩ := except_ite_throw_any h8); simp only [hC, Bool.false_eq_true, ↓reduceIte]
    split at h9
    · rename_i hPos; simp only [hPos, ↓reduceDIte]
      split at h9
      · rename_i y hEv; cases h9; exact ⟨y, rfl, by simp only [hEv]; rfl⟩
      · cases h9
    · cases h9
  · cases h8

set_option maxHeartbeats 800000 in
/-- Lift any successful `evalOnnxNode` step from `(fp16Sub, envSub)` to `(fp16Full, envFull)`
    preserving the exact newly prepended bindings (`addedEnv`), `i64'`, and `deq'`. -/
theorem evalOnnxNode_env_lift
    {opset : Int} {fp16Sub fp16Full : List OnnxInitSpec}
    {q : OnnxQuantInitMap} {i64 i64' : OnnxInt64InitMap}
    {deq deq' : OnnxDeqWeightMap} {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hExt : OnnxNodeEnvExtends fp16Sub fp16Full envSub envFull nd.outputs.toList)
    (hOk : evalOnnxNode opset fp16Sub q i64 deq envSub nd = .ok (envSub', i64', deq')) :
    ∃ added : OnnxValEnv,
      envSub' = added ++ envSub ∧
      (∀ p ∈ added, p.1 ∈ nd.outputs.toList) ∧
      evalOnnxNode opset fp16Full q i64 deq envFull nd = .ok (added ++ envFull, i64', deq') := by
  obtain ⟨hFp, hEnv, hFrOut⟩ := hExt
  have hUnf := hOk
  unfold evalOnnxNode at hUnf
  (obtain ⟨hDom, h1⟩ := except_ite_throw_any hUnf)
  (obtain ⟨_, hDI64, h2⟩ := except_bind_ok h1)
  (obtain ⟨_, hDQ, h3⟩ := except_bind_ok h2)
  (obtain ⟨_, hDDeq, h4⟩ := except_bind_ok h3)
  have hFr0 : nd.outputs.size = 1 → (onnxValEnvLookup envFull nd.outputs[0]!).isSome = false := by
    intro hSz; exact hFrOut _ (by rw [array_toList_singleton hSz]; simp)
  have hMem1 : ∀ (y : TensorVal UInt16), nd.outputs.size = 1 →
      ∀ p ∈ ([(nd.outputs[0]!, y)] : OnnxValEnv), p.1 ∈ nd.outputs.toList := by
    intro y hSz p hp
    simp only [List.mem_singleton] at hp; subst hp
    rw [array_toList_singleton hSz]; simp
  unfold evalOnnxNode
  simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte, hDI64, hDQ, hDDeq]
  generalize hOp : nd.opType = opStr at h4 ⊢
  split at h4
  -- Relu
  · (obtain ⟨hIO, h5⟩ := except_ite_throw_any h4); (obtain ⟨hAt, h6⟩ := except_ite_throw_any h5); (obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); (obtain ⟨_, h8⟩ := except_ite_throw_any h7)
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h8 | some x =>
    simp only [hX, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h8
    rcases h8 with ⟨rfl, rfl, rfl⟩
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    exact ⟨[(nd.outputs[0]!, _)], rfl, hMem1 _ hOut, by simp [hIO, hAt, hNe, hFr0 hOut, hEnv _ _ hX]⟩
  -- Clip
  · (obtain ⟨hIO, h5⟩ := except_ite_throw_any h4); (obtain ⟨hAt, h6⟩ := except_ite_throw_any h5); (obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); (obtain ⟨_, h8⟩ := except_ite_throw_any h7)
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h8 | some x =>
    simp only [hX] at h8
    cases hMn : onnxValEnvLookup envSub nd.inputs[1]! with | none => simp [hMn] at h8 | some mn =>
    simp only [hMn] at h8
    cases hMx : onnxValEnvLookup envSub nd.inputs[2]! with | none => simp [hMx] at h8 | some mx =>
    simp only [hMx] at h8
    split at h8
    · rename_i hMnSh hMxSh
      (obtain ⟨tri, hRes, hP⟩ := except_bind_ok h8); rcases tri with ⟨spec, lo, hi⟩; cases hP
      have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
      exact ⟨[(nd.outputs[0]!, _)], rfl, hMem1 _ hOut, by
        simp [hIO, hAt, hNe, hFr0 hOut, hEnv _ _ hX, hEnv _ _ hMn, hEnv _ _ hMx, hMnSh, hMxSh, hRes]
        split <;> simp_all⟩
    · cases h8
  -- Sub
  · (obtain ⟨env1, hBin, hP⟩ := except_bind_ok h4); cases hP
    have hOut : nd.outputs.size = 1 := by
      have hU := hBin; unfold evalOnnxPeBinary at hU; (obtain ⟨hIO, _⟩ := except_ite_throw_any hU)
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    obtain ⟨z, rfl, hFull⟩ := evalOnnxPeBinary_lift hEnv hFrOut hBin
    exact ⟨[(nd.outputs[0]!, z)], rfl, hMem1 z hOut, by simp [hFull]⟩
  -- Add
  · (obtain ⟨env1, hBin, hP⟩ := except_bind_ok h4); cases hP
    have hOut : nd.outputs.size = 1 := by
      have hU := hBin; unfold evalOnnxPeBinary at hU; (obtain ⟨hIO, _⟩ := except_ite_throw_any hU)
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    obtain ⟨z, rfl, hFull⟩ := evalOnnxPeBinary_lift hEnv hFrOut hBin
    exact ⟨[(nd.outputs[0]!, z)], rfl, hMem1 z hOut, by simp [hFull]⟩
  -- Mul
  · (obtain ⟨env1, hBin, hP⟩ := except_bind_ok h4); cases hP
    have hOut : nd.outputs.size = 1 := by
      have hU := hBin; unfold evalOnnxPeBinary at hU; (obtain ⟨hIO, _⟩ := except_ite_throw_any hU)
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    obtain ⟨z, rfl, hFull⟩ := evalOnnxPeBinary_lift hEnv hFrOut hBin
    exact ⟨[(nd.outputs[0]!, z)], rfl, hMem1 z hOut, by simp [hFull]⟩
  -- Div
  · (obtain ⟨env1, hBin, hP⟩ := except_bind_ok h4); cases hP
    have hOut : nd.outputs.size = 1 := by
      have hU := hBin; unfold evalOnnxPeBinary at hU; (obtain ⟨hIO, _⟩ := except_ite_throw_any hU)
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    obtain ⟨z, rfl, hFull⟩ := evalOnnxPeBinary_lift hEnv hFrOut hBin
    exact ⟨[(nd.outputs[0]!, z)], rfl, hMem1 z hOut, by simp [hFull]⟩
  -- Sigmoid
  · (obtain ⟨env1, hU, hP⟩ := except_bind_ok h4); cases hP
    unfold evalOnnxSigmoid at hU
    (obtain ⟨hIO, h5⟩ := except_ite_throw_any hU); (obtain ⟨hAt, h6⟩ := except_ite_throw_any h5); (obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); (obtain ⟨_, h8⟩ := except_ite_throw_any h7)
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h8 | some x =>
    simp only [hX, except_bind_pure] at h8
    split at h8
    · rename_i hV
      split at h8
      · rename_i y hEv; cases h8
        exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [evalOnnxSigmoid, hIO, hAt, hNe, hFr0 hOut, hEnv _ _ hX, hV, hEv]; rfl⟩
      · cases h8
    · rename_i hV
      (obtain ⟨y, hY, hP2⟩ := except_map_ok h8); subst hP2
      exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [evalOnnxSigmoid, hIO, hAt, hNe, hFr0 hOut, hEnv _ _ hX, hV, hY]; rfl⟩
  -- Tanh
  · (obtain ⟨env1, hU, hP⟩ := except_bind_ok h4); cases hP
    unfold evalOnnxTanh at hU
    (obtain ⟨hOp6, h4b⟩ := except_ite_prop_throw_any hU); (obtain ⟨hIO, h5⟩ := except_ite_throw_any h4b); (obtain ⟨hAt, h6⟩ := except_ite_throw_any h5); (obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); (obtain ⟨_, h8⟩ := except_ite_throw_any h7)
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h8 | some x =>
    simp only [hX] at h8; (obtain ⟨y, hY, hP2⟩ := except_map_ok h8); subst hP2
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [evalOnnxTanh, hOp6, hIO, hAt, hNe, hFr0 hOut, hEnv _ _ hX, hY]; rfl⟩
  -- HardSigmoid
  · (obtain ⟨env1, hU, hP⟩ := except_bind_ok h4); cases hP
    unfold evalOnnxHardSigmoid at hU
    (obtain ⟨hIO, h5⟩ := except_ite_throw_any hU); (obtain ⟨ab, hAt, h6⟩ := except_bind_ok h5); (obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); (obtain ⟨_, h8⟩ := except_ite_throw_any h7)
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h8 | some x =>
    simp only [hX] at h8; (obtain ⟨_, hV, h8b⟩ := except_bind_ok h8)
    split at h8b
    · rename_i y hEv; cases h8b
      exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [evalOnnxHardSigmoid, hIO, hAt, hNe, hFr0 hOut, hEnv _ _ hX, hV, hEv, bind, Except.bind, pure, Except.pure]⟩
    · cases h8b
  -- HardSwish
  · (obtain ⟨env1, hU, hP⟩ := except_bind_ok h4); cases hP
    unfold evalOnnxHardSwish at hU
    (obtain ⟨hIO, h5⟩ := except_ite_throw_any hU); (obtain ⟨hAt, h6⟩ := except_ite_throw_any h5); (obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); (obtain ⟨_, h8⟩ := except_ite_throw_any h7)
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h8 | some x =>
    simp only [hX] at h8; (obtain ⟨_, hV, h8b⟩ := except_bind_ok h8)
    split at h8b
    · rename_i h1 hEv1
      split at h8b
      · rename_i y hEv2; cases h8b
        exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [evalOnnxHardSwish, hIO, hAt, hNe, hFr0 hOut, hEnv _ _ hX, hV, hEv1, hEv2, bind, Except.bind, pure, Except.pure]⟩
      · cases h8b
    · cases h8b
  -- Gelu
  · (obtain ⟨env1, hU, hP⟩ := except_bind_ok h4); cases hP
    unfold evalOnnxGelu at hU
    (obtain ⟨hOp20, h4b⟩ := except_ite_prop_throw_any hU); (obtain ⟨hIO, h5⟩ := except_ite_throw_any h4b); (obtain ⟨app, hAt, h6⟩ := except_bind_ok h5); (obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); (obtain ⟨_, h8⟩ := except_ite_throw_any h7)
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h8 | some x =>
    simp only [hX] at h8; (obtain ⟨y, hY, hP2⟩ := except_map_ok h8); subst hP2
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [evalOnnxGelu, hOp20, hIO, hAt, hNe, hFr0 hOut, hEnv _ _ hX, hY]; rfl⟩
  -- Reciprocal
  · (obtain ⟨env1, hU, hP⟩ := except_bind_ok h4); cases hP
    unfold evalOnnxReciprocal at hU
    (obtain ⟨hIO, h5⟩ := except_ite_throw_any hU); (obtain ⟨hAt, h6⟩ := except_ite_throw_any h5); (obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); (obtain ⟨_, h8⟩ := except_ite_throw_any h7)
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h8 | some x =>
    simp only [hX] at h8; (obtain ⟨y, hY, hP2⟩ := except_map_ok h8); subst hP2
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [evalOnnxReciprocal, hIO, hAt, hNe, hFr0 hOut, hEnv _ _ hX, hY]; rfl⟩
  -- Sqrt
  · (obtain ⟨env1, hU, hP⟩ := except_bind_ok h4); cases hP
    unfold evalOnnxSqrt at hU
    (obtain ⟨hIO, h5⟩ := except_ite_throw_any hU); (obtain ⟨hAt, h6⟩ := except_ite_throw_any h5); (obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); (obtain ⟨_, h8⟩ := except_ite_throw_any h7)
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h8 | some x =>
    simp only [hX] at h8; (obtain ⟨y, hY, hP2⟩ := except_map_ok h8); subst hP2
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [evalOnnxSqrt, hIO, hAt, hNe, hFr0 hOut, hEnv _ _ hX, hY]; rfl⟩
  -- Neg
  · (obtain ⟨env1, hU, hP⟩ := except_bind_ok h4); cases hP
    unfold evalOnnxNeg at hU
    (obtain ⟨hOp6, h4b⟩ := except_ite_prop_throw_any hU); (obtain ⟨hIO, h5⟩ := except_ite_throw_any h4b); (obtain ⟨hAt, h6⟩ := except_ite_throw_any h5); (obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); (obtain ⟨_, h8⟩ := except_ite_throw_any h7)
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h8 | some x =>
    simp only [hX] at h8; (obtain ⟨y, hY, hP2⟩ := except_map_ok h8); subst hP2
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [evalOnnxNeg, hOp6, hIO, hAt, hNe, hFr0 hOut, hEnv _ _ hX, hY]; rfl⟩
  -- DequantizeLinear
  · (obtain ⟨deq1, hDq, hP⟩ := except_bind_ok h4); cases hP
    unfold evalOnnxDequantizeLinear at hDq
    (obtain ⟨hOp19, h5⟩ := except_ite_prop_throw_any hDq); (obtain ⟨hIO, h6⟩ := except_ite_throw_any h5); (obtain ⟨attrs, hAt, h6b⟩ := except_bind_ok h6)
    (obtain ⟨hNe, h7⟩ := except_ite_throw_any h6b); (obtain ⟨hNotDup, h8⟩ := except_ite_throw_any h7)
    cases hQIn : onnxQuantInitLookup q nd.inputs[0]! with | none => simp [hQIn] at h8 | some qSpec =>
    simp only [hQIn] at h8
    (obtain ⟨hFmt21, h8b⟩ := except_ite_throw_any h8)
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    have hNDf : ((onnxValEnvLookup envFull nd.outputs[0]!).isSome || (onnxQuantInitLookup q nd.outputs[0]!).isSome ||
        (onnxDeqWeightLookup deq nd.outputs[0]!).isSome) = false := by
      simp only [Bool.or_eq_false_iff] at hNotDup ⊢; exact ⟨⟨hFr0 hOut, hNotDup.1.2⟩, hNotDup.2⟩
    refine ⟨[], rfl, (fun _ hm => by cases hm), ?_⟩
    simp only [evalOnnxDequantizeLinear, bind, Except.bind, pure, Except.pure,
      hOp19, hIO, hAt, hNe, hNDf, hFmt21, Bool.false_eq_true, ↓reduceIte, hQIn]
    rcases qSpec with ⟨qNm, qFmt, qSh, qCodes, qSz⟩; dsimp only at h8b ⊢
    split at h8b
    · rcases except_ite_cases h8b with ⟨hK13, h8b'⟩ | ⟨_, h8b'⟩
      · simp only [hK13, ↓reduceIte, except_bind_pure] at h8b' ⊢
        ((try dsimp only at h8b'); obtain ⟨hAxR, h8c⟩ := except_ite_throw_any h8b')
        cases hSc : onnxFp16InitLookup fp16Sub nd.inputs[1]! with | none => simp [hSc, throw, MonadExcept.throw] at h8c | some scSpec =>
        simp only [hSc] at h8c
        simp only [hAxR, Bool.false_eq_true, ↓reduceIte, hFp _ _ hSc]
        simpa [bind, Except.bind, pure, Except.pure] using congrArg (· >>= fun d => Except.ok (envFull, i64, d)) h8c
      · simp only [throw, MonadExcept.throw, bind, Except.bind] at h8b'; cases h8b'
    · rcases except_ite_cases h8b with ⟨hK1, h8b'⟩ | ⟨_, h8b'⟩
      · simp only [hK1, ↓reduceIte, except_bind_pure] at h8b' ⊢
        ((try dsimp only at h8b'); obtain ⟨hAxR, h8c⟩ := except_ite_throw_any h8b')
        cases hSc : onnxFp16InitLookup fp16Sub nd.inputs[1]! with | none => simp [hSc, throw, MonadExcept.throw] at h8c | some scSpec =>
        simp only [hSc] at h8c
        simp only [hAxR, Bool.false_eq_true, ↓reduceIte, hFp _ _ hSc]
        simpa [bind, Except.bind, pure, Except.pure] using congrArg (· >>= fun d => Except.ok (envFull, i64, d)) h8c
      · simp only [throw, MonadExcept.throw, bind, Except.bind] at h8b'; cases h8b'
    · simp only [except_bind_pure] at h8b ⊢
      (obtain ⟨hAxR, h8c⟩ := except_ite_throw_any h8b)
      cases hSc : onnxFp16InitLookup fp16Sub nd.inputs[1]! with | none => simp [hSc, throw, MonadExcept.throw] at h8c | some scSpec =>
      simp only [hSc] at h8c
      simp only [hAxR, Bool.false_eq_true, ↓reduceIte, hFp _ _ hSc]
      simpa [bind, Except.bind, pure, Except.pure] using congrArg (· >>= fun d => Except.ok (envFull, i64, d)) h8c
    · simp only [throw, MonadExcept.throw, bind, Except.bind] at h8b; cases h8b
  -- Cast
  · (obtain ⟨i64_1, hCast, hP⟩ := except_bind_ok h4); cases hP
    unfold evalOnnxCastQuantToInt64 at hCast
    (obtain ⟨hIO, h6⟩ := except_ite_throw_any hCast); (obtain ⟨_, hTo, h7⟩ := except_bind_ok h6)
    (obtain ⟨hNe, h8⟩ := except_ite_throw_any h7); (obtain ⟨hNotDup, h9⟩ := except_ite_throw_any h8)
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    have hNDf : ((onnxValEnvLookup envFull nd.outputs[0]!).isSome || (onnxInt64EnvLookup i64 nd.outputs[0]!).isSome ||
        (onnxQuantInitLookup q nd.outputs[0]!).isSome || (onnxDeqWeightLookup deq nd.outputs[0]!).isSome) = false := by
      simp only [Bool.or_eq_false_iff] at hNotDup ⊢; exact ⟨⟨⟨hFr0 hOut, hNotDup.1.1.2⟩, hNotDup.1.2⟩, hNotDup.2⟩
    refine ⟨[], rfl, (fun _ hm => by cases hm), ?_⟩
    simp only [evalOnnxCastQuantToInt64, bind, Except.bind, pure, Except.pure,
      hIO, hTo, hNe, hNDf, Bool.false_eq_true, ↓reduceIte]
    simpa [bind, Except.bind, pure, Except.pure] using congrArg (· >>= fun x => Except.ok (envFull, x, deq)) h9
  -- Gather
  · (obtain ⟨deq1, hG, hP⟩ := except_bind_ok h4); cases hP
    unfold evalOnnxGatherPal at hG
    (obtain ⟨hIO, h5⟩ := except_ite_throw_any hG); (obtain ⟨_, hAx, h6⟩ := except_bind_ok h5); (obtain ⟨hNe, h7⟩ := except_ite_throw_any h6)
    (obtain ⟨hNotDup, h8⟩ := except_ite_throw_any h7)
    cases hLut : onnxFp16InitLookup fp16Sub nd.inputs[0]! with | none => simp [hLut] at h8 | some lutSpec =>
    simp only [hLut] at h8
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    have hNDf : ((onnxValEnvLookup envFull nd.outputs[0]!).isSome || (onnxInt64EnvLookup i64 nd.outputs[0]!).isSome ||
        (onnxQuantInitLookup q nd.outputs[0]!).isSome || (onnxDeqWeightLookup deq nd.outputs[0]!).isSome) = false := by
      simp only [Bool.or_eq_false_iff] at hNotDup ⊢; exact ⟨⟨⟨hFr0 hOut, hNotDup.1.1.2⟩, hNotDup.1.2⟩, hNotDup.2⟩
    refine ⟨[], rfl, (fun _ hm => by cases hm), ?_⟩
    simp only [evalOnnxGatherPal, bind, Except.bind, pure, Except.pure,
      hIO, hAx, hNe, hNDf, Bool.false_eq_true, ↓reduceIte, hFp _ _ hLut]
    simpa [bind, Except.bind, pure, Except.pure] using congrArg (· >>= fun d => Except.ok (envFull, i64, d)) h8
  -- Conv
  · have hC3 : ∀ (hEq3F : (if nd.inputs.size ≥ 1 then match onnxValEnvLookup envFull nd.inputs[0]! with | some x => x.shape.length == 3 | none => false else false) = true),
        (if (decide (nd.inputs.size ≥ 2) && (onnxDeqWeightLookup deq nd.inputs[1]!).isSome) = true then
          evalOnnxConvQuant1D fp16Sub envSub deq nd >>= fun env' => pure (env', i64, deq)
         else evalOnnxConv1D fp16Sub envSub nd >>= fun env' => pure (env', i64, deq)) = Except.ok (envSub', i64', deq') →
        ∃ added, envSub' = added ++ envSub ∧
          (∀ p ∈ added, p.1 ∈ nd.outputs.toList) ∧
          (if (if nd.inputs.size ≥ 1 then match onnxValEnvLookup envFull nd.inputs[0]! with | some x => x.shape.length == 3 | none => false else false) = true then
            if (decide (nd.inputs.size ≥ 2) && (onnxDeqWeightLookup deq nd.inputs[1]!).isSome) = true then
              evalOnnxConvQuant1D fp16Full envFull deq nd >>= fun env' => pure (env', i64, deq)
            else evalOnnxConv1D fp16Full envFull nd >>= fun env' => pure (env', i64, deq)
          else
            if (decide (nd.inputs.size ≥ 2) && (onnxDeqWeightLookup deq nd.inputs[1]!).isSome) = true then
              evalOnnxConvQuant fp16Full envFull deq nd >>= fun env' => pure (env', i64, deq)
            else evalOnnxConv2D envFull nd >>= fun env' => pure (env', i64, deq)) = Except.ok (added ++ envFull, i64', deq') := by
      intro hEq3F hSub
      split at hSub
      · rename_i hDW; (obtain ⟨e1, hC, hP⟩ := except_bind_ok hSub); cases hP
        have hOut : nd.outputs.size = 1 := by
          have hU := hC; unfold evalOnnxConvQuant1D at hU; (obtain ⟨hIO, _⟩ := except_ite_throw_any hU)
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
        obtain ⟨y, rfl, hF⟩ := evalOnnxConvQuant1D_lift hFp hEnv hFrOut hC
        exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp only [hEq3F, hDW, ↓reduceIte, hF, except_bind_ok_eq]; rfl⟩
      · rename_i hDW; (obtain ⟨e1, hC, hP⟩ := except_bind_ok hSub); cases hP
        have hOut : nd.outputs.size = 1 := by
          have hU := hC; unfold evalOnnxConv1D at hU; (obtain ⟨hIO, _⟩ := except_ite_throw_any hU)
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
        obtain ⟨y, rfl, hF⟩ := evalOnnxConv1D_lift hFp hEnv hFrOut hC
        exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp only [hEq3F, hDW, ↓reduceIte, hF, except_bind_ok_eq]; rfl⟩
    have hC2 : (if nd.inputs.size ≥ 1 then match onnxValEnvLookup envSub nd.inputs[0]! with | some x => x.shape.length == 3 | none => false else false) = false →
        (if (decide (nd.inputs.size ≥ 2) && (onnxDeqWeightLookup deq nd.inputs[1]!).isSome) = true then
          evalOnnxConvQuant fp16Sub envSub deq nd >>= fun env' => pure (env', i64, deq)
         else evalOnnxConv2D envSub nd >>= fun env' => pure (env', i64, deq)) = Except.ok (envSub', i64', deq') →
        ∃ added, envSub' = added ++ envSub ∧
          (∀ p ∈ added, p.1 ∈ nd.outputs.toList) ∧
          (if (if nd.inputs.size ≥ 1 then match onnxValEnvLookup envFull nd.inputs[0]! with | some x => x.shape.length == 3 | none => false else false) = true then
            if (decide (nd.inputs.size ≥ 2) && (onnxDeqWeightLookup deq nd.inputs[1]!).isSome) = true then
              evalOnnxConvQuant1D fp16Full envFull deq nd >>= fun env' => pure (env', i64, deq)
            else evalOnnxConv1D fp16Full envFull nd >>= fun env' => pure (env', i64, deq)
          else
            if (decide (nd.inputs.size ≥ 2) && (onnxDeqWeightLookup deq nd.inputs[1]!).isSome) = true then
              evalOnnxConvQuant fp16Full envFull deq nd >>= fun env' => pure (env', i64, deq)
            else evalOnnxConv2D envFull nd >>= fun env' => pure (env', i64, deq)) = Except.ok (added ++ envFull, i64', deq') := by
      intro hIs3D hSub
      split at hSub
      · rename_i hDW; (obtain ⟨e1, hC, hP⟩ := except_bind_ok hSub); cases hP
        have hOut : nd.outputs.size = 1 := by
          have hU := hC; unfold evalOnnxConvQuant at hU; (obtain ⟨hIO, _⟩ := except_ite_throw_any hU)
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
        have hIn1 : nd.inputs.size ≥ 1 := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hDW; omega
        have hX0Some : ∃ x0, onnxValEnvLookup envSub nd.inputs[0]! = some x0 := by
          have hU := hC; unfold evalOnnxConvQuant at hU
          (obtain ⟨_, h5⟩ := except_ite_throw_any hU); (obtain ⟨_, h6⟩ := except_ite_throw_any h5); (obtain ⟨_, h7⟩ := except_ite_throw_any h6)
          cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h7 | some x0 => exact ⟨x0, rfl⟩
        obtain ⟨x0, hX0⟩ := hX0Some
        have hEq3F : (if nd.inputs.size ≥ 1 then match onnxValEnvLookup envFull nd.inputs[0]! with | some x => x.shape.length == 3 | none => false else false) = false := by
          simp only [hIn1, ↓reduceIte, hEnv _ _ hX0]; simpa [hIn1, hX0] using hIs3D
        obtain ⟨y, rfl, hF⟩ := evalOnnxConvQuant_lift hFp hEnv hFrOut hC
        exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp only [hEq3F, hDW, Bool.false_eq_true, ↓reduceIte, hF, except_bind_ok_eq]; rfl⟩
      · rename_i hDW; (obtain ⟨e1, hC, hP⟩ := except_bind_ok hSub); cases hP
        have hOut : nd.outputs.size = 1 := by
          have hU := hC; unfold evalOnnxConv2D at hU; (obtain ⟨hIO, _⟩ := except_ite_throw_any hU)
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
        have hX0Some : nd.inputs.size ≥ 1 ∧ ∃ x0, onnxValEnvLookup envSub nd.inputs[0]! = some x0 := by
          have hU := hC; unfold evalOnnxConv2D at hU
          (obtain ⟨hIO, h5⟩ := except_ite_throw_any hU); (obtain ⟨_, h6⟩ := except_ite_throw_any h5); (obtain ⟨_, h7⟩ := except_ite_throw_any h6)
          have hIn1 : nd.inputs.size ≥ 1 := by
            simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hIO; omega
          cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h7 | some x0 => exact ⟨hIn1, x0, rfl⟩
        obtain ⟨hIn1, x0, hX0⟩ := hX0Some
        have hEq3F : (if nd.inputs.size ≥ 1 then match onnxValEnvLookup envFull nd.inputs[0]! with | some x => x.shape.length == 3 | none => false else false) = false := by
          simp only [hIn1, ↓reduceIte, hEnv _ _ hX0]; simpa [hIn1, hX0] using hIs3D
        obtain ⟨y, rfl, hF⟩ := evalOnnxConv2D_lift hEnv hFrOut hC
        exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp only [hEq3F, hDW, Bool.false_eq_true, ↓reduceIte, hF, except_bind_ok_eq]; rfl⟩
    by_cases hG1 : nd.inputs.size ≥ 1
    · cases hX0 : onnxValEnvLookup envSub nd.inputs[0]! with
      | none =>
        have hF : (if nd.inputs.size ≥ 1 then match onnxValEnvLookup envSub nd.inputs[0]! with | some x => x.shape.length == 3 | none => false else false) = false := by
          simp [hG1, hX0]
        simp only [hG1, ↓reduceIte, hX0, Bool.false_eq_true] at h4
        exact hC2 hF h4
      | some x0 =>
        cases hL3 : (x0.shape.length == 3) with
        | true =>
          have hT : (if nd.inputs.size ≥ 1 then match onnxValEnvLookup envFull nd.inputs[0]! with | some x => x.shape.length == 3 | none => false else false) = true := by
            simp [hG1, hEnv _ _ hX0, hL3]
          simp only [hG1, ↓reduceIte, hX0, hL3] at h4
          exact hC3 hT h4
        | false =>
          have hF : (if nd.inputs.size ≥ 1 then match onnxValEnvLookup envSub nd.inputs[0]! with | some x => x.shape.length == 3 | none => false else false) = false := by
            simp [hG1, hX0, hL3]
          simp only [hG1, ↓reduceIte, hX0, hL3, Bool.false_eq_true] at h4
          exact hC2 hF h4
    · have hF : (if nd.inputs.size ≥ 1 then match onnxValEnvLookup envSub nd.inputs[0]! with | some x => x.shape.length == 3 | none => false else false) = false := by
        simp [hG1]
      simp only [hG1, ↓reduceIte, Bool.false_eq_true] at h4
      exact hC2 hF h4
  -- Gemm
  · split at h4
    · rename_i hDW; (obtain ⟨env1, hG, hP⟩ := except_bind_ok h4); cases hP
      have hOut : nd.outputs.size = 1 := by
        have hU := hG; unfold evalOnnxGemmQuant at hU; (obtain ⟨hIO, _⟩ := except_ite_throw_any hU)
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
      obtain ⟨y, rfl, hF⟩ := evalOnnxGemmQuant_lift hFp hEnv hFrOut hG
      exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [hDW, hF]⟩
    · rename_i hDW; (obtain ⟨env1, hG, hP⟩ := except_bind_ok h4); cases hP
      have hOut : nd.outputs.size = 1 := by
        have hU := hG; unfold evalOnnxGemm at hU; (obtain ⟨hIO, _⟩ := except_ite_throw_any hU)
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
      obtain ⟨y, rfl, hF⟩ := evalOnnxGemm_lift hEnv hFrOut hG
      exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [hDW, hF]⟩
  -- GlobalAveragePool
  · (obtain ⟨hIO, h5⟩ := except_ite_throw_any h4); (obtain ⟨hAt, h6⟩ := except_ite_throw_any h5); (obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); (obtain ⟨_, h8⟩ := except_ite_throw_any h7)
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h8 | some x =>
    simp only [hX] at h8
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    split at h8
    · rename_i hXSh
      (obtain ⟨hRng, h9⟩ := except_ite_throw_any h8)
      split at h9
      · rename_i y hEv; cases h9
        exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [hIO, hAt, hNe, hFr0 hOut, hEnv _ _ hX, hXSh, hRng, hEv]⟩
      · cases h9
    · cases h8
  -- ReduceMean
  · (obtain ⟨env1, hR, hP⟩ := except_bind_ok h4); cases hP
    have hOut : nd.outputs.size = 1 := by
      have hU := hR; unfold evalOnnxReduceMean at hU; (obtain ⟨_, h5⟩ := except_ite_prop_throw_any hU); (obtain ⟨hO, _⟩ := except_ite_throw_any h5)
      simpa [bne_eq_false_iff_eq] using hO
    obtain ⟨y, rfl, hF⟩ := evalOnnxReduceMean_lift hEnv hFrOut hR
    exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [hF]⟩
  -- Softmax
  · (obtain ⟨env1, hR, hP⟩ := except_bind_ok h4); cases hP
    unfold evalOnnxSoftmax at hR
    (obtain ⟨hOp1, h5⟩ := except_ite_prop_throw_any hR); (obtain ⟨hIO, h6⟩ := except_ite_throw_any h5); (obtain ⟨ax1, hAt, h7⟩ := except_bind_ok h6)
    (obtain ⟨hNe, h8⟩ := except_ite_throw_any h7); (obtain ⟨_, h9⟩ := except_ite_throw_any h8)
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h9 | some x =>
    simp only [hX] at h9
    (obtain ⟨hRk, h10⟩ := except_ite_throw_any h9)
    (obtain ⟨v1, hs1, h11⟩ := except_bind_ok h10); (obtain ⟨v2, hs2, h12⟩ := except_bind_ok h11); (obtain ⟨v3, hs3, h13⟩ := except_bind_ok h12)
    (obtain ⟨v4, hs4, h14⟩ := except_bind_ok h13); (obtain ⟨y, hEv, hP2⟩ := except_map_ok h14); subst hP2
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    refine ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, ?_⟩
    unfold evalOnnxSoftmax
    simp only [hOp1, hIO, Bool.false_eq_true, ↓reduceIte]
    rw [hAt]; simp only [except_bind_ok_eq, hNe, hFr0 hOut, Bool.false_eq_true, ↓reduceIte, hEnv _ _ hX]
    rw [hRk]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hs1]; simp only [except_bind_ok_eq]; rw [hs2]; simp only [except_bind_ok_eq]
    rw [hs3]; simp only [except_bind_ok_eq]; rw [hs4]; simp only [except_bind_ok_eq]
    rw [hEv]; rfl
  -- LayerNormalization
  · (obtain ⟨env1, hR, hP⟩ := except_bind_ok h4); cases hP
    have hOut : nd.outputs.size = 1 := by
      have hU := hR; unfold evalOnnxLayerNorm at hU; (obtain ⟨_, h5⟩ := except_ite_prop_throw_any hU); (obtain ⟨hIO, _⟩ := except_ite_throw_any h5)
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    obtain ⟨y, rfl, hF⟩ := evalOnnxLayerNorm_lift hEnv hFrOut hR
    exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [hF]⟩
  -- RMSNormalization
  · (obtain ⟨env1, hR, hP⟩ := except_bind_ok h4); cases hP
    unfold evalOnnxRmsNorm at hR
    (obtain ⟨hOp23, h5⟩ := except_ite_prop_throw_any hR); (obtain ⟨hIO, h6⟩ := except_ite_throw_any h5); (obtain ⟨at1, hAt, h6b⟩ := except_bind_ok h6)
    (obtain ⟨hE1, h6c⟩ := except_ite_throw_any h6b); (obtain ⟨hE2, h7⟩ := except_ite_throw_any h6c)
    (obtain ⟨hNe, h8⟩ := except_ite_throw_any h7); (obtain ⟨_, h9⟩ := except_ite_throw_any h8)
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h9 | some x =>
    simp only [hX] at h9
    cases hS : onnxValEnvLookup envSub nd.inputs[1]! with | none => simp [hS] at h9 | some s =>
    simp only [hS] at h9
    (obtain ⟨hr1, h10⟩ := except_ite_throw_any h9); (obtain ⟨hr2, h11⟩ := except_ite_throw_any h10); (obtain ⟨hr3, h12⟩ := except_ite_throw_any h11)
    (obtain ⟨_, hr4, h13⟩ := except_bind_ok h12); (obtain ⟨_, hr5, h14⟩ := except_bind_ok h13); (obtain ⟨_, hr6, h15⟩ := except_bind_ok h14)
    (obtain ⟨_, hr7, h16⟩ := except_bind_ok h15); (obtain ⟨_, hr8, h17⟩ := except_bind_ok h16); (obtain ⟨y, hEv, hP2⟩ := except_map_ok h17); subst hP2
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    refine ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, ?_⟩
    unfold evalOnnxRmsNorm
    simp only [hOp23, hIO, Bool.false_eq_true, ↓reduceIte]
    rw [hAt]; simp only [except_bind_ok_eq, hE1, hE2, hNe, hFr0 hOut, Bool.false_eq_true, ↓reduceIte, hEnv _ _ hX, hEnv _ _ hS]
    rw [hr1]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hr2]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hr3]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hr4]; simp only [except_bind_ok_eq]; rw [hr5]; simp only [except_bind_ok_eq]
    rw [hr6]; simp only [except_bind_ok_eq]; rw [hr7]; simp only [except_bind_ok_eq]
    rw [hr8]; simp only [except_bind_ok_eq]; rw [hEv]; rfl
  -- GroupNormalization
  · (obtain ⟨env1, hR, hP⟩ := except_bind_ok h4); cases hP
    have hOut : nd.outputs.size = 1 := by
      have hU := hR; unfold evalOnnxGroupNorm at hU; (obtain ⟨_, h5⟩ := except_ite_prop_throw_any hU); (obtain ⟨hIO, _⟩ := except_ite_throw_any h5)
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    obtain ⟨y, rfl, hF⟩ := evalOnnxGroupNorm_lift hFp hEnv hFrOut hR
    exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [hF]⟩
  -- BatchNormalization
  · (obtain ⟨env1, hR, hP⟩ := except_bind_ok h4); cases hP
    have hOut : nd.outputs.size = 1 := by
      have hU := hR; unfold evalOnnxBatchNorm at hU; (obtain ⟨_, h5⟩ := except_ite_prop_throw_any hU); (obtain ⟨hIO, _⟩ := except_ite_throw_any h5)
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    obtain ⟨y, rfl, hF⟩ := evalOnnxBatchNorm_lift hFp hEnv hFrOut hR
    exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [hF]⟩
  -- MaxPool
  · (obtain ⟨env1, hR, hP⟩ := except_bind_ok h4); cases hP
    unfold evalOnnxPool at hR
    (obtain ⟨hIO, h5⟩ := except_ite_throw_any hR); (obtain ⟨hNe, h6⟩ := except_ite_throw_any h5); (obtain ⟨_, h7⟩ := except_ite_throw_any h6)
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h7 | some x =>
    simp only [hX] at h7; (obtain ⟨at1, hAt, h8⟩ := except_bind_ok h7); (obtain ⟨rp, hRp, h9⟩ := except_bind_ok h8)
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    split at h9
    · rename_i y hEv; cases h9
      exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [evalOnnxPool, hIO, hNe, hFr0 hOut, hEnv _ _ hX, hAt, hRp, hEv]; rfl⟩
    · cases h9
  -- AveragePool
  · (obtain ⟨env1, hR, hP⟩ := except_bind_ok h4); cases hP
    unfold evalOnnxPool at hR
    (obtain ⟨hIO, h5⟩ := except_ite_throw_any hR); (obtain ⟨hNe, h6⟩ := except_ite_throw_any h5); (obtain ⟨_, h7⟩ := except_ite_throw_any h6)
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h7 | some x =>
    simp only [hX] at h7; (obtain ⟨at1, hAt, h8⟩ := except_bind_ok h7); (obtain ⟨rp, hRp, h9⟩ := except_bind_ok h8)
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    split at h9
    · rename_i y hEv; cases h9
      exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [evalOnnxPool, hIO, hNe, hFr0 hOut, hEnv _ _ hX, hAt, hRp, hEv]; rfl⟩
    · cases h9
  -- Flatten
  · (obtain ⟨hIO, h5⟩ := except_ite_throw_any h4); (obtain ⟨ax, hAt, h6⟩ := except_bind_ok h5); (obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); (obtain ⟨_, h8⟩ := except_ite_throw_any h7)
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h8 | some x =>
    simp only [hX] at h8
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    split at h8
    · rename_i hXSh
      (obtain ⟨hC, h9⟩ := except_ite_throw_any h8); (obtain ⟨hAx, h10⟩ := except_ite_throw_any h9)
      split at h10
      · rename_i y hEv; cases h10
        exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [hIO, hAt, hNe, hFr0 hOut, hEnv _ _ hX, hXSh, hC, hAx, hEv]⟩
      · cases h10
    · cases h8
  -- Concat
  · (obtain ⟨env1, hC, hP⟩ := except_bind_ok h4); cases hP
    unfold evalOnnxConcat at hC
    (obtain ⟨hIO, h5⟩ := except_ite_throw_any hC); (obtain ⟨ax, hAt, h6⟩ := except_bind_ok h5); (obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); (obtain ⟨_, h8⟩ := except_ite_throw_any h7)
    (obtain ⟨ts, hLu, h9⟩ := except_bind_ok h8)
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    cases ts with
    | nil => cases h9
    | cons t0 restTs =>
      dsimp only at h9
      (obtain ⟨hRk, h10⟩ := except_ite_throw_any h9); (obtain ⟨hAx, h11⟩ := except_ite_throw_any h10)
      split at h11
      · rename_i y hEv; cases h11
        refine ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, ?_⟩
        unfold evalOnnxConcat
        simp only [hIO, Bool.false_eq_true, ↓reduceIte]
        rw [hAt]; simp only [except_bind_ok_eq, hNe, hFr0 hOut, Bool.false_eq_true, ↓reduceIte]
        rw [lookupOnnxInputs_lift hEnv _ hLu]; simp only [except_bind_ok_eq, hRk, hAx, Bool.false_eq_true, ↓reduceIte, hEv]; rfl
      · cases h11
  -- Reshape
  · (obtain ⟨env1, hR, hP⟩ := except_bind_ok h4); cases hP
    unfold evalOnnxReshape at hR
    (obtain ⟨hOp5, h5⟩ := except_ite_prop_throw_any hR); (obtain ⟨hIO, h6⟩ := except_ite_throw_any h5); (obtain ⟨az, hAt, h7⟩ := except_bind_ok h6)
    (obtain ⟨hNe, h8⟩ := except_ite_throw_any h7); (obtain ⟨hND, h9⟩ := except_ite_throw_any h8)
    have hI64ND : (onnxInt64EnvLookup i64 nd.outputs[0]!).isSome = false := by
      simp only [Bool.or_eq_false_iff] at hND; exact hND.2
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h9 | some x =>
    simp only [hX] at h9
    cases hS : onnxInt64EnvLookup i64 nd.inputs[1]! with | none => simp [hS] at h9 | some sp =>
    simp only [hS] at h9
    (obtain ⟨h1D, h10⟩ := except_ite_throw_any h9); (obtain ⟨oSh, hRes, h11⟩ := except_bind_ok h10)
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    split at h11
    · rename_i y hEv; cases h11
      exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [evalOnnxReshape, hOp5, hIO, hAt, hNe, hFr0 hOut, hI64ND, hEnv _ _ hX, hS, h1D, hRes, hEv]; rfl⟩
    · cases h11
  -- Transpose
  · (obtain ⟨env1, hR, hP⟩ := except_bind_ok h4); cases hP
    unfold evalOnnxTranspose at hR
    (obtain ⟨hIO, h5⟩ := except_ite_throw_any hR); (obtain ⟨pm?, hAt, h6⟩ := except_bind_ok h5); (obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); (obtain ⟨_, h8⟩ := except_ite_throw_any h7)
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h8 | some x =>
    simp only [hX] at h8; (obtain ⟨pm, hPm, h9⟩ := except_bind_ok h8)
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    split at h9
    · rename_i y hEv; cases h9
      exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [evalOnnxTranspose, hIO, hAt, hNe, hFr0 hOut, hEnv _ _ hX, hPm, hEv]; rfl⟩
    · cases h9
  -- Slice
  · (obtain ⟨env1, hSl, hP⟩ := except_bind_ok h4); cases hP
    have hOut : nd.outputs.size = 1 := by
      have hU := hSl; unfold evalOnnxSlice at hU; (obtain ⟨_, h5⟩ := except_ite_prop_throw_any hU); (obtain ⟨hIO, _⟩ := except_ite_throw_any h5)
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    obtain ⟨y, rfl, hF⟩ := evalOnnxSlice_lift hEnv hFrOut hSl
    exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [hF]⟩
  -- Split
  · (obtain ⟨env1, hSp, hP⟩ := except_bind_ok h4); cases hP
    unfold evalOnnxSplit at hSp
    (obtain ⟨hOp13, h5⟩ := except_ite_prop_throw_any hSp); (obtain ⟨hInSz, h6⟩ := except_ite_throw_any h5); (obtain ⟨hOutNe, h7⟩ := except_ite_throw_any h6)
    (obtain ⟨attrs, hAt, h8⟩ := except_bind_ok h7); (obtain ⟨_, hSpFr, h8b⟩ := except_bind_ok h8)
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h8b | some x =>
    simp only [hX] at h8b
    (obtain ⟨hRk, h9⟩ := except_ite_throw_any h8b); (obtain ⟨hAx, h10⟩ := except_ite_throw_any h9); (obtain ⟨hB4, h10b⟩ := except_ite_throw_any h10)
    have hSpFrFull := checkSplitOutputsFresh_lift [] nd.outputs.toList hFrOut hSpFr
    simp only [evalOnnxSplit, hOp13, hInSz, hOutNe, hAt, hSpFrFull, hEnv _ _ hX, hRk, hAx, hB4, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
    split at h10b
    · rename_i hHasSp; simp only [hHasSp, ↓reduceIte] at h10b ⊢
      cases hSpI : onnxInt64EnvLookup i64 nd.inputs[1]! with
      | none => simp [hSpI, throw, MonadExcept.throw, bind, Except.bind] at h10b
      | some spSp =>
        simp only [hSpI] at h10b ⊢
        (obtain ⟨hSp1D, h10c⟩ := except_ite_throw_any h10b); simp only [hSp1D, Bool.false_eq_true, ↓reduceIte, except_bind_pure] at h10c ⊢
        (obtain ⟨szs, hSzs, h12⟩ := except_bind_ok h10c)
        obtain ⟨added, hAddEq, hMem, hFullAux⟩ := evalOnnxSplitOutputsAux_lift x _ 0 envSub envFull nd.outputs.toList szs h12
        exact ⟨added, hAddEq, hMem, by rw [hSzs]; simp only [hFullAux]⟩
    · rename_i hNoSp; have hNoSpF := Bool.eq_false_iff.mpr hNoSp
      simp only [hNoSpF, Bool.false_eq_true, ↓reduceIte, except_bind_pure] at h10b ⊢
      (obtain ⟨szs, hSzs, h12⟩ := except_bind_ok h10b)
      obtain ⟨added, hAddEq, hMem, hFullAux⟩ := evalOnnxSplitOutputsAux_lift x _ 0 envSub envFull nd.outputs.toList szs h12
      exact ⟨added, hAddEq, hMem, by rw [hSzs]; simp only [hFullAux]⟩
  -- Unsqueeze
  · (obtain ⟨env1, hU, hP⟩ := except_bind_ok h4); cases hP
    unfold evalOnnxUnsqueeze at hU
    (obtain ⟨hOp13, h5⟩ := except_ite_prop_throw_any hU); (obtain ⟨hIO, h6⟩ := except_ite_throw_any h5); (obtain ⟨hAt, h7⟩ := except_ite_throw_any h6)
    (obtain ⟨hNe, h8⟩ := except_ite_throw_any h7); (obtain ⟨hND, h9⟩ := except_ite_throw_any h8)
    have hI64ND : (onnxInt64EnvLookup i64 nd.outputs[0]!).isSome = false := by
      simp only [Bool.or_eq_false_iff] at hND; exact hND.2
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h9 | some x =>
    simp only [hX] at h9
    cases hAx : onnxInt64EnvLookup i64 nd.inputs[1]! with | none => simp [hAx] at h9 | some axSp =>
    simp only [hAx] at h9
    (obtain ⟨h1D, h10⟩ := except_ite_throw_any h9); (obtain ⟨oSh, hRes, h11⟩ := except_bind_ok h10)
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    split at h11
    · rename_i y hEv; cases h11
      exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [evalOnnxUnsqueeze, hOp13, hIO, hAt, hNe, hFr0 hOut, hI64ND, hEnv _ _ hX, hAx, h1D, hRes, hEv]; rfl⟩
    · cases h11
  -- Squeeze
  · (obtain ⟨env1, hSq, hP⟩ := except_bind_ok h4); cases hP
    unfold evalOnnxSqueeze at hSq
    (obtain ⟨hOp13, h5⟩ := except_ite_prop_throw_any hSq); (obtain ⟨hIO, h6⟩ := except_ite_throw_any h5); (obtain ⟨hAt, h7⟩ := except_ite_throw_any h6)
    (obtain ⟨hNe, h8⟩ := except_ite_throw_any h7); (obtain ⟨hND, h9⟩ := except_ite_throw_any h8)
    have hI64ND : (onnxInt64EnvLookup i64 nd.outputs[0]!).isSome = false := by
      simp only [Bool.or_eq_false_iff] at hND; exact hND.2
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h9 | some x =>
    simp only [hX] at h9
    simp only [evalOnnxSqueeze, hOp13, hIO, hAt, hNe, hFr0 hOut, hI64ND, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hEnv _ _ hX, bind, Except.bind, pure, Except.pure]
    split at h9
    · rename_i hHasAx; simp only [hHasAx, ↓reduceIte] at h9 ⊢
      cases hAx : onnxInt64EnvLookup i64 nd.inputs[1]! with
      | none => simp [hAx, throw, MonadExcept.throw, bind, Except.bind] at h9
      | some axSp =>
        simp only [hAx] at h9 ⊢
        (obtain ⟨h1D, h9b⟩ := except_ite_throw_any h9); simp only [h1D, Bool.false_eq_true, ↓reduceIte, except_bind_pure] at h9b ⊢
        (obtain ⟨oSh, hRes, h11⟩ := except_bind_ok h9b); simp only [hRes]
        split at h11
        · rename_i y _; cases h11; exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, rfl⟩
        · cases h11
    · rename_i hNoAx; have hNoAxF := Bool.eq_false_iff.mpr hNoAx
      simp only [hNoAxF, Bool.false_eq_true, ↓reduceIte, except_bind_pure] at h9 ⊢
      (obtain ⟨oSh, hRes, h11⟩ := except_bind_ok h9); simp only [hRes]
      split at h11
      · rename_i y _; cases h11; exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, rfl⟩
      · cases h11
  -- Pad
  · (obtain ⟨env1, hPd, hP⟩ := except_bind_ok h4); cases hP
    have hOut : nd.outputs.size = 1 := by
      have hU := hPd; unfold evalOnnxPad at hU; (obtain ⟨_, h5⟩ := except_ite_prop_throw_any hU); (obtain ⟨hIO, _⟩ := except_ite_throw_any h5)
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    obtain ⟨y, rfl, hF⟩ := evalOnnxPad_lift hFp hEnv hFrOut hPd
    exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [hF]⟩
  -- MatMul
  · (obtain ⟨env1, hM, hP⟩ := except_bind_ok h4); cases hP
    have hOut : nd.outputs.size = 1 := by
      have hU := hM; unfold evalOnnxMatMul at hU; (obtain ⟨hIO, _⟩ := except_ite_throw_any hU)
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    obtain ⟨y, rfl, hF⟩ := evalOnnxMatMul_lift hEnv hFrOut hM
    exact ⟨[(nd.outputs[0]!, y)], rfl, hMem1 y hOut, by simp [hF]⟩
  -- wildcard
  · cases h4


end Vane.Proofs.E2E
