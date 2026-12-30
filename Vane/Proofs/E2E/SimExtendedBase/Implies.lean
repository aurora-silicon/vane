module
public import Vane.Spec.OnnxGraphSem
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimExtendedBase
import Vane.Proofs.E2E.SimExtendedBase.Init
import Vane.Proofs.E2E.SimExtendedBase.Out
import Vane.Proofs.E2E.SimExtendedBase.OutNorm
import Vane.Proofs.E2E.SimHelpers.LookupConcat

public section

/-!
# Split submodule of `SimExtendedBase`/`SimDenseConvT1D` (Vane/Proofs/E2E/SimExtendedBaseImplies.lean)

Content moved verbatim from the original monolithic module.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Spec
open Vane.Proofs.ProofHelpers

private theorem evalOnnxSingleEnvOp_out_aux
    (opset : Int) (fp16 : List OnnxInitSpec) (i64 : OnnxInt64InitMap)
    {env env' : OnnxValEnv} {nd : OnnxNode}
    (h : evalOnnxReduceMean opset i64 env nd = .ok env' ∨
         evalOnnxSoftmax opset env nd = .ok env' ∨
         evalOnnxLayerNorm opset env nd = .ok env' ∨
         evalOnnxRmsNorm opset env nd = .ok env' ∨
         evalOnnxGroupNorm opset fp16 env nd = .ok env' ∨
         evalOnnxBatchNorm opset fp16 env nd = .ok env' ∨
         evalOnnxPool "MaxPool" .max env nd = .ok env' ∨
         evalOnnxPool "AveragePool" .avg env nd = .ok env' ∨
         evalOnnxTranspose env nd = .ok env' ∨
         evalOnnxPad opset fp16 i64 env nd = .ok env' ∨
         evalOnnxMatMul env nd = .ok env') :
    nd.outputs.size = 1 ∧ nd.outputs[0]!.isEmpty = false ∧
    (onnxValEnvLookup env nd.outputs[0]!).isSome = false ∧
    ∃ y, env' = (nd.outputs[0]!, y) :: env := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h
  · exact evalOnnxReduceMean_out h
  · unfold evalOnnxSoftmax at h
    ((try dsimp only at h); obtain ⟨_, h1⟩ := except_ite_prop_throw_any h); ((try dsimp only at h1); obtain ⟨hIO, h2⟩ := except_ite_throw_any h1)
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    ((try dsimp only at h2); obtain ⟨_, _, h3⟩ := except_bind_ok h2); ((try dsimp only at h3); obtain ⟨hNe, h4⟩ := except_ite_throw_any h3); ((try dsimp only at h4); obtain ⟨hND, h5⟩ := except_ite_throw_any h4)
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h5 | some _ =>
    simp only [hX] at h5
    ((try dsimp only at h5); obtain ⟨_, h6⟩ := except_ite_throw_any h5)
    ((try dsimp only at h6); obtain ⟨_, _, h7⟩ := except_bind_ok h6); ((try dsimp only at h7); obtain ⟨_, _, h8⟩ := except_bind_ok h7); ((try dsimp only at h8); obtain ⟨_, _, h9⟩ := except_bind_ok h8)
    ((try dsimp only at h9); obtain ⟨_, _, h10⟩ := except_bind_ok h9); ((try dsimp only at h10); obtain ⟨y, _, hP⟩ := except_map_ok h10)
    exact ⟨hOut, hNe, hND, y, hP.symm⟩
  · unfold evalOnnxLayerNorm at h
    ((try dsimp only at h); obtain ⟨_, h1⟩ := except_ite_prop_throw_any h); ((try dsimp only at h1); obtain ⟨hIO, h2⟩ := except_ite_throw_any h1)
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    ((try dsimp only at h2); obtain ⟨_, _, h3⟩ := except_bind_ok h2); ((try dsimp only at h3); obtain ⟨_, h3b⟩ := except_ite_throw_any h3); ((try dsimp only at h3b); obtain ⟨_, h3c⟩ := except_ite_throw_any h3b)
    ((try dsimp only at h3c); obtain ⟨hNe, h4⟩ := except_ite_throw_any h3c); ((try dsimp only at h4); obtain ⟨hND, h5⟩ := except_ite_throw_any h4)
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h5 | some x =>
    simp only [hX] at h5
    cases hS : onnxValEnvLookup env nd.inputs[1]! with | none => simp [hS] at h5 | some s =>
    simp only [hS] at h5
    split at h5
    · simp only [except_bind_pure] at h5
      ((try dsimp only at h5); obtain ⟨_, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨_, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨_, h8⟩ := except_ite_throw_any h7)
      ((try dsimp only at h8); obtain ⟨_, _, h9⟩ := except_bind_ok h8); ((try dsimp only at h9); obtain ⟨_, _, h10⟩ := except_bind_ok h9); ((try dsimp only at h10); obtain ⟨_, _, h11⟩ := except_bind_ok h10)
      ((try dsimp only at h11); obtain ⟨_, _, h12⟩ := except_bind_ok h11); ((try dsimp only at h12); obtain ⟨_, _, h13⟩ := except_bind_ok h12); ((try dsimp only at h13); obtain ⟨_, _, h14⟩ := except_bind_ok h13)
      ((try dsimp only at h14); obtain ⟨_, _, h15⟩ := except_bind_ok h14); ((try dsimp only at h15); obtain ⟨y, _, hP⟩ := except_map_ok h15)
      exact ⟨hOut, hNe, hND, y, hP.symm⟩
    · split at h5
      · simp only [except_bind_pure] at h5
        ((try dsimp only at h5); obtain ⟨_, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨_, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨_, h7b⟩ := except_ite_throw_any h7); ((try dsimp only at h7b); obtain ⟨_, h8⟩ := except_ite_throw_any h7b)
        ((try dsimp only at h8); obtain ⟨_, _, h9⟩ := except_bind_ok h8); ((try dsimp only at h9); obtain ⟨_, _, h10⟩ := except_bind_ok h9); ((try dsimp only at h10); obtain ⟨_, _, h11⟩ := except_bind_ok h10)
        ((try dsimp only at h11); obtain ⟨_, _, h12⟩ := except_bind_ok h11); ((try dsimp only at h12); obtain ⟨_, _, h13⟩ := except_bind_ok h12); ((try dsimp only at h13); obtain ⟨_, _, h14⟩ := except_bind_ok h13)
        ((try dsimp only at h14); obtain ⟨_, _, h15⟩ := except_bind_ok h14); ((try dsimp only at h15); obtain ⟨_, _, h16⟩ := except_bind_ok h15); ((try dsimp only at h16); obtain ⟨y, _, hP⟩ := except_map_ok h16)
        exact ⟨hOut, hNe, hND, y, hP.symm⟩
      · simp only [throw, MonadExcept.throw, bind, Except.bind] at h5; cases h5
  · unfold evalOnnxRmsNorm at h
    ((try dsimp only at h); obtain ⟨_, h1⟩ := except_ite_prop_throw_any h); ((try dsimp only at h1); obtain ⟨hIO, h2⟩ := except_ite_throw_any h1)
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    ((try dsimp only at h2); obtain ⟨_, _, h3⟩ := except_bind_ok h2); ((try dsimp only at h3); obtain ⟨_, h3b⟩ := except_ite_throw_any h3); ((try dsimp only at h3b); obtain ⟨_, h3c⟩ := except_ite_throw_any h3b)
    ((try dsimp only at h3c); obtain ⟨hNe, h4⟩ := except_ite_throw_any h3c); ((try dsimp only at h4); obtain ⟨hND, h5⟩ := except_ite_throw_any h4)
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h5 | some _ =>
    simp only [hX] at h5
    cases hS : onnxValEnvLookup env nd.inputs[1]! with | none => simp [hS] at h5 | some _ =>
    simp only [hS] at h5
    ((try dsimp only at h5); obtain ⟨_, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨_, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨_, h8⟩ := except_ite_throw_any h7)
    ((try dsimp only at h8); obtain ⟨_, _, h9⟩ := except_bind_ok h8); ((try dsimp only at h9); obtain ⟨_, _, h10⟩ := except_bind_ok h9); ((try dsimp only at h10); obtain ⟨_, _, h11⟩ := except_bind_ok h10)
    ((try dsimp only at h11); obtain ⟨_, _, h12⟩ := except_bind_ok h11); ((try dsimp only at h12); obtain ⟨_, _, h13⟩ := except_bind_ok h12); ((try dsimp only at h13); obtain ⟨y, _, hP⟩ := except_map_ok h13)
    exact ⟨hOut, hNe, hND, y, hP.symm⟩
  · exact evalOnnxGroupNorm_out h
  · exact evalOnnxBatchNorm_out h
  · unfold evalOnnxPool at h
    ((try dsimp only at h); obtain ⟨hIO, h1⟩ := except_ite_throw_any h)
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    ((try dsimp only at h1); obtain ⟨hNe, h2⟩ := except_ite_throw_any h1); ((try dsimp only at h2); obtain ⟨hND, h3⟩ := except_ite_throw_any h2)
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h3 | some _ =>
    simp only [hX] at h3
    ((try dsimp only at h3); obtain ⟨_, _, h4⟩ := except_bind_ok h3); ((try dsimp only at h4); obtain ⟨_, _, h5⟩ := except_bind_ok h4)
    split at h5
    · rename_i y _; cases h5; exact ⟨hOut, hNe, hND, y, rfl⟩
    · cases h5
  · unfold evalOnnxPool at h
    ((try dsimp only at h); obtain ⟨hIO, h1⟩ := except_ite_throw_any h)
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    ((try dsimp only at h1); obtain ⟨hNe, h2⟩ := except_ite_throw_any h1); ((try dsimp only at h2); obtain ⟨hND, h3⟩ := except_ite_throw_any h2)
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h3 | some _ =>
    simp only [hX] at h3
    ((try dsimp only at h3); obtain ⟨_, _, h4⟩ := except_bind_ok h3); ((try dsimp only at h4); obtain ⟨_, _, h5⟩ := except_bind_ok h4)
    split at h5
    · rename_i y _; cases h5; exact ⟨hOut, hNe, hND, y, rfl⟩
    · cases h5
  · unfold evalOnnxTranspose at h
    ((try dsimp only at h); obtain ⟨hIO, h1⟩ := except_ite_throw_any h)
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    ((try dsimp only at h1); obtain ⟨_, _, h2⟩ := except_bind_ok h1); ((try dsimp only at h2); obtain ⟨hNe, h3⟩ := except_ite_throw_any h2); ((try dsimp only at h3); obtain ⟨hND, h4⟩ := except_ite_throw_any h3)
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h4 | some _ =>
    simp only [hX] at h4
    ((try dsimp only at h4); obtain ⟨_, _, h5⟩ := except_bind_ok h4)
    split at h5
    · rename_i y _; cases h5; exact ⟨hOut, hNe, hND, y, rfl⟩
    · cases h5
  · exact evalOnnxPad_out h
  · exact evalOnnxMatMul_out h

private theorem evalOnnxUnary_out_aux (opset : Int) {env env' : OnnxValEnv} {nd : OnnxNode}
    (h : evalOnnxSigmoid env nd = .ok env' ∨
         evalOnnxTanh opset env nd = .ok env' ∨
         evalOnnxHardSigmoid env nd = .ok env' ∨
         evalOnnxHardSwish env nd = .ok env' ∨
         evalOnnxGelu opset env nd = .ok env' ∨
         evalOnnxReciprocal env nd = .ok env' ∨
         evalOnnxSqrt env nd = .ok env' ∨
         evalOnnxNeg opset env nd = .ok env') :
    nd.outputs.size = 1 ∧ nd.outputs[0]!.isEmpty = false ∧
    (onnxValEnvLookup env nd.outputs[0]!).isSome = false ∧
    ∃ y, env' = (nd.outputs[0]!, y) :: env := by
  rcases h with hU | hU | hU | hU | hU | hU | hU | hU
  · unfold evalOnnxSigmoid at hU
    ((try dsimp only at hU); obtain ⟨hIO, h5⟩ := except_ite_throw_any hU); ((try dsimp only at h5); obtain ⟨_, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨hND, h8⟩ := except_ite_throw_any h7)
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h8 | some _ =>
    simp only [hX, except_bind_pure] at h8
    split at h8
    · split at h8
      · rename_i y _; cases h8; exact ⟨hOut, hNe, hND, y, rfl⟩
      · cases h8
    · ((try dsimp only at h8); obtain ⟨y, _, hP⟩ := except_map_ok h8); exact ⟨hOut, hNe, hND, y, hP.symm⟩
  · unfold evalOnnxTanh at hU
    ((try dsimp only at hU); obtain ⟨_, h4b⟩ := except_ite_prop_throw_any hU); ((try dsimp only at h4b); obtain ⟨hIO, h5⟩ := except_ite_throw_any h4b); ((try dsimp only at h5); obtain ⟨_, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨hND, h8⟩ := except_ite_throw_any h7)
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h8 | some _ =>
    simp only [hX] at h8; ((try dsimp only at h8); obtain ⟨y, _, hP⟩ := except_map_ok h8)
    exact ⟨by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2, hNe, hND, y, hP.symm⟩
  · unfold evalOnnxHardSigmoid at hU
    ((try dsimp only at hU); obtain ⟨hIO, h5⟩ := except_ite_throw_any hU); ((try dsimp only at h5); obtain ⟨_, _, h6⟩ := except_bind_ok h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨hND, h8⟩ := except_ite_throw_any h7)
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h8 | some _ =>
    simp only [hX] at h8
    ((try dsimp only at h8); obtain ⟨_, _, h8b⟩ := except_bind_ok h8)
    split at h8b
    · rename_i y _; cases h8b; exact ⟨hOut, hNe, hND, y, rfl⟩
    · cases h8b
  · unfold evalOnnxHardSwish at hU
    ((try dsimp only at hU); obtain ⟨hIO, h5⟩ := except_ite_throw_any hU); ((try dsimp only at h5); obtain ⟨_, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨hND, h8⟩ := except_ite_throw_any h7)
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h8 | some _ =>
    simp only [hX] at h8
    ((try dsimp only at h8); obtain ⟨_, _, h8b⟩ := except_bind_ok h8)
    split at h8b
    · split at h8b
      · rename_i y _; cases h8b; exact ⟨hOut, hNe, hND, y, rfl⟩
      · cases h8b
    · cases h8b
  · unfold evalOnnxGelu at hU
    ((try dsimp only at hU); obtain ⟨_, h4b⟩ := except_ite_prop_throw_any hU); ((try dsimp only at h4b); obtain ⟨hIO, h5⟩ := except_ite_throw_any h4b); ((try dsimp only at h5); obtain ⟨_, _, h6⟩ := except_bind_ok h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨hND, h8⟩ := except_ite_throw_any h7)
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h8 | some _ =>
    simp only [hX] at h8; ((try dsimp only at h8); obtain ⟨y, _, hP⟩ := except_map_ok h8)
    exact ⟨by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2, hNe, hND, y, hP.symm⟩
  · unfold evalOnnxReciprocal at hU
    ((try dsimp only at hU); obtain ⟨hIO, h5⟩ := except_ite_throw_any hU); ((try dsimp only at h5); obtain ⟨_, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨hND, h8⟩ := except_ite_throw_any h7)
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h8 | some _ =>
    simp only [hX] at h8; ((try dsimp only at h8); obtain ⟨y, _, hP⟩ := except_map_ok h8)
    exact ⟨by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2, hNe, hND, y, hP.symm⟩
  · unfold evalOnnxSqrt at hU
    ((try dsimp only at hU); obtain ⟨hIO, h5⟩ := except_ite_throw_any hU); ((try dsimp only at h5); obtain ⟨_, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨hND, h8⟩ := except_ite_throw_any h7)
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h8 | some _ =>
    simp only [hX] at h8; ((try dsimp only at h8); obtain ⟨y, _, hP⟩ := except_map_ok h8)
    exact ⟨by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2, hNe, hND, y, hP.symm⟩
  · unfold evalOnnxNeg at hU
    ((try dsimp only at hU); obtain ⟨_, h4b⟩ := except_ite_prop_throw_any hU); ((try dsimp only at h4b); obtain ⟨hIO, h5⟩ := except_ite_throw_any h4b); ((try dsimp only at h5); obtain ⟨_, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨hND, h8⟩ := except_ite_throw_any h7)
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h8 | some _ =>
    simp only [hX] at h8; ((try dsimp only at h8); obtain ⟨y, _, hP⟩ := except_map_ok h8)
    exact ⟨by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2, hNe, hND, y, hP.symm⟩

private theorem evalOnnxNode_implies_extended
    {opset : Int} {fp16 : List OnnxInitSpec} {q : OnnxQuantInitMap}
    {i64 i64' : OnnxInt64InitMap} {deq deq' : OnnxDeqWeightMap}
    {env env' : OnnxValEnv} {nd : OnnxNode}
    (hOpset : opset ≥ 7)
    (hDisj : ∀ nm, (onnxValEnvLookup env nm).isSome = true → (onnxInt64EnvLookup i64 nm).isSome = false)
    (hFp16InEnv : ∀ nm, (onnxFp16InitLookup fp16 nm).isSome = true → (onnxValEnvLookup env nm).isSome = true)
    (hOk : evalOnnxNode opset fp16 q i64 deq env nd = .ok (env', i64', deq')) :
    evalOnnxNodeExtended opset
      ({ fp16Inits := fp16, quantInits := q, int64Inits := i64,
         f32Inits := [], deqEnv := deq, env := env } : OnnxEvalState) nd =
      .ok ({ fp16Inits := fp16, quantInits := q, int64Inits := i64',
             f32Inits := [], deqEnv := deq', env := env' } : OnnxEvalState) ∧
    (∀ nm, (onnxValEnvLookup env' nm).isSome = true → (onnxInt64EnvLookup i64' nm).isSome = false) ∧
    (∀ nm, (onnxFp16InitLookup fp16 nm).isSome = true → (onnxValEnvLookup env' nm).isSome = true) := by
  let st : OnnxEvalState := {
    fp16Inits := fp16, quantInits := q, int64Inits := i64,
    f32Inits := [], deqEnv := deq, env := env
  }
  have hUnf := hOk
  unfold evalOnnxNode at hUnf
  ((try dsimp only at hUnf); obtain ⟨hDom, h1⟩ := except_ite_throw_any hUnf)
  ((try dsimp only at h1); obtain ⟨_, hDI64, h2⟩ := except_bind_ok h1)
  ((try dsimp only at h2); obtain ⟨_, hDQ, h3⟩ := except_bind_ok h2)
  ((try dsimp only at h3); obtain ⟨_, hDDeq, h4⟩ := except_bind_ok h3)
  have hI64Out := checkOutputsDisjointFromInt64_mem hDI64
  have hQOut := checkOutputsDisjointFromQuant_mem hDQ
  have hDeqOut := checkOutputsDisjointFromDeq_mem hDDeq
  have hWild : ∀ (hFr : checkOutputsFreshInState st [] nd.outputs.toList = .ok ()),
      nd.opType ≠ "Constant" ∧ nd.opType ≠ "Shape" ∧ nd.opType ≠ "Identity" ∧
      nd.opType ≠ "Cast" ∧ nd.opType ≠ "ConstantOfShape" ∧ nd.opType ≠ "Expand" ∧
      nd.opType ≠ "Erf" ∧ nd.opType ≠ "Pow" ∧ nd.opType ≠ "Gather" ∧
      nd.opType ≠ "Add" ∧ nd.opType ≠ "Sub" ∧ nd.opType ≠ "Mul" ∧ nd.opType ≠ "Div" ∧
      nd.opType ≠ "Concat" ∧ nd.opType ≠ "Reshape" ∧ nd.opType ≠ "Slice" ∧
      nd.opType ≠ "Unsqueeze" ∧ nd.opType ≠ "Squeeze" ∧ nd.opType ≠ "Split" ∧
      nd.opType ≠ "Conv" ∧ nd.opType ≠ "Pad" ∧
      nd.opType ≠ "LeakyRelu" ∧ nd.opType ≠ "Elu" ∧ nd.opType ≠ "Swish" ∧
      nd.opType ≠ "Abs" ∧ nd.opType ≠ "Exp" ∧ nd.opType ≠ "Sin" ∧ nd.opType ≠ "Cos" ∧
      nd.opType ≠ "PRelu" ∧ nd.opType ≠ "InstanceNormalization" ∧ nd.opType ≠ "Resize" ∧
      nd.opType ≠ "ConvTranspose" →
      evalOnnxNodeExtended opset st nd =
        .ok { st with env := env', int64Inits := i64', deqEnv := deq' } := by
    intro hFr hOps
    rcases hOps with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
      h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩
    unfold evalOnnxNodeExtended
    rw [hDom]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hFr]; simp only [bind, Except.bind, pure, Except.pure, st, hOk]
  generalize hOp : nd.opType = opStr at h4
  split at h4
  -- Relu
  ·
    ((try dsimp only at h4); obtain ⟨hIO, h5⟩ := except_ite_throw_any h4); ((try dsimp only at h5); obtain ⟨_, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨hND, h8⟩ := except_ite_throw_any h7)
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h8 | some _ =>
    simp only [hX, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h8
    rcases h8 with ⟨rfl, rfl, rfl⟩
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND ⟨_, rfl⟩ hI64Out hQOut hDeqOut hDisj hFp16InEnv
    exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
  -- Clip
  ·
    ((try dsimp only at h4); obtain ⟨hIO, h5⟩ := except_ite_throw_any h4); ((try dsimp only at h5); obtain ⟨_, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨hND, h8⟩ := except_ite_throw_any h7)
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h8 | some _ =>
    simp only [hX] at h8
    cases hMn : onnxValEnvLookup env nd.inputs[1]! with | none => simp [hMn] at h8 | some _ =>
    simp only [hMn] at h8
    cases hMx : onnxValEnvLookup env nd.inputs[2]! with | none => simp [hMx] at h8 | some _ =>
    simp only [hMx] at h8
    split at h8
    · ((try dsimp only at h8); obtain ⟨_, _, hP⟩ := except_bind_ok h8); cases hP
      have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
      obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND ⟨_, rfl⟩ hI64Out hQOut hDeqOut hDisj hFp16InEnv
      exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
    · cases h8
  -- Sub
  ·
    ((try dsimp only at h4); obtain ⟨env1, hBin, hPure⟩ := except_bind_ok h4); cases hPure
    obtain ⟨hOut, hNe, hND, hX0, hForm⟩ := evalOnnxPeBinary_out hBin
    have hNotI64 : (onnxInt64EnvLookup i64 nd.inputs[0]!).isSome = false := hDisj _ hX0
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    refine ⟨?_, hD', hF'⟩
    unfold evalOnnxNodeExtended
    simp [bind, Except.bind, pure, Except.pure, hDom, hFr, hOp, hNotI64, hBin]
  -- Add
  ·
    ((try dsimp only at h4); obtain ⟨env1, hBin, hPure⟩ := except_bind_ok h4); cases hPure
    obtain ⟨hOut, hNe, hND, hX0, hForm⟩ := evalOnnxPeBinary_out hBin
    have hNotI64 : (onnxInt64EnvLookup i64 nd.inputs[0]!).isSome = false := hDisj _ hX0
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    refine ⟨?_, hD', hF'⟩
    unfold evalOnnxNodeExtended
    simp [bind, Except.bind, pure, Except.pure, hDom, hFr, hOp, hNotI64, hBin]
  -- Mul
  ·
    ((try dsimp only at h4); obtain ⟨env1, hBin, hPure⟩ := except_bind_ok h4); cases hPure
    obtain ⟨hOut, hNe, hND, hX0, hForm⟩ := evalOnnxPeBinary_out hBin
    have hNotI64 : (onnxInt64EnvLookup i64 nd.inputs[0]!).isSome = false := hDisj _ hX0
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    refine ⟨?_, hD', hF'⟩
    unfold evalOnnxNodeExtended
    simp [bind, Except.bind, pure, Except.pure, hDom, hFr, hOp, hNotI64, hBin]
  -- Div
  ·
    ((try dsimp only at h4); obtain ⟨env1, hBin, hPure⟩ := except_bind_ok h4); cases hPure
    obtain ⟨hOut, hNe, hND, hX0, hForm⟩ := evalOnnxPeBinary_out hBin
    have hNotI64 : (onnxInt64EnvLookup i64 nd.inputs[0]!).isSome = false := hDisj _ hX0
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    refine ⟨?_, hD', hF'⟩
    unfold evalOnnxNodeExtended
    simp [bind, Except.bind, pure, Except.pure, hDom, hFr, hOp, hNotI64, hBin]
  -- Sigmoid
  · ((try dsimp only at h4); obtain ⟨env1, hU, hP⟩ := except_bind_ok h4); cases hP
    obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxUnary_out_aux opset (Or.inl hU)
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
  -- Tanh
  · ((try dsimp only at h4); obtain ⟨env1, hU, hP⟩ := except_bind_ok h4); cases hP
    obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxUnary_out_aux opset (Or.inr (Or.inl hU))
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
  -- HardSigmoid
  · ((try dsimp only at h4); obtain ⟨env1, hU, hP⟩ := except_bind_ok h4); cases hP
    obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxUnary_out_aux opset (Or.inr (Or.inr (Or.inl hU)))
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
  -- HardSwish
  · ((try dsimp only at h4); obtain ⟨env1, hU, hP⟩ := except_bind_ok h4); cases hP
    obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxUnary_out_aux opset (Or.inr (Or.inr (Or.inr (Or.inl hU))))
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
  -- Gelu
  · ((try dsimp only at h4); obtain ⟨env1, hU, hP⟩ := except_bind_ok h4); cases hP
    obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxUnary_out_aux opset (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hU)))))
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
  -- Reciprocal
  · ((try dsimp only at h4); obtain ⟨env1, hU, hP⟩ := except_bind_ok h4); cases hP
    obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxUnary_out_aux opset (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hU))))))
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
  -- Sqrt
  · ((try dsimp only at h4); obtain ⟨env1, hU, hP⟩ := except_bind_ok h4); cases hP
    obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxUnary_out_aux opset (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hU)))))))
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
  -- Neg
  · ((try dsimp only at h4); obtain ⟨env1, hU, hP⟩ := except_bind_ok h4); cases hP
    obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxUnary_out_aux opset (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hU)))))))
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
  -- DequantizeLinear
  ·
    ((try dsimp only at h4); obtain ⟨deq1, hDq, hPure⟩ := except_bind_ok h4); cases hPure
    unfold evalOnnxDequantizeLinear at hDq
    ((try dsimp only at hDq); obtain ⟨_, h5⟩ := except_ite_prop_throw_any hDq); ((try dsimp only at h5); obtain ⟨hIO, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨_, _, h6b⟩ := except_bind_ok h6)
    ((try dsimp only at h6b); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6b); ((try dsimp only at h7); obtain ⟨hNotDup, h8Dummy⟩ := except_ite_throw_any h7)
    have hNotEnv : (onnxValEnvLookup env nd.outputs[0]!).isSome = false := by
      simp only [Bool.or_eq_false_iff] at hNotDup; exact hNotDup.1.1
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    have hList := array_toList_singleton hOut
    have hMem : nd.outputs[0]! ∈ nd.outputs.toList := by rw [hList]; simp
    have hFr : checkOutputsFreshInState st [] nd.outputs.toList = .ok () := by
      rw [hList]
      exact checkOutputsFreshInState_singleton hNe hNotEnv (hI64Out _ hMem hNe) (hQOut _ hMem hNe)
        (by simp [st, onnxF32EnvLookup]) (hDeqOut _ hMem hNe)
    exact ⟨hWild hFr (by simp [hOp]), hDisj, hFp16InEnv⟩
  -- Cast
  ·
    ((try dsimp only at h4); obtain ⟨i641, hCast, hPure⟩ := except_bind_ok h4); cases hPure
    have hCastUnf := hCast; unfold evalOnnxCastQuantToInt64 at hCastUnf
    ((try dsimp only at hCastUnf); obtain ⟨hIO, h6⟩ := except_ite_throw_any hCastUnf)
    ((try dsimp only at h6); obtain ⟨_, hTo, h7⟩ := except_bind_ok h6); ((try dsimp only at h7); obtain ⟨hNe, h8⟩ := except_ite_throw_any h7)
    ((try dsimp only at h8); obtain ⟨hNotDup, h9⟩ := except_ite_throw_any h8)
    have hNotEnv : (onnxValEnvLookup env nd.outputs[0]!).isSome = false := by
      simp only [Bool.or_eq_false_iff] at hNotDup; exact hNotDup.1.1.1
    cases hQIn : onnxQuantInitLookup q nd.inputs[0]! with | none => simp [hQIn] at h9 | some qInit =>
    simp only [hQIn] at h9
    ((try dsimp only at h9); obtain ⟨_, h10⟩ := except_ite_throw_any h9); ((try dsimp only at h10); obtain ⟨_, h11⟩ := except_ite_throw_any h10)
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    have hList := array_toList_singleton hOut
    have hMem : nd.outputs[0]! ∈ nd.outputs.toList := by rw [hList]; simp
    have hFr : checkOutputsFreshInState st [] nd.outputs.toList = .ok () := by
      rw [hList]
      exact checkOutputsFreshInState_singleton hNe hNotEnv (hI64Out _ hMem hNe) (hQOut _ hMem hNe)
        (by simp [st, onnxF32EnvLookup]) (hDeqOut _ hMem hNe)
    have hParseCast : parseOnnxCastTargetAttrAux opset none false nd.attributes.toList = .ok (onnxInt64 : Int) := by
      have hAux : ∀ (as : List OnnxAttribute) (seen : Bool) (sat : Bool),
          parseOnnxCastAttrsAux opset seen sat as = .ok () →
          parseOnnxCastTargetAttrAux opset (if seen then some (onnxInt64 : Int) else none) sat as = .ok (onnxInt64 : Int) := by
        intro as; induction as with
        | nil => intro seen sat hP; cases seen <;> simp [parseOnnxCastAttrsAux, parseOnnxCastTargetAttrAux] at hP ⊢
        | cons a rest ih =>
          intro seen sat hP
          unfold parseOnnxCastAttrsAux at hP; unfold parseOnnxCastTargetAttrAux
          generalize hNm : a.name = aNm at hP ⊢
          split at hP
          · cases seen with
            | true => simp at hP
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Option.isSome_none] at hP ⊢
              split at hP
              · cases hP
              · split at hP
                · cases hP
                · rename_i hTy hVal
                  have hTyF := Bool.eq_false_iff.mpr hTy
                  have hI : a.i = (onnxInt64 : Int) := by
                    have hVF := Bool.eq_false_iff.mpr hVal
                    simpa [bne_eq_false_iff_eq] using hVF
                  simp only [hTyF, Bool.false_eq_true, ↓reduceIte, hI]
                  exact ih true sat hP
          · split at hP
            · cases hP
            · rename_i hOp19
              cases sat with
              | true => simp at hP
              | false =>
                simp only [hOp19, Bool.false_eq_true, ↓reduceIte] at hP ⊢
                split at hP
                · cases hP
                · split at hP
                  · cases hP
                  · rename_i hTy hVal
                    have hTyF := Bool.eq_false_iff.mpr hTy
                    have hValF := Bool.eq_false_iff.mpr hVal
                    simp only [hTyF, hValF, Bool.false_eq_true, ↓reduceIte]
                    exact ih seen true hP
          · cases hP
      unfold parseOnnxCastAttrs at hTo
      exact hAux nd.attributes.toList false false hTo
    have hI64Form : ∃ sp, i64' = (nd.outputs[0]!, sp) :: i64 := by
      cases h11; exact ⟨_, rfl⟩
    obtain ⟨sp, hI64Eq⟩ := hI64Form
    have hNotLt6 : ¬ (opset < 6) := by omega
    refine ⟨?_, ?_, hFp16InEnv⟩
    · unfold evalOnnxNodeExtended evalOnnxCastExtended
      dsimp only [st] at hFr
      simp [bind, Except.bind, pure, Except.pure, hDom, hFr, hOp, hNotLt6, hIO, hParseCast, hQIn, hCast]
    · intro nm hL
      rw [hI64Eq]
      have hNeOut : (nd.outputs[0]! == nm) = false := by
        apply beq_false_of_ne; intro hEq; subst hEq; rw [hNotEnv] at hL; cases hL
      simp [onnxInt64EnvLookup, hNeOut, hDisj nm hL]
  -- Gather
  ·
    ((try dsimp only at h4); obtain ⟨deq1, hG, hPure⟩ := except_bind_ok h4); cases hPure
    have hGUnf := hG; unfold evalOnnxGatherPal at hGUnf
    ((try dsimp only at hGUnf); obtain ⟨hIO, h5⟩ := except_ite_throw_any hGUnf); ((try dsimp only at h5); obtain ⟨_, _, h6⟩ := except_bind_ok h5)
    ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨hNotDup, h8⟩ := except_ite_throw_any h7)
    have hNotEnv : (onnxValEnvLookup env nd.outputs[0]!).isSome = false := by
      simp only [Bool.or_eq_false_iff] at hNotDup; exact hNotDup.1.1.1
    cases hLut : onnxFp16InitLookup fp16 nd.inputs[0]! with | none => simp [hLut] at h8 | some lutSpec =>
    simp only [hLut] at h8
    split at h8
    · split at h8
      · simp only [except_bind_pure] at h8
        ((try dsimp only at h8); obtain ⟨_, h8b⟩ := except_ite_throw_any h8); ((try dsimp only at h8b); obtain ⟨_, h8c⟩ := except_ite_throw_any h8b)
        cases hIdx : onnxInt64EnvLookup i64 nd.inputs[1]! with | none => simp [hIdx] at h8c | some idxSpec =>
        simp only [hIdx] at h8c
        have hIdxRank : (idxSpec.shape.length <= 1) = false := by
          cases hS : idxSpec.shape with
          | nil => simp [hS, throw, MonadExcept.throw, bind, Except.bind] at h8c
          | cons d0 r0 =>
            cases r0 with
            | nil => simp [hS, throw, MonadExcept.throw, bind, Except.bind] at h8c
            | cons d1 r1 => simp
        have hDataNotI64 : (onnxInt64EnvLookup i64 nd.inputs[0]!).isSome = false :=
          hDisj _ (hFp16InEnv _ (by simp [hLut]))
        have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
        have hList := array_toList_singleton hOut
        have hMem : nd.outputs[0]! ∈ nd.outputs.toList := by rw [hList]; simp
        have hFr : checkOutputsFreshInState st [] nd.outputs.toList = .ok () := by
          rw [hList]
          exact checkOutputsFreshInState_singleton hNe hNotEnv (hI64Out _ hMem hNe) (hQOut _ hMem hNe)
            (by simp [st, onnxF32EnvLookup]) (hDeqOut _ hMem hNe)
        refine ⟨?_, hDisj, hFp16InEnv⟩
        unfold evalOnnxNodeExtended evalOnnxGatherExtended
        dsimp only [st] at hFr
        simp [bind, Except.bind, pure, Except.pure, hDom, hFr, hOp, hIO, hDataNotI64, hIdx, hIdxRank, hG]
      · simp only [throw, MonadExcept.throw, bind, Except.bind] at h8; cases h8
    · simp only [throw, MonadExcept.throw, bind, Except.bind] at h8; cases h8
  -- Conv
  ·
    have hConv3D : ∀ (hG1 : nd.inputs.size ≥ 1) (x0 : TensorVal UInt16)
        (hX0 : onnxValEnvLookup env nd.inputs[0]! = some x0) (hL3 : (x0.shape.length == 3) = true),
        (if (decide (nd.inputs.size ≥ 2) && (onnxDeqWeightLookup deq nd.inputs[1]!).isSome) = true then
          evalOnnxConvQuant1D fp16 env deq nd >>= fun env' => pure (env', i64, deq)
         else evalOnnxConv1D fp16 env nd >>= fun env' => pure (env', i64, deq)) = Except.ok (env', i64', deq') →
        evalOnnxNodeExtended opset st nd = .ok { st with env := env', int64Inits := i64', deqEnv := deq' } ∧
        (∀ nm, (onnxValEnvLookup env' nm).isSome = true → (onnxInt64EnvLookup i64' nm).isSome = false) ∧
        (∀ nm, (onnxFp16InitLookup fp16 nm).isSome = true → (onnxValEnvLookup env' nm).isSome = true) := by
      intro hG1 x0 hX0 hL3 hC3
      rcases except_ite_cases hC3 with ⟨_, hC3⟩ | ⟨_, hC3⟩
      · ((try dsimp only at hC3); obtain ⟨env1, hC, hPure⟩ := except_bind_ok hC3); cases hPure
        obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxConvQuant1D_out hC
        obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
        refine ⟨?_, hD', hF'⟩
        unfold evalOnnxNodeExtended
        simp only [bind, Except.bind, pure, Except.pure, st, hDom, Bool.false_eq_true, ↓reduceIte, hFr, hOp, hOk,
          hG1, hX0, hL3, Bool.true_or]
      · ((try dsimp only at hC3); obtain ⟨env1, hC, hPure⟩ := except_bind_ok hC3); cases hPure
        obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxConv1D_out hC
        obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
        refine ⟨?_, hD', hF'⟩
        unfold evalOnnxNodeExtended
        simp only [bind, Except.bind, pure, Except.pure, st, hDom, Bool.false_eq_true, ↓reduceIte, hFr, hOp, hOk,
          hG1, hX0, hL3, Bool.true_or]
    have hConv2D : ∀ (hNot3D : (¬ nd.inputs.size ≥ 1) ∨ onnxValEnvLookup env nd.inputs[0]! = none ∨
        ∃ x0, onnxValEnvLookup env nd.inputs[0]! = some x0 ∧ (x0.shape.length == 3) = false),
        (if (decide (nd.inputs.size ≥ 2) && (onnxDeqWeightLookup deq nd.inputs[1]!).isSome) = true then
          evalOnnxConvQuant fp16 env deq nd >>= fun env' => pure (env', i64, deq)
         else evalOnnxConv2D env nd >>= fun env' => pure (env', i64, deq)) = Except.ok (env', i64', deq') →
        evalOnnxNodeExtended opset st nd = .ok { st with env := env', int64Inits := i64', deqEnv := deq' } ∧
        (∀ nm, (onnxValEnvLookup env' nm).isSome = true → (onnxInt64EnvLookup i64' nm).isSome = false) ∧
        (∀ nm, (onnxFp16InitLookup fp16 nm).isSome = true → (onnxValEnvLookup env' nm).isSome = true) := by
      intro hNot3D hC2
      rcases except_ite_cases hC2 with ⟨hDeqW, hC2⟩ | ⟨hDeqF, hC2⟩
      · ((try dsimp only at hC2); obtain ⟨env1, hC, hPure⟩ := except_bind_ok hC2); cases hPure
        obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxConvQuant_out hC
        obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
        refine ⟨?_, hD', hF'⟩
        unfold evalOnnxNodeExtended
        simp only [bind, Except.bind, pure, Except.pure, st, hDom, Bool.false_eq_true, ↓reduceIte, hFr, hOp, hOk,
          hDeqW, Bool.or_true]
      · ((try dsimp only at hC2); obtain ⟨env1, hC, hPure⟩ := except_bind_ok hC2); cases hPure
        obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxConv2D_out hC
        obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
        refine ⟨?_, hD', hF'⟩
        unfold evalOnnxNodeExtended
        rcases hNot3D with hNG1 | hNone | ⟨x0, hX0, hL3F⟩
        · simp only [bind, Except.bind, pure, Except.pure, st, hDom, Bool.false_eq_true, ↓reduceIte, hFr, hOp, hC,
            hNG1, hDeqF, Bool.or_false]
        · by_cases hG1 : nd.inputs.size ≥ 1 <;>
            simp only [bind, Except.bind, pure, Except.pure, st, hDom, Bool.false_eq_true, ↓reduceIte, hFr, hOp, hC,
              hG1, hNone, hDeqF, Bool.or_false]
        · by_cases hG1 : nd.inputs.size ≥ 1 <;>
            simp only [bind, Except.bind, pure, Except.pure, st, hDom, Bool.false_eq_true, ↓reduceIte, hFr, hOp, hC,
              hG1, hX0, hL3F, hDeqF, Bool.or_false]
    by_cases hG1 : nd.inputs.size ≥ 1
    · cases hX0 : onnxValEnvLookup env nd.inputs[0]! with
      | none =>
        simp only [hG1, ↓reduceIte, hX0, Bool.false_eq_true] at h4
        exact hConv2D (Or.inr (Or.inl hX0)) h4
      | some x0 =>
        cases hL3 : (x0.shape.length == 3) with
        | true =>
          simp only [hG1, ↓reduceIte, hX0, hL3] at h4
          exact hConv3D hG1 x0 hX0 hL3 h4
        | false =>
          simp only [hG1, ↓reduceIte, hX0, hL3, Bool.false_eq_true] at h4
          exact hConv2D (Or.inr (Or.inr ⟨x0, hX0, hL3⟩)) h4
    · simp only [hG1, ↓reduceIte, Bool.false_eq_true] at h4
      exact hConv2D (Or.inl hG1) h4
  -- Gemm
  ·
    split at h4
    · ((try dsimp only at h4); obtain ⟨env1, hG, hPure⟩ := except_bind_ok h4); cases hPure
      obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxGemmQuant_out hG
      obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
      exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
    · ((try dsimp only at h4); obtain ⟨env1, hG, hPure⟩ := except_bind_ok h4); cases hPure
      obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxGemm_out hG
      obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
      exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
  -- GlobalAveragePool
  ·
    ((try dsimp only at h4); obtain ⟨hIO, h5⟩ := except_ite_throw_any h4); ((try dsimp only at h5); obtain ⟨_, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨hND, h8⟩ := except_ite_throw_any h7)
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h8 | some _ =>
    simp only [hX] at h8
    split at h8
    · ((try dsimp only at h8); obtain ⟨_, h9⟩ := except_ite_throw_any h8)
      split at h9
      · rename_i y _; cases h9
        have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
        obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND ⟨y, rfl⟩ hI64Out hQOut hDeqOut hDisj hFp16InEnv
        exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
      · cases h9
    · cases h8
  -- ReduceMean
  · ((try dsimp only at h4); obtain ⟨env1, hEv, hP⟩ := except_bind_ok h4); cases hP
    obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxSingleEnvOp_out_aux opset fp16 i64 (Or.inl hEv)
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
  -- Softmax
  · ((try dsimp only at h4); obtain ⟨env1, hEv, hP⟩ := except_bind_ok h4); cases hP
    obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxSingleEnvOp_out_aux opset fp16 i64 (Or.inr (Or.inl hEv))
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
  -- LayerNormalization
  · ((try dsimp only at h4); obtain ⟨env1, hEv, hP⟩ := except_bind_ok h4); cases hP
    obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxSingleEnvOp_out_aux opset fp16 i64 (Or.inr (Or.inr (Or.inl hEv)))
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
  -- RMSNormalization
  · ((try dsimp only at h4); obtain ⟨env1, hEv, hP⟩ := except_bind_ok h4); cases hP
    obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxSingleEnvOp_out_aux opset fp16 i64 (Or.inr (Or.inr (Or.inr (Or.inl hEv))))
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
  -- GroupNormalization
  · ((try dsimp only at h4); obtain ⟨env1, hEv, hP⟩ := except_bind_ok h4); cases hP
    obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxSingleEnvOp_out_aux opset fp16 i64 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hEv)))))
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
  -- BatchNormalization
  · ((try dsimp only at h4); obtain ⟨env1, hEv, hP⟩ := except_bind_ok h4); cases hP
    obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxSingleEnvOp_out_aux opset fp16 i64 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hEv))))))
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
  -- MaxPool
  · ((try dsimp only at h4); obtain ⟨env1, hEv, hP⟩ := except_bind_ok h4); cases hP
    obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxSingleEnvOp_out_aux opset fp16 i64 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hEv)))))))
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
  -- AveragePool
  · ((try dsimp only at h4); obtain ⟨env1, hEv, hP⟩ := except_bind_ok h4); cases hP
    obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxSingleEnvOp_out_aux opset fp16 i64 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hEv))))))))
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
  -- Flatten
  ·
    ((try dsimp only at h4); obtain ⟨hIO, h5⟩ := except_ite_throw_any h4); ((try dsimp only at h5); obtain ⟨_, _, h6⟩ := except_bind_ok h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨hND, h8⟩ := except_ite_throw_any h7)
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h8 | some _ =>
    simp only [hX] at h8
    split at h8
    · ((try dsimp only at h8); obtain ⟨_, h9⟩ := except_ite_throw_any h8); ((try dsimp only at h9); obtain ⟨_, h10⟩ := except_ite_throw_any h9)
      split at h10
      · rename_i y _; cases h10
        have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
        obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND ⟨y, rfl⟩ hI64Out hQOut hDeqOut hDisj hFp16InEnv
        exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
      · cases h10
    · cases h8
  -- Concat
  ·
    ((try dsimp only at h4); obtain ⟨env1, hC, hPure⟩ := except_bind_ok h4); cases hPure
    have hCUnf := hC; unfold evalOnnxConcat at hCUnf
    ((try dsimp only at hCUnf); obtain ⟨hIO, h5⟩ := except_ite_throw_any hCUnf); ((try dsimp only at h5); obtain ⟨_, _, h6⟩ := except_bind_ok h5); ((try dsimp only at h6); obtain ⟨hNe, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨hND, h8⟩ := except_ite_throw_any h7)
    ((try dsimp only at h8); obtain ⟨ts, hLu, h9⟩ := except_bind_ok h8)
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    have hNotI64 : (onnxInt64EnvLookup i64 nd.inputs[0]!).isSome = false := by
      cases hL : nd.inputs.toList with
      | nil =>
        have hEmp : nd.inputs.isEmpty = true := by
          cases hA : nd.inputs with | mk l => simp [hA] at hL; subst hL; rfl
        simp [hEmp] at hIO
      | cons nm0 restIn =>
        rw [hL] at hLu; unfold lookupOnnxInputs at hLu
        cases hX0 : onnxValEnvLookup env nm0 with
        | none => simp [hX0] at hLu
        | some _ =>
          have hEq0 : nd.inputs[0]! = nm0 := by
            cases hA : nd.inputs with | mk l => simp [hA] at hL; subst hL; rfl
          rw [hEq0]; exact hDisj nm0 (by simp [hX0])
    have hForm : ∃ y, env' = (nd.outputs[0]!, y) :: env := by
      cases ts with
      | nil => cases h9
      | cons t0 restTs =>
        dsimp only at h9
        ((try dsimp only at h9); obtain ⟨_, h10⟩ := except_ite_throw_any h9); ((try dsimp only at h10); obtain ⟨_, h11⟩ := except_ite_throw_any h10)
        split at h11
        · rename_i y _; cases h11; exact ⟨y, rfl⟩
        · cases h11
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    refine ⟨?_, hD', hF'⟩
    unfold evalOnnxNodeExtended
    simp [bind, Except.bind, pure, Except.pure, hDom, hFr, hOp, hNotI64, hC]
  -- Reshape
  ·
    ((try dsimp only at h4); obtain ⟨env1, hR, hPure⟩ := except_bind_ok h4); cases hPure
    have hRUnf := hR; unfold evalOnnxReshape at hRUnf
    ((try dsimp only at hRUnf); obtain ⟨_, h5⟩ := except_ite_prop_throw_any hRUnf); ((try dsimp only at h5); obtain ⟨hIO, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨_, _, h7⟩ := except_bind_ok h6)
    ((try dsimp only at h7); obtain ⟨hNe, h8⟩ := except_ite_throw_any h7); ((try dsimp only at h8); obtain ⟨hND, h9⟩ := except_ite_throw_any h8)
    have hND' : (onnxValEnvLookup env nd.outputs[0]!).isSome = false := by
      simp only [Bool.or_eq_false_iff] at hND; exact hND.1
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h9 | some _ =>
    simp only [hX] at h9
    cases hS : onnxInt64EnvLookup i64 nd.inputs[1]! with | none => simp [hS] at h9 | some _ =>
    simp only [hS] at h9
    ((try dsimp only at h9); obtain ⟨_, h10⟩ := except_ite_throw_any h9); ((try dsimp only at h10); obtain ⟨_, _, h11⟩ := except_bind_ok h10)
    have hForm : ∃ y, env' = (nd.outputs[0]!, y) :: env := by
      split at h11
      · rename_i y _; cases h11; exact ⟨y, rfl⟩
      · cases h11
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    have hNotI64 : (onnxInt64EnvLookup i64 nd.inputs[0]!).isSome = false := hDisj _ (by simp [hX])
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND' hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    refine ⟨?_, hD', hF'⟩
    unfold evalOnnxNodeExtended
    simp [bind, Except.bind, pure, Except.pure, hDom, hFr, hOp, hNotI64, hR]
  -- Transpose
  · ((try dsimp only at h4); obtain ⟨env1, hEv, hP⟩ := except_bind_ok h4); cases hP
    obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxSingleEnvOp_out_aux opset fp16 i64 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hEv)))))))))
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
  -- Slice
  ·
    ((try dsimp only at h4); obtain ⟨env1, hSl, hPure⟩ := except_bind_ok h4); cases hPure
    have hSlUnf := hSl; unfold evalOnnxSlice at hSlUnf
    ((try dsimp only at hSlUnf); obtain ⟨_, h5⟩ := except_ite_prop_throw_any hSlUnf); ((try dsimp only at h5); obtain ⟨hIO, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨_, h7⟩ := except_ite_throw_any h6)
    ((try dsimp only at h7); obtain ⟨hNe, h8⟩ := except_ite_throw_any h7); ((try dsimp only at h8); obtain ⟨hND, h9⟩ := except_ite_throw_any h8)
    have hND' : (onnxValEnvLookup env nd.outputs[0]!).isSome = false := by
      simp only [Bool.or_eq_false_iff] at hND; exact hND.1
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h9 | some x =>
    simp only [hX] at h9
    ((try dsimp only at h9); obtain ⟨starts, _, h9b⟩ := except_bind_ok h9); ((try dsimp only at h9b); obtain ⟨ends, _, h9c⟩ := except_bind_ok h9b)
    ((try dsimp only at h9c); obtain ⟨_, h10⟩ := except_ite_throw_any h9c); ((try dsimp only at h10); obtain ⟨_, h11⟩ := except_ite_prop_throw_any h10)
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    have hForm : ∃ y, env' = (nd.outputs[0]!, y) :: env := by
      split at h11
      · ((try dsimp only at h11); obtain ⟨_, _, ha⟩ := except_bind_ok h11); ((try dsimp only at ha); obtain ⟨_, ha2⟩ := except_ite_throw_any ha); try simp only [except_bind_pure] at ha2
        split at ha2
        · ((try dsimp only at ha2); obtain ⟨_, _, hs⟩ := except_bind_ok ha2); ((try dsimp only at hs); obtain ⟨_, hs2⟩ := except_ite_throw_any hs); try simp only [except_bind_pure] at hs2
          ((try dsimp only at hs2); obtain ⟨_, _, h12⟩ := except_bind_ok hs2); split at h12
          · rename_i y _; cases h12; exact ⟨y, rfl⟩
          · cases h12
        · try simp only [except_bind_pure] at ha2
          ((try dsimp only at ha2); obtain ⟨_, _, h12⟩ := except_bind_ok ha2); split at h12
          · rename_i y _; cases h12; exact ⟨y, rfl⟩
          · cases h12
      · try simp only [except_bind_pure] at h11
        split at h11
        · ((try dsimp only at h11); obtain ⟨_, _, hs⟩ := except_bind_ok h11); ((try dsimp only at hs); obtain ⟨_, hs2⟩ := except_ite_throw_any hs); try simp only [except_bind_pure] at hs2
          ((try dsimp only at hs2); obtain ⟨_, _, h12⟩ := except_bind_ok hs2); split at h12
          · rename_i y _; cases h12; exact ⟨y, rfl⟩
          · cases h12
        · try simp only [except_bind_pure] at h11
          ((try dsimp only at h11); obtain ⟨_, _, h12⟩ := except_bind_ok h11); split at h12
          · rename_i y _; cases h12; exact ⟨y, rfl⟩
          · cases h12
    have hNotI64 : (onnxInt64EnvLookup i64 nd.inputs[0]!).isSome = false := hDisj _ (by simp [hX])
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND' hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    refine ⟨?_, hD', hF'⟩
    unfold evalOnnxNodeExtended
    simp [bind, Except.bind, pure, Except.pure, hDom, hFr, hOp, hNotI64, hSl]
  -- Split
  ·
    ((try dsimp only at h4); obtain ⟨env1, hSp, hPure⟩ := except_bind_ok h4); cases hPure
    unfold evalOnnxSplit at hSp
    ((try dsimp only at hSp); obtain ⟨hOp13, h5⟩ := except_ite_prop_throw_any hSp); ((try dsimp only at h5); obtain ⟨hInSz, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨hOutNe, h7⟩ := except_ite_throw_any h6)
    ((try dsimp only at h7); obtain ⟨attrs, hAttrs, h8⟩ := except_bind_ok h7); ((try dsimp only at h8); obtain ⟨_, hSpFr, h8b⟩ := except_bind_ok h8)
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h8b | some x =>
    simp only [hX] at h8b
    ((try dsimp only at h8b); obtain ⟨hRank, h9⟩ := except_ite_throw_any h8b); ((try dsimp only at h9); obtain ⟨hAxRng, h10⟩ := except_ite_throw_any h9); ((try dsimp only at h10); obtain ⟨_, h10b⟩ := except_ite_throw_any h10)
    obtain ⟨hFr, hMemOut⟩ := checkSplitOutputsFresh_implies_state (fp16 := fp16) [] nd.outputs.toList hSpFr
    have hRankOk : (x.shape.length == 0 || !x.shape.all (· > 0)) = false := by
      cases hD : onnxShapeToDims? x.shape with
      | none => simp [hD] at hRank
      | some d =>
        have hPos := onnxShapeToDims?_all_pos hD
        cases hS : x.shape with
        | nil => simp [hS, onnxShapeToDims?, logicalToDims?, onnxShapeToCoreShape] at hD
        | cons _ _ => rw [hS] at hPos; simp [hPos]
    split at h10b
    · rename_i hHasSp
      cases hSpI : onnxInt64EnvLookup i64 nd.inputs[1]! with
      | none => simp [hSpI, throw, MonadExcept.throw, bind, Except.bind] at h10b
      | some spSpec =>
        simp only [hSpI] at h10b
        ((try dsimp only at h10b); obtain ⟨hSp1D, h10c⟩ := except_ite_throw_any h10b); simp only [except_bind_pure] at h10c
        ((try dsimp only at h10c); obtain ⟨sizes, hSizes, h12⟩ := except_bind_ok h10c)
        obtain ⟨hExtOut, hDomOut, hMonoOut⟩ := evalOnnxSplitOutputsAux_eq_extended _ _ _ _ _ _ h12
        refine ⟨?_, ?_, ?_⟩
        · unfold evalOnnxNodeExtended evalOnnxSplitExtended
          simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte, hFr, hOp, hOp13, hInSz, hOutNe, hAttrs, hX, hRankOk, hAxRng, hHasSp, hSpI, hSp1D]
          rw [hSizes]; simp only [hExtOut]
        · intro nm hL
          rcases hDomOut nm hL with hE | hIn
          · exact hDisj nm hE
          · exact (hMemOut nm hIn).2
        · intro nm hF; exact hMonoOut nm (hFp16InEnv nm hF)
    · rename_i hNoSp
      simp only [except_bind_pure] at h10b
      ((try dsimp only at h10b); obtain ⟨sizes, hSizes, h12⟩ := except_bind_ok h10b)
      obtain ⟨hExtOut, hDomOut, hMonoOut⟩ := evalOnnxSplitOutputsAux_eq_extended _ _ _ _ _ _ h12
      refine ⟨?_, ?_, ?_⟩
      · unfold evalOnnxNodeExtended evalOnnxSplitExtended
        simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte, hFr, hOp, hOp13, hInSz, hOutNe, hAttrs, hX, hRankOk, hAxRng, hNoSp]
        rw [hSizes]; simp only [hExtOut]
      · intro nm hL
        rcases hDomOut nm hL with hE | hIn
        · exact hDisj nm hE
        · exact (hMemOut nm hIn).2
      · intro nm hF; exact hMonoOut nm (hFp16InEnv nm hF)
  -- Unsqueeze
  ·
    ((try dsimp only at h4); obtain ⟨env1, hU, hPure⟩ := except_bind_ok h4); cases hPure
    unfold evalOnnxUnsqueeze at hU
    ((try dsimp only at hU); obtain ⟨hOp13, h5⟩ := except_ite_prop_throw_any hU); ((try dsimp only at h5); obtain ⟨hIO, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨hAttr0, h7⟩ := except_ite_throw_any h6)
    ((try dsimp only at h7); obtain ⟨hNe, h8⟩ := except_ite_throw_any h7); ((try dsimp only at h8); obtain ⟨hND, h9⟩ := except_ite_throw_any h8)
    have hND' : (onnxValEnvLookup env nd.outputs[0]!).isSome = false := by
      simp only [Bool.or_eq_false_iff] at hND; exact hND.1
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h9 | some x =>
    simp only [hX] at h9
    cases hAx : onnxInt64EnvLookup i64 nd.inputs[1]! with | none => simp [hAx] at h9 | some axSpec =>
    simp only [hAx] at h9
    ((try dsimp only at h9); obtain ⟨hAx1D, h10⟩ := except_ite_throw_any h9); ((try dsimp only at h10); obtain ⟨outSh, hResSh, h11⟩ := except_bind_ok h10)
    unfold resolveOnnxUnsqueezeShape at hResSh
    ((try dsimp only at hResSh); obtain ⟨_, hR1⟩ := except_ite_throw_any hResSh); ((try dsimp only at hR1); obtain ⟨hAxNe, hR2⟩ := except_ite_throw_any hR1); ((try dsimp only at hR2); obtain ⟨_, hR3⟩ := except_ite_throw_any hR2)
    ((try dsimp only at hR3); obtain ⟨sorted, hSort, hR4⟩ := except_bind_ok hR3); ((try dsimp only at hR4); obtain ⟨_, hR5⟩ := except_ite_throw_any hR4); cases hR5
    cases hEr : evalReshape (insertUnitAxesAux 0 sorted (x.shape.length + axSpec.values.size) x.shape).toArray x with
    | none => simp [hEr] at h11
    | some y =>
      simp only [hEr, pure, Except.pure, Except.ok.injEq] at h11; subst h11
      have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
      have hNotI64 : (onnxInt64EnvLookup i64 nd.inputs[0]!).isSome = false := hDisj _ (by simp [hX])
      obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND' ⟨y, rfl⟩ hI64Out hQOut hDeqOut hDisj hFp16InEnv
      have hExtAx : extractOnnxUnsqueezeAxes opset i64 nd = .ok axSpec.values := by
        unfold extractOnnxUnsqueezeAxes
        have hGe13 : opset ≥ 13 := by omega
        simp [hGe13, hIO, hAttr0, hAx, hAx1D]; rfl
      refine ⟨?_, hD', hF'⟩
      unfold evalOnnxNodeExtended evalOnnxUnsqueezeExtended
      simp [bind, Except.bind, pure, Except.pure, hDom, hFr, hOp, hNotI64, hExtAx, hAxNe, hX, hSort, hEr]
  -- Squeeze
  ·
    ((try dsimp only at h4); obtain ⟨env1, hSq, hPure⟩ := except_bind_ok h4); cases hPure
    unfold evalOnnxSqueeze at hSq
    ((try dsimp only at hSq); obtain ⟨hOp13, h5⟩ := except_ite_prop_throw_any hSq); ((try dsimp only at h5); obtain ⟨hIO, h6⟩ := except_ite_throw_any h5); ((try dsimp only at h6); obtain ⟨hAttr0, h7⟩ := except_ite_throw_any h6)
    ((try dsimp only at h7); obtain ⟨hNe, h8⟩ := except_ite_throw_any h7); ((try dsimp only at h8); obtain ⟨hND, h9⟩ := except_ite_throw_any h8)
    have hND' : (onnxValEnvLookup env nd.outputs[0]!).isSome = false := by
      simp only [Bool.or_eq_false_iff] at hND; exact hND.1
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h9 | some x =>
    simp only [hX] at h9
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    have hNotI64 : (onnxInt64EnvLookup i64 nd.inputs[0]!).isSome = false := hDisj _ (by simp [hX])
    have hGe13 : opset ≥ 13 := by omega
    split at h9
    · rename_i hHasAx
      cases hAx : onnxInt64EnvLookup i64 nd.inputs[1]! with
      | none => simp [hAx, throw, MonadExcept.throw, bind, Except.bind] at h9
      | some axSpec =>
        simp only [hAx] at h9
        ((try dsimp only at h9); obtain ⟨hAx1D, h9b⟩ := except_ite_throw_any h9); simp only [except_bind_pure] at h9b
        ((try dsimp only at h9b); obtain ⟨outSh, hResSh, h11⟩ := except_bind_ok h9b)
        unfold resolveOnnxSqueezeShape at hResSh
        ((try dsimp only at hResSh); obtain ⟨_, hR1⟩ := except_ite_throw_any hResSh); ((try dsimp only at hR1); obtain ⟨hAxNe, hR2⟩ := except_ite_throw_any hR1); ((try dsimp only at hR2); obtain ⟨sorted, hSort, hR3⟩ := except_bind_ok hR2)
        ((try dsimp only at hR3); obtain ⟨hAll1, hR4⟩ := except_ite_throw_any hR3); simp only [except_bind_pure] at hR4
        ((try dsimp only at hR4); obtain ⟨_, hR5⟩ := except_ite_throw_any hR4); ((try dsimp only at hR5); obtain ⟨_, hR6⟩ := except_ite_throw_any hR5); cases hR6
        cases hEr : evalReshape (dropAxesFromShapeAux 0 sorted x.shape).toArray x with
        | none => simp [hEr] at h11
        | some y =>
          simp only [hEr, pure, Except.pure, Except.ok.injEq] at h11; subst h11
          obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND' ⟨y, rfl⟩ hI64Out hQOut hDeqOut hDisj hFp16InEnv
          have hExtAx : extractOnnxSqueezeAxes opset i64 nd = .ok (some axSpec.values) := by
            unfold extractOnnxSqueezeAxes
            simp [hGe13, hIO, hAttr0, hHasAx, hAx, hAx1D]; rfl
          refine ⟨?_, hD', hF'⟩
          unfold evalOnnxNodeExtended evalOnnxSqueezeExtended
          simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, Bool.and_false, ↓reduceIte, hFr, hOp, hNotI64, hExtAx, hAxNe, hX, hSort, hAll1, hEr]
    · rename_i hNoAx
      simp only [except_bind_pure] at h9
      ((try dsimp only at h9); obtain ⟨outSh, hResSh, h11⟩ := except_bind_ok h9)
      unfold resolveOnnxSqueezeShape at hResSh
      ((try dsimp only at hResSh); obtain ⟨_, hR1⟩ := except_ite_throw_any hResSh); simp only [except_bind_pure] at hR1
      ((try dsimp only at hR1); obtain ⟨_, hR2⟩ := except_ite_throw_any hR1); ((try dsimp only at hR2); obtain ⟨_, hR3⟩ := except_ite_throw_any hR2); cases hR3
      cases hEr : evalReshape (x.shape.filter (· != 1)).toArray x with
      | none => simp [hEr] at h11
      | some y =>
        simp only [hEr, pure, Except.pure, Except.ok.injEq] at h11; subst h11
        obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND' ⟨y, rfl⟩ hI64Out hQOut hDeqOut hDisj hFp16InEnv
        have hExtAx : extractOnnxSqueezeAxes opset i64 nd = .ok none := by
          unfold extractOnnxSqueezeAxes
          simp [hGe13, hIO, hAttr0, hNoAx]; rfl
        refine ⟨?_, hD', hF'⟩
        unfold evalOnnxNodeExtended evalOnnxSqueezeExtended
        simp [bind, Except.bind, pure, Except.pure, hDom, hFr, hOp, hNotI64, hExtAx, hX, hEr]
  -- Pad
  · ((try dsimp only at h4); obtain ⟨env1, hEv, hP⟩ := except_bind_ok h4); cases hP
    obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxSingleEnvOp_out_aux opset fp16 i64 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hEv))))))))))
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    refine ⟨?_, hD', hF'⟩
    unfold evalOnnxNodeExtended
    simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte, hFr, hOp, hOk]
  -- MatMul
  · ((try dsimp only at h4); obtain ⟨env1, hEv, hP⟩ := except_bind_ok h4); cases hP
    obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxSingleEnvOp_out_aux opset fp16 i64 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hEv))))))))))
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm hI64Out hQOut hDeqOut hDisj hFp16InEnv
    exact ⟨hWild hFr (by simp [hOp]), hD', hF'⟩
  -- wildcard
  · cases h4

private theorem evalOnnxNodes_implies_extended
    (opset : Int) (fp16 : List OnnxInitSpec) (q : OnnxQuantInitMap)
    (i64 : OnnxInt64InitMap) (deq : OnnxDeqWeightMap) (env : OnnxValEnv)
    (nodes : List OnnxNode)
    {envF : OnnxValEnv} {i64F : OnnxInt64InitMap} {deqF : OnnxDeqWeightMap}
    (hOpset : opset ≥ 7)
    (hDisj : ∀ nm, (onnxValEnvLookup env nm).isSome = true → (onnxInt64EnvLookup i64 nm).isSome = false)
    (hFp16InEnv : ∀ nm, (onnxFp16InitLookup fp16 nm).isSome = true → (onnxValEnvLookup env nm).isSome = true)
    (hOk : evalOnnxNodes opset fp16 q i64 deq env nodes = .ok (envF, i64F, deqF)) :
    evalOnnxNodesExtended opset
      ({ fp16Inits := fp16, quantInits := q, int64Inits := i64,
         f32Inits := [], deqEnv := deq, env := env } : OnnxEvalState) nodes =
      .ok ({ fp16Inits := fp16, quantInits := q, int64Inits := i64F,
             f32Inits := [], deqEnv := deqF, env := envF } : OnnxEvalState) := by
  induction nodes generalizing i64 deq env with
  | nil => cases hOk; rfl
  | cons nd rest ih =>
    unfold evalOnnxNodes at hOk
    obtain ⟨⟨env1, i64_1, deq1⟩, hStep, hRest⟩ := except_bind_ok hOk
    obtain ⟨hExtStep, hDisj1, hFp16_1⟩ := evalOnnxNode_implies_extended hOpset hDisj hFp16InEnv hStep
    unfold evalOnnxNodesExtended
    simp only [bind, Except.bind, hExtStep]
    exact ih i64_1 deq1 env1 hDisj1 hFp16_1 hRest

/-- Any successful extended evaluation `evalOnnxGraphExtended` guarantees identical results
    from the top-level `evalOnnxGraph` entry point (for any valid ONNX opset `≥ 7`). -/
theorem evalOnnxGraph_of_extended {opset : Int} {g : OnnxGraph}
    {inputs outs : Array (Machine.Surface UInt16)}
    (hOpset : opset ≥ 7)
    (hExt : evalOnnxGraphExtended opset g inputs = .ok outs) :
    evalOnnxGraph opset g inputs = .ok outs := by
  unfold evalOnnxGraph
  cases hQ : extractOnnxAllInitSpecsWithQuant g with
  | error _ => exact hExt
  | ok triple =>
    rcases triple with ⟨fp16Inits, int64Inits, quantInits⟩
    have hF32 : extractOnnxAllInitSpecsWithF32 g = .ok (fp16Inits, int64Inits, quantInits, []) :=
      extractOnnxAllInitSpecsWithQuant_implies_f32 hQ
    have hExtUnf := hExt
    unfold evalOnnxGraphExtended at hExtUnf
    obtain ⟨⟨fp16', i64', q', f32'⟩, hF32', hE0⟩ := except_bind_ok hExtUnf
    rw [hF32] at hF32'; cases hF32'
    ((try dsimp only at hE0); obtain ⟨inSpecs, hInSpecs, hE1⟩ := except_bind_ok hE0)
    ((try dsimp only at hE1); obtain ⟨hOutsNe, hE2⟩ := except_ite_throw_any hE1)
    ((try dsimp only at hE2); obtain ⟨envIn, hBuildIn, hE3⟩ := except_bind_ok hE2)
    ((try dsimp only at hE3); obtain ⟨stF, hNodesExt, hE4⟩ := except_bind_ok hE3)
    ((try dsimp only at hE4); obtain ⟨outList, hCollect, hPure⟩ := except_bind_ok hE4)
    cases hPure
    simp only [bind, Except.bind, hInSpecs, hOutsNe, Bool.false_eq_true, ↓reduceIte, hBuildIn]
    cases hStd : evalOnnxNodes opset fp16Inits.toList quantInits int64Inits []
        (buildOnnxInitEnv fp16Inits.toList envIn) g.nodes.toList with
    | error _ => exact hExt
    | ok resStd =>
      rcases resStd with ⟨envStd, i64Std, deqStd⟩
      have hDisj0 : ∀ nm, (onnxValEnvLookup (buildOnnxInitEnv fp16Inits.toList envIn) nm).isSome = true →
          (onnxInt64EnvLookup int64Inits nm).isSome = false := by
        intro nm hL
        cases hI : onnxInt64EnvLookup int64Inits nm with
        | none => rfl
        | some sp =>
          have hMemI64 : nm ∈ int64Inits.map (·.1) := onnxInt64EnvLookup_isSome_mem int64Inits nm (by simp [hI])
          have hF32Copy := hF32
          unfold extractOnnxAllInitSpecsWithF32 at hF32Copy
          obtain ⟨⟨fp16L, i64L, qL, f32L⟩, hAux, hP⟩ := except_bind_ok hF32Copy
          cases hP
          have hNotFp16 : nm ∉ fp16L.map (·.name) := by
            intro hM; exact (extractOnnxAllInitSpecsWithF32Aux_props _ _ hAux).2.2 nm hM hMemI64
          unfold extractOnnxInputSpecs at hInSpecs
          rw [hF32] at hInSpecs
          dsimp only at hInSpecs
          ((try dsimp only at hInSpecs); obtain ⟨_, hIn1⟩ := except_ite_throw_any hInSpecs)
          ((try dsimp only at hIn1); obtain ⟨inL, hInAux, hInP⟩ := except_bind_ok hIn1)
          cases hInP
          have hNotInSpecs : nm ∉ inL.map (·.name) :=
            extractOnnxInputSpecsAux_disjoint _ _ hInAux nm (by simp [hMemI64])
          have hNoneIn : onnxValEnvLookup envIn nm = none :=
            onnxValEnvLookup_buildOnnxInputEnv_none _ _ _ hBuildIn rfl hNotInSpecs
          have hNone0 : onnxValEnvLookup (buildOnnxInitEnv fp16L envIn) nm = none :=
            onnxValEnvLookup_buildOnnxInitEnv_none _ _ hNoneIn hNotFp16
          simp [hNone0] at hL
      have hFp16_0 : ∀ nm, (onnxFp16InitLookup fp16Inits.toList nm).isSome = true →
          (onnxValEnvLookup (buildOnnxInitEnv fp16Inits.toList envIn) nm).isSome = true :=
        fun nm hM => onnxValEnvLookup_buildOnnxInitEnv_isSome_of_mem fp16Inits.toList envIn nm hM
      have hNodesEq := evalOnnxNodes_implies_extended opset fp16Inits.toList quantInits int64Inits []
        (buildOnnxInitEnv fp16Inits.toList envIn) g.nodes.toList hOpset hDisj0 hFp16_0 hStd
      rw [hNodesEq] at hNodesExt
      cases hNodesExt
      simp [hCollect, pure, Except.pure]


end Vane.Proofs.E2E
