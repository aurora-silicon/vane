module
public import Vane.Spec.OnnxGraphSem
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimExtendedBase

public section

/-!
# Split submodule of `SimExtendedBase`/`SimDenseConvT1D` (Vane/Proofs/E2E/SimExtendedBaseLiftNorm.lean)

Content moved verbatim from the original monolithic module.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Spec
open Vane.Proofs.ProofHelpers

theorem evalOnnxReduceMean_lift {opset : Int} {i64 : OnnxInt64InitMap}
    {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hR : evalOnnxReduceMean opset i64 envSub nd = .ok envSub') :
    ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxReduceMean opset i64 envFull nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  unfold evalOnnxReduceMean at hR ⊢
  ((try dsimp only at hR); obtain ⟨hOp7, h5⟩ := except_ite_prop_throw_any hR); ((try dsimp only at h5); obtain ⟨hOutB, h6⟩ := except_ite_throw_any h5)
  have hOut : nd.outputs.size = 1 := by simpa [bne_eq_false_iff_eq] using hOutB
  have hFr0 : (onnxValEnvLookup envFull nd.outputs[0]!).isSome = false :=
    hFrOut _ (by rw [array_toList_singleton hOut]; simp)
  simp only [hOp7, hOutB, Bool.false_eq_true, ↓reduceIte]
  by_cases h18 : opset < 18
  · simp only [h18, ↓reduceIte] at h6 ⊢
    ((try dsimp only at h6); obtain ⟨hIn, h6b⟩ := except_ite_throw_any h6); ((try dsimp only at h6b); obtain ⟨at1, hAt, h7⟩ := except_bind_ok h6b)
    ((try dsimp only at h7); obtain ⟨hNe, h8⟩ := except_ite_throw_any h7); ((try dsimp only at h8); obtain ⟨hND, h9⟩ := except_ite_throw_any h8)
    have hNDf : ((onnxValEnvLookup envFull nd.outputs[0]!).isSome || (onnxInt64EnvLookup i64 nd.outputs[0]!).isSome) = false := by
      simp only [Bool.or_eq_false_iff] at hND ⊢; exact ⟨hFr0, hND.2⟩
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h9 | some x =>
    simp only [hX, except_bind_pure] at h9
    simp only [hIn, Bool.false_eq_true, ↓reduceIte]
    rw [hAt]; simp only [except_bind_ok_eq, hNe, hNDf, Bool.false_eq_true, ↓reduceIte, hEnv _ _ hX, except_bind_pure]
    rcases except_ite_cases h9 with ⟨hNoop, h'⟩ | ⟨hNoop, h'⟩
    · simp only [hNoop, ↓reduceIte]; cases h'; exact ⟨x, rfl, rfl⟩
    · simp only [hNoop, Bool.false_eq_true, ↓reduceIte]
      rcases except_ite_cases h' with ⟨hEmp, h''⟩ | ⟨hEmp, h''⟩
      · simp only [hEmp, ↓reduceIte]
        (try simp only [except_bind_pure] at h'' ⊢)
        ((try dsimp only at h''); obtain ⟨hSE, h1⟩ := except_ite_throw_any h''); simp only [hSE, Bool.false_eq_true, ↓reduceIte]
        rcases except_ite_cases h1 with ⟨hCb, h1'⟩ | ⟨hCb, h1'⟩
        · simp only [hCb, ↓reduceIte]; (try simp only [except_bind_pure] at h1' ⊢)
          rcases except_ite_cases h1' with ⟨hKd, h2'⟩ | ⟨hKd, h2'⟩
          · simp only [hKd, ↓reduceIte]; cases h2'; exact ⟨x, rfl, rfl⟩
          · simp only [hKd, Bool.false_eq_true, ↓reduceIte]
            (try dsimp only at h2' ⊢)
            revert h2'; split
            · rename_i y hEv; intro h2'; (try simp only [hEv]); cases h2'; exact ⟨y, rfl, rfl⟩
            · intro h2'; cases h2'
        · simp only [hCb, Bool.false_eq_true, ↓reduceIte]
          ((try dsimp only at h1'); obtain ⟨yKeep, hYK, h2⟩ := except_bind_ok h1'); rw [hYK]; simp only [except_bind_ok_eq]
          rcases except_ite_cases h2 with ⟨hKd, h2'⟩ | ⟨hKd, h2'⟩
          · simp only [hKd, ↓reduceIte]; cases h2'; exact ⟨yKeep, rfl, rfl⟩
          · simp only [hKd, Bool.false_eq_true, ↓reduceIte]
            (try dsimp only at h2' ⊢)
            revert h2'; split
            · rename_i y hEv; intro h2'; (try simp only [hEv]); cases h2'; exact ⟨y, rfl, rfl⟩
            · intro h2'; cases h2'
      · simp only [hEmp, Bool.false_eq_true, ↓reduceIte]
        ((try dsimp only at h''); obtain ⟨sa, hSa, hsa⟩ := except_bind_ok h''); rw [hSa]; simp only [except_bind_ok_eq]
        ((try dsimp only at hsa); obtain ⟨hSE, h1⟩ := except_ite_throw_any hsa); simp only [hSE, Bool.false_eq_true, ↓reduceIte]
        rcases except_ite_cases h1 with ⟨hCb, h1'⟩ | ⟨hCb, h1'⟩
        · simp only [hCb, ↓reduceIte]; (try simp only [except_bind_pure] at h1' ⊢)
          rcases except_ite_cases h1' with ⟨hKd, h2'⟩ | ⟨hKd, h2'⟩
          · simp only [hKd, ↓reduceIte]; cases h2'; exact ⟨x, rfl, rfl⟩
          · simp only [hKd, Bool.false_eq_true, ↓reduceIte]
            (try dsimp only at h2' ⊢)
            revert h2'; split
            · rename_i y hEv; intro h2'; (try simp only [hEv]); cases h2'; exact ⟨y, rfl, rfl⟩
            · intro h2'; cases h2'
        · simp only [hCb, Bool.false_eq_true, ↓reduceIte]
          ((try dsimp only at h1'); obtain ⟨yKeep, hYK, h2⟩ := except_bind_ok h1'); rw [hYK]; simp only [except_bind_ok_eq]
          rcases except_ite_cases h2 with ⟨hKd, h2'⟩ | ⟨hKd, h2'⟩
          · simp only [hKd, ↓reduceIte]; cases h2'; exact ⟨yKeep, rfl, rfl⟩
          · simp only [hKd, Bool.false_eq_true, ↓reduceIte]
            (try dsimp only at h2' ⊢)
            revert h2'; split
            · rename_i y hEv; intro h2'; (try simp only [hEv]); cases h2'; exact ⟨y, rfl, rfl⟩
            · intro h2'; cases h2'
  · simp only [h18, ↓reduceIte] at h6 ⊢
    ((try dsimp only at h6); obtain ⟨hIn, h6b⟩ := except_ite_throw_any h6); ((try dsimp only at h6b); obtain ⟨at1, hAt, h7⟩ := except_bind_ok h6b)
    ((try dsimp only at h7); obtain ⟨hNe, h8⟩ := except_ite_throw_any h7); ((try dsimp only at h8); obtain ⟨hND, h9⟩ := except_ite_throw_any h8)
    have hNDf : ((onnxValEnvLookup envFull nd.outputs[0]!).isSome || (onnxInt64EnvLookup i64 nd.outputs[0]!).isSome) = false := by
      simp only [Bool.or_eq_false_iff] at hND ⊢; exact ⟨hFr0, hND.2⟩
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h9 | some x =>
    simp only [hX] at h9
    simp only [hIn, Bool.false_eq_true, ↓reduceIte]
    rw [hAt]; simp only [except_bind_ok_eq, hNe, hNDf, Bool.false_eq_true, ↓reduceIte, hEnv _ _ hX]
    by_cases hA2 : (nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty) = true
    · simp only [hA2, ↓reduceIte] at h9 ⊢
      cases hAx : onnxInt64EnvLookup i64 nd.inputs[1]! with
      | none => simp [hAx, throw, MonadExcept.throw, bind, Except.bind] at h9
      | some axSp =>
        simp only [hAx] at h9 ⊢
        ((try dsimp only at h9); obtain ⟨h1D, h9b⟩ := except_ite_throw_any h9); simp only [h1D, Bool.false_eq_true, ↓reduceIte, except_bind_pure] at h9b ⊢
        rcases except_ite_cases h9b with ⟨hNoop, h'⟩ | ⟨hNoop, h'⟩
        · simp only [hNoop, ↓reduceIte]; cases h'; exact ⟨x, rfl, rfl⟩
        · simp only [hNoop, Bool.false_eq_true, ↓reduceIte]
          rcases except_ite_cases h' with ⟨hEmp, h''⟩ | ⟨hEmp, h''⟩
          · simp only [hEmp, ↓reduceIte]
            (try simp only [except_bind_pure] at h'' ⊢)
            ((try dsimp only at h''); obtain ⟨hSE, h1⟩ := except_ite_throw_any h''); simp only [hSE, Bool.false_eq_true, ↓reduceIte]
            rcases except_ite_cases h1 with ⟨hCb, h1'⟩ | ⟨hCb, h1'⟩
            · simp only [hCb, ↓reduceIte]; (try simp only [except_bind_pure] at h1' ⊢)
              rcases except_ite_cases h1' with ⟨hKd, h2'⟩ | ⟨hKd, h2'⟩
              · simp only [hKd, ↓reduceIte]; cases h2'; exact ⟨x, rfl, rfl⟩
              · simp only [hKd, Bool.false_eq_true, ↓reduceIte]
                (try dsimp only at h2' ⊢)
                revert h2'; split
                · rename_i y hEv; intro h2'; (try simp only [hEv]); cases h2'; exact ⟨y, rfl, rfl⟩
                · intro h2'; cases h2'
            · simp only [hCb, Bool.false_eq_true, ↓reduceIte]
              ((try dsimp only at h1'); obtain ⟨yKeep, hYK, h2⟩ := except_bind_ok h1'); rw [hYK]; simp only [except_bind_ok_eq]
              rcases except_ite_cases h2 with ⟨hKd, h2'⟩ | ⟨hKd, h2'⟩
              · simp only [hKd, ↓reduceIte]; cases h2'; exact ⟨yKeep, rfl, rfl⟩
              · simp only [hKd, Bool.false_eq_true, ↓reduceIte]
                (try dsimp only at h2' ⊢)
                revert h2'; split
                · rename_i y hEv; intro h2'; (try simp only [hEv]); cases h2'; exact ⟨y, rfl, rfl⟩
                · intro h2'; cases h2'
          · simp only [hEmp, Bool.false_eq_true, ↓reduceIte]
            ((try dsimp only at h''); obtain ⟨sa, hSa, hsa⟩ := except_bind_ok h''); rw [hSa]; simp only [except_bind_ok_eq]
            ((try dsimp only at hsa); obtain ⟨hSE, h1⟩ := except_ite_throw_any hsa); simp only [hSE, Bool.false_eq_true, ↓reduceIte]
            rcases except_ite_cases h1 with ⟨hCb, h1'⟩ | ⟨hCb, h1'⟩
            · simp only [hCb, ↓reduceIte]; (try simp only [except_bind_pure] at h1' ⊢)
              rcases except_ite_cases h1' with ⟨hKd, h2'⟩ | ⟨hKd, h2'⟩
              · simp only [hKd, ↓reduceIte]; cases h2'; exact ⟨x, rfl, rfl⟩
              · simp only [hKd, Bool.false_eq_true, ↓reduceIte]
                (try dsimp only at h2' ⊢)
                revert h2'; split
                · rename_i y hEv; intro h2'; (try simp only [hEv]); cases h2'; exact ⟨y, rfl, rfl⟩
                · intro h2'; cases h2'
            · simp only [hCb, Bool.false_eq_true, ↓reduceIte]
              ((try dsimp only at h1'); obtain ⟨yKeep, hYK, h2⟩ := except_bind_ok h1'); rw [hYK]; simp only [except_bind_ok_eq]
              rcases except_ite_cases h2 with ⟨hKd, h2'⟩ | ⟨hKd, h2'⟩
              · simp only [hKd, ↓reduceIte]; cases h2'; exact ⟨yKeep, rfl, rfl⟩
              · simp only [hKd, Bool.false_eq_true, ↓reduceIte]
                (try dsimp only at h2' ⊢)
                revert h2'; split
                · rename_i y hEv; intro h2'; (try simp only [hEv]); cases h2'; exact ⟨y, rfl, rfl⟩
                · intro h2'; cases h2'
    · have hA2F : (nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty) = false := Bool.eq_false_iff.mpr hA2
      simp only [hA2F, Bool.false_eq_true, ↓reduceIte] at h9 ⊢
      try simp only [except_bind_pure] at h9 ⊢
      rcases except_ite_cases h9 with ⟨hNoop, h'⟩ | ⟨hNoop, h'⟩
      · simp only [hNoop, ↓reduceIte]; cases h'; exact ⟨x, rfl, rfl⟩
      · simp only [hNoop, Bool.false_eq_true, ↓reduceIte]
        rcases except_ite_cases h' with ⟨hEmp, h''⟩ | ⟨hEmp, h''⟩
        · simp only [hEmp, ↓reduceIte]
          (try simp only [except_bind_pure] at h'' ⊢)
          ((try dsimp only at h''); obtain ⟨hSE, h1⟩ := except_ite_throw_any h''); simp only [hSE, Bool.false_eq_true, ↓reduceIte]
          rcases except_ite_cases h1 with ⟨hCb, h1'⟩ | ⟨hCb, h1'⟩
          · simp only [hCb, ↓reduceIte]; (try simp only [except_bind_pure] at h1' ⊢)
            rcases except_ite_cases h1' with ⟨hKd, h2'⟩ | ⟨hKd, h2'⟩
            · simp only [hKd, ↓reduceIte]; cases h2'; exact ⟨x, rfl, rfl⟩
            · simp only [hKd, Bool.false_eq_true, ↓reduceIte]
              (try dsimp only at h2' ⊢)
              revert h2'; split
              · rename_i y hEv; intro h2'; (try simp only [hEv]); cases h2'; exact ⟨y, rfl, rfl⟩
              · intro h2'; cases h2'
          · simp only [hCb, Bool.false_eq_true, ↓reduceIte]
            ((try dsimp only at h1'); obtain ⟨yKeep, hYK, h2⟩ := except_bind_ok h1'); rw [hYK]; simp only [except_bind_ok_eq]
            rcases except_ite_cases h2 with ⟨hKd, h2'⟩ | ⟨hKd, h2'⟩
            · simp only [hKd, ↓reduceIte]; cases h2'; exact ⟨yKeep, rfl, rfl⟩
            · simp only [hKd, Bool.false_eq_true, ↓reduceIte]
              (try dsimp only at h2' ⊢)
              revert h2'; split
              · rename_i y hEv; intro h2'; (try simp only [hEv]); cases h2'; exact ⟨y, rfl, rfl⟩
              · intro h2'; cases h2'
        · simp only [hEmp, Bool.false_eq_true, ↓reduceIte]
          ((try dsimp only at h''); obtain ⟨sa, hSa, hsa⟩ := except_bind_ok h''); rw [hSa]; simp only [except_bind_ok_eq]
          ((try dsimp only at hsa); obtain ⟨hSE, h1⟩ := except_ite_throw_any hsa); simp only [hSE, Bool.false_eq_true, ↓reduceIte]
          rcases except_ite_cases h1 with ⟨hCb, h1'⟩ | ⟨hCb, h1'⟩
          · simp only [hCb, ↓reduceIte]; (try simp only [except_bind_pure] at h1' ⊢)
            rcases except_ite_cases h1' with ⟨hKd, h2'⟩ | ⟨hKd, h2'⟩
            · simp only [hKd, ↓reduceIte]; cases h2'; exact ⟨x, rfl, rfl⟩
            · simp only [hKd, Bool.false_eq_true, ↓reduceIte]
              (try dsimp only at h2' ⊢)
              revert h2'; split
              · rename_i y hEv; intro h2'; (try simp only [hEv]); cases h2'; exact ⟨y, rfl, rfl⟩
              · intro h2'; cases h2'
          · simp only [hCb, Bool.false_eq_true, ↓reduceIte]
            ((try dsimp only at h1'); obtain ⟨yKeep, hYK, h2⟩ := except_bind_ok h1'); rw [hYK]; simp only [except_bind_ok_eq]
            rcases except_ite_cases h2 with ⟨hKd, h2'⟩ | ⟨hKd, h2'⟩
            · simp only [hKd, ↓reduceIte]; cases h2'; exact ⟨yKeep, rfl, rfl⟩
            · simp only [hKd, Bool.false_eq_true, ↓reduceIte]
              (try dsimp only at h2' ⊢)
              revert h2'; split
              · rename_i y hEv; intro h2'; (try simp only [hEv]); cases h2'; exact ⟨y, rfl, rfl⟩
              · intro h2'; cases h2'

theorem evalOnnxLayerNorm_lift {opset : Int}
    {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hR : evalOnnxLayerNorm opset envSub nd = .ok envSub') :
    ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxLayerNorm opset envFull nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  unfold evalOnnxLayerNorm at hR ⊢
  (obtain ⟨hOp17, h5⟩ := except_ite_prop_throw_any hR); (obtain ⟨hIO, h6⟩ := except_ite_throw_any h5); (obtain ⟨at1, hAt, h6b⟩ := except_bind_ok h6)
  (obtain ⟨hE1, h6c⟩ := except_ite_throw_any h6b); (obtain ⟨hE2, h7⟩ := except_ite_throw_any h6c)
  (obtain ⟨hNe, h8⟩ := except_ite_throw_any h7); (obtain ⟨_, h9⟩ := except_ite_throw_any h8)
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hFr0 : (onnxValEnvLookup envFull nd.outputs[0]!).isSome = false :=
    hFrOut _ (by rw [array_toList_singleton hOut]; simp)
  cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h9 | some x =>
  rw [hX] at h9
  cases hS : onnxValEnvLookup envSub nd.inputs[1]! with | none => simp [hS] at h9 | some s =>
  rw [hS] at h9
  simp only [hOp17, hIO, Bool.false_eq_true, ↓reduceIte]
  rw [hAt]; simp only [except_bind_ok_eq, hE1, hE2, hNe, hFr0, Bool.false_eq_true, ↓reduceIte, hEnv _ _ hX, hEnv _ _ hS]
  cases hBOpt : (if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none) with
  | none =>
    simp only [hBOpt, except_bind_pure] at h9 ⊢
    (obtain ⟨h1, h10⟩ := except_ite_throw_any h9); (obtain ⟨h2, h11⟩ := except_ite_throw_any h10); (obtain ⟨h3, h12⟩ := except_ite_throw_any h11)
    (obtain ⟨_, h4b, h13⟩ := except_bind_ok h12); (obtain ⟨_, h5b, h14⟩ := except_bind_ok h13); (obtain ⟨_, h6d, h15⟩ := except_bind_ok h14)
    (obtain ⟨_, h7b, h16⟩ := except_bind_ok h15); (obtain ⟨_, h8b, h17⟩ := except_bind_ok h16); (obtain ⟨_, h9b, h18⟩ := except_bind_ok h17)
    (obtain ⟨_, h10b, h19⟩ := except_bind_ok h18); (obtain ⟨y, hEv, hP2⟩ := except_bind_ok h19)
    simp only [pure, Except.pure, Except.ok.injEq] at hP2; subst hP2
    simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
    rw [h4b]; simp only [except_bind_ok_eq]
    rw [h5b]; simp only [except_bind_ok_eq]
    rw [h6d]; simp only [except_bind_ok_eq]
    rw [h7b]; simp only [except_bind_ok_eq]
    rw [h8b]; simp only [except_bind_ok_eq]
    rw [h9b]; simp only [except_bind_ok_eq]
    rw [h10b]; simp only [except_bind_ok_eq]
    rw [hEv]; exact ⟨y, rfl, rfl⟩
  | some bn =>
    simp only [hBOpt] at h9 ⊢
    cases hBi : onnxValEnvLookup envSub bn with
    | none => simp [hBi, throw, MonadExcept.throw, bind, Except.bind] at h9
    | some b =>
      simp only [hBi, except_bind_pure] at h9
      simp only [hEnv _ _ hBi, except_bind_pure]
      (obtain ⟨h1, h10⟩ := except_ite_throw_any h9); (obtain ⟨h2, h11⟩ := except_ite_throw_any h10); (obtain ⟨h2b, h11b⟩ := except_ite_throw_any h11); (obtain ⟨h3, h12⟩ := except_ite_throw_any h11b)
      (obtain ⟨_, h4b, h13⟩ := except_bind_ok h12); (obtain ⟨_, h5b, h14⟩ := except_bind_ok h13); (obtain ⟨_, h6d, h15⟩ := except_bind_ok h14)
      (obtain ⟨_, h7b, h16⟩ := except_bind_ok h15); (obtain ⟨_, h8b, h17⟩ := except_bind_ok h16); (obtain ⟨_, h9b, h18⟩ := except_bind_ok h17)
      (obtain ⟨_, h10b, h19⟩ := except_bind_ok h18); (obtain ⟨_, h11c, h20⟩ := except_bind_ok h19); (obtain ⟨y, hEv, hP2⟩ := except_map_ok h20); subst hP2
      simp only [h1, h2, h2b, h3, Bool.false_eq_true, ↓reduceIte]
      rw [h4b]; simp only [except_bind_ok_eq]
      rw [h5b]; simp only [except_bind_ok_eq]
      rw [h6d]; simp only [except_bind_ok_eq]
      rw [h7b]; simp only [except_bind_ok_eq]
      rw [h8b]; simp only [except_bind_ok_eq]
      rw [h9b]; simp only [except_bind_ok_eq]
      rw [h10b]; simp only [except_bind_ok_eq]
      rw [h11c]; simp only [except_bind_ok_eq]
      rw [hEv]; exact ⟨y, rfl, rfl⟩

set_option maxHeartbeats 800000 in
theorem evalOnnxGroupNorm_lift {opset : Int} {fp16Sub fp16Full : List OnnxInitSpec}
    {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hFp : ∀ nm sp, onnxFp16InitLookup fp16Sub nm = some sp → onnxFp16InitLookup fp16Full nm = some sp)
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hR : evalOnnxGroupNorm opset fp16Sub envSub nd = .ok envSub') :
    ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxGroupNorm opset fp16Full envFull nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  unfold evalOnnxGroupNorm at hR ⊢
  (obtain ⟨hOp21, h5⟩ := except_ite_prop_throw_any hR); (obtain ⟨hIO, h6⟩ := except_ite_throw_any h5); (obtain ⟨at1, hAt, h7⟩ := except_bind_ok h6)
  (obtain ⟨hNe, h8⟩ := except_ite_throw_any h7); (obtain ⟨_, h9⟩ := except_ite_throw_any h8)
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hFr0 : (onnxValEnvLookup envFull nd.outputs[0]!).isSome = false :=
    hFrOut _ (by rw [array_toList_singleton hOut]; simp)
  cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h9 | some x =>
  rw [hX] at h9
  (obtain ⟨hSF, h9b⟩ := except_ite_throw_any h9)
  have hSFf : (onnxFp16InitLookup fp16Full nd.inputs[1]!).isNone = false := by
    cases hS0 : onnxFp16InitLookup fp16Sub nd.inputs[1]! with | none => simp [hS0] at hSF | some _ => simp [hFp _ _ hS0]
  cases hS : onnxValEnvLookup envSub nd.inputs[1]! with | none => simp [hS] at h9b | some s =>
  rw [hS] at h9b
  (obtain ⟨hBF, h9c⟩ := except_ite_throw_any h9b)
  have hBFf : (onnxFp16InitLookup fp16Full nd.inputs[2]!).isNone = false := by
    cases hB0 : onnxFp16InitLookup fp16Sub nd.inputs[2]! with | none => simp [hB0] at hBF | some _ => simp [hFp _ _ hB0]
  cases hB : onnxValEnvLookup envSub nd.inputs[2]! with | none => simp [hB] at h9c | some b =>
  rw [hB] at h9c
  simp only [hOp21, hIO, Bool.false_eq_true, ↓reduceIte]
  rw [hAt]; simp only [except_bind_ok_eq, hNe, hFr0, hSFf, hBFf, Bool.false_eq_true, ↓reduceIte, hEnv _ _ hX, hEnv _ _ hS, hEnv _ _ hB]
  rcases x with ⟨xSh, xData⟩; dsimp only at h9c ⊢
  split at h9c
  · (obtain ⟨h1, h10⟩ := except_ite_throw_any h9c); simp only [h1, Bool.false_eq_true, ↓reduceIte, except_bind_pure] at h10 ⊢
    (obtain ⟨h1, h11⟩ := except_ite_throw_any h10); (obtain ⟨h2, h12⟩ := except_ite_throw_any h11); (obtain ⟨h3, h13⟩ := except_ite_throw_any h12); (obtain ⟨h4b, h14⟩ := except_ite_throw_any h13)
    simp only [h1, h2, h3, h4b, Bool.false_eq_true, ↓reduceIte]
    rcases except_ite_cases h14 with ⟨hg1, h14'⟩ | ⟨hg1, h14'⟩
    · simp only [hg1, ↓reduceIte]
      ((try dsimp only at h14'); obtain ⟨_, ha, h15⟩ := except_bind_ok h14'); (obtain ⟨_, hb, h16⟩ := except_bind_ok h15); (obtain ⟨_, hc, h17⟩ := except_bind_ok h16)
      (obtain ⟨_, hd, h18⟩ := except_bind_ok h17); (obtain ⟨_, he, h19⟩ := except_bind_ok h18); (obtain ⟨_, hf, h20⟩ := except_bind_ok h19)
      (obtain ⟨_, hg, h21⟩ := except_bind_ok h20)
      rw [ha]; simp only [except_bind_ok_eq]; rw [hb]; simp only [except_bind_ok_eq]
      rw [hc]; simp only [except_bind_ok_eq]; rw [hd]; simp only [except_bind_ok_eq]
      rw [he]; simp only [except_bind_ok_eq]; rw [hf]; simp only [except_bind_ok_eq]
      rw [hg]; simp only [except_bind_ok_eq]
      (try dsimp only at h21 ⊢)
      first
      | (simp only [↓reduceIte] at h21 ⊢; revert h21; split
         · rename_i _ hN3; intro h21; (try simp only [hN3]); (try simp only [except_bind_pure] at h21 ⊢)
           (try dsimp only at h21 ⊢)
           revert h21; split
           · rename_i _ hSc; intro h21; (try simp only [↓reduceIte, Bool.false_eq_true] at hSc); (try simp only [hSc])
             revert h21; split
             · rename_i _ hBc; intro h21; (try simp only [↓reduceIte, Bool.false_eq_true] at hBc); (try simp only [hBc])
               (obtain ⟨_, hSl, h16⟩ := except_bind_ok h21); (obtain ⟨y, hEv, hP2⟩ := except_map_ok h16); subst hP2
               rw [hSl]; simp only [except_bind_ok_eq]; rw [hEv]; exact ⟨y, rfl, rfl⟩
             · intro h21; cases h21
           · intro h21; cases h21
         · intro h21; simp only [throw, MonadExcept.throw, bind, Except.bind] at h21; cases h21)
      | ((try simp only [Bool.false_eq_true, ↓reduceIte, except_bind_pure] at h21 ⊢);
         (try dsimp only at h21 ⊢)
         revert h21; split
         · rename_i _ hSc; intro h21; (try simp only [↓reduceIte, Bool.false_eq_true] at hSc); (try simp only [hSc])
           revert h21; split
           · rename_i _ hBc; intro h21; (try simp only [↓reduceIte, Bool.false_eq_true] at hBc); (try simp only [hBc])
             (obtain ⟨_, hSl, h16⟩ := except_bind_ok h21); (obtain ⟨y, hEv, hP2⟩ := except_map_ok h16); subst hP2
             rw [hSl]; simp only [except_bind_ok_eq]; rw [hEv]; exact ⟨y, rfl, rfl⟩
           · intro h21; cases h21
         · intro h21; cases h21)
    · simp only [hg1, Bool.false_eq_true, ↓reduceIte]
      ((try dsimp only at h14'); obtain ⟨hga, h14b⟩ := except_ite_prop_throw_any h14'); (obtain ⟨hgb, h14c⟩ := except_ite_throw_any h14b)
      simp only [hga, hgb, Bool.false_eq_true, ↓reduceIte]
      revert h14c; split
      · rename_i _ hXg; intro h14c; (try simp only [hXg])
        (obtain ⟨_, ha, h15⟩ := except_bind_ok h14c); (obtain ⟨_, hb, h16⟩ := except_bind_ok h15); (obtain ⟨_, hc, h17⟩ := except_bind_ok h16)
        (obtain ⟨_, hd, h18⟩ := except_bind_ok h17); (obtain ⟨_, he, h19⟩ := except_bind_ok h18); (obtain ⟨_, hf, h20⟩ := except_bind_ok h19)
        (obtain ⟨_, hg, h21⟩ := except_bind_ok h20)
        rw [ha]; simp only [except_bind_ok_eq]; rw [hb]; simp only [except_bind_ok_eq]
        rw [hc]; simp only [except_bind_ok_eq]; rw [hd]; simp only [except_bind_ok_eq]
        rw [he]; simp only [except_bind_ok_eq]; rw [hf]; simp only [except_bind_ok_eq]
        rw [hg]; simp only [except_bind_ok_eq]
        revert h21; split
        · rename_i _ hUng; intro h21; (try simp only [hUng]); (try simp only [except_bind_pure] at h21 ⊢)
          (try dsimp only at h21 ⊢)
          revert h21; split
          · rename_i _ hSc; intro h21; (try simp only [↓reduceIte, Bool.false_eq_true] at hSc); (try simp only [hSc])
            revert h21; split
            · rename_i _ hBc; intro h21; (try simp only [↓reduceIte, Bool.false_eq_true] at hBc); (try simp only [hBc])
              (obtain ⟨_, hSl, h16⟩ := except_bind_ok h21); (obtain ⟨y, hEv, hP2⟩ := except_map_ok h16); subst hP2
              rw [hSl]; simp only [except_bind_ok_eq]; rw [hEv]; exact ⟨y, rfl, rfl⟩
            · intro h21; cases h21
          · intro h21; cases h21
        · intro h21; simp only [throw, MonadExcept.throw, bind, Except.bind] at h21; cases h21
      · intro h14c; simp only [throw, MonadExcept.throw, bind, Except.bind] at h14c; cases h14c
  · (obtain ⟨h1, h10⟩ := except_ite_throw_any h9c); simp only [h1, Bool.false_eq_true, ↓reduceIte]
    split at h10
    · rename_i _ hX4; (try simp only [hX4])
      (try simp only [except_bind_pure] at h10 ⊢)
      (obtain ⟨h1, h11⟩ := except_ite_throw_any h10); (obtain ⟨h2, h12⟩ := except_ite_throw_any h11); (obtain ⟨h3, h13⟩ := except_ite_throw_any h12); (obtain ⟨h4b, h14⟩ := except_ite_throw_any h13)
      simp only [h1, h2, h3, h4b, Bool.false_eq_true, ↓reduceIte]
      rcases except_ite_cases h14 with ⟨hg1, h14'⟩ | ⟨hg1, h14'⟩
      · simp only [hg1, ↓reduceIte]
        ((try dsimp only at h14'); obtain ⟨_, ha, h15⟩ := except_bind_ok h14'); (obtain ⟨_, hb, h16⟩ := except_bind_ok h15); (obtain ⟨_, hc, h17⟩ := except_bind_ok h16)
        (obtain ⟨_, hd, h18⟩ := except_bind_ok h17); (obtain ⟨_, he, h19⟩ := except_bind_ok h18); (obtain ⟨_, hf, h20⟩ := except_bind_ok h19)
        (obtain ⟨_, hg, h21⟩ := except_bind_ok h20)
        rw [ha]; simp only [except_bind_ok_eq]; rw [hb]; simp only [except_bind_ok_eq]
        rw [hc]; simp only [except_bind_ok_eq]; rw [hd]; simp only [except_bind_ok_eq]
        rw [he]; simp only [except_bind_ok_eq]; rw [hf]; simp only [except_bind_ok_eq]
        rw [hg]; simp only [except_bind_ok_eq]
        (try dsimp only at h21 ⊢)
        first
        | (simp only [↓reduceIte] at h21 ⊢; revert h21; split
           · rename_i _ hN3; intro h21; (try simp only [hN3]); (try simp only [except_bind_pure] at h21 ⊢)
             (try dsimp only at h21 ⊢)
             revert h21; split
             · rename_i _ hSc; intro h21; (try simp only [↓reduceIte, Bool.false_eq_true] at hSc); (try simp only [hSc])
               revert h21; split
               · rename_i _ hBc; intro h21; (try simp only [↓reduceIte, Bool.false_eq_true] at hBc); (try simp only [hBc])
                 (obtain ⟨_, hSl, h16⟩ := except_bind_ok h21); (obtain ⟨y, hEv, hP2⟩ := except_map_ok h16); subst hP2
                 rw [hSl]; simp only [except_bind_ok_eq]; rw [hEv]; exact ⟨y, rfl, rfl⟩
               · intro h21; cases h21
             · intro h21; cases h21
           · intro h21; simp only [throw, MonadExcept.throw, bind, Except.bind] at h21; cases h21)
        | ((try simp only [Bool.false_eq_true, ↓reduceIte, except_bind_pure] at h21 ⊢);
           (try dsimp only at h21 ⊢)
           revert h21; split
           · rename_i _ hSc; intro h21; (try simp only [↓reduceIte, Bool.false_eq_true] at hSc); (try simp only [hSc])
             revert h21; split
             · rename_i _ hBc; intro h21; (try simp only [↓reduceIte, Bool.false_eq_true] at hBc); (try simp only [hBc])
               (obtain ⟨_, hSl, h16⟩ := except_bind_ok h21); (obtain ⟨y, hEv, hP2⟩ := except_map_ok h16); subst hP2
               rw [hSl]; simp only [except_bind_ok_eq]; rw [hEv]; exact ⟨y, rfl, rfl⟩
             · intro h21; cases h21
           · intro h21; cases h21)
      · simp only [hg1, Bool.false_eq_true, ↓reduceIte]
        ((try dsimp only at h14'); obtain ⟨hga, h14b⟩ := except_ite_prop_throw_any h14'); (obtain ⟨hgb, h14c⟩ := except_ite_throw_any h14b)
        simp only [hga, hgb, Bool.false_eq_true, ↓reduceIte]
        revert h14c; split
        · rename_i _ hXg; intro h14c; (try simp only [hXg])
          (obtain ⟨_, ha, h15⟩ := except_bind_ok h14c); (obtain ⟨_, hb, h16⟩ := except_bind_ok h15); (obtain ⟨_, hc, h17⟩ := except_bind_ok h16)
          (obtain ⟨_, hd, h18⟩ := except_bind_ok h17); (obtain ⟨_, he, h19⟩ := except_bind_ok h18); (obtain ⟨_, hf, h20⟩ := except_bind_ok h19)
          (obtain ⟨_, hg, h21⟩ := except_bind_ok h20)
          rw [ha]; simp only [except_bind_ok_eq]; rw [hb]; simp only [except_bind_ok_eq]
          rw [hc]; simp only [except_bind_ok_eq]; rw [hd]; simp only [except_bind_ok_eq]
          rw [he]; simp only [except_bind_ok_eq]; rw [hf]; simp only [except_bind_ok_eq]
          rw [hg]; simp only [except_bind_ok_eq]
          revert h21; split
          · rename_i _ hUng; intro h21; (try simp only [hUng]); (try simp only [except_bind_pure] at h21 ⊢)
            (try dsimp only at h21 ⊢)
            revert h21; split
            · rename_i _ hSc; intro h21; (try simp only [↓reduceIte] at hSc); (try simp only [hSc])
              revert h21; split
              · rename_i _ hBc; intro h21; (try simp only [↓reduceIte] at hBc); (try simp only [hBc])
                (obtain ⟨_, hSl, h16⟩ := except_bind_ok h21); (obtain ⟨y, hEv, hP2⟩ := except_map_ok h16); subst hP2
                rw [hSl]; simp only [except_bind_ok_eq]; rw [hEv]; exact ⟨y, rfl, rfl⟩
              · intro h21; cases h21
            · intro h21; cases h21
          · intro h21; simp only [throw, MonadExcept.throw, bind, Except.bind] at h21; cases h21
        · intro h14c; simp only [throw, MonadExcept.throw, bind, Except.bind] at h14c; cases h14c
    · simp only [throw, MonadExcept.throw, bind, Except.bind] at h10; cases h10
  · simp only [throw, MonadExcept.throw, bind, Except.bind] at h9c; cases h9c

theorem evalOnnxBatchNorm_lift {opset : Int} {fp16Sub fp16Full : List OnnxInitSpec}
    {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hFp : ∀ nm sp, onnxFp16InitLookup fp16Sub nm = some sp → onnxFp16InitLookup fp16Full nm = some sp)
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hR : evalOnnxBatchNorm opset fp16Sub envSub nd = .ok envSub') :
    ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxBatchNorm opset fp16Full envFull nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  unfold evalOnnxBatchNorm at hR ⊢
  (obtain ⟨hOp9, h5⟩ := except_ite_prop_throw_any hR); (obtain ⟨hIO, h6⟩ := except_ite_throw_any h5); (obtain ⟨at1, hAt, h7⟩ := except_bind_ok h6)
  (obtain ⟨hNe, h8⟩ := except_ite_throw_any h7); (obtain ⟨_, h9⟩ := except_ite_throw_any h8)
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hFr0 : (onnxValEnvLookup envFull nd.outputs[0]!).isSome = false :=
    hFrOut _ (by rw [array_toList_singleton hOut]; simp)
  cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h9 | some x =>
  rw [hX] at h9
  (obtain ⟨hSF, h9b⟩ := except_ite_throw_any h9)
  have hSFf : (onnxFp16InitLookup fp16Full nd.inputs[1]!).isNone = false := by
    cases h0 : onnxFp16InitLookup fp16Sub nd.inputs[1]! with | none => simp [h0] at hSF | some _ => simp [hFp _ _ h0]
  cases hS : onnxValEnvLookup envSub nd.inputs[1]! with | none => simp [hS] at h9b | some s =>
  rw [hS] at h9b
  (obtain ⟨hBF, h9c⟩ := except_ite_throw_any h9b)
  have hBFf : (onnxFp16InitLookup fp16Full nd.inputs[2]!).isNone = false := by
    cases h0 : onnxFp16InitLookup fp16Sub nd.inputs[2]! with | none => simp [h0] at hBF | some _ => simp [hFp _ _ h0]
  cases hB : onnxValEnvLookup envSub nd.inputs[2]! with | none => simp [hB] at h9c | some b =>
  rw [hB] at h9c
  (obtain ⟨hMF, h9d⟩ := except_ite_throw_any h9c)
  have hMFf : (onnxFp16InitLookup fp16Full nd.inputs[3]!).isNone = false := by
    cases h0 : onnxFp16InitLookup fp16Sub nd.inputs[3]! with | none => simp [h0] at hMF | some _ => simp [hFp _ _ h0]
  cases hM : onnxValEnvLookup envSub nd.inputs[3]! with | none => simp [hM] at h9d | some m =>
  rw [hM] at h9d
  (obtain ⟨hVF, h9e⟩ := except_ite_throw_any h9d)
  have hVFf : (onnxFp16InitLookup fp16Full nd.inputs[4]!).isNone = false := by
    cases h0 : onnxFp16InitLookup fp16Sub nd.inputs[4]! with | none => simp [h0] at hVF | some _ => simp [hFp _ _ h0]
  cases hV : onnxValEnvLookup envSub nd.inputs[4]! with | none => simp [hV] at h9e | some v =>
  rw [hV] at h9e
  simp only [hOp9, hIO, Bool.false_eq_true, ↓reduceIte]
  rw [hAt]; simp only [except_bind_ok_eq, hNe, hFr0, hSFf, hBFf, hMFf, hVFf, Bool.false_eq_true, ↓reduceIte, hEnv _ _ hX, hEnv _ _ hS, hEnv _ _ hB, hEnv _ _ hM, hEnv _ _ hV]
  rcases x with ⟨xSh, xData⟩; dsimp only at h9e ⊢
  split at h9e
  · (obtain ⟨h1, h10⟩ := except_ite_throw_any h9e); simp only [h1, Bool.false_eq_true, ↓reduceIte, except_bind_pure] at h10 ⊢
    (obtain ⟨h2, h11⟩ := except_ite_throw_any h10); (obtain ⟨h3, h12⟩ := except_ite_throw_any h11); (obtain ⟨h4b, h13⟩ := except_ite_throw_any h12); (obtain ⟨h5b, h14⟩ := except_ite_throw_any h13)
    simp only [h2, h3, h4b, h5b, Bool.false_eq_true, ↓reduceIte]
    (try dsimp only at h14 ⊢)
    split at h14
    · split at h14
      · split at h14
        · split at h14
          · (obtain ⟨_, hv1, h15⟩ := except_bind_ok h14); (obtain ⟨_, hv2, h16⟩ := except_bind_ok h15); (obtain ⟨_, hv3, h17⟩ := except_bind_ok h16)
            (obtain ⟨_, hv4, h18⟩ := except_bind_ok h17); (obtain ⟨_, hv5, h19⟩ := except_bind_ok h18); (obtain ⟨y, hEv, hP2⟩ := except_map_ok h19); subst hP2
            rw [hv1]; simp only [except_bind_ok_eq]; rw [hv2]; simp only [except_bind_ok_eq]
            rw [hv3]; simp only [except_bind_ok_eq]; rw [hv4]; simp only [except_bind_ok_eq]
            rw [hv5]; simp only [except_bind_ok_eq]; rw [hEv]; exact ⟨y, rfl, rfl⟩
          · cases h14
        · cases h14
      · cases h14
    · cases h14
  · (obtain ⟨h1, h10⟩ := except_ite_throw_any h9e); simp only [h1, Bool.false_eq_true, ↓reduceIte, except_bind_pure] at h10 ⊢
    (obtain ⟨h2, h11⟩ := except_ite_throw_any h10); (obtain ⟨h3, h12⟩ := except_ite_throw_any h11); (obtain ⟨h4b, h13⟩ := except_ite_throw_any h12); (obtain ⟨h5b, h14⟩ := except_ite_throw_any h13)
    simp only [h2, h3, h4b, h5b, Bool.false_eq_true, ↓reduceIte]
    (try dsimp only at h14 ⊢)
    split at h14
    · split at h14
      · split at h14
        · split at h14
          · (obtain ⟨_, hv1, h15⟩ := except_bind_ok h14); (obtain ⟨_, hv2, h16⟩ := except_bind_ok h15); (obtain ⟨_, hv3, h17⟩ := except_bind_ok h16)
            (obtain ⟨_, hv4, h18⟩ := except_bind_ok h17); (obtain ⟨_, hv5, h19⟩ := except_bind_ok h18); (obtain ⟨y, hEv, hP2⟩ := except_map_ok h19); subst hP2
            rw [hv1]; simp only [except_bind_ok_eq]; rw [hv2]; simp only [except_bind_ok_eq]
            rw [hv3]; simp only [except_bind_ok_eq]; rw [hv4]; simp only [except_bind_ok_eq]
            rw [hv5]; simp only [except_bind_ok_eq]; rw [hEv]; exact ⟨y, rfl, rfl⟩
          · cases h14
        · cases h14
      · cases h14
    · cases h14
  · simp only [throw, MonadExcept.throw, bind, Except.bind] at h9e; cases h9e

theorem evalOnnxSlice_lift {opset : Int} {i64 : OnnxInt64InitMap}
    {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hSl : evalOnnxSlice opset i64 envSub nd = .ok envSub') :
    ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxSlice opset i64 envFull nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  unfold evalOnnxSlice at hSl ⊢
  (obtain ⟨hOp10, h5⟩ := except_ite_prop_throw_any hSl); (obtain ⟨hIO, h6⟩ := except_ite_throw_any h5); (obtain ⟨hAt, h7⟩ := except_ite_throw_any h6)
  (obtain ⟨hNe, h8⟩ := except_ite_throw_any h7); (obtain ⟨hND, h9⟩ := except_ite_throw_any h8)
  have hI64ND : (onnxInt64EnvLookup i64 nd.outputs[0]!).isSome = false := by
    simp only [Bool.or_eq_false_iff] at hND; exact hND.2
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hFr0 : (onnxValEnvLookup envFull nd.outputs[0]!).isSome = false :=
    hFrOut _ (by rw [array_toList_singleton hOut]; simp)
  cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h9 | some x =>
  rw [hX] at h9
  (obtain ⟨st1, hSt, h9b⟩ := except_bind_ok h9); (obtain ⟨en1, hEn, h9c⟩ := except_bind_ok h9b)
  (obtain ⟨hSz, h10⟩ := except_ite_throw_any h9c); (obtain ⟨hRk, h11⟩ := except_ite_prop_throw_any h10)
  simp only [hOp10, hIO, hAt, hNe, hFr0, hI64ND, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hEnv _ _ hX]
  rw [hSt]; simp only [except_bind_ok_eq]
  rw [hEn]; simp only [except_bind_ok_eq, hSz, hRk, Bool.false_eq_true, ↓reduceIte]
  rcases except_ite_cases h11 with ⟨hHasAx, h11'⟩ | ⟨hHasAx, h11'⟩
  · simp only [hHasAx, ↓reduceIte]
    ((try dsimp only at h11'); obtain ⟨a, hA, h11b⟩ := except_bind_ok h11'); (obtain ⟨h1, h11c⟩ := except_ite_throw_any h11b)
    rw [hA]; simp only [except_bind_ok_eq, h1, Bool.false_eq_true, ↓reduceIte]
    try simp only [except_bind_pure] at h11c ⊢
    rcases except_ite_cases h11c with ⟨hStp, hax'⟩ | ⟨hStp, hax'⟩
    · simp only [hStp, ↓reduceIte]
      ((try dsimp only at hax'); obtain ⟨s, hS, h11d⟩ := except_bind_ok hax'); (obtain ⟨h2, h11e⟩ := except_ite_throw_any h11d)
      rw [hS]; simp only [except_bind_ok_eq, h2, Bool.false_eq_true, ↓reduceIte]
      (try simp only [except_bind_pure] at h11e ⊢)
      (obtain ⟨p, hP, h12⟩ := except_bind_ok h11e); rw [hP]; simp only [except_bind_ok_eq]
      revert h12; split
      · rename_i y hEv; intro h12; cases h12; exact ⟨y, rfl, by (try simp only [hEv]); rfl⟩
      · intro h12; cases h12
    · simp only [hStp, Bool.false_eq_true, ↓reduceIte]
      (try simp only [except_bind_pure] at hax' ⊢)
      ((try dsimp only at hax'); obtain ⟨p, hP, h12⟩ := except_bind_ok hax'); rw [hP]; simp only [except_bind_ok_eq]
      revert h12; split
      · rename_i y hEv; intro h12; cases h12; exact ⟨y, rfl, by (try simp only [hEv]); rfl⟩
      · intro h12; cases h12
  · simp only [hHasAx, Bool.false_eq_true, ↓reduceIte]
    try simp only [except_bind_pure] at h11' ⊢
    rcases except_ite_cases h11' with ⟨hStp, hax'⟩ | ⟨hStp, hax'⟩
    · simp only [hStp, ↓reduceIte]
      ((try dsimp only at hax'); obtain ⟨s, hS, h11d⟩ := except_bind_ok hax'); (obtain ⟨h2, h11e⟩ := except_ite_throw_any h11d)
      rw [hS]; simp only [except_bind_ok_eq, h2, Bool.false_eq_true, ↓reduceIte]
      (try simp only [except_bind_pure] at h11e ⊢)
      (obtain ⟨p, hP, h12⟩ := except_bind_ok h11e); rw [hP]; simp only [except_bind_ok_eq]
      revert h12; split
      · rename_i y hEv; intro h12; cases h12; exact ⟨y, rfl, by (try simp only [hEv]); rfl⟩
      · intro h12; cases h12
    · simp only [hStp, Bool.false_eq_true, ↓reduceIte]
      (try simp only [except_bind_pure] at hax' ⊢)
      ((try dsimp only at hax'); obtain ⟨p, hP, h12⟩ := except_bind_ok hax'); rw [hP]; simp only [except_bind_ok_eq]
      revert h12; split
      · rename_i y hEv; intro h12; cases h12; exact ⟨y, rfl, by (try simp only [hEv]); rfl⟩
      · intro h12; cases h12


end Vane.Proofs.E2E
