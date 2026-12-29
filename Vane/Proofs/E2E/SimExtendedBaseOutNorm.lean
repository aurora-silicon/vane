module
public import Vane.Spec.OnnxGraphSem
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimExtendedBase

public section

/-!
# Split submodule of `SimExtendedBase`/`SimDenseConvT1D` (Vane/Proofs/E2E/SimExtendedBaseOutNorm.lean)

Content moved verbatim from the original monolithic module.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Spec
open Vane.Proofs.ProofHelpers

theorem evalOnnxReduceMean_out {opset : Int} {i64 : OnnxInt64InitMap}
    {env env' : OnnxValEnv} {nd : OnnxNode}
    (h : evalOnnxReduceMean opset i64 env nd = .ok env') :
    nd.outputs.size = 1 ∧ nd.outputs[0]!.isEmpty = false ∧
    (onnxValEnvLookup env nd.outputs[0]!).isSome = false ∧
    ∃ y, env' = (nd.outputs[0]!, y) :: env := by
  unfold evalOnnxReduceMean at h
  ((try dsimp only at h); obtain ⟨_, h1⟩ := except_ite_prop_throw_any h); ((try dsimp only at h1); obtain ⟨hOut, h2⟩ := except_ite_throw_any h1)
  have hOut1 : nd.outputs.size = 1 := by simpa [bne_eq_false_iff_eq] using hOut
  by_cases h18 : opset < 18
  · simp only [h18, ↓reduceIte] at h2
    ((try dsimp only at h2); obtain ⟨_, h2b⟩ := except_ite_throw_any h2)
    ((try dsimp only at h2b); obtain ⟨_, _, h3⟩ := except_bind_ok h2b); ((try dsimp only at h3); obtain ⟨hNe, h4⟩ := except_ite_throw_any h3); ((try dsimp only at h4); obtain ⟨hND, h5⟩ := except_ite_throw_any h4)
    have hND' : (onnxValEnvLookup env nd.outputs[0]!).isSome = false := by
      simp only [Bool.or_eq_false_iff] at hND; exact hND.1
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h5 | some x =>
    simp only [hX, except_bind_pure] at h5
    split at h5
    · cases h5; exact ⟨hOut1, hNe, hND', x, rfl⟩
    · split at h5
      · (try simp only [except_bind_pure] at h5)
        ((try dsimp only at h5); obtain ⟨_, hSa1⟩ := except_ite_throw_any h5)
        split at hSa1
        · split at hSa1
          · (try simp only [except_bind_pure] at hSa1)
            split at hSa1
            · cases hSa1; exact ⟨hOut1, hNe, hND', x, rfl⟩
            · (try dsimp only at hSa1); split at hSa1
              · cases hSa1; exact ⟨hOut1, hNe, hND', _, rfl⟩
              · cases hSa1
          · ((try dsimp only at hSa1); obtain ⟨yKeep, _, hYK⟩ := except_bind_ok hSa1)
            split at hYK
            · cases hYK; exact ⟨hOut1, hNe, hND', yKeep, rfl⟩
            · (try dsimp only at hYK); split at hYK
              · cases hYK; exact ⟨hOut1, hNe, hND', _, rfl⟩
              · cases hYK
        · split at hSa1
          · (try simp only [except_bind_pure] at hSa1)
            split at hSa1
            · cases hSa1; exact ⟨hOut1, hNe, hND', x, rfl⟩
            · (try dsimp only at hSa1); split at hSa1
              · cases hSa1; exact ⟨hOut1, hNe, hND', _, rfl⟩
              · cases hSa1
          · ((try dsimp only at hSa1); obtain ⟨yKeep, _, hYK⟩ := except_bind_ok hSa1)
            split at hYK
            · cases hYK; exact ⟨hOut1, hNe, hND', yKeep, rfl⟩
            · (try dsimp only at hYK); split at hYK
              · cases hYK; exact ⟨hOut1, hNe, hND', _, rfl⟩
              · cases hYK
      · ((try dsimp only at h5); obtain ⟨_, _, hSa0⟩ := except_bind_ok h5)
        ((try dsimp only at hSa0); obtain ⟨_, hSa1⟩ := except_ite_throw_any hSa0)
        split at hSa1
        · split at hSa1
          · (try simp only [except_bind_pure] at hSa1)
            split at hSa1
            · cases hSa1; exact ⟨hOut1, hNe, hND', x, rfl⟩
            · (try dsimp only at hSa1); split at hSa1
              · cases hSa1; exact ⟨hOut1, hNe, hND', _, rfl⟩
              · cases hSa1
          · ((try dsimp only at hSa1); obtain ⟨yKeep, _, hYK⟩ := except_bind_ok hSa1)
            split at hYK
            · cases hYK; exact ⟨hOut1, hNe, hND', yKeep, rfl⟩
            · (try dsimp only at hYK); split at hYK
              · cases hYK; exact ⟨hOut1, hNe, hND', _, rfl⟩
              · cases hYK
        · split at hSa1
          · (try simp only [except_bind_pure] at hSa1)
            split at hSa1
            · cases hSa1; exact ⟨hOut1, hNe, hND', x, rfl⟩
            · (try dsimp only at hSa1); split at hSa1
              · cases hSa1; exact ⟨hOut1, hNe, hND', _, rfl⟩
              · cases hSa1
          · ((try dsimp only at hSa1); obtain ⟨yKeep, _, hYK⟩ := except_bind_ok hSa1)
            split at hYK
            · cases hYK; exact ⟨hOut1, hNe, hND', yKeep, rfl⟩
            · (try dsimp only at hYK); split at hYK
              · cases hYK; exact ⟨hOut1, hNe, hND', _, rfl⟩
              · cases hYK
  · simp only [h18, ↓reduceIte] at h2
    ((try dsimp only at h2); obtain ⟨_, h2b⟩ := except_ite_throw_any h2)
    ((try dsimp only at h2b); obtain ⟨_, _, h3⟩ := except_bind_ok h2b); ((try dsimp only at h3); obtain ⟨hNe, h4⟩ := except_ite_throw_any h3); ((try dsimp only at h4); obtain ⟨hND, h5⟩ := except_ite_throw_any h4)
    have hND' : (onnxValEnvLookup env nd.outputs[0]!).isSome = false := by
      simp only [Bool.or_eq_false_iff] at hND; exact hND.1
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h5 | some x =>
    simp only [hX] at h5
    by_cases hA2 : (nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty) = true
    · simp only [hA2, ↓reduceIte] at h5
      cases hAx : onnxInt64EnvLookup i64 nd.inputs[1]! with
      | none => simp [hAx, throw, MonadExcept.throw, bind, Except.bind] at h5
      | some axSp =>
        simp only [hAx] at h5
        ((try dsimp only at h5); obtain ⟨_, h5b⟩ := except_ite_throw_any h5); simp only [except_bind_pure] at h5b
        split at h5b
        · cases h5b; exact ⟨hOut1, hNe, hND', x, rfl⟩
        · split at h5b
          · (try simp only [except_bind_pure] at h5b)
            ((try dsimp only at h5b); obtain ⟨_, hSa1⟩ := except_ite_throw_any h5b)
            split at hSa1
            · split at hSa1
              · (try simp only [except_bind_pure] at hSa1)
                split at hSa1
                · cases hSa1; exact ⟨hOut1, hNe, hND', x, rfl⟩
                · (try dsimp only at hSa1); split at hSa1
                  · cases hSa1; exact ⟨hOut1, hNe, hND', _, rfl⟩
                  · cases hSa1
              · ((try dsimp only at hSa1); obtain ⟨yKeep, _, hYK⟩ := except_bind_ok hSa1)
                split at hYK
                · cases hYK; exact ⟨hOut1, hNe, hND', yKeep, rfl⟩
                · (try dsimp only at hYK); split at hYK
                  · cases hYK; exact ⟨hOut1, hNe, hND', _, rfl⟩
                  · cases hYK
            · split at hSa1
              · (try simp only [except_bind_pure] at hSa1)
                split at hSa1
                · cases hSa1; exact ⟨hOut1, hNe, hND', x, rfl⟩
                · (try dsimp only at hSa1); split at hSa1
                  · cases hSa1; exact ⟨hOut1, hNe, hND', _, rfl⟩
                  · cases hSa1
              · ((try dsimp only at hSa1); obtain ⟨yKeep, _, hYK⟩ := except_bind_ok hSa1)
                split at hYK
                · cases hYK; exact ⟨hOut1, hNe, hND', yKeep, rfl⟩
                · (try dsimp only at hYK); split at hYK
                  · cases hYK; exact ⟨hOut1, hNe, hND', _, rfl⟩
                  · cases hYK
          · ((try dsimp only at h5b); obtain ⟨_, _, hSa0⟩ := except_bind_ok h5b)
            ((try dsimp only at hSa0); obtain ⟨_, hSa1⟩ := except_ite_throw_any hSa0)
            split at hSa1
            · split at hSa1
              · (try simp only [except_bind_pure] at hSa1)
                split at hSa1
                · cases hSa1; exact ⟨hOut1, hNe, hND', x, rfl⟩
                · (try dsimp only at hSa1); split at hSa1
                  · cases hSa1; exact ⟨hOut1, hNe, hND', _, rfl⟩
                  · cases hSa1
              · ((try dsimp only at hSa1); obtain ⟨yKeep, _, hYK⟩ := except_bind_ok hSa1)
                split at hYK
                · cases hYK; exact ⟨hOut1, hNe, hND', yKeep, rfl⟩
                · (try dsimp only at hYK); split at hYK
                  · cases hYK; exact ⟨hOut1, hNe, hND', _, rfl⟩
                  · cases hYK
            · split at hSa1
              · (try simp only [except_bind_pure] at hSa1)
                split at hSa1
                · cases hSa1; exact ⟨hOut1, hNe, hND', x, rfl⟩
                · (try dsimp only at hSa1); split at hSa1
                  · cases hSa1; exact ⟨hOut1, hNe, hND', _, rfl⟩
                  · cases hSa1
              · ((try dsimp only at hSa1); obtain ⟨yKeep, _, hYK⟩ := except_bind_ok hSa1)
                split at hYK
                · cases hYK; exact ⟨hOut1, hNe, hND', yKeep, rfl⟩
                · (try dsimp only at hYK); split at hYK
                  · cases hYK; exact ⟨hOut1, hNe, hND', _, rfl⟩
                  · cases hYK
    · have hA2F : (nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty) = false := Bool.eq_false_iff.mpr hA2
      simp only [hA2F, Bool.false_eq_true, ↓reduceIte] at h5
      try simp only [except_bind_pure] at h5
      split at h5
      · cases h5; exact ⟨hOut1, hNe, hND', x, rfl⟩
      · split at h5
        · (try simp only [except_bind_pure] at h5)
          ((try dsimp only at h5); obtain ⟨_, hSa1⟩ := except_ite_throw_any h5)
          split at hSa1
          · split at hSa1
            · (try simp only [except_bind_pure] at hSa1)
              split at hSa1
              · cases hSa1; exact ⟨hOut1, hNe, hND', x, rfl⟩
              · (try dsimp only at hSa1); split at hSa1
                · cases hSa1; exact ⟨hOut1, hNe, hND', _, rfl⟩
                · cases hSa1
            · ((try dsimp only at hSa1); obtain ⟨yKeep, _, hYK⟩ := except_bind_ok hSa1)
              split at hYK
              · cases hYK; exact ⟨hOut1, hNe, hND', yKeep, rfl⟩
              · (try dsimp only at hYK); split at hYK
                · cases hYK; exact ⟨hOut1, hNe, hND', _, rfl⟩
                · cases hYK
          · split at hSa1
            · (try simp only [except_bind_pure] at hSa1)
              split at hSa1
              · cases hSa1; exact ⟨hOut1, hNe, hND', x, rfl⟩
              · (try dsimp only at hSa1); split at hSa1
                · cases hSa1; exact ⟨hOut1, hNe, hND', _, rfl⟩
                · cases hSa1
            · ((try dsimp only at hSa1); obtain ⟨yKeep, _, hYK⟩ := except_bind_ok hSa1)
              split at hYK
              · cases hYK; exact ⟨hOut1, hNe, hND', yKeep, rfl⟩
              · (try dsimp only at hYK); split at hYK
                · cases hYK; exact ⟨hOut1, hNe, hND', _, rfl⟩
                · cases hYK
        · ((try dsimp only at h5); obtain ⟨_, _, hSa0⟩ := except_bind_ok h5)
          ((try dsimp only at hSa0); obtain ⟨_, hSa1⟩ := except_ite_throw_any hSa0)
          split at hSa1
          · split at hSa1
            · (try simp only [except_bind_pure] at hSa1)
              split at hSa1
              · cases hSa1; exact ⟨hOut1, hNe, hND', x, rfl⟩
              · (try dsimp only at hSa1); split at hSa1
                · cases hSa1; exact ⟨hOut1, hNe, hND', _, rfl⟩
                · cases hSa1
            · ((try dsimp only at hSa1); obtain ⟨yKeep, _, hYK⟩ := except_bind_ok hSa1)
              split at hYK
              · cases hYK; exact ⟨hOut1, hNe, hND', yKeep, rfl⟩
              · (try dsimp only at hYK); split at hYK
                · cases hYK; exact ⟨hOut1, hNe, hND', _, rfl⟩
                · cases hYK
          · split at hSa1
            · (try simp only [except_bind_pure] at hSa1)
              split at hSa1
              · cases hSa1; exact ⟨hOut1, hNe, hND', x, rfl⟩
              · (try dsimp only at hSa1); split at hSa1
                · cases hSa1; exact ⟨hOut1, hNe, hND', _, rfl⟩
                · cases hSa1
            · ((try dsimp only at hSa1); obtain ⟨yKeep, _, hYK⟩ := except_bind_ok hSa1)
              split at hYK
              · cases hYK; exact ⟨hOut1, hNe, hND', yKeep, rfl⟩
              · (try dsimp only at hYK); split at hYK
                · cases hYK; exact ⟨hOut1, hNe, hND', _, rfl⟩
                · cases hYK

theorem evalOnnxGroupNorm_out {opset : Int} {fp16 : List OnnxInitSpec}
    {env env' : OnnxValEnv} {nd : OnnxNode}
    (h : evalOnnxGroupNorm opset fp16 env nd = .ok env') :
    nd.outputs.size = 1 ∧ nd.outputs[0]!.isEmpty = false ∧
    (onnxValEnvLookup env nd.outputs[0]!).isSome = false ∧
    ∃ y, env' = (nd.outputs[0]!, y) :: env := by
  unfold evalOnnxGroupNorm at h
  (obtain ⟨_, h1⟩ := except_ite_prop_throw_any h); (obtain ⟨hIO, h2⟩ := except_ite_throw_any h1)
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  (obtain ⟨at1, _, h3⟩ := except_bind_ok h2); (obtain ⟨hNe, h4⟩ := except_ite_throw_any h3); (obtain ⟨hND, h5⟩ := except_ite_throw_any h4)
  cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h5 | some x =>
  rw [hX] at h5
  (obtain ⟨_, h5b⟩ := except_ite_throw_any h5)
  cases hS : onnxValEnvLookup env nd.inputs[1]! with | none => simp [hS] at h5b | some s =>
  rw [hS] at h5b
  (obtain ⟨_, h5c⟩ := except_ite_throw_any h5b)
  cases hB : onnxValEnvLookup env nd.inputs[2]! with | none => simp [hB] at h5c | some b =>
  rw [hB] at h5c
  rcases x with ⟨xSh, xData⟩; dsimp only at h5c
  split at h5c
  · (obtain ⟨_, h6⟩ := except_ite_throw_any h5c); simp only [except_bind_pure] at h6
    (obtain ⟨_, hGn1⟩ := except_ite_throw_any h6); (obtain ⟨_, hGn2⟩ := except_ite_throw_any hGn1); (obtain ⟨_, hGn3⟩ := except_ite_throw_any hGn2); (obtain ⟨_, hGn4⟩ := except_ite_throw_any hGn3)
    split at hGn4
    · (obtain ⟨_, _, ha⟩ := except_bind_ok hGn4); (obtain ⟨_, _, hb⟩ := except_bind_ok ha); (obtain ⟨_, _, hc⟩ := except_bind_ok hb)
      (obtain ⟨_, _, hd⟩ := except_bind_ok hc); (obtain ⟨_, _, he⟩ := except_bind_ok hd); (obtain ⟨_, _, hf⟩ := except_bind_ok he)
      (obtain ⟨_, _, hg⟩ := except_bind_ok hf)
      (try dsimp only at hg)
      first
      | (simp only [↓reduceIte] at hg; split at hg
         · (try simp only [except_bind_pure] at hg)
           (try dsimp only at hg)
           split at hg
           · split at hg
             · (obtain ⟨_, _, hGnS⟩ := except_bind_ok hg); (obtain ⟨y, _, hGnP⟩ := except_map_ok hGnS)
               exact ⟨hOut, hNe, hND, y, hGnP.symm⟩
             · cases hg
           · cases hg
         · simp only [throw, MonadExcept.throw, bind, Except.bind] at hg; cases hg)
      | ((try simp only [Bool.false_eq_true, ↓reduceIte] at hg); (try simp only [except_bind_pure] at hg);
         (try dsimp only at hg)
         split at hg
         · split at hg
           · (obtain ⟨_, _, hGnS⟩ := except_bind_ok hg); (obtain ⟨y, _, hGnP⟩ := except_map_ok hGnS)
             exact ⟨hOut, hNe, hND, y, hGnP.symm⟩
           · cases hg
         · cases hg)
    · (obtain ⟨_, h4b⟩ := except_ite_prop_throw_any hGn4); (obtain ⟨_, h4c⟩ := except_ite_throw_any h4b)
      split at h4c
      · (obtain ⟨_, _, ha⟩ := except_bind_ok h4c); (obtain ⟨_, _, hb⟩ := except_bind_ok ha); (obtain ⟨_, _, hc⟩ := except_bind_ok hb)
        (obtain ⟨_, _, hd⟩ := except_bind_ok hc); (obtain ⟨_, _, he⟩ := except_bind_ok hd); (obtain ⟨_, _, hf⟩ := except_bind_ok he)
        (obtain ⟨_, _, hg⟩ := except_bind_ok hf)
        split at hg
        · (try simp only [except_bind_pure] at hg)
          (try dsimp only at hg)
          split at hg
          · split at hg
            · (obtain ⟨_, _, hGnS⟩ := except_bind_ok hg); (obtain ⟨y, _, hGnP⟩ := except_map_ok hGnS)
              exact ⟨hOut, hNe, hND, y, hGnP.symm⟩
            · cases hg
          · cases hg
        · simp only [throw, MonadExcept.throw, bind, Except.bind] at hg; cases hg
      · simp only [throw, MonadExcept.throw, bind, Except.bind] at h4c; cases h4c
  · (obtain ⟨_, h6⟩ := except_ite_throw_any h5c)
    split at h6
    · simp only [except_bind_pure] at h6
      (obtain ⟨_, hGn1⟩ := except_ite_throw_any h6); (obtain ⟨_, hGn2⟩ := except_ite_throw_any hGn1); (obtain ⟨_, hGn3⟩ := except_ite_throw_any hGn2); (obtain ⟨_, hGn4⟩ := except_ite_throw_any hGn3)
      split at hGn4
      · (obtain ⟨_, _, ha⟩ := except_bind_ok hGn4); (obtain ⟨_, _, hb⟩ := except_bind_ok ha); (obtain ⟨_, _, hc⟩ := except_bind_ok hb)
        (obtain ⟨_, _, hd⟩ := except_bind_ok hc); (obtain ⟨_, _, he⟩ := except_bind_ok hd); (obtain ⟨_, _, hf⟩ := except_bind_ok he)
        (obtain ⟨_, _, hg⟩ := except_bind_ok hf)
        (try dsimp only at hg)
        first
        | (simp only [↓reduceIte] at hg; split at hg
           · (try simp only [except_bind_pure] at hg)
             (try dsimp only at hg)
             split at hg
             · split at hg
               · (obtain ⟨_, _, hGnS⟩ := except_bind_ok hg); (obtain ⟨y, _, hGnP⟩ := except_map_ok hGnS)
                 exact ⟨hOut, hNe, hND, y, hGnP.symm⟩
               · cases hg
             · cases hg
           · simp only [throw, MonadExcept.throw, bind, Except.bind] at hg; cases hg)
        | ((try simp only [Bool.false_eq_true, ↓reduceIte] at hg); (try simp only [except_bind_pure] at hg);
           (try dsimp only at hg)
           split at hg
           · split at hg
             · (obtain ⟨_, _, hGnS⟩ := except_bind_ok hg); (obtain ⟨y, _, hGnP⟩ := except_map_ok hGnS)
               exact ⟨hOut, hNe, hND, y, hGnP.symm⟩
             · cases hg
           · cases hg)
      · (obtain ⟨_, h4b⟩ := except_ite_prop_throw_any hGn4); (obtain ⟨_, h4c⟩ := except_ite_throw_any h4b)
        split at h4c
        · (obtain ⟨_, _, ha⟩ := except_bind_ok h4c); (obtain ⟨_, _, hb⟩ := except_bind_ok ha); (obtain ⟨_, _, hc⟩ := except_bind_ok hb)
          (obtain ⟨_, _, hd⟩ := except_bind_ok hc); (obtain ⟨_, _, he⟩ := except_bind_ok hd); (obtain ⟨_, _, hf⟩ := except_bind_ok he)
          (obtain ⟨_, _, hg⟩ := except_bind_ok hf)
          split at hg
          · (try simp only [except_bind_pure] at hg)
            (try dsimp only at hg)
            split at hg
            · split at hg
              · (obtain ⟨_, _, hGnS⟩ := except_bind_ok hg); (obtain ⟨y, _, hGnP⟩ := except_map_ok hGnS)
                exact ⟨hOut, hNe, hND, y, hGnP.symm⟩
              · cases hg
            · cases hg
          · simp only [throw, MonadExcept.throw, bind, Except.bind] at hg; cases hg
        · simp only [throw, MonadExcept.throw, bind, Except.bind] at h4c; cases h4c
    · simp only [throw, MonadExcept.throw, bind, Except.bind] at h6; cases h6
  · simp only [throw, MonadExcept.throw, bind, Except.bind] at h5c; cases h5c

theorem evalOnnxBatchNorm_out {opset : Int} {fp16 : List OnnxInitSpec}
    {env env' : OnnxValEnv} {nd : OnnxNode}
    (h : evalOnnxBatchNorm opset fp16 env nd = .ok env') :
    nd.outputs.size = 1 ∧ nd.outputs[0]!.isEmpty = false ∧
    (onnxValEnvLookup env nd.outputs[0]!).isSome = false ∧
    ∃ y, env' = (nd.outputs[0]!, y) :: env := by
  unfold evalOnnxBatchNorm at h
  (obtain ⟨_, h1⟩ := except_ite_prop_throw_any h); (obtain ⟨hIO, h2⟩ := except_ite_throw_any h1)
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  (obtain ⟨_, _, h3⟩ := except_bind_ok h2); (obtain ⟨hNe, h4⟩ := except_ite_throw_any h3); (obtain ⟨hND, h5⟩ := except_ite_throw_any h4)
  cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h5 | some _ =>
  simp only [hX] at h5
  (obtain ⟨_, h5b⟩ := except_ite_throw_any h5)
  cases hS : onnxValEnvLookup env nd.inputs[1]! with | none => simp [hS] at h5b | some _ =>
  simp only [hS] at h5b
  (obtain ⟨_, h5c⟩ := except_ite_throw_any h5b)
  cases hB : onnxValEnvLookup env nd.inputs[2]! with | none => simp [hB] at h5c | some _ =>
  simp only [hB] at h5c
  (obtain ⟨_, h5d⟩ := except_ite_throw_any h5c)
  cases hM : onnxValEnvLookup env nd.inputs[3]! with | none => simp [hM] at h5d | some _ =>
  simp only [hM] at h5d
  (obtain ⟨_, h5e⟩ := except_ite_throw_any h5d)
  cases hV : onnxValEnvLookup env nd.inputs[4]! with | none => simp [hV] at h5e | some _ =>
  simp only [hV] at h5e
  split at h5e
  · (obtain ⟨_, h6⟩ := except_ite_throw_any h5e); simp only [except_bind_pure] at h6
    (obtain ⟨_, h7⟩ := except_ite_throw_any h6); (obtain ⟨_, h8⟩ := except_ite_throw_any h7); (obtain ⟨_, h9⟩ := except_ite_throw_any h8); (obtain ⟨_, h10⟩ := except_ite_throw_any h9)
    split at h10
    · split at h10
      · split at h10
        · split at h10
          · (obtain ⟨_, _, h11⟩ := except_bind_ok h10); (obtain ⟨_, _, h12⟩ := except_bind_ok h11); (obtain ⟨_, _, h13⟩ := except_bind_ok h12)
            (obtain ⟨_, _, h14⟩ := except_bind_ok h13); (obtain ⟨_, _, h15⟩ := except_bind_ok h14); (obtain ⟨y, _, hP⟩ := except_map_ok h15)
            exact ⟨hOut, hNe, hND, y, hP.symm⟩
          · cases h10
        · cases h10
      · cases h10
    · cases h10
  · (obtain ⟨_, h6⟩ := except_ite_throw_any h5e); simp only [except_bind_pure] at h6
    (obtain ⟨_, h7⟩ := except_ite_throw_any h6); (obtain ⟨_, h8⟩ := except_ite_throw_any h7); (obtain ⟨_, h9⟩ := except_ite_throw_any h8); (obtain ⟨_, h10⟩ := except_ite_throw_any h9)
    split at h10
    · split at h10
      · split at h10
        · split at h10
          · (obtain ⟨_, _, h11⟩ := except_bind_ok h10); (obtain ⟨_, _, h12⟩ := except_bind_ok h11); (obtain ⟨_, _, h13⟩ := except_bind_ok h12)
            (obtain ⟨_, _, h14⟩ := except_bind_ok h13); (obtain ⟨_, _, h15⟩ := except_bind_ok h14); (obtain ⟨y, _, hP⟩ := except_map_ok h15)
            exact ⟨hOut, hNe, hND, y, hP.symm⟩
          · cases h10
        · cases h10
      · cases h10
    · cases h10
  · simp only [throw, MonadExcept.throw, bind, Except.bind] at h5e; cases h5e

private theorem pad_step_y_lift (outName : String) (is3D : Bool) (cOut wOut : Nat)
    (curW : TensorVal UInt16) (env1 env2 env1' : OnnxValEnv)
    (h : (if is3D = true then
            match evalReshape #[1, cOut, wOut] curW with
            | some y3 => pure y3 >>= fun y => pure ((outName, y) :: env1)
            | none => throw s!"evalOnnxNode: Pad 3D unlift failed for {curW.shape} -> [1, {cOut}, {wOut}]" >>= fun y => pure ((outName, y) :: env1)
          else
            pure curW >>= fun y => pure ((outName, y) :: env1)) = Except.ok env1') :
    ∃ y, env1' = (outName, y) :: env1 ∧
      (if is3D = true then
         match evalReshape #[1, cOut, wOut] curW with
         | some y3 => pure y3 >>= fun y => pure ((outName, y) :: env2)
         | none => throw s!"evalOnnxNode: Pad 3D unlift failed for {curW.shape} -> [1, {cOut}, {wOut}]" >>= fun y => pure ((outName, y) :: env2)
       else
         pure curW >>= fun y => pure ((outName, y) :: env2)) = Except.ok ((outName, y) :: env2) := by
  cases is3D
  · simp only [Bool.false_eq_true, ↓reduceIte, except_bind_pure] at h ⊢; cases h; exact ⟨curW, rfl, rfl⟩
  · simp only [↓reduceIte] at h ⊢
    cases hR : evalReshape #[1, cOut, wOut] curW with
    | none => simp [hR, throw, MonadExcept.throw, bind, Except.bind] at h
    | some y3 => simp only [hR, except_bind_pure] at h ⊢; cases h; exact ⟨y3, rfl, rfl⟩

private theorem pad_opt_concat_lift (axis : Nat) (cond : Bool)
    (chunks : List (TensorVal UInt16)) (fallback : TensorVal UInt16) (err : String)
    (k1 k2 : TensorVal UInt16 → Except String OnnxValEnv) (outName : String) (env1 env2 env1' : OnnxValEnv)
    (hk : ∀ t, k1 t = .ok env1' → ∃ y, env1' = (outName, y) :: env1 ∧ k2 t = .ok ((outName, y) :: env2))
    (h : (if cond = true then
            match evalConcat axis chunks with
            | some next => pure next >>= k1
            | none => throw err >>= k1
          else
            pure fallback >>= k1) = .ok env1') :
    ∃ y, env1' = (outName, y) :: env1 ∧
      (if cond = true then
         match evalConcat axis chunks with
         | some next => pure next >>= k2
         | none => throw err >>= k2
       else
         pure fallback >>= k2) = .ok ((outName, y) :: env2) := by
  cases cond
  · simp only [Bool.false_eq_true, ↓reduceIte, except_bind_pure] at h ⊢; exact hk fallback h
  · simp only [↓reduceIte] at h ⊢
    cases hC : evalConcat axis chunks with
    | none => simp [hC, throw, MonadExcept.throw, bind, Except.bind] at h
    | some next => simp only [hC, except_bind_pure] at h ⊢; exact hk next h

private theorem pad_after_fill_lift (outName : String) (x : TensorVal UInt16)
    (is3D : Bool) (c h w pC0 pH0 pW0 pC1 pH1 pW1 : Nat) (fillWord : UInt16)
    (env1 env2 env1' : OnnxValEnv)
    (hBody :
      (do
        let cOut := c + pC0 + pC1
        let hOut := h + pH0 + pH1
        let wOut := w + pW0 + pW1
        if cOut == 0 || hOut == 0 || wOut == 0 || cOut > 65535 || hOut > 65535 || wOut > 65535 then
          throw s!"evalOnnxNode: Pad output dims out of range [1, {cOut}, {hOut}, {wOut}]"
        if pW0 > 0 && pW0 % 32 != 0 then
          throw s!"evalOnnxNode: Pad W-axis left pad {pW0} must be a multiple of 32 (64-byte DMA alignment)"
        if pW1 > 0 && (pW0 + w) % 32 != 0 then
          throw s!"evalOnnxNode: Pad W-axis right pad start offset {pW0 + w} must be a multiple of 32 (64-byte DMA alignment)"
        if pC0 == 0 && pH0 == 0 && pW0 == 0 && pC1 == 0 && pH1 == 0 && pW1 == 0 then
          pure ((outName, x) :: env1)
        else
          let x4 ←
            if is3D then
              match evalReshape #[1, c, 1, w] x with
              | some t4 => pure t4
              | none => throw s!"evalOnnxNode: Pad 3D lift failed for {x.shape} -> [1, {c}, 1, {w}]"
            else pure x
          let curC ←
            if pC0 > 0 || pC1 > 0 then
              let cChunks := (if pC0 > 0 then [mkConstFp16TensorVal [1, pC0, h, w] fillWord] else []) ++ [x4] ++ (if pC1 > 0 then [mkConstFp16TensorVal [1, pC1, h, w] fillWord] else [])
              match evalConcat 1 cChunks with
              | some next => pure next
              | none => throw s!"evalOnnxNode: Pad C-axis concat failed for shape {x4.shape} pads=[{pC0}, {pC1}]"
            else pure x4
          let curH ←
            if pH0 > 0 || pH1 > 0 then
              let hChunks := (if pH0 > 0 then [mkConstFp16TensorVal [1, cOut, pH0, w] fillWord] else []) ++ [curC] ++ (if pH1 > 0 then [mkConstFp16TensorVal [1, cOut, pH1, w] fillWord] else [])
              match evalConcat 2 hChunks with
              | some next => pure next
              | none => throw s!"evalOnnxNode: Pad H-axis concat failed for shape {curC.shape} pads=[{pH0}, {pH1}]"
            else pure curC
          let curW ←
            if pW0 > 0 || pW1 > 0 then
              let wChunks := (if pW0 > 0 then [mkConstFp16TensorVal [1, cOut, hOut, pW0] fillWord] else []) ++ [curH] ++ (if pW1 > 0 then [mkConstFp16TensorVal [1, cOut, hOut, pW1] fillWord] else [])
              match evalConcat 3 wChunks with
              | some next => pure next
              | none => throw s!"evalOnnxNode: Pad W-axis concat failed for shape {curH.shape} pads=[{pW0}, {pW1}]"
            else pure curH
          let y ←
            if is3D then
              match evalReshape #[1, cOut, wOut] curW with
              | some y3 => pure y3
              | none => throw s!"evalOnnxNode: Pad 3D unlift failed for {curW.shape} -> [1, {cOut}, {wOut}]"
            else pure curW
          pure ((outName, y) :: env1)) = Except.ok env1') :
    ∃ y, env1' = (outName, y) :: env1 ∧
      (do
        let cOut := c + pC0 + pC1
        let hOut := h + pH0 + pH1
        let wOut := w + pW0 + pW1
        if cOut == 0 || hOut == 0 || wOut == 0 || cOut > 65535 || hOut > 65535 || wOut > 65535 then
          throw s!"evalOnnxNode: Pad output dims out of range [1, {cOut}, {hOut}, {wOut}]"
        if pW0 > 0 && pW0 % 32 != 0 then
          throw s!"evalOnnxNode: Pad W-axis left pad {pW0} must be a multiple of 32 (64-byte DMA alignment)"
        if pW1 > 0 && (pW0 + w) % 32 != 0 then
          throw s!"evalOnnxNode: Pad W-axis right pad start offset {pW0 + w} must be a multiple of 32 (64-byte DMA alignment)"
        if pC0 == 0 && pH0 == 0 && pW0 == 0 && pC1 == 0 && pH1 == 0 && pW1 == 0 then
          pure ((outName, x) :: env2)
        else
          let x4 ←
            if is3D then
              match evalReshape #[1, c, 1, w] x with
              | some t4 => pure t4
              | none => throw s!"evalOnnxNode: Pad 3D lift failed for {x.shape} -> [1, {c}, 1, {w}]"
            else pure x
          let curC ←
            if pC0 > 0 || pC1 > 0 then
              let cChunks := (if pC0 > 0 then [mkConstFp16TensorVal [1, pC0, h, w] fillWord] else []) ++ [x4] ++ (if pC1 > 0 then [mkConstFp16TensorVal [1, pC1, h, w] fillWord] else [])
              match evalConcat 1 cChunks with
              | some next => pure next
              | none => throw s!"evalOnnxNode: Pad C-axis concat failed for shape {x4.shape} pads=[{pC0}, {pC1}]"
            else pure x4
          let curH ←
            if pH0 > 0 || pH1 > 0 then
              let hChunks := (if pH0 > 0 then [mkConstFp16TensorVal [1, cOut, pH0, w] fillWord] else []) ++ [curC] ++ (if pH1 > 0 then [mkConstFp16TensorVal [1, cOut, pH1, w] fillWord] else [])
              match evalConcat 2 hChunks with
              | some next => pure next
              | none => throw s!"evalOnnxNode: Pad H-axis concat failed for shape {curC.shape} pads=[{pH0}, {pH1}]"
            else pure curC
          let curW ←
            if pW0 > 0 || pW1 > 0 then
              let wChunks := (if pW0 > 0 then [mkConstFp16TensorVal [1, cOut, hOut, pW0] fillWord] else []) ++ [curH] ++ (if pW1 > 0 then [mkConstFp16TensorVal [1, cOut, hOut, pW1] fillWord] else [])
              match evalConcat 3 wChunks with
              | some next => pure next
              | none => throw s!"evalOnnxNode: Pad W-axis concat failed for shape {curH.shape} pads=[{pW0}, {pW1}]"
            else pure curH
          let y ←
            if is3D then
              match evalReshape #[1, cOut, wOut] curW with
              | some y3 => pure y3
              | none => throw s!"evalOnnxNode: Pad 3D unlift failed for {curW.shape} -> [1, {cOut}, {wOut}]"
            else pure curW
          pure ((outName, y) :: env2)) = Except.ok ((outName, y) :: env2) := by
  dsimp only at hBody ⊢
  (obtain ⟨hO1, hb1⟩ := except_ite_throw_any hBody); (obtain ⟨hO2, hb2⟩ := except_ite_throw_any hb1); (obtain ⟨hO3, hb3⟩ := except_ite_throw_any hb2)
  simp only [hO1, hO2, hO3, Bool.false_eq_true, ↓reduceIte]
  by_cases hZ : (pC0 == 0 && pH0 == 0 && pW0 == 0 && pC1 == 0 && pH1 == 0 && pW1 == 0) = true
  · simp only [hZ, ↓reduceIte] at hb3 ⊢; cases hb3; exact ⟨x, rfl, rfl⟩
  · have hZF := Bool.eq_false_iff.mpr hZ
    simp only [hZF, Bool.false_eq_true, ↓reduceIte] at hb3 ⊢
    have hAfterX4 : ∀ x4,
        (do
          let curC ←
            if pC0 > 0 || pC1 > 0 then
              let cChunks := (if pC0 > 0 then [mkConstFp16TensorVal [1, pC0, h, w] fillWord] else []) ++ [x4] ++ (if pC1 > 0 then [mkConstFp16TensorVal [1, pC1, h, w] fillWord] else [])
              match evalConcat 1 cChunks with
              | some next => pure next
              | none => throw s!"evalOnnxNode: Pad C-axis concat failed for shape {x4.shape} pads=[{pC0}, {pC1}]"
            else pure x4
          let curH ←
            if pH0 > 0 || pH1 > 0 then
              let hChunks := (if pH0 > 0 then [mkConstFp16TensorVal [1, c + pC0 + pC1, pH0, w] fillWord] else []) ++ [curC] ++ (if pH1 > 0 then [mkConstFp16TensorVal [1, c + pC0 + pC1, pH1, w] fillWord] else [])
              match evalConcat 2 hChunks with
              | some next => pure next
              | none => throw s!"evalOnnxNode: Pad H-axis concat failed for shape {curC.shape} pads=[{pH0}, {pH1}]"
            else pure curC
          let curW ←
            if pW0 > 0 || pW1 > 0 then
              let wChunks := (if pW0 > 0 then [mkConstFp16TensorVal [1, c + pC0 + pC1, h + pH0 + pH1, pW0] fillWord] else []) ++ [curH] ++ (if pW1 > 0 then [mkConstFp16TensorVal [1, c + pC0 + pC1, h + pH0 + pH1, pW1] fillWord] else [])
              match evalConcat 3 wChunks with
              | some next => pure next
              | none => throw s!"evalOnnxNode: Pad W-axis concat failed for shape {curH.shape} pads=[{pW0}, {pW1}]"
            else pure curH
          let y ←
            if is3D then
              match evalReshape #[1, c + pC0 + pC1, w + pW0 + pW1] curW with
              | some y3 => pure y3
              | none => throw s!"evalOnnxNode: Pad 3D unlift failed for {curW.shape} -> [1, {c + pC0 + pC1}, {w + pW0 + pW1}]"
            else pure curW
          pure ((outName, y) :: env1)) = Except.ok env1' →
        ∃ y, env1' = (outName, y) :: env1 ∧
        (do
          let curC ←
            if pC0 > 0 || pC1 > 0 then
              let cChunks := (if pC0 > 0 then [mkConstFp16TensorVal [1, pC0, h, w] fillWord] else []) ++ [x4] ++ (if pC1 > 0 then [mkConstFp16TensorVal [1, pC1, h, w] fillWord] else [])
              match evalConcat 1 cChunks with
              | some next => pure next
              | none => throw s!"evalOnnxNode: Pad C-axis concat failed for shape {x4.shape} pads=[{pC0}, {pC1}]"
            else pure x4
          let curH ←
            if pH0 > 0 || pH1 > 0 then
              let hChunks := (if pH0 > 0 then [mkConstFp16TensorVal [1, c + pC0 + pC1, pH0, w] fillWord] else []) ++ [curC] ++ (if pH1 > 0 then [mkConstFp16TensorVal [1, c + pC0 + pC1, pH1, w] fillWord] else [])
              match evalConcat 2 hChunks with
              | some next => pure next
              | none => throw s!"evalOnnxNode: Pad H-axis concat failed for shape {curC.shape} pads=[{pH0}, {pH1}]"
            else pure curC
          let curW ←
            if pW0 > 0 || pW1 > 0 then
              let wChunks := (if pW0 > 0 then [mkConstFp16TensorVal [1, c + pC0 + pC1, h + pH0 + pH1, pW0] fillWord] else []) ++ [curH] ++ (if pW1 > 0 then [mkConstFp16TensorVal [1, c + pC0 + pC1, h + pH0 + pH1, pW1] fillWord] else [])
              match evalConcat 3 wChunks with
              | some next => pure next
              | none => throw s!"evalOnnxNode: Pad W-axis concat failed for shape {curH.shape} pads=[{pW0}, {pW1}]"
            else pure curH
          let y ←
            if is3D then
              match evalReshape #[1, c + pC0 + pC1, w + pW0 + pW1] curW with
              | some y3 => pure y3
              | none => throw s!"evalOnnxNode: Pad 3D unlift failed for {curW.shape} -> [1, {c + pC0 + pC1}, {w + pW0 + pW1}]"
            else pure curW
          pure ((outName, y) :: env2)) = Except.ok ((outName, y) :: env2) := by
      intro x4 hC
      refine pad_opt_concat_lift 1 _ _ _ _ _ _ outName env1 env2 env1' (fun curC hH => ?_) hC
      refine pad_opt_concat_lift 2 _ _ _ _ _ _ outName env1 env2 env1' (fun curH hW => ?_) hH
      refine pad_opt_concat_lift 3 _ _ _ _ _ _ outName env1 env2 env1' (fun curW hY => ?_) hW
      exact pad_step_y_lift outName is3D (c + pC0 + pC1) (w + pW0 + pW1) curW env1 env2 env1' hY
    cases is3D
    · simp only [Bool.false_eq_true, ↓reduceIte, except_bind_pure] at hb3 ⊢
      exact hAfterX4 x hb3
    · simp only [↓reduceIte] at hb3 ⊢
      cases hR : evalReshape #[1, c, 1, w] x with
      | none => simp [hR, throw, MonadExcept.throw, bind, Except.bind] at hb3
      | some t4 => simp only [hR, except_bind_pure] at hb3 ⊢; exact hAfterX4 t4 hb3

private theorem except_bind_eq_of_ok_b {α β : Type} {x : Except String α} {a : α}
    {f : α → Except String β} {r : Except String β} (hx : x = .ok a) (hf : f a = r) :
    (x >>= f) = r := by rw [hx]; exact hf

private theorem ite_prop_false_eq_b {α : Type} {p : Prop} [Decidable p] {a b r : α}
    (hp : ¬p) (hb : b = r) : (if p then a else b) = r := by simp [hp, hb]

private theorem ite_bool_false_eq_b {α : Type} {c : Bool} {a b r : α}
    (hc : c = false) (hb : b = r) : (if c = true then a else b) = r := by simp [hc, hb]

private theorem ite_bool_true_eq_b {α : Type} {c : Bool} {a b r : α}
    (hc : c = true) (ha : a = r) : (if c = true then a else b) = r := by simp [hc, ha]

set_option maxHeartbeats 800000 in
theorem evalOnnxPad_lift {opset : Int} {fp16Sub fp16Full : List OnnxInitSpec}
    {i64 : OnnxInt64InitMap} {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hFp : ∀ nm sp, onnxFp16InitLookup fp16Sub nm = some sp → onnxFp16InitLookup fp16Full nm = some sp)
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hPd : evalOnnxPad opset fp16Sub i64 envSub nd = .ok envSub') :
    ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxPad opset fp16Full i64 envFull nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  have hUnf := hPd
  unfold evalOnnxPad at hUnf
  (obtain ⟨hOp11, h5⟩ := except_ite_prop_throw_any hUnf); (obtain ⟨hIO, h6⟩ := except_ite_throw_any h5); (obtain ⟨at1, hAt, h7⟩ := except_bind_ok h6)
  (obtain ⟨hNe, h8⟩ := except_ite_throw_any h7); (obtain ⟨hND, h9⟩ := except_ite_throw_any h8)
  have hI64ND : (onnxInt64EnvLookup i64 nd.outputs[0]!).isSome = false := by
    simp only [Bool.or_eq_false_iff] at hND; exact hND.2
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hFr0 : (onnxValEnvLookup envFull nd.outputs[0]!).isSome = false :=
    hFrOut _ (by rw [array_toList_singleton hOut]; simp)
  cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => simp [hX] at h9 | some x =>
  rw [hX] at h9
  cases hPs : onnxInt64EnvLookup i64 nd.inputs[1]! with | none => simp [hPs] at h9 | some ps =>
  rw [hPs] at h9
  (obtain ⟨h1D, h10⟩ := except_ite_throw_any h9)
  have hNDf : ((onnxValEnvLookup envFull nd.outputs[0]!).isSome || (onnxInt64EnvLookup i64 nd.outputs[0]!).isSome) = false := by
    simp [hFr0, hI64ND]
  have hAfterPads : ∀ (is3D : Bool) (c h w pC0 pH0 pW0 pC1 pH1 pW1 : Nat),
      (do
        let fillWord : UInt16 ←
          match (if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none) with
          | none => pure 0x0000
          | some cvName =>
            if (onnxFp16InitLookup fp16Sub cvName).isNone then
              throw s!"evalOnnxNode: Pad constant_value '{cvName}' must be a static FP16 initializer"
            let some cv := onnxValEnvLookup envSub cvName
              | throw s!"evalOnnxNode: unknown Pad constant_value tensor '{cvName}'"
            match hCv : cv.shape with
            | [] =>
              let raw := cv.data ⟨0, by simp [hCv, shapeProd]⟩
              if isF16NaN raw then throw s!"evalOnnxNode: Pad constant_value '{cvName}' must not be NaN"
              pure (canonicalZeroF16 raw)
            | [1] =>
              let raw := cv.data ⟨0, by simp [hCv, shapeProd]⟩
              if isF16NaN raw then throw s!"evalOnnxNode: Pad constant_value '{cvName}' must not be NaN"
              pure (canonicalZeroF16 raw)
            | other => throw s!"evalOnnxNode: Pad constant_value must be scalar ([] or [1]), got shape {other}"
        let cOut := c + pC0 + pC1
        let hOut := h + pH0 + pH1
        let wOut := w + pW0 + pW1
        if cOut == 0 || hOut == 0 || wOut == 0 || cOut > 65535 || hOut > 65535 || wOut > 65535 then
          throw s!"evalOnnxNode: Pad output dims out of range [1, {cOut}, {hOut}, {wOut}]"
        if pW0 > 0 && pW0 % 32 != 0 then
          throw s!"evalOnnxNode: Pad W-axis left pad {pW0} must be a multiple of 32 (64-byte DMA alignment)"
        if pW1 > 0 && (pW0 + w) % 32 != 0 then
          throw s!"evalOnnxNode: Pad W-axis right pad start offset {pW0 + w} must be a multiple of 32 (64-byte DMA alignment)"
        if pC0 == 0 && pH0 == 0 && pW0 == 0 && pC1 == 0 && pH1 == 0 && pW1 == 0 then
          pure ((nd.outputs[0]!, x) :: envSub)
        else
          let x4 ← if is3D then match evalReshape #[1, c, 1, w] x with | some t4 => pure t4 | none => throw s!"evalOnnxNode: Pad 3D lift failed for {x.shape} -> [1, {c}, 1, {w}]" else pure x
          let curC ← if pC0 > 0 || pC1 > 0 then match evalConcat 1 ((if pC0 > 0 then [mkConstFp16TensorVal [1, pC0, h, w] fillWord] else []) ++ [x4] ++ (if pC1 > 0 then [mkConstFp16TensorVal [1, pC1, h, w] fillWord] else [])) with | some next => pure next | none => throw s!"evalOnnxNode: Pad C-axis concat failed for shape {x4.shape} pads=[{pC0}, {pC1}]" else pure x4
          let curH ← if pH0 > 0 || pH1 > 0 then match evalConcat 2 ((if pH0 > 0 then [mkConstFp16TensorVal [1, cOut, pH0, w] fillWord] else []) ++ [curC] ++ (if pH1 > 0 then [mkConstFp16TensorVal [1, cOut, pH1, w] fillWord] else [])) with | some next => pure next | none => throw s!"evalOnnxNode: Pad H-axis concat failed for shape {curC.shape} pads=[{pH0}, {pH1}]" else pure curC
          let curW ← if pW0 > 0 || pW1 > 0 then match evalConcat 3 ((if pW0 > 0 then [mkConstFp16TensorVal [1, cOut, hOut, pW0] fillWord] else []) ++ [curH] ++ (if pW1 > 0 then [mkConstFp16TensorVal [1, cOut, hOut, pW1] fillWord] else [])) with | some next => pure next | none => throw s!"evalOnnxNode: Pad W-axis concat failed for shape {curH.shape} pads=[{pW0}, {pW1}]" else pure curH
          let y ← if is3D then match evalReshape #[1, cOut, wOut] curW with | some y3 => pure y3 | none => throw s!"evalOnnxNode: Pad 3D unlift failed for {curW.shape} -> [1, {cOut}, {wOut}]" else pure curW
          pure ((nd.outputs[0]!, y) :: envSub)) = Except.ok envSub' →
      ∃ y, envSub' = (nd.outputs[0]!, y) :: envSub ∧
      (do
        let fillWord : UInt16 ←
          match (if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none) with
          | none => pure 0x0000
          | some cvName =>
            if (onnxFp16InitLookup fp16Full cvName).isNone then
              throw s!"evalOnnxNode: Pad constant_value '{cvName}' must be a static FP16 initializer"
            let some cv := onnxValEnvLookup envFull cvName
              | throw s!"evalOnnxNode: unknown Pad constant_value tensor '{cvName}'"
            match hCv : cv.shape with
            | [] =>
              let raw := cv.data ⟨0, by simp [hCv, shapeProd]⟩
              if isF16NaN raw then throw s!"evalOnnxNode: Pad constant_value '{cvName}' must not be NaN"
              pure (canonicalZeroF16 raw)
            | [1] =>
              let raw := cv.data ⟨0, by simp [hCv, shapeProd]⟩
              if isF16NaN raw then throw s!"evalOnnxNode: Pad constant_value '{cvName}' must not be NaN"
              pure (canonicalZeroF16 raw)
            | other => throw s!"evalOnnxNode: Pad constant_value must be scalar ([] or [1]), got shape {other}"
        let cOut := c + pC0 + pC1
        let hOut := h + pH0 + pH1
        let wOut := w + pW0 + pW1
        if cOut == 0 || hOut == 0 || wOut == 0 || cOut > 65535 || hOut > 65535 || wOut > 65535 then
          throw s!"evalOnnxNode: Pad output dims out of range [1, {cOut}, {hOut}, {wOut}]"
        if pW0 > 0 && pW0 % 32 != 0 then
          throw s!"evalOnnxNode: Pad W-axis left pad {pW0} must be a multiple of 32 (64-byte DMA alignment)"
        if pW1 > 0 && (pW0 + w) % 32 != 0 then
          throw s!"evalOnnxNode: Pad W-axis right pad start offset {pW0 + w} must be a multiple of 32 (64-byte DMA alignment)"
        if pC0 == 0 && pH0 == 0 && pW0 == 0 && pC1 == 0 && pH1 == 0 && pW1 == 0 then
          pure ((nd.outputs[0]!, x) :: envFull)
        else
          let x4 ← if is3D then match evalReshape #[1, c, 1, w] x with | some t4 => pure t4 | none => throw s!"evalOnnxNode: Pad 3D lift failed for {x.shape} -> [1, {c}, 1, {w}]" else pure x
          let curC ← if pC0 > 0 || pC1 > 0 then match evalConcat 1 ((if pC0 > 0 then [mkConstFp16TensorVal [1, pC0, h, w] fillWord] else []) ++ [x4] ++ (if pC1 > 0 then [mkConstFp16TensorVal [1, pC1, h, w] fillWord] else [])) with | some next => pure next | none => throw s!"evalOnnxNode: Pad C-axis concat failed for shape {x4.shape} pads=[{pC0}, {pC1}]" else pure x4
          let curH ← if pH0 > 0 || pH1 > 0 then match evalConcat 2 ((if pH0 > 0 then [mkConstFp16TensorVal [1, cOut, pH0, w] fillWord] else []) ++ [curC] ++ (if pH1 > 0 then [mkConstFp16TensorVal [1, cOut, pH1, w] fillWord] else [])) with | some next => pure next | none => throw s!"evalOnnxNode: Pad H-axis concat failed for shape {curC.shape} pads=[{pH0}, {pH1}]" else pure curC
          let curW ← if pW0 > 0 || pW1 > 0 then match evalConcat 3 ((if pW0 > 0 then [mkConstFp16TensorVal [1, cOut, hOut, pW0] fillWord] else []) ++ [curH] ++ (if pW1 > 0 then [mkConstFp16TensorVal [1, cOut, hOut, pW1] fillWord] else [])) with | some next => pure next | none => throw s!"evalOnnxNode: Pad W-axis concat failed for shape {curH.shape} pads=[{pW0}, {pW1}]" else pure curH
          let y ← if is3D then match evalReshape #[1, cOut, wOut] curW with | some y3 => pure y3 | none => throw s!"evalOnnxNode: Pad 3D unlift failed for {curW.shape} -> [1, {cOut}, {wOut}]" else pure curW
          pure ((nd.outputs[0]!, y) :: envFull)) = Except.ok ((nd.outputs[0]!, y) :: envFull) := by
    intro is3D c h w pC0 pH0 pW0 pC1 pH1 pW1 hF
    cases hCOpt : (if nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty then some nd.inputs[2]! else none) with
    | none =>
      simp only [hCOpt, except_bind_pure] at hF ⊢
      exact pad_after_fill_lift nd.outputs[0]! x is3D c h w pC0 pH0 pW0 pC1 pH1 pW1 0x0000 envSub envFull envSub' hF
    | some cvName =>
      simp only [hCOpt] at hF ⊢
      (obtain ⟨hFi, hFb⟩ := except_ite_throw_any hF)
      have hFiF : (onnxFp16InitLookup fp16Full cvName).isNone = false := by
        cases h0 : onnxFp16InitLookup fp16Sub cvName with | none => simp [h0] at hFi | some _ => simp [hFp _ _ h0]
      simp only [hFiF, Bool.false_eq_true, ↓reduceIte]
      cases hCv : onnxValEnvLookup envSub cvName with
      | none => simp [hCv, throw, MonadExcept.throw, bind, Except.bind] at hFb
      | some cv =>
        simp only [hCv] at hFb; simp only [hEnv _ _ hCv]
        rcases cv with ⟨cvSh, cvData⟩; dsimp only at hFb ⊢
        split at hFb
        · (obtain ⟨hN, hFc⟩ := except_ite_throw_any hFb); simp only [hN, Bool.false_eq_true, ↓reduceIte, except_bind_pure] at hFc ⊢
          exact pad_after_fill_lift nd.outputs[0]! x is3D c h w pC0 pH0 pW0 pC1 pH1 pW1 _ envSub envFull envSub' hFc
        · (obtain ⟨hN, hFc⟩ := except_ite_throw_any hFb); simp only [hN, Bool.false_eq_true, ↓reduceIte, except_bind_pure] at hFc ⊢
          exact pad_after_fill_lift nd.outputs[0]! x is3D c h w pC0 pH0 pW0 pC1 pH1 pW1 _ envSub envFull envSub' hFc
        · simp only [throw, MonadExcept.throw, bind, Except.bind] at hFb; cases hFb
  have hXFull := hEnv _ _ hX
  rcases x with ⟨xSh, xData⟩; dsimp only at h10 hXFull ⊢
  split at h10
  · (obtain ⟨hR, h10b⟩ := except_ite_throw_any h10); rw [except_bind_pure] at h10b
    (obtain ⟨pNat, hPN, h11⟩ := except_bind_ok h10b); simp only [Bool.false_eq_true, ↓reduceIte] at h11
    split at h11
    · (obtain ⟨hB0, h12⟩ := except_ite_throw_any h11); rw [except_bind_pure] at h12
      obtain ⟨y, hy, hFullBody⟩ := hAfterPads false _ _ _ _ _ _ _ _ _ h12
      refine ⟨y, hy, ?_⟩
      unfold evalOnnxPad
      refine ite_prop_false_eq_b hOp11 ?_
      refine ite_bool_false_eq_b hIO ?_
      refine except_bind_eq_of_ok_b hAt ?_
      refine ite_bool_false_eq_b hNe ?_
      refine ite_bool_false_eq_b hNDf ?_
      rw [hXFull, hPs]
      refine ite_bool_false_eq_b h1D ?_
      refine ite_bool_false_eq_b hR ?_
      refine except_bind_eq_of_ok_b rfl ?_
      refine except_bind_eq_of_ok_b hPN ?_
      refine ite_bool_false_eq_b rfl ?_
      refine ite_bool_false_eq_b hB0 ?_
      refine except_bind_eq_of_ok_b rfl ?_
      exact hFullBody
    · simp only [throw, MonadExcept.throw, bind, Except.bind] at h11; cases h11
  · (obtain ⟨hR, h10b⟩ := except_ite_throw_any h10); rw [except_bind_pure] at h10b
    (obtain ⟨pNat, hPN, h11⟩ := except_bind_ok h10b); simp only [↓reduceIte] at h11
    split at h11
    · (obtain ⟨hB0, h12⟩ := except_ite_throw_any h11); rw [except_bind_pure] at h12
      obtain ⟨y, hy, hFullBody⟩ := hAfterPads true _ 1 _ _ 0 _ _ 0 _ h12
      refine ⟨y, hy, ?_⟩
      unfold evalOnnxPad
      refine ite_prop_false_eq_b hOp11 ?_
      refine ite_bool_false_eq_b hIO ?_
      refine except_bind_eq_of_ok_b hAt ?_
      refine ite_bool_false_eq_b hNe ?_
      refine ite_bool_false_eq_b hNDf ?_
      rw [hXFull, hPs]
      refine ite_bool_false_eq_b h1D ?_
      refine ite_bool_false_eq_b hR ?_
      refine except_bind_eq_of_ok_b rfl ?_
      refine except_bind_eq_of_ok_b hPN ?_
      refine ite_bool_true_eq_b rfl ?_
      refine ite_bool_false_eq_b hB0 ?_
      refine except_bind_eq_of_ok_b rfl ?_
      exact hFullBody
    · simp only [throw, MonadExcept.throw, bind, Except.bind] at h11; cases h11
  · simp only [throw, MonadExcept.throw, bind, Except.bind] at h10; cases h10

theorem evalOnnxPad_out {opset : Int} {fp16 : List OnnxInitSpec} {i64 : OnnxInt64InitMap}
    {env env' : OnnxValEnv} {nd : OnnxNode}
    (h : evalOnnxPad opset fp16 i64 env nd = .ok env') :
    nd.outputs.size = 1 ∧ nd.outputs[0]!.isEmpty = false ∧
    (onnxValEnvLookup env nd.outputs[0]!).isSome = false ∧
    ∃ y, env' = (nd.outputs[0]!, y) :: env := by
  have hUnf := h
  unfold evalOnnxPad at hUnf
  (obtain ⟨_, h1⟩ := except_ite_prop_throw_any hUnf); (obtain ⟨hIO, h2⟩ := except_ite_throw_any h1)
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  (obtain ⟨_, _, h3⟩ := except_bind_ok h2); (obtain ⟨hNe, h4⟩ := except_ite_throw_any h3); (obtain ⟨hND, h5⟩ := except_ite_throw_any h4)
  have hND' : (onnxValEnvLookup env nd.outputs[0]!).isSome = false := by
    simp only [Bool.or_eq_false_iff] at hND; exact hND.1
  have hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup env nm).isSome = false := by
    intro nm hM; rw [array_toList_singleton hOut, List.mem_singleton] at hM; subst hM; exact hND'
  obtain ⟨y, hy, _⟩ := evalOnnxPad_lift (fun _ _ h => h) (fun _ _ h => h) hFrOut h
  exact ⟨hOut, hNe, hND', y, hy⟩


end Vane.Proofs.E2E
