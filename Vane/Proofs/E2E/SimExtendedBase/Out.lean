module
public import Vane.Spec.OnnxGraphSem
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimExtendedBase
import Vane.Proofs.E2E.SimExtendedBase.Init

public section

/-!
# Split submodule of `SimExtendedBase`/`SimDenseConvT1D` (Vane/Proofs/E2E/SimExtendedBaseOut.lean)

Content moved verbatim from the original monolithic module.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Spec
open Vane.Proofs.ProofHelpers

theorem extractOnnxSingleOut_common
    {nd : OnnxNode} {env env' : OnnxValEnv}
    (hOutSz : nd.outputs.size = 1)
    (hNe : nd.outputs[0]!.isEmpty = false)
    (hNotDup : (onnxValEnvLookup env nd.outputs[0]!).isSome = false)
    (hForm : ∃ y, env' = (nd.outputs[0]!, y) :: env)
    {fp16 : List OnnxInitSpec} {q : OnnxQuantInitMap}
    {i64 : OnnxInt64InitMap} {deq : OnnxDeqWeightMap}
    (hI64Out : ∀ nm ∈ nd.outputs.toList, nm.isEmpty = false → (onnxInt64EnvLookup i64 nm).isSome = false)
    (hQOut : ∀ nm ∈ nd.outputs.toList, nm.isEmpty = false → (onnxQuantInitLookup q nm).isSome = false)
    (hDeqOut : ∀ nm ∈ nd.outputs.toList, nm.isEmpty = false → (onnxDeqWeightLookup deq nm).isSome = false)
    (hDisj : ∀ nm, (onnxValEnvLookup env nm).isSome = true → (onnxInt64EnvLookup i64 nm).isSome = false)
    (hFp16InEnv : ∀ nm, (onnxFp16InitLookup fp16 nm).isSome = true → (onnxValEnvLookup env nm).isSome = true) :
    checkOutputsFreshInState
      ({ fp16Inits := fp16, quantInits := q, int64Inits := i64,
         f32Inits := [], deqEnv := deq, env := env } : OnnxEvalState)
      [] nd.outputs.toList = .ok () ∧
    (∀ nm, (onnxValEnvLookup env' nm).isSome = true → (onnxInt64EnvLookup i64 nm).isSome = false) ∧
    (∀ nm, (onnxFp16InitLookup fp16 nm).isSome = true → (onnxValEnvLookup env' nm).isSome = true) := by
  have hList : nd.outputs.toList = [nd.outputs[0]!] := array_toList_singleton hOutSz
  have hMem : nd.outputs[0]! ∈ nd.outputs.toList := by rw [hList]; simp
  obtain ⟨y, rfl⟩ := hForm
  refine ⟨?_, ?_, ?_⟩
  · rw [hList]
    exact checkOutputsFreshInState_singleton hNe hNotDup
      (hI64Out _ hMem hNe) (hQOut _ hMem hNe) (by simp [onnxF32EnvLookup]) (hDeqOut _ hMem hNe)
  · intro nm hL
    by_cases hEq : (nd.outputs[0]! == nm) = true
    · rw [← beq_iff_eq.mp hEq]; exact hI64Out _ hMem hNe
    · simp [onnxValEnvLookup, Bool.eq_false_iff.mpr hEq] at hL
      exact hDisj nm hL
  · intro nm hF
    by_cases hEq : (nd.outputs[0]! == nm) = true
    · simp [onnxValEnvLookup, hEq]
    · simp [onnxValEnvLookup, Bool.eq_false_iff.mpr hEq, hFp16InEnv nm hF]

-- Extract `(outSz, outNonEmpty, outFreshInEnv, ∃ y, env' = (out, y) :: env)` for standard ops
theorem evalOnnxPeBinary_out {opName : String} {op : ElemBinaryOp}
    {env env' : OnnxValEnv} {nd : OnnxNode}
    (h : evalOnnxPeBinary opName op env nd = .ok env') :
    nd.outputs.size = 1 ∧ nd.outputs[0]!.isEmpty = false ∧
    (onnxValEnvLookup env nd.outputs[0]!).isSome = false ∧
    (onnxValEnvLookup env nd.inputs[0]!).isSome = true ∧
    ∃ y, env' = (nd.outputs[0]!, y) :: env := by
  unfold evalOnnxPeBinary at h
  ((try dsimp only at h); obtain ⟨hIO, h1⟩ := except_ite_throw_any h)
  ((try dsimp only at h1); obtain ⟨_, h2⟩ := except_ite_throw_any h1)
  ((try dsimp only at h2); obtain ⟨hNe, h3⟩ := except_ite_throw_any h2)
  ((try dsimp only at h3); obtain ⟨hND, h4⟩ := except_ite_throw_any h3)
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h4 | some x =>
  simp only [hX] at h4
  cases hY : onnxValEnvLookup env nd.inputs[1]! with | none => simp [hY] at h4 | some y =>
  simp only [hY] at h4
  cases hB : onnxBroadcastShape? x.shape y.shape with | none => simp [hB] at h4 | some bs =>
  simp only [hB] at h4
  split at h4
  · rename_i z _; cases h4; exact ⟨hOut, hNe, hND, by simp, z, rfl⟩
  · split at h4
    · rename_i z _; cases h4; exact ⟨hOut, hNe, hND, by simp, z, rfl⟩
    · cases h4

theorem evalOnnxConv2D_out {env env' : OnnxValEnv} {nd : OnnxNode}
    (h : evalOnnxConv2D env nd = .ok env') :
    nd.outputs.size = 1 ∧ nd.outputs[0]!.isEmpty = false ∧
    (onnxValEnvLookup env nd.outputs[0]!).isSome = false ∧
    ∃ y, env' = (nd.outputs[0]!, y) :: env := by
  unfold evalOnnxConv2D at h
  ((try dsimp only at h); obtain ⟨hIO, h1⟩ := except_ite_throw_any h)
  ((try dsimp only at h1); obtain ⟨hNe, h2⟩ := except_ite_throw_any h1)
  ((try dsimp only at h2); obtain ⟨hND, h3⟩ := except_ite_throw_any h2)
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h3 | some x =>
  simp only [hX] at h3
  cases hW : onnxValEnvLookup env nd.inputs[1]! with | none => simp [hW] at h3 | some w =>
  simp only [hW] at h3
  split at h3
  · simp only [bind, Except.bind, pure, Except.pure] at h3
    ((try dsimp only at h3); obtain ⟨_, _, h4⟩ := except_bind_ok h3); ((try dsimp only at h4); obtain ⟨_, _, h5⟩ := except_bind_ok h4)
    split at h5
    · rename_i y _; cases h5; exact ⟨hOut, hNe, hND, y, rfl⟩
    · cases h5
  · split at h3
    · simp only [bind, Except.bind, pure, Except.pure] at h3
      ((try dsimp only at h3); obtain ⟨_, _, h4⟩ := except_bind_ok h3); ((try dsimp only at h4); obtain ⟨_, _, h5⟩ := except_bind_ok h4)
      split at h5
      · rename_i y _; cases h5; exact ⟨hOut, hNe, hND, y, rfl⟩
      · cases h5
    · simp only [throw, MonadExcept.throw, bind, Except.bind] at h3; cases h3

private theorem evalOnnxConv1DExtended_out {attrs : OnnxConv1DAttrs} {cin win cout cinW : Nat}
    {x w : TensorVal UInt16} {b? : Option (TensorVal UInt16)} {outName : String}
    {env env' : OnnxValEnv}
    (h : evalOnnxConv1DExtended attrs cin win cout cinW x w b? outName env = .ok env') :
    ∃ y, env' = (outName, y) :: env := by
  unfold evalOnnxConv1DExtended at h
  ((try dsimp only at h); obtain ⟨_, _, h1⟩ := except_bind_ok h)
  split at h1
  · split at h1
    · split at h1
      · split at h1
        · split at h1
          · simp only [except_bind_pure] at h1
            split at h1
            · split at h1
              · rename_i y _; cases h1; exact ⟨y, rfl⟩
              · cases h1
            · cases h1
          · simp only [throw, MonadExcept.throw, bind, Except.bind] at h1; cases h1
        · split at h1
          · split at h1
            · simp only [except_bind_pure] at h1
              split at h1
              · split at h1
                · rename_i y _; cases h1; exact ⟨y, rfl⟩
                · cases h1
              · cases h1
            · simp only [throw, MonadExcept.throw, bind, Except.bind] at h1; cases h1
          · simp only [throw, MonadExcept.throw, bind, Except.bind] at h1; cases h1
      · cases h1
    · cases h1
  · cases h1

theorem evalOnnxConv1D_out {fp16 : List OnnxInitSpec} {env env' : OnnxValEnv} {nd : OnnxNode}
    (h : evalOnnxConv1D fp16 env nd = .ok env') :
    nd.outputs.size = 1 ∧ nd.outputs[0]!.isEmpty = false ∧
    (onnxValEnvLookup env nd.outputs[0]!).isSome = false ∧
    ∃ y, env' = (nd.outputs[0]!, y) :: env := by
  unfold evalOnnxConv1D at h
  ((try dsimp only at h); obtain ⟨hIO, h1⟩ := except_ite_throw_any h)
  ((try dsimp only at h1); obtain ⟨hNe, h2⟩ := except_ite_throw_any h1)
  ((try dsimp only at h2); obtain ⟨hND, h3⟩ := except_ite_throw_any h2)
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h3 | some x =>
  simp only [hX] at h3
  ((try dsimp only at h3); obtain ⟨_, h3b⟩ := except_ite_throw_any h3)
  cases hW : onnxValEnvLookup env nd.inputs[1]! with | none => simp [hW] at h3b | some w =>
  simp only [hW] at h3b
  split at h3b
  · simp only [except_bind_pure] at h3b
    ((try dsimp only at h3b); obtain ⟨_, _, h4⟩ := except_bind_ok h3b)
    split at h4
    · split at h4
      · split at h4
        · split at h4
          · rename_i y _; cases h4; exact ⟨hOut, hNe, hND, y, rfl⟩
          · cases h4
        · cases h4
      · split at h4
        · exact ⟨hOut, hNe, hND, evalOnnxConv1DExtended_out h4⟩
        · cases h4
    · cases h4
  · ((try dsimp only at h3b); obtain ⟨_, h3c⟩ := except_ite_throw_any h3b)
    split at h3c
    · simp only [except_bind_pure] at h3c
      ((try dsimp only at h3c); obtain ⟨_, _, h4⟩ := except_bind_ok h3c)
      split at h4
      · split at h4
        · split at h4
          · split at h4
            · rename_i y _; cases h4; exact ⟨hOut, hNe, hND, y, rfl⟩
            · cases h4
          · cases h4
        · split at h4
          · exact ⟨hOut, hNe, hND, evalOnnxConv1DExtended_out h4⟩
          · cases h4
      · cases h4
    · simp only [throw, MonadExcept.throw, bind, Except.bind] at h3c; cases h3c

theorem evalOnnxConvQuant_out {fp16 : List OnnxInitSpec} {env env' : OnnxValEnv}
    {deq : OnnxDeqWeightMap} {nd : OnnxNode}
    (h : evalOnnxConvQuant fp16 env deq nd = .ok env') :
    nd.outputs.size = 1 ∧ nd.outputs[0]!.isEmpty = false ∧
    (onnxValEnvLookup env nd.outputs[0]!).isSome = false ∧
    ∃ y, env' = (nd.outputs[0]!, y) :: env := by
  unfold evalOnnxConvQuant at h
  ((try dsimp only at h); obtain ⟨hIO, h1⟩ := except_ite_throw_any h)
  ((try dsimp only at h1); obtain ⟨hNe, h2⟩ := except_ite_throw_any h1)
  ((try dsimp only at h2); obtain ⟨hND, h3⟩ := except_ite_throw_any h2)
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hND' : (onnxValEnvLookup env nd.outputs[0]!).isSome = false := by
    simp only [Bool.or_eq_false_iff] at hND; exact hND.1
  cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h3 | some x =>
  simp only [hX] at h3
  cases hW : onnxDeqWeightLookup deq nd.inputs[1]! with | none => simp [hW] at h3 | some wEntry =>
  simp only [hW] at h3
  split at h3
  · ((try dsimp only at h3); obtain ⟨_, h4⟩ := except_ite_throw_any h3)
    split at h4
    · simp only [except_bind_pure] at h4
      ((try dsimp only at h4); obtain ⟨_, _, h5⟩ := except_bind_ok h4); ((try dsimp only at h5); obtain ⟨_, _, h6⟩ := except_bind_ok h5)
      ((try dsimp only at h6); obtain ⟨_, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨_, h8⟩ := except_ite_throw_any h7); ((try dsimp only at h8); obtain ⟨_, h9⟩ := except_ite_throw_any h8)
      split at h9
      · split at h9
        · split at h9
          · rename_i y _; cases h9; exact ⟨hOut, hNe, hND', y, rfl⟩
          · cases h9
        · cases h9
      · cases h9
    · split at h4
      · split at h4
        · simp only [except_bind_pure] at h4
          ((try dsimp only at h4); obtain ⟨_, _, h5⟩ := except_bind_ok h4); ((try dsimp only at h5); obtain ⟨_, _, h6⟩ := except_bind_ok h5)
          ((try dsimp only at h6); obtain ⟨_, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨_, h8⟩ := except_ite_throw_any h7); ((try dsimp only at h8); obtain ⟨_, h9⟩ := except_ite_throw_any h8)
          split at h9
          · split at h9
            · split at h9
              · rename_i y _; cases h9; exact ⟨hOut, hNe, hND', y, rfl⟩
              · cases h9
            · cases h9
          · cases h9
        · simp only [throw, MonadExcept.throw, bind, Except.bind] at h4; cases h4
      · simp only [throw, MonadExcept.throw, bind, Except.bind] at h4; cases h4
  · cases h3

theorem evalOnnxConvQuant1D_out {fp16 : List OnnxInitSpec} {env env' : OnnxValEnv}
    {deq : OnnxDeqWeightMap} {nd : OnnxNode}
    (h : evalOnnxConvQuant1D fp16 env deq nd = .ok env') :
    nd.outputs.size = 1 ∧ nd.outputs[0]!.isEmpty = false ∧
    (onnxValEnvLookup env nd.outputs[0]!).isSome = false ∧
    ∃ y, env' = (nd.outputs[0]!, y) :: env := by
  unfold evalOnnxConvQuant1D at h
  ((try dsimp only at h); obtain ⟨hIO, h1⟩ := except_ite_throw_any h)
  ((try dsimp only at h1); obtain ⟨hNe, h2⟩ := except_ite_throw_any h1)
  ((try dsimp only at h2); obtain ⟨hND, h3⟩ := except_ite_throw_any h2)
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hND' : (onnxValEnvLookup env nd.outputs[0]!).isSome = false := by
    simp only [Bool.or_eq_false_iff] at hND; exact hND.1
  cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hX] at h3 | some x =>
  simp only [hX] at h3
  cases hW : onnxDeqWeightLookup deq nd.inputs[1]! with | none => simp [hW] at h3 | some wEntry =>
  simp only [hW] at h3
  split at h3
  · ((try dsimp only at h3); obtain ⟨_, h4⟩ := except_ite_throw_any h3)
    split at h4
    · simp only [except_bind_pure] at h4
      ((try dsimp only at h4); obtain ⟨_, _, h5⟩ := except_bind_ok h4); ((try dsimp only at h5); obtain ⟨_, _, h6⟩ := except_bind_ok h5)
      ((try dsimp only at h6); obtain ⟨_, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨_, h8⟩ := except_ite_throw_any h7); ((try dsimp only at h8); obtain ⟨_, h9⟩ := except_ite_throw_any h8)
      ((try dsimp only at h9); obtain ⟨_, h10⟩ := except_ite_throw_any h9)
      split at h10
      · split at h10
        · split at h10
          · split at h10
            · rename_i y _; cases h10; exact ⟨hOut, hNe, hND', y, rfl⟩
            · cases h10
          · cases h10
        · cases h10
      · cases h10
    · split at h4
      · split at h4
        · simp only [except_bind_pure] at h4
          ((try dsimp only at h4); obtain ⟨_, _, h5⟩ := except_bind_ok h4); ((try dsimp only at h5); obtain ⟨_, _, h6⟩ := except_bind_ok h5)
          ((try dsimp only at h6); obtain ⟨_, h7⟩ := except_ite_throw_any h6); ((try dsimp only at h7); obtain ⟨_, h8⟩ := except_ite_throw_any h7); ((try dsimp only at h8); obtain ⟨_, h9⟩ := except_ite_throw_any h8)
          ((try dsimp only at h9); obtain ⟨_, h10⟩ := except_ite_throw_any h9)
          split at h10
          · split at h10
            · split at h10
              · split at h10
                · rename_i y _; cases h10; exact ⟨hOut, hNe, hND', y, rfl⟩
                · cases h10
              · cases h10
            · cases h10
          · cases h10
        · simp only [throw, MonadExcept.throw, bind, Except.bind] at h4; cases h4
      · simp only [throw, MonadExcept.throw, bind, Except.bind] at h4; cases h4
  · cases h3

theorem evalOnnxGemmQuant_out {fp16 : List OnnxInitSpec} {env env' : OnnxValEnv}
    {deq : OnnxDeqWeightMap} {nd : OnnxNode}
    (h : evalOnnxGemmQuant fp16 env deq nd = .ok env') :
    nd.outputs.size = 1 ∧ nd.outputs[0]!.isEmpty = false ∧
    (onnxValEnvLookup env nd.outputs[0]!).isSome = false ∧
    ∃ y, env' = (nd.outputs[0]!, y) :: env := by
  unfold evalOnnxGemmQuant at h
  ((try dsimp only at h); obtain ⟨hIO, h1⟩ := except_ite_throw_any h)
  ((try dsimp only at h1); obtain ⟨_, _, h2⟩ := except_bind_ok h1)
  ((try dsimp only at h2); obtain ⟨hNe, h3⟩ := except_ite_throw_any h2)
  ((try dsimp only at h3); obtain ⟨hND, h4⟩ := except_ite_throw_any h3)
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hND' : (onnxValEnvLookup env nd.outputs[0]!).isSome = false := by
    simp only [Bool.or_eq_false_iff] at hND; exact hND.1
  cases hA : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hA] at h4 | some a =>
  simp only [hA] at h4
  cases hB : onnxDeqWeightLookup deq nd.inputs[1]! with | none => simp [hB] at h4 | some wEntry =>
  simp only [hB] at h4
  split at h4
  · simp only [except_bind_pure] at h4
    split at h4
    · ((try dsimp only at h4); obtain ⟨_, h5⟩ := except_ite_throw_any h4); ((try dsimp only at h5); obtain ⟨_, h6⟩ := except_ite_throw_any h5)
      ((try dsimp only at h6); obtain ⟨_, h7⟩ := except_ite_throw_any h6)
      split at h7
      · split at h7
        · split at h7
          · rename_i y _; cases h7; exact ⟨hOut, hNe, hND', y, rfl⟩
          · cases h7
        · cases h7
      · cases h7
    · cases h4
  · split at h4
    · split at h4
      · simp only [except_bind_pure] at h4
        split at h4
        · ((try dsimp only at h4); obtain ⟨_, h5⟩ := except_ite_throw_any h4); ((try dsimp only at h5); obtain ⟨_, h6⟩ := except_ite_throw_any h5)
          ((try dsimp only at h6); obtain ⟨_, h6b⟩ := except_ite_throw_any h6)
          ((try dsimp only at h6b); obtain ⟨_, h7⟩ := except_ite_throw_any h6b)
          split at h7
          · split at h7
            · split at h7
              · rename_i y _; cases h7; exact ⟨hOut, hNe, hND', y, rfl⟩
              · cases h7
            · cases h7
          · cases h7
        · cases h4
      · simp only [throw, MonadExcept.throw, bind, Except.bind] at h4; cases h4
    · simp only [throw, MonadExcept.throw, bind, Except.bind] at h4; cases h4

theorem evalOnnxGemm_out {env env' : OnnxValEnv} {nd : OnnxNode}
    (h : evalOnnxGemm env nd = .ok env') :
    nd.outputs.size = 1 ∧ nd.outputs[0]!.isEmpty = false ∧
    (onnxValEnvLookup env nd.outputs[0]!).isSome = false ∧
    ∃ y, env' = (nd.outputs[0]!, y) :: env := by
  unfold evalOnnxGemm at h
  ((try dsimp only at h); obtain ⟨hIO, h1⟩ := except_ite_throw_any h)
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  cases hP : parseOnnxGemmAttrs nd.attributes.toList with
  | ok _ =>
    simp only [hP] at h1
    ((try dsimp only at h1); obtain ⟨hNe, h2⟩ := except_ite_throw_any h1)
    ((try dsimp only at h2); obtain ⟨hND, h3⟩ := except_ite_throw_any h2)
    cases hA : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hA] at h3 | some a =>
    simp only [hA] at h3
    cases hB : onnxValEnvLookup env nd.inputs[1]! with | none => simp [hB] at h3 | some b =>
    simp only [hB] at h3
    split at h3
    · simp only [except_bind_pure] at h3
      split at h3
      · split at h3
        · cases h3
        · ((try dsimp only at h3); obtain ⟨_, h5⟩ := except_ite_throw_any h3)
          split at h5
          · rename_i y _; cases h5; exact ⟨hOut, hNe, hND, y, rfl⟩
          · cases h5
      · cases h3
    · split at h3
      · simp only [except_bind_pure] at h3
        split at h3
        · split at h3
          · cases h3
          · ((try dsimp only at h3); obtain ⟨_, h5⟩ := except_ite_throw_any h3)
            ((try dsimp only at h5); obtain ⟨_, h5b⟩ := except_ite_throw_any h5)
            split at h5b
            · rename_i y _; cases h5b; exact ⟨hOut, hNe, hND, y, rfl⟩
            · cases h5b
        · cases h3
      · simp only [throw, MonadExcept.throw, bind, Except.bind] at h3; cases h3
  | error _ =>
    simp only [hP] at h1
    cases hM : parseOnnxGemmMode nd.attributes.toList with
    | error _ => simp [hM] at h1
    | ok mode =>
      simp only [hM] at h1
      cases mode with
      | staticMatVec => simp at h1
      | dynamicMatMul _ =>
        ((try dsimp only at h1); obtain ⟨_, h2⟩ := except_ite_throw_any h1)
        ((try dsimp only at h2); obtain ⟨hNe, h3⟩ := except_ite_throw_any h2)
        ((try dsimp only at h3); obtain ⟨hND, h4⟩ := except_ite_throw_any h3)
        cases hA : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hA] at h4 | some _ =>
        simp only [hA] at h4
        cases hB : onnxValEnvLookup env nd.inputs[1]! with | none => simp [hB] at h4 | some _ =>
        simp only [hB] at h4
        split at h4
        · split at h4
          · split at h4
            · split at h4
              · cases h4; exact ⟨hOut, hNe, hND, _, rfl⟩
              · cases h4
            · cases h4
          · cases h4
        · cases h4

theorem evalOnnxMatMul_out {env env' : OnnxValEnv} {nd : OnnxNode}
    (h : evalOnnxMatMul env nd = .ok env') :
    nd.outputs.size = 1 ∧ nd.outputs[0]!.isEmpty = false ∧
    (onnxValEnvLookup env nd.outputs[0]!).isSome = false ∧
    ∃ y, env' = (nd.outputs[0]!, y) :: env := by
  unfold evalOnnxMatMul at h
  ((try dsimp only at h); obtain ⟨hIO, h1⟩ := except_ite_throw_any h)
  have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  ((try dsimp only at h1); obtain ⟨_, h2⟩ := except_ite_throw_any h1)
  ((try dsimp only at h2); obtain ⟨hNe, h3⟩ := except_ite_throw_any h2)
  ((try dsimp only at h3); obtain ⟨hND, h4⟩ := except_ite_throw_any h3)
  cases hA : onnxValEnvLookup env nd.inputs[0]! with | none => simp [hA] at h4 | some _ =>
  simp only [hA] at h4
  cases hB : onnxValEnvLookup env nd.inputs[1]! with | none => simp [hB] at h4 | some _ =>
  simp only [hB] at h4
  split at h4
  · split at h4
    · split at h4
      · split at h4
        · cases h4; exact ⟨hOut, hNe, hND, _, rfl⟩
        · cases h4
      · cases h4
    · cases h4
  · ((try dsimp only at h4); obtain ⟨_, h5⟩ := except_ite_throw_any h4)
    split at h5
    · rename_i y _; cases h5; exact ⟨hOut, hNe, hND, y, rfl⟩
    · cases h5
  · ((try dsimp only at h4); obtain ⟨_, h5⟩ := except_ite_throw_any h4)
    split at h5
    · split at h5
      · rename_i y _; cases h5; exact ⟨hOut, hNe, hND, y, rfl⟩
      · cases h5
    · cases h5
  · ((try dsimp only at h4); obtain ⟨_, h5⟩ := except_ite_throw_any h4)
    split at h5
    · rename_i y _; cases h5; exact ⟨hOut, hNe, hND, y, rfl⟩
    · cases h5
  · ((try dsimp only at h4); obtain ⟨_, h5⟩ := except_ite_throw_any h4)
    split at h5
    · split at h5
      · rename_i y _; cases h5; exact ⟨hOut, hNe, hND, y, rfl⟩
      · cases h5
    · cases h5
  · cases h4


end Vane.Proofs.E2E
