module
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimExtendedBase
import Vane.Proofs.E2E.SimExtendedBase.OutNorm
public import Vane.Proofs.E2E.SimExtendedBase.Lift
import Vane.Proofs.E2E.SimExtendedBase.LiftConv
import Vane.Proofs.E2E.SimExtendedBase.LiftNorm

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

private theorem have_elim {α β : Type} {a : α} {f : α → β} {r : β}
    (h : (have x := a; f x) = r) : f a = r := h

private theorem ite_bool_false_eq {α : Type} {c : Bool} {a b r : α}
    (hc : c = false) (hb : b = r) : (if c = true then a else b) = r := by rw [hc]; exact hb

private theorem ite_prop_false_eq {α : Type} {p : Prop} [Decidable p] {a b r : α}
    (hp : ¬p) (hb : b = r) : (if p then a else b) = r := by rw [ite_eq_right hp]; exact hb

private abbrev LiftEq (outName : String) (env1 env1' env2 : OnnxValEnv)
    (rhs : Except String OnnxValEnv) : Prop :=
  ∃ y, env1' = (outName, y) :: env1 ∧ rhs = .ok ((outName, y) :: env2)

private theorem liftEq_ite_throw {α : Type} {outName : String} {env1 env1' env2 : OnnxValEnv}
    {c : Bool} {e : String} {k1 k2 : α → Except String OnnxValEnv} {r1 r2 : Except String OnnxValEnv}
    (h : (if c = true then throw e >>= k1 else r1) = .ok env1')
    (hk : r1 = .ok env1' → LiftEq outName env1 env1' env2 r2) :
    LiftEq outName env1 env1' env2 (if c = true then throw e >>= k2 else r2) := by
  cases c with
  | true => cases h
  | false => exact hk h

private theorem liftEq_ite_branch {outName : String} {env1 env1' env2 : OnnxValEnv}
    {c : Bool} {t1 e1 t2 e2 : Except String OnnxValEnv}
    (h : (if c = true then t1 else e1) = .ok env1')
    (ht : t1 = .ok env1' → LiftEq outName env1 env1' env2 t2)
    (he : e1 = .ok env1' → LiftEq outName env1 env1' env2 e2) :
    LiftEq outName env1 env1' env2 (if c = true then t2 else e2) := by
  cases c with
  | true => exact ht h
  | false => exact he h

private theorem liftEq_bind {α : Type} {outName : String} {env1 env1' env2 : OnnxValEnv}
    {m : Except String α} {k1 k2 : α → Except String OnnxValEnv}
    (h : (m >>= k1) = .ok env1')
    (hk : ∀ a, k1 a = .ok env1' → LiftEq outName env1 env1' env2 (k2 a)) :
    LiftEq outName env1 env1' env2 (m >>= k2) := by
  obtain ⟨a, hm, h1⟩ := except_bind_ok h
  obtain ⟨y, hy, h2⟩ := hk a h1
  exact ⟨y, hy, except_bind_eq_ok hm h2⟩

private theorem liftEq_pure_cons {outName : String} {env1 env1' env2 : OnnxValEnv}
    {y : TensorVal UInt16}
    (h : (pure ((outName, y) :: env1) : Except String OnnxValEnv) = .ok env1') :
    LiftEq outName env1 env1' env2 (pure ((outName, y) :: env2)) := by
  cases h; exact ⟨y, rfl, rfl⟩

private theorem liftEq_map_cons {outName : String} {env1 env1' env2 : OnnxValEnv}
    {m : Except String (TensorVal UInt16)}
    (h : ((fun y => (outName, y) :: env1) <$> m) = .ok env1') :
    LiftEq outName env1 env1' env2 ((fun y => (outName, y) :: env2) <$> m) := by
  obtain ⟨y, hm, hEq⟩ := except_map_ok h
  exact ⟨y, hEq.symm, by rw [hm]; rfl⟩

private theorem liftEq_ite_bool_false {outName : String} {env1 env1' env2 : OnnxValEnv}
    {c : Bool} {a b : Except String OnnxValEnv}
    (hc : c = false) (hb : LiftEq outName env1 env1' env2 b) :
    LiftEq outName env1 env1' env2 (if c = true then a else b) := by
  rw [hc]; exact hb

private theorem mem_outputs_singleton {nd : OnnxNode} (hOut : nd.outputs.size = 1)
    (y : TensorVal UInt16) :
    ∀ p ∈ ([(nd.outputs[0]!, y)] : OnnxValEnv), p.1 ∈ nd.outputs.toList := by
  intro p hp
  simp only [List.mem_singleton] at hp; subst hp
  rw [array_toList_singleton hOut]; simp

private theorem frOut_zero {envFull : OnnxValEnv} {nd : OnnxNode}
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hOut : nd.outputs.size = 1) :
    (onnxValEnvLookup envFull nd.outputs[0]!).isSome = false :=
  hFrOut _ (by rw [array_toList_singleton hOut]; simp)

private theorem node_lift_single {envSub envSub' envFull : OnnxValEnv}
    {i64 i64' : OnnxInt64InitMap} {deq deq' : OnnxDeqWeightMap} {nd : OnnxNode}
    {fSub fFull : Except String OnnxValEnv}
    (hBind : (fSub >>= fun env1 => pure (env1, i64, deq)) = .ok (envSub', i64', deq'))
    (hOut : ∀ env1, fSub = .ok env1 → nd.outputs.size = 1)
    (hLift : ∀ env1, fSub = .ok env1 →
      ∃ y, env1 = [(nd.outputs[0]!, y)] ++ envSub ∧ fFull = .ok ([(nd.outputs[0]!, y)] ++ envFull)) :
    ∃ added : OnnxValEnv,
      envSub' = added ++ envSub ∧
      (∀ p ∈ added, p.1 ∈ nd.outputs.toList) ∧
      (fFull >>= fun env1 => pure (env1, i64, deq)) = .ok (added ++ envFull, i64', deq') := by
  obtain ⟨env1, hF, hP⟩ := except_bind_ok hBind
  rcases Prod.mk.inj (except_pure_ok hP) with ⟨rfl, rfl, rfl⟩
  have hSz := hOut env1 hF
  obtain ⟨y, rfl, hFull⟩ := hLift env1 hF
  exact ⟨[(nd.outputs[0]!, y)], rfl, mem_outputs_singleton hSz y, by rw [hFull]; rfl⟩

private theorem evalOnnxMatMul_lift {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hM : evalOnnxMatMul envSub nd = .ok envSub') :
    nd.outputs.size = 1 ∧ ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxMatMul envFull nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  unfold evalOnnxMatMul at hM ⊢
  obtain ⟨hIO, h5⟩ := except_ite_throw_any hM; clear hM; dsimp -zeta only at h5
  have hOut : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  refine ⟨hOut, ?_⟩
  change LiftEq nd.outputs[0]! envSub envSub' envFull _
  refine liftEq_ite_bool_false hIO ?_; dsimp -zeta only
  refine liftEq_ite_throw h5 fun h6 => ?_; dsimp -zeta only at h6 ⊢
  refine liftEq_ite_throw h6 fun h7 => ?_; dsimp -zeta only at h7 ⊢
  obtain ⟨_, h8⟩ := except_ite_throw_any h7; clear h7; dsimp -zeta only at h8
  refine liftEq_ite_bool_false (frOut_zero hFrOut hOut) ?_; dsimp -zeta only
  cases hA : onnxValEnvLookup envSub nd.inputs[0]! with | none => rw [hA] at h8; cases h8 | some a =>
  rw [hA] at h8; rw [hEnv _ _ hA]; dsimp -zeta only at h8 ⊢
  cases hB : onnxValEnvLookup envSub nd.inputs[1]! with | none => rw [hB] at h8; cases h8 | some b =>
  rw [hB] at h8; rw [hEnv _ _ hB]; dsimp -zeta only at h8 ⊢
  rcases a with ⟨aSh, aData⟩; rcases b with ⟨bSh, bData⟩; dsimp only at h8 ⊢
  split at h8
  · split at h8
    · rename_i hKeq; simp only [hKeq, ↓reduceDIte]
      split at h8
      · rename_i y3 hEv; simp only [hEv]
        split at h8
        · rename_i hYSh; simp only [hYSh, ↓reduceDIte]; exact liftEq_pure_cons h8
        · cases h8
      · cases h8
    · cases h8
  · refine liftEq_ite_throw h8 fun h9 => ?_
    split at h9
    · exact liftEq_pure_cons h9
    · cases h9
  · refine liftEq_ite_throw h8 fun h9 => ?_
    split at h9
    · rename_i hPos; simp only [hPos, ↓reduceDIte]
      split at h9
      · rename_i y hEv; simp only [hEv]; exact liftEq_pure_cons h9
      · cases h9
    · cases h9
  · refine liftEq_ite_throw h8 fun h9 => ?_
    split at h9
    · exact liftEq_pure_cons h9
    · cases h9
  · refine liftEq_ite_throw h8 fun h9 => ?_
    split at h9
    · rename_i hPos; simp only [hPos, ↓reduceDIte]
      split at h9
      · rename_i y hEv; simp only [hEv]; exact liftEq_pure_cons h9
      · cases h9
    · cases h9
  · cases h8

private theorem evalOnnxSigmoid_lift {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hU : evalOnnxSigmoid envSub nd = .ok envSub') :
    nd.outputs.size = 1 ∧ ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxSigmoid envFull nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  unfold evalOnnxSigmoid at hU ⊢
  obtain ⟨hIO, h5⟩ := except_ite_throw_any hU; clear hU; dsimp -zeta only at h5
  have hOut : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  refine ⟨hOut, ?_⟩
  change LiftEq nd.outputs[0]! envSub envSub' envFull _
  refine liftEq_ite_bool_false hIO ?_; dsimp -zeta only
  refine liftEq_ite_throw h5 fun h6 => ?_; dsimp -zeta only at h6 ⊢
  refine liftEq_ite_throw h6 fun h7 => ?_; dsimp -zeta only at h7 ⊢
  obtain ⟨_, h8⟩ := except_ite_throw_any h7; clear h7; dsimp -zeta only at h8
  refine liftEq_ite_bool_false (frOut_zero hFrOut hOut) ?_; dsimp -zeta only
  cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => rw [hX] at h8; cases h8 | some x =>
  rw [hX] at h8; rw [hEnv _ _ hX]; dsimp only at h8 ⊢
  replace h8 := except_bind_pure_ok h8
  change LiftEq _ _ _ _ (match validateOnnxActShape "Sigmoid" x.shape with | .ok _ => _ | .error _ => _)
  cases hV : validateOnnxActShape "Sigmoid" x.shape with
  | ok _ =>
    rw [hV] at h8; dsimp only at h8 ⊢
    split at h8
    · exact liftEq_pure_cons h8
    · cases h8
  | error _ =>
    rw [hV] at h8; dsimp only at h8 ⊢
    exact liftEq_map_cons h8

private theorem evalOnnxTanh_lift {opset : Int} {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hU : evalOnnxTanh opset envSub nd = .ok envSub') :
    nd.outputs.size = 1 ∧ ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxTanh opset envFull nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  unfold evalOnnxTanh at hU ⊢
  obtain ⟨hOp, h4⟩ := except_ite_prop_throw_any hU; clear hU; dsimp -zeta only at h4
  obtain ⟨hIO, h5⟩ := except_ite_throw_any h4; clear h4; dsimp -zeta only at h5
  have hOut : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  refine ⟨hOut, ?_⟩
  change LiftEq nd.outputs[0]! envSub envSub' envFull _
  rw [ite_eq_right hOp]; dsimp -zeta only
  refine liftEq_ite_bool_false hIO ?_; dsimp -zeta only
  refine liftEq_ite_throw h5 fun h6 => ?_; dsimp -zeta only at h6 ⊢
  refine liftEq_ite_throw h6 fun h7 => ?_; dsimp -zeta only at h7 ⊢
  obtain ⟨_, h8⟩ := except_ite_throw_any h7; clear h7; dsimp -zeta only at h8
  refine liftEq_ite_bool_false (frOut_zero hFrOut hOut) ?_; dsimp -zeta only
  cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => rw [hX] at h8; cases h8 | some x =>
  rw [hX] at h8; rw [hEnv _ _ hX]; dsimp -zeta only at h8 ⊢
  exact liftEq_map_cons h8

private theorem evalOnnxHardSigmoid_lift {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hU : evalOnnxHardSigmoid envSub nd = .ok envSub') :
    nd.outputs.size = 1 ∧ ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxHardSigmoid envFull nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  unfold evalOnnxHardSigmoid at hU ⊢
  obtain ⟨hIO, h5⟩ := except_ite_throw_any hU; clear hU; dsimp -zeta only at h5
  have hOut : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  refine ⟨hOut, ?_⟩
  change LiftEq nd.outputs[0]! envSub envSub' envFull _
  refine liftEq_ite_bool_false hIO ?_; dsimp -zeta only
  refine liftEq_bind h5 fun _ h6 => ?_
  refine liftEq_ite_throw h6 fun h7 => ?_; dsimp -zeta only at h7 ⊢
  obtain ⟨_, h8⟩ := except_ite_throw_any h7; clear h7; dsimp -zeta only at h8
  refine liftEq_ite_bool_false (frOut_zero hFrOut hOut) ?_; dsimp -zeta only
  cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => rw [hX] at h8; cases h8 | some x =>
  rw [hX] at h8; rw [hEnv _ _ hX]; dsimp -zeta only at h8 ⊢
  refine liftEq_bind h8 fun _ h8b => ?_
  dsimp only at h8b ⊢
  split at h8b
  · exact liftEq_pure_cons h8b
  · cases h8b

private theorem evalOnnxHardSwish_lift {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hU : evalOnnxHardSwish envSub nd = .ok envSub') :
    nd.outputs.size = 1 ∧ ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxHardSwish envFull nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  unfold evalOnnxHardSwish at hU ⊢
  obtain ⟨hIO, h5⟩ := except_ite_throw_any hU; clear hU; dsimp -zeta only at h5
  have hOut : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  refine ⟨hOut, ?_⟩
  change LiftEq nd.outputs[0]! envSub envSub' envFull _
  refine liftEq_ite_bool_false hIO ?_; dsimp -zeta only
  refine liftEq_ite_throw h5 fun h6 => ?_; dsimp -zeta only at h6 ⊢
  refine liftEq_ite_throw h6 fun h7 => ?_; dsimp -zeta only at h7 ⊢
  obtain ⟨_, h8⟩ := except_ite_throw_any h7; clear h7; dsimp -zeta only at h8
  refine liftEq_ite_bool_false (frOut_zero hFrOut hOut) ?_; dsimp -zeta only
  cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => rw [hX] at h8; cases h8 | some x =>
  rw [hX] at h8; rw [hEnv _ _ hX]; dsimp -zeta only at h8 ⊢
  refine liftEq_bind h8 fun _ h8b => ?_
  dsimp only at h8b ⊢
  split at h8b
  · split at h8b
    · exact liftEq_pure_cons h8b
    · cases h8b
  · cases h8b

private theorem evalOnnxGelu_lift {opset : Int} {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hU : evalOnnxGelu opset envSub nd = .ok envSub') :
    nd.outputs.size = 1 ∧ ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxGelu opset envFull nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  unfold evalOnnxGelu at hU ⊢
  obtain ⟨hOp, h4⟩ := except_ite_prop_throw_any hU; clear hU; dsimp -zeta only at h4
  obtain ⟨hIO, h5⟩ := except_ite_throw_any h4; clear h4; dsimp -zeta only at h5
  have hOut : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  refine ⟨hOut, ?_⟩
  change LiftEq nd.outputs[0]! envSub envSub' envFull _
  rw [ite_eq_right hOp]; dsimp -zeta only
  refine liftEq_ite_bool_false hIO ?_; dsimp -zeta only
  refine liftEq_bind h5 fun _ h6 => ?_
  refine liftEq_ite_throw h6 fun h7 => ?_; dsimp -zeta only at h7 ⊢
  obtain ⟨_, h8⟩ := except_ite_throw_any h7; clear h7; dsimp -zeta only at h8
  refine liftEq_ite_bool_false (frOut_zero hFrOut hOut) ?_; dsimp -zeta only
  cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => rw [hX] at h8; cases h8 | some x =>
  rw [hX] at h8; rw [hEnv _ _ hX]; dsimp -zeta only at h8 ⊢
  exact liftEq_map_cons h8

private theorem evalOnnxReciprocal_lift {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hU : evalOnnxReciprocal envSub nd = .ok envSub') :
    nd.outputs.size = 1 ∧ ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxReciprocal envFull nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  unfold evalOnnxReciprocal at hU ⊢
  obtain ⟨hIO, h5⟩ := except_ite_throw_any hU; clear hU; dsimp -zeta only at h5
  have hOut : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  refine ⟨hOut, ?_⟩
  change LiftEq nd.outputs[0]! envSub envSub' envFull _
  refine liftEq_ite_bool_false hIO ?_; dsimp -zeta only
  refine liftEq_ite_throw h5 fun h6 => ?_; dsimp -zeta only at h6 ⊢
  refine liftEq_ite_throw h6 fun h7 => ?_; dsimp -zeta only at h7 ⊢
  obtain ⟨_, h8⟩ := except_ite_throw_any h7; clear h7; dsimp -zeta only at h8
  refine liftEq_ite_bool_false (frOut_zero hFrOut hOut) ?_; dsimp -zeta only
  cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => rw [hX] at h8; cases h8 | some x =>
  rw [hX] at h8; rw [hEnv _ _ hX]; dsimp -zeta only at h8 ⊢
  exact liftEq_map_cons h8

private theorem evalOnnxSqrt_lift {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hU : evalOnnxSqrt envSub nd = .ok envSub') :
    nd.outputs.size = 1 ∧ ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxSqrt envFull nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  unfold evalOnnxSqrt at hU ⊢
  obtain ⟨hIO, h5⟩ := except_ite_throw_any hU; clear hU; dsimp -zeta only at h5
  have hOut : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  refine ⟨hOut, ?_⟩
  change LiftEq nd.outputs[0]! envSub envSub' envFull _
  refine liftEq_ite_bool_false hIO ?_; dsimp -zeta only
  refine liftEq_ite_throw h5 fun h6 => ?_; dsimp -zeta only at h6 ⊢
  refine liftEq_ite_throw h6 fun h7 => ?_; dsimp -zeta only at h7 ⊢
  obtain ⟨_, h8⟩ := except_ite_throw_any h7; clear h7; dsimp -zeta only at h8
  refine liftEq_ite_bool_false (frOut_zero hFrOut hOut) ?_; dsimp -zeta only
  cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => rw [hX] at h8; cases h8 | some x =>
  rw [hX] at h8; rw [hEnv _ _ hX]; dsimp -zeta only at h8 ⊢
  exact liftEq_map_cons h8

private theorem evalOnnxNeg_lift {opset : Int} {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hU : evalOnnxNeg opset envSub nd = .ok envSub') :
    nd.outputs.size = 1 ∧ ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxNeg opset envFull nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  unfold evalOnnxNeg at hU ⊢
  obtain ⟨hOp, h4⟩ := except_ite_prop_throw_any hU; clear hU; dsimp -zeta only at h4
  obtain ⟨hIO, h5⟩ := except_ite_throw_any h4; clear h4; dsimp -zeta only at h5
  have hOut : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  refine ⟨hOut, ?_⟩
  change LiftEq nd.outputs[0]! envSub envSub' envFull _
  rw [ite_eq_right hOp]; dsimp -zeta only
  refine liftEq_ite_bool_false hIO ?_; dsimp -zeta only
  refine liftEq_ite_throw h5 fun h6 => ?_; dsimp -zeta only at h6 ⊢
  refine liftEq_ite_throw h6 fun h7 => ?_; dsimp -zeta only at h7 ⊢
  obtain ⟨_, h8⟩ := except_ite_throw_any h7; clear h7; dsimp -zeta only at h8
  refine liftEq_ite_bool_false (frOut_zero hFrOut hOut) ?_; dsimp -zeta only
  cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => rw [hX] at h8; cases h8 | some x =>
  rw [hX] at h8; rw [hEnv _ _ hX]; dsimp -zeta only at h8 ⊢
  exact liftEq_map_cons h8

private theorem evalOnnxDequantizeLinear_lift {opset : Int} {fp16Sub fp16Full : List OnnxInitSpec}
    {q : OnnxQuantInitMap} {envSub envFull : OnnxValEnv} {deq deq1 : OnnxDeqWeightMap} {nd : OnnxNode}
    (hFp : ∀ nm sp, onnxFp16InitLookup fp16Sub nm = some sp → onnxFp16InitLookup fp16Full nm = some sp)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hDq : evalOnnxDequantizeLinear opset fp16Sub q envSub deq nd = .ok deq1) :
    evalOnnxDequantizeLinear opset fp16Full q envFull deq nd = .ok deq1 := by
  unfold evalOnnxDequantizeLinear at hDq ⊢
  obtain ⟨hOp19, h5⟩ := except_ite_prop_throw_any hDq; clear hDq; dsimp -zeta only at h5
  obtain ⟨hIO, h6⟩ := except_ite_throw_any h5; clear h5; dsimp -zeta only at h6
  obtain ⟨attrs, hAt, h6b⟩ := except_bind_ok h6; clear h6
  obtain ⟨hNe, h7⟩ := except_ite_throw_any h6b; clear h6b; dsimp -zeta only at h7
  obtain ⟨hNotDup, h8⟩ := except_ite_throw_any h7; clear h7; dsimp -zeta only at h8
  have hOut : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hNDf : ((onnxValEnvLookup envFull nd.outputs[0]!).isSome || (onnxQuantInitLookup q nd.outputs[0]!).isSome ||
      (onnxDeqWeightLookup deq nd.outputs[0]!).isSome) = false := by
    simp only [Bool.or_eq_false_iff] at hNotDup ⊢; exact ⟨⟨frOut_zero hFrOut hOut, hNotDup.1.2⟩, hNotDup.2⟩
  refine ite_prop_false_eq hOp19 ?_; dsimp -zeta only
  refine ite_bool_false_eq hIO ?_; dsimp -zeta only
  refine except_bind_eq_ok hAt ?_
  refine ite_bool_false_eq hNe ?_; dsimp -zeta only
  refine ite_bool_false_eq hNDf ?_; dsimp -zeta only
  cases hQIn : onnxQuantInitLookup q nd.inputs[0]! with | none => rw [hQIn] at h8; cases h8 | some qSpec =>
  rw [hQIn] at h8; dsimp -zeta only at h8 ⊢
  obtain ⟨hFmt21, h8b⟩ := except_ite_throw_any h8; clear h8; dsimp -zeta only at h8b
  refine ite_bool_false_eq hFmt21 ?_; dsimp -zeta only
  extract_lets -underBinder +onlyGivenNames jpK1 at h8b
  extract_lets -underBinder +onlyGivenNames jpK2
  have hTailK : ∀ k, jpK1 k = .ok deq1 → jpK2 k = .ok deq1 := by
    intro k hK
    dsimp -zeta only [jpK1] at hK; dsimp -zeta only [jpK2]; clear jpK1 jpK2 h8b
    obtain ⟨hAxR, h8c⟩ := except_ite_throw_any hK; clear hK; dsimp -zeta only at h8c
    refine ite_bool_false_eq hAxR ?_; dsimp -zeta only
    cases hSc : onnxFp16InitLookup fp16Sub nd.inputs[1]! with | none => rw [hSc] at h8c; cases h8c | some scSpec =>
    rw [hSc] at h8c; rw [hFp _ _ hSc]; dsimp -zeta only at h8c ⊢
    exact h8c
  clear_value jpK1 jpK2
  rcases qSpec with ⟨qNm, qFmt, qSh, qCodes, qSz⟩; dsimp -zeta only at h8b ⊢
  split at h8b
  · rcases except_ite_cases h8b with ⟨hC, h8b'⟩ | ⟨_, h8b'⟩
    · rw [hC]; exact hTailK _ (except_bind_pure_ok h8b')
    · cases h8b'
  · rcases except_ite_cases h8b with ⟨hC, h8b'⟩ | ⟨_, h8b'⟩
    · rw [hC]; exact hTailK _ (except_bind_pure_ok h8b')
    · cases h8b'
  · exact hTailK _ (except_bind_pure_ok h8b)
  · cases h8b

private theorem evalOnnxCastQuantToInt64_lift {opset : Int} {i64 i64_1 : OnnxInt64InitMap}
    {q : OnnxQuantInitMap} {envSub envFull : OnnxValEnv} {deq : OnnxDeqWeightMap} {nd : OnnxNode}
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hCast : evalOnnxCastQuantToInt64 opset i64 q envSub deq nd = .ok i64_1) :
    evalOnnxCastQuantToInt64 opset i64 q envFull deq nd = .ok i64_1 := by
  unfold evalOnnxCastQuantToInt64 at hCast ⊢
  obtain ⟨hIO, h6⟩ := except_ite_throw_any hCast; clear hCast; dsimp -zeta only at h6
  obtain ⟨_, hTo, h7⟩ := except_bind_ok h6; clear h6
  obtain ⟨hNe, h8⟩ := except_ite_throw_any h7; clear h7; dsimp -zeta only at h8
  obtain ⟨hNotDup, h9⟩ := except_ite_throw_any h8; clear h8; dsimp -zeta only at h9
  have hOut : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hNDf : ((onnxValEnvLookup envFull nd.outputs[0]!).isSome || (onnxInt64EnvLookup i64 nd.outputs[0]!).isSome ||
      (onnxQuantInitLookup q nd.outputs[0]!).isSome || (onnxDeqWeightLookup deq nd.outputs[0]!).isSome) = false := by
    simp only [Bool.or_eq_false_iff] at hNotDup ⊢; exact ⟨⟨⟨frOut_zero hFrOut hOut, hNotDup.1.1.2⟩, hNotDup.1.2⟩, hNotDup.2⟩
  refine ite_bool_false_eq hIO ?_; dsimp -zeta only
  refine except_bind_eq_ok hTo ?_
  refine ite_bool_false_eq hNe ?_; dsimp -zeta only
  refine ite_bool_false_eq hNDf ?_; dsimp -zeta only
  exact h9

private theorem evalOnnxGatherPal_lift {fp16Sub fp16Full : List OnnxInitSpec}
    {i64 : OnnxInt64InitMap} {q : OnnxQuantInitMap} {envSub envFull : OnnxValEnv}
    {deq deq1 : OnnxDeqWeightMap} {nd : OnnxNode}
    (hFp : ∀ nm sp, onnxFp16InitLookup fp16Sub nm = some sp → onnxFp16InitLookup fp16Full nm = some sp)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hG : evalOnnxGatherPal fp16Sub i64 q envSub deq nd = .ok deq1) :
    evalOnnxGatherPal fp16Full i64 q envFull deq nd = .ok deq1 := by
  unfold evalOnnxGatherPal at hG ⊢
  obtain ⟨hIO, h5⟩ := except_ite_throw_any hG; clear hG; dsimp -zeta only at h5
  obtain ⟨_, hAx, h6⟩ := except_bind_ok h5; clear h5
  obtain ⟨hNe, h7⟩ := except_ite_throw_any h6; clear h6; dsimp -zeta only at h7
  obtain ⟨hNotDup, h8⟩ := except_ite_throw_any h7; clear h7; dsimp -zeta only at h8
  have hOut : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hNDf : ((onnxValEnvLookup envFull nd.outputs[0]!).isSome || (onnxInt64EnvLookup i64 nd.outputs[0]!).isSome ||
      (onnxQuantInitLookup q nd.outputs[0]!).isSome || (onnxDeqWeightLookup deq nd.outputs[0]!).isSome) = false := by
    simp only [Bool.or_eq_false_iff] at hNotDup ⊢; exact ⟨⟨⟨frOut_zero hFrOut hOut, hNotDup.1.1.2⟩, hNotDup.1.2⟩, hNotDup.2⟩
  refine ite_bool_false_eq hIO ?_; dsimp -zeta only
  refine except_bind_eq_ok hAx ?_
  refine ite_bool_false_eq hNe ?_; dsimp -zeta only
  refine ite_bool_false_eq hNDf ?_; dsimp -zeta only
  cases hLut : onnxFp16InitLookup fp16Sub nd.inputs[0]! with | none => rw [hLut] at h8; cases h8 | some lutSpec =>
  rw [hLut] at h8; rw [hFp _ _ hLut]; dsimp -zeta only at h8 ⊢
  exact h8

private theorem evalOnnxSoftmax_lift {opset : Int} {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hR : evalOnnxSoftmax opset envSub nd = .ok envSub') :
    nd.outputs.size = 1 ∧ ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxSoftmax opset envFull nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  unfold evalOnnxSoftmax at hR ⊢
  obtain ⟨hOp, h4⟩ := except_ite_prop_throw_any hR; clear hR; dsimp -zeta only at h4
  obtain ⟨hIO, h5⟩ := except_ite_throw_any h4; clear h4; dsimp -zeta only at h5
  have hOut : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  refine ⟨hOut, ?_⟩
  change LiftEq nd.outputs[0]! envSub envSub' envFull _
  rw [ite_eq_right hOp]; dsimp -zeta only
  refine liftEq_ite_bool_false hIO ?_; dsimp -zeta only
  refine liftEq_bind h5 fun _ h6 => ?_
  refine liftEq_ite_throw h6 fun h7 => ?_; dsimp -zeta only at h7 ⊢
  obtain ⟨_, h8⟩ := except_ite_throw_any h7; clear h7; dsimp -zeta only at h8
  refine liftEq_ite_bool_false (frOut_zero hFrOut hOut) ?_; dsimp -zeta only
  cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => rw [hX] at h8; cases h8 | some x =>
  rw [hX] at h8; rw [hEnv _ _ hX]; dsimp -zeta only at h8 ⊢
  refine liftEq_ite_throw h8 fun h9 => ?_; dsimp -zeta only at h9 ⊢
  refine liftEq_bind h9 fun _ h => ?_
  refine liftEq_bind h fun _ h => ?_
  refine liftEq_bind h fun _ h => ?_
  refine liftEq_bind h fun _ h => ?_
  exact liftEq_map_cons h

private theorem evalOnnxRmsNorm_lift {opset : Int} {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hR : evalOnnxRmsNorm opset envSub nd = .ok envSub') :
    nd.outputs.size = 1 ∧ ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxRmsNorm opset envFull nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  unfold evalOnnxRmsNorm at hR ⊢
  obtain ⟨hOp, h4⟩ := except_ite_prop_throw_any hR; clear hR; dsimp -zeta only at h4
  obtain ⟨hIO, h5⟩ := except_ite_throw_any h4; clear h4; dsimp -zeta only at h5
  have hOut : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  refine ⟨hOut, ?_⟩
  change LiftEq nd.outputs[0]! envSub envSub' envFull _
  rw [ite_eq_right hOp]; dsimp -zeta only
  refine liftEq_ite_bool_false hIO ?_; dsimp -zeta only
  refine liftEq_bind h5 fun _ h6 => ?_
  refine liftEq_ite_throw h6 fun h6b => ?_; dsimp -zeta only at h6b ⊢
  refine liftEq_ite_throw h6b fun h6c => ?_; dsimp -zeta only at h6c ⊢
  refine liftEq_ite_throw h6c fun h7 => ?_; dsimp -zeta only at h7 ⊢
  obtain ⟨_, h8⟩ := except_ite_throw_any h7; clear h7; dsimp -zeta only at h8
  refine liftEq_ite_bool_false (frOut_zero hFrOut hOut) ?_; dsimp -zeta only
  cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => rw [hX] at h8; cases h8 | some x =>
  rw [hX] at h8; rw [hEnv _ _ hX]; dsimp -zeta only at h8 ⊢
  cases hS : onnxValEnvLookup envSub nd.inputs[1]! with | none => rw [hS] at h8; cases h8 | some s =>
  rw [hS] at h8; rw [hEnv _ _ hS]; dsimp -zeta only at h8 ⊢
  refine liftEq_ite_throw h8 fun h9 => ?_; dsimp -zeta only at h9 ⊢
  refine liftEq_ite_throw h9 fun h10 => ?_; dsimp -zeta only at h10 ⊢
  refine liftEq_ite_throw h10 fun h11 => ?_; dsimp -zeta only at h11 ⊢
  refine liftEq_bind h11 fun _ h => ?_
  refine liftEq_bind h fun _ h => ?_
  refine liftEq_bind h fun _ h => ?_
  refine liftEq_bind h fun _ h => ?_
  refine liftEq_bind h fun _ h => ?_
  exact liftEq_map_cons h

private theorem evalOnnxPool_lift (opName : String) (op : Pool.PoolKind)
    {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hR : evalOnnxPool opName op envSub nd = .ok envSub') :
    nd.outputs.size = 1 ∧ ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxPool opName op envFull nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  unfold evalOnnxPool at hR ⊢
  obtain ⟨hIO, h5⟩ := except_ite_throw_any hR; clear hR; dsimp -zeta only at h5
  have hOut : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  refine ⟨hOut, ?_⟩
  change LiftEq nd.outputs[0]! envSub envSub' envFull _
  refine liftEq_ite_bool_false hIO ?_; dsimp -zeta only
  refine liftEq_ite_throw h5 fun h6 => ?_; dsimp -zeta only at h6 ⊢
  obtain ⟨_, h7⟩ := except_ite_throw_any h6; clear h6; dsimp -zeta only at h7
  refine liftEq_ite_bool_false (frOut_zero hFrOut hOut) ?_; dsimp -zeta only
  cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => rw [hX] at h7; cases h7 | some x =>
  rw [hX] at h7; rw [hEnv _ _ hX]; dsimp -zeta only at h7 ⊢
  refine liftEq_bind h7 fun _ h8 => ?_
  refine liftEq_bind h8 fun _ h9 => ?_
  dsimp only at h9 ⊢
  split at h9
  · exact liftEq_pure_cons h9
  · cases h9

private theorem evalOnnxConcat_lift {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hC : evalOnnxConcat envSub nd = .ok envSub') :
    nd.outputs.size = 1 ∧ ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxConcat envFull nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  unfold evalOnnxConcat at hC ⊢
  obtain ⟨hIO, h5⟩ := except_ite_throw_any hC; clear hC; dsimp -zeta only at h5
  have hOut : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  refine ⟨hOut, ?_⟩
  change LiftEq nd.outputs[0]! envSub envSub' envFull _
  refine liftEq_ite_bool_false hIO ?_; dsimp -zeta only
  refine liftEq_bind h5 fun _ h6 => ?_
  refine liftEq_ite_throw h6 fun h7 => ?_; dsimp -zeta only at h7 ⊢
  obtain ⟨_, h8⟩ := except_ite_throw_any h7; clear h7; dsimp -zeta only at h8
  refine liftEq_ite_bool_false (frOut_zero hFrOut hOut) ?_; dsimp -zeta only
  obtain ⟨ts, hLu, h9⟩ := except_bind_ok h8; clear h8
  rw [lookupOnnxInputs_lift hEnv _ hLu]; simp only [except_bind_ok_eq]
  cases ts with
  | nil => cases h9
  | cons t0 restTs =>
    dsimp -zeta only at h9 ⊢
    refine liftEq_ite_throw h9 fun h10 => ?_; dsimp -zeta only at h10 ⊢
    refine liftEq_ite_throw h10 fun h11 => ?_; dsimp only at h11 ⊢
    split at h11
    · exact liftEq_pure_cons h11
    · cases h11

private theorem evalOnnxReshape_lift {opset : Int} {i64 : OnnxInt64InitMap}
    {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hR : evalOnnxReshape opset i64 envSub nd = .ok envSub') :
    nd.outputs.size = 1 ∧ ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxReshape opset i64 envFull nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  unfold evalOnnxReshape at hR ⊢
  obtain ⟨hOp, h4⟩ := except_ite_prop_throw_any hR; clear hR; dsimp -zeta only at h4
  obtain ⟨hIO, h5⟩ := except_ite_throw_any h4; clear h4; dsimp -zeta only at h5
  have hOut : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  refine ⟨hOut, ?_⟩
  change LiftEq nd.outputs[0]! envSub envSub' envFull _
  rw [ite_eq_right hOp]; dsimp -zeta only
  refine liftEq_ite_bool_false hIO ?_; dsimp -zeta only
  refine liftEq_bind h5 fun _ h6 => ?_
  refine liftEq_ite_throw h6 fun h7 => ?_; dsimp -zeta only at h7 ⊢
  obtain ⟨hND, h8⟩ := except_ite_throw_any h7; clear h7; dsimp -zeta only at h8
  have hNDf : ((onnxValEnvLookup envFull nd.outputs[0]!).isSome || (onnxInt64EnvLookup i64 nd.outputs[0]!).isSome) = false := by
    simp only [Bool.or_eq_false_iff] at hND ⊢; exact ⟨frOut_zero hFrOut hOut, hND.2⟩
  refine liftEq_ite_bool_false hNDf ?_; dsimp -zeta only
  cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => rw [hX] at h8; cases h8 | some x =>
  rw [hX] at h8; rw [hEnv _ _ hX]; dsimp -zeta only at h8 ⊢
  cases hS : onnxInt64EnvLookup i64 nd.inputs[1]! with | none => rw [hS] at h8; cases h8 | some sp =>
  rw [hS] at h8; dsimp -zeta only at h8 ⊢
  refine liftEq_ite_throw h8 fun h9 => ?_; dsimp -zeta only at h9 ⊢
  refine liftEq_bind h9 fun _ h10 => ?_
  split at h10
  · exact liftEq_pure_cons h10
  · cases h10

private theorem evalOnnxTranspose_lift {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hR : evalOnnxTranspose envSub nd = .ok envSub') :
    nd.outputs.size = 1 ∧ ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxTranspose envFull nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  unfold evalOnnxTranspose at hR ⊢
  obtain ⟨hIO, h5⟩ := except_ite_throw_any hR; clear hR; dsimp -zeta only at h5
  have hOut : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  refine ⟨hOut, ?_⟩
  change LiftEq nd.outputs[0]! envSub envSub' envFull _
  refine liftEq_ite_bool_false hIO ?_; dsimp -zeta only
  refine liftEq_bind h5 fun _ h6 => ?_
  refine liftEq_ite_throw h6 fun h7 => ?_; dsimp -zeta only at h7 ⊢
  obtain ⟨_, h8⟩ := except_ite_throw_any h7; clear h7; dsimp -zeta only at h8
  refine liftEq_ite_bool_false (frOut_zero hFrOut hOut) ?_; dsimp -zeta only
  cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => rw [hX] at h8; cases h8 | some x =>
  rw [hX] at h8; rw [hEnv _ _ hX]; dsimp -zeta only at h8 ⊢
  refine liftEq_bind h8 fun _ h9 => ?_
  split at h9
  · exact liftEq_pure_cons h9
  · cases h9

private abbrev LiftAddedEq (nd : OnnxNode) (envSub envSub' envFull : OnnxValEnv)
    (rhs : Except String OnnxValEnv) : Prop :=
  ∃ added : OnnxValEnv, envSub' = added ++ envSub ∧
    (∀ p ∈ added, p.1 ∈ nd.outputs.toList) ∧ rhs = .ok (added ++ envFull)

private theorem liftAddedEq_ite_bool_false {nd : OnnxNode} {envSub envSub' envFull : OnnxValEnv}
    {c : Bool} {a b : Except String OnnxValEnv}
    (hc : c = false) (hb : LiftAddedEq nd envSub envSub' envFull b) :
    LiftAddedEq nd envSub envSub' envFull (if c = true then a else b) := by
  rw [hc]; exact hb

private theorem liftAddedEq_bind_ok {α : Type} {nd : OnnxNode} {envSub envSub' envFull : OnnxValEnv}
    {m : Except String α} {a : α} {k : α → Except String OnnxValEnv}
    (hm : m = .ok a) (hk : LiftAddedEq nd envSub envSub' envFull (k a)) :
    LiftAddedEq nd envSub envSub' envFull (m >>= k) := by
  rw [hm]; exact hk

private theorem evalOnnxSplit_lift {opset : Int} {i64 : OnnxInt64InitMap}
    {q : OnnxQuantInitMap} {deq : OnnxDeqWeightMap} {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hSp : evalOnnxSplit opset i64 q deq envSub nd = .ok envSub') :
    ∃ added : OnnxValEnv,
      envSub' = added ++ envSub ∧
      (∀ p ∈ added, p.1 ∈ nd.outputs.toList) ∧
      evalOnnxSplit opset i64 q deq envFull nd = .ok (added ++ envFull) := by
  change LiftAddedEq nd envSub envSub' envFull (evalOnnxSplit opset i64 q deq envFull nd)
  unfold evalOnnxSplit at hSp ⊢
  obtain ⟨hOp13, h5⟩ := except_ite_prop_throw_any hSp; clear hSp; dsimp -zeta only at h5
  obtain ⟨hInSz, h6⟩ := except_ite_throw_any h5; clear h5; dsimp -zeta only at h6
  obtain ⟨hOutNe, h7⟩ := except_ite_throw_any h6; clear h6; dsimp -zeta only at h7
  obtain ⟨attrs, hAt, h8⟩ := except_bind_ok h7; clear h7
  obtain ⟨_, hSpFr, h8b⟩ := except_bind_ok h8; clear h8
  replace h8b := have_elim h8b
  rw [ite_eq_right hOp13]; dsimp -zeta only
  refine liftAddedEq_ite_bool_false hInSz ?_; dsimp -zeta only
  refine liftAddedEq_ite_bool_false hOutNe ?_; dsimp -zeta only
  refine liftAddedEq_bind_ok hAt ?_
  refine liftAddedEq_bind_ok (checkSplitOutputsFresh_lift [] nd.outputs.toList hFrOut hSpFr) ?_
  cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => rw [hX] at h8b; cases h8b | some x =>
  rw [hX] at h8b; dsimp -zeta only at h8b
  change LiftAddedEq nd envSub envSub' envFull (match onnxValEnvLookup envFull nd.inputs[0]! with | some _ => _ | _ => _)
  rw [hEnv _ _ hX]; dsimp -zeta only
  obtain ⟨hRk, h9⟩ := except_ite_throw_any h8b; clear h8b; dsimp -zeta only at h9
  refine liftAddedEq_ite_bool_false hRk ?_; dsimp -zeta only
  obtain ⟨hAx, h10⟩ := except_ite_throw_any (have_elim (have_elim h9)); clear h9; dsimp -zeta only at h10
  refine liftAddedEq_ite_bool_false hAx ?_; dsimp -zeta only
  obtain ⟨hB4, h10b⟩ := except_ite_throw_any (have_elim (have_elim h10)); clear h10; dsimp -zeta only at h10b
  refine liftAddedEq_ite_bool_false hB4 ?_; dsimp -zeta only
  extract_lets -underBinder +onlyGivenNames jpS1 at h10b
  extract_lets -underBinder +onlyGivenNames jpS2
  have hTail : ∀ (sv? : Option (Array Int)), jpS1 sv? = .ok envSub' →
      LiftAddedEq nd envSub envSub' envFull (jpS2 sv?) := by
    intro sv? hS
    dsimp -zeta only [jpS1] at hS; dsimp -zeta only [jpS2]; clear jpS1 jpS2 h10b
    obtain ⟨szs, hSzs, h12⟩ := except_bind_ok (have_elim hS)
    obtain ⟨added, hAddEq, hMem, hFullAux⟩ := evalOnnxSplitOutputsAux_lift x _ 0 envSub envFull nd.outputs.toList szs h12
    exact ⟨added, hAddEq, hMem, except_bind_eq_ok hSzs hFullAux⟩
  clear_value jpS1 jpS2
  by_cases hHas : (nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty) = true
  · rw [ite_eq_left hHas] at h10b ⊢
    replace h10b := have_elim h10b
    change LiftAddedEq nd envSub envSub' envFull (match onnxInt64EnvLookup i64 nd.inputs[1]! with | some _ => _ | _ => _)
    cases hSpI : onnxInt64EnvLookup i64 nd.inputs[1]! with
    | none => rw [hSpI] at h10b; cases h10b
    | some spSp =>
      rw [hSpI] at h10b; dsimp -zeta only at h10b ⊢
      obtain ⟨hSp1D, h10c⟩ := except_ite_throw_any h10b; dsimp -zeta only at h10c
      refine liftAddedEq_ite_bool_false hSp1D ?_; dsimp -zeta only
      exact hTail (some spSp.values) (except_bind_pure_ok h10c)
  · have hNo := Bool.eq_false_iff.mpr hHas
    rw [hNo] at h10b ⊢
    exact hTail none (except_bind_pure_ok h10b)

private theorem evalOnnxUnsqueeze_lift {opset : Int} {i64 : OnnxInt64InitMap}
    {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hU : evalOnnxUnsqueeze opset i64 envSub nd = .ok envSub') :
    nd.outputs.size = 1 ∧ ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxUnsqueeze opset i64 envFull nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  unfold evalOnnxUnsqueeze at hU ⊢
  obtain ⟨hOp, h4⟩ := except_ite_prop_throw_any hU; clear hU; dsimp -zeta only at h4
  obtain ⟨hIO, h5⟩ := except_ite_throw_any h4; clear h4; dsimp -zeta only at h5
  have hOut : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  refine ⟨hOut, ?_⟩
  change LiftEq nd.outputs[0]! envSub envSub' envFull _
  rw [ite_eq_right hOp]; dsimp -zeta only
  refine liftEq_ite_bool_false hIO ?_; dsimp -zeta only
  refine liftEq_ite_throw h5 fun h6 => ?_; dsimp -zeta only at h6 ⊢
  refine liftEq_ite_throw h6 fun h7 => ?_; dsimp -zeta only at h7 ⊢
  obtain ⟨hND, h8⟩ := except_ite_throw_any h7; clear h7; dsimp -zeta only at h8
  have hNDf : ((onnxValEnvLookup envFull nd.outputs[0]!).isSome || (onnxInt64EnvLookup i64 nd.outputs[0]!).isSome) = false := by
    simp only [Bool.or_eq_false_iff] at hND ⊢; exact ⟨frOut_zero hFrOut hOut, hND.2⟩
  refine liftEq_ite_bool_false hNDf ?_; dsimp -zeta only
  cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => rw [hX] at h8; cases h8 | some x =>
  rw [hX] at h8; rw [hEnv _ _ hX]; dsimp -zeta only at h8 ⊢
  cases hAx : onnxInt64EnvLookup i64 nd.inputs[1]! with | none => rw [hAx] at h8; cases h8 | some axSp =>
  rw [hAx] at h8; dsimp -zeta only at h8 ⊢
  refine liftEq_ite_throw h8 fun h9 => ?_; dsimp -zeta only at h9 ⊢
  refine liftEq_bind h9 fun _ h10 => ?_
  split at h10
  · exact liftEq_pure_cons h10
  · cases h10

private theorem evalOnnxSqueeze_lift {opset : Int} {i64 : OnnxInt64InitMap}
    {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hSq : evalOnnxSqueeze opset i64 envSub nd = .ok envSub') :
    nd.outputs.size = 1 ∧ ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxSqueeze opset i64 envFull nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  unfold evalOnnxSqueeze at hSq ⊢
  obtain ⟨hOp, h4⟩ := except_ite_prop_throw_any hSq; clear hSq; dsimp -zeta only at h4
  obtain ⟨hIO, h5⟩ := except_ite_throw_any h4; clear h4; dsimp -zeta only at h5
  have hOut : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  refine ⟨hOut, ?_⟩
  change LiftEq nd.outputs[0]! envSub envSub' envFull _
  rw [ite_eq_right hOp]; dsimp -zeta only
  refine liftEq_ite_bool_false hIO ?_; dsimp -zeta only
  refine liftEq_ite_throw h5 fun h6 => ?_; dsimp -zeta only at h6 ⊢
  refine liftEq_ite_throw h6 fun h7 => ?_; dsimp -zeta only at h7 ⊢
  obtain ⟨hND, h8⟩ := except_ite_throw_any h7; clear h7; dsimp -zeta only at h8
  have hNDf : ((onnxValEnvLookup envFull nd.outputs[0]!).isSome || (onnxInt64EnvLookup i64 nd.outputs[0]!).isSome) = false := by
    simp only [Bool.or_eq_false_iff] at hND ⊢; exact ⟨frOut_zero hFrOut hOut, hND.2⟩
  refine liftEq_ite_bool_false hNDf ?_; dsimp -zeta only
  cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => rw [hX] at h8; cases h8 | some x =>
  rw [hX] at h8; rw [hEnv _ _ hX]; dsimp -zeta only at h8 ⊢
  extract_lets -underBinder +onlyGivenNames jpA1 at h8
  extract_lets -underBinder +onlyGivenNames jpA2
  have hTailA : ∀ axes?, jpA1 axes? = .ok envSub' → LiftEq nd.outputs[0]! envSub envSub' envFull (jpA2 axes?) := by
    intro axes? hA
    dsimp -zeta only [jpA1] at hA; dsimp -zeta only [jpA2]; clear jpA1 jpA2 h8
    refine liftEq_bind hA fun _ h11 => ?_
    split at h11
    · exact liftEq_pure_cons h11
    · cases h11
  clear_value jpA1 jpA2
  refine liftEq_ite_branch h8 (fun hHas => ?_) (fun hNo => hTailA none (except_bind_pure_ok hNo))
  replace hHas := have_elim hHas
  change LiftEq _ _ _ _ (match onnxInt64EnvLookup i64 nd.inputs[1]! with | some _ => _ | _ => _)
  cases hAx : onnxInt64EnvLookup i64 nd.inputs[1]! with | none => rw [hAx] at hHas; cases hHas | some axSp =>
  rw [hAx] at hHas; dsimp -zeta only at hHas ⊢
  refine liftEq_ite_throw hHas fun h9b => ?_; dsimp -zeta only at h9b ⊢
  exact hTailA (some axSp.values) (except_bind_pure_ok h9b)

private theorem evalOnnxConv_dispatch_lift
    {fp16Sub fp16Full : List OnnxInitSpec} {i64 i64' : OnnxInt64InitMap}
    {deq deq' : OnnxDeqWeightMap} {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hFp : ∀ nm sp, onnxFp16InitLookup fp16Sub nm = some sp → onnxFp16InitLookup fp16Full nm = some sp)
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (h4 : (let is3D :=
             if nd.inputs.size >= 1 then
               match onnxValEnvLookup envSub nd.inputs[0]! with | some x => x.shape.length == 3 | none => false
             else false
           if is3D then
             if nd.inputs.size >= 2 && (onnxDeqWeightLookup deq nd.inputs[1]!).isSome then
               evalOnnxConvQuant1D fp16Sub envSub deq nd >>= fun env' => pure (env', i64, deq)
             else evalOnnxConv1D fp16Sub envSub nd >>= fun env' => pure (env', i64, deq)
           else if nd.inputs.size >= 2 && (onnxDeqWeightLookup deq nd.inputs[1]!).isSome then
             evalOnnxConvQuant fp16Sub envSub deq nd >>= fun env' => pure (env', i64, deq)
           else evalOnnxConv2D envSub nd >>= fun env' => pure (env', i64, deq)) = .ok (envSub', i64', deq')) :
    ∃ added : OnnxValEnv,
      envSub' = added ++ envSub ∧
      (∀ p ∈ added, p.1 ∈ nd.outputs.toList) ∧
      (let is3D :=
         if nd.inputs.size >= 1 then
           match onnxValEnvLookup envFull nd.inputs[0]! with | some x => x.shape.length == 3 | none => false
         else false
       if is3D then
         if nd.inputs.size >= 2 && (onnxDeqWeightLookup deq nd.inputs[1]!).isSome then
           evalOnnxConvQuant1D fp16Full envFull deq nd >>= fun env' => pure (env', i64, deq)
         else evalOnnxConv1D fp16Full envFull nd >>= fun env' => pure (env', i64, deq)
       else if nd.inputs.size >= 2 && (onnxDeqWeightLookup deq nd.inputs[1]!).isSome then
         evalOnnxConvQuant fp16Full envFull deq nd >>= fun env' => pure (env', i64, deq)
       else evalOnnxConv2D envFull nd >>= fun env' => pure (env', i64, deq)) = .ok (added ++ envFull, i64', deq') := by
  have hC3 : (if nd.inputs.size ≥ 1 then match onnxValEnvLookup envFull nd.inputs[0]! with | some x => x.shape.length == 3 | none => false else false) = true →
      (if (decide (nd.inputs.size ≥ 2) && (onnxDeqWeightLookup deq nd.inputs[1]!).isSome) = true then
        evalOnnxConvQuant1D fp16Sub envSub deq nd >>= fun env' => pure (env', i64, deq)
       else evalOnnxConv1D fp16Sub envSub nd >>= fun env' => pure (env', i64, deq)) = .ok (envSub', i64', deq') →
      ∃ added, envSub' = added ++ envSub ∧ (∀ p ∈ added, p.1 ∈ nd.outputs.toList) ∧
      (if (if nd.inputs.size ≥ 1 then match onnxValEnvLookup envFull nd.inputs[0]! with | some x => x.shape.length == 3 | none => false else false) = true then
        if (decide (nd.inputs.size ≥ 2) && (onnxDeqWeightLookup deq nd.inputs[1]!).isSome) = true then
          evalOnnxConvQuant1D fp16Full envFull deq nd >>= fun env' => pure (env', i64, deq)
        else evalOnnxConv1D fp16Full envFull nd >>= fun env' => pure (env', i64, deq)
       else if (decide (nd.inputs.size ≥ 2) && (onnxDeqWeightLookup deq nd.inputs[1]!).isSome) = true then
         evalOnnxConvQuant fp16Full envFull deq nd >>= fun env' => pure (env', i64, deq)
       else evalOnnxConv2D envFull nd >>= fun env' => pure (env', i64, deq)) = .ok (added ++ envFull, i64', deq') := by
    intro hEq3F hSub
    rw [hEq3F]
    cases hDW : (decide (nd.inputs.size ≥ 2) && (onnxDeqWeightLookup deq nd.inputs[1]!).isSome) with
    | true =>
      rw [hDW] at hSub
      exact node_lift_single hSub (fun _ hC => by
        unfold evalOnnxConvQuant1D at hC
        have hIO := (except_ite_throw_any hC).1
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2)
        (fun _ hC => evalOnnxConvQuant1D_lift hFp hEnv hFrOut hC)
    | false =>
      rw [hDW] at hSub
      exact node_lift_single hSub (fun _ hC => by
        unfold evalOnnxConv1D at hC
        have hIO := (except_ite_throw_any hC).1
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2)
        (fun _ hC => evalOnnxConv1D_lift hFp hEnv hFrOut hC)
  have hC2 : (if nd.inputs.size ≥ 1 then match onnxValEnvLookup envSub nd.inputs[0]! with | some x => x.shape.length == 3 | none => false else false) = false →
      (if (decide (nd.inputs.size ≥ 2) && (onnxDeqWeightLookup deq nd.inputs[1]!).isSome) = true then
        evalOnnxConvQuant fp16Sub envSub deq nd >>= fun env' => pure (env', i64, deq)
       else evalOnnxConv2D envSub nd >>= fun env' => pure (env', i64, deq)) = .ok (envSub', i64', deq') →
      ∃ added, envSub' = added ++ envSub ∧ (∀ p ∈ added, p.1 ∈ nd.outputs.toList) ∧
      (if (if nd.inputs.size ≥ 1 then match onnxValEnvLookup envFull nd.inputs[0]! with | some x => x.shape.length == 3 | none => false else false) = true then
        if (decide (nd.inputs.size ≥ 2) && (onnxDeqWeightLookup deq nd.inputs[1]!).isSome) = true then
          evalOnnxConvQuant1D fp16Full envFull deq nd >>= fun env' => pure (env', i64, deq)
        else evalOnnxConv1D fp16Full envFull nd >>= fun env' => pure (env', i64, deq)
       else if (decide (nd.inputs.size ≥ 2) && (onnxDeqWeightLookup deq nd.inputs[1]!).isSome) = true then
         evalOnnxConvQuant fp16Full envFull deq nd >>= fun env' => pure (env', i64, deq)
       else evalOnnxConv2D envFull nd >>= fun env' => pure (env', i64, deq)) = .ok (added ++ envFull, i64', deq') := by
    intro hIs3D hSub
    cases hDW : (decide (nd.inputs.size ≥ 2) && (onnxDeqWeightLookup deq nd.inputs[1]!).isSome) with
    | true =>
      rw [hDW] at hSub
      obtain ⟨e1, hC, hP⟩ := except_bind_ok hSub
      rcases Prod.mk.inj (except_pure_ok hP) with ⟨rfl, rfl, rfl⟩
      have hOut : nd.outputs.size = 1 := by
        have hU := hC; unfold evalOnnxConvQuant at hU
        have hIO := (except_ite_throw_any hU).1
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
      have hIn1 : nd.inputs.size ≥ 1 := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hDW; omega
      have ⟨x0, hX0⟩ : ∃ x0, onnxValEnvLookup envSub nd.inputs[0]! = some x0 := by
        have hU := hC; unfold evalOnnxConvQuant at hU
        have h5 := (except_ite_throw_any hU).2; dsimp -zeta only at h5
        have h6 := (except_ite_throw_any h5).2; dsimp -zeta only at h6
        have h7 := (except_ite_throw_any h6).2; dsimp -zeta only at h7
        cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => rw [hX] at h7; cases h7 | some x0 => exact ⟨x0, rfl⟩
      have hEq3F : (if nd.inputs.size ≥ 1 then match onnxValEnvLookup envFull nd.inputs[0]! with | some x => x.shape.length == 3 | none => false else false) = false := by
        simp only [hIn1, ↓reduceIte, hEnv _ _ hX0]; simpa [hIn1, hX0] using hIs3D
      obtain ⟨y, rfl, hF⟩ := evalOnnxConvQuant_lift hFp hEnv hFrOut hC
      exact ⟨[(nd.outputs[0]!, y)], rfl, mem_outputs_singleton hOut y, by rw [hEq3F]; simp only [↓reduceIte, hF, except_bind_ok_eq]; rfl⟩
    | false =>
      rw [hDW] at hSub
      obtain ⟨e1, hC, hP⟩ := except_bind_ok hSub
      rcases Prod.mk.inj (except_pure_ok hP) with ⟨rfl, rfl, rfl⟩
      have hOut : nd.outputs.size = 1 := by
        have hU := hC; unfold evalOnnxConv2D at hU
        have hIO := (except_ite_throw_any hU).1
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
      have ⟨hIn1, x0, hX0⟩ : nd.inputs.size ≥ 1 ∧ ∃ x0, onnxValEnvLookup envSub nd.inputs[0]! = some x0 := by
        have hU := hC; unfold evalOnnxConv2D at hU
        obtain ⟨hIO, h5⟩ := except_ite_throw_any hU; dsimp -zeta only at h5
        have h6 := (except_ite_throw_any h5).2; dsimp -zeta only at h6
        have h7 := (except_ite_throw_any h6).2; dsimp -zeta only at h7
        have hIn1 : nd.inputs.size ≥ 1 := by
          simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hIO; omega
        cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => rw [hX] at h7; cases h7 | some x0 => exact ⟨hIn1, x0, rfl⟩
      have hEq3F : (if nd.inputs.size ≥ 1 then match onnxValEnvLookup envFull nd.inputs[0]! with | some x => x.shape.length == 3 | none => false else false) = false := by
        simp only [hIn1, ↓reduceIte, hEnv _ _ hX0]; simpa [hIn1, hX0] using hIs3D
      obtain ⟨y, rfl, hF⟩ := evalOnnxConv2D_lift hEnv hFrOut hC
      exact ⟨[(nd.outputs[0]!, y)], rfl, mem_outputs_singleton hOut y, by rw [hEq3F]; simp only [hF, except_bind_ok_eq]; rfl⟩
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

private abbrev NodeLiftEq (nd : OnnxNode) (envSub envSub' envFull : OnnxValEnv)
    (i64' : OnnxInt64InitMap) (deq' : OnnxDeqWeightMap)
    (rhs : Except String (OnnxValEnv × OnnxInt64InitMap × OnnxDeqWeightMap)) : Prop :=
  ∃ added : OnnxValEnv,
    envSub' = added ++ envSub ∧
    (∀ p ∈ added, p.1 ∈ nd.outputs.toList) ∧
    rhs = .ok (added ++ envFull, i64', deq')

private theorem nodeLiftEq_ite_bool_false {nd : OnnxNode} {envSub envSub' envFull : OnnxValEnv}
    {i64' : OnnxInt64InitMap} {deq' : OnnxDeqWeightMap}
    {c : Bool} {a b : Except String (OnnxValEnv × OnnxInt64InitMap × OnnxDeqWeightMap)}
    (hc : c = false) (hb : NodeLiftEq nd envSub envSub' envFull i64' deq' b) :
    NodeLiftEq nd envSub envSub' envFull i64' deq' (if c = true then a else b) := by
  rw [hc]; exact hb

private theorem nodeLiftEq_bind_ok {α : Type} {nd : OnnxNode} {envSub envSub' envFull : OnnxValEnv}
    {i64' : OnnxInt64InitMap} {deq' : OnnxDeqWeightMap}
    {m : Except String α} {a : α} {k : α → Except String (OnnxValEnv × OnnxInt64InitMap × OnnxDeqWeightMap)}
    (hm : m = .ok a) (hk : NodeLiftEq nd envSub envSub' envFull i64' deq' (k a)) :
    NodeLiftEq nd envSub envSub' envFull i64' deq' (m >>= k) := by
  rw [hm]; exact hk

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
  change NodeLiftEq nd envSub envSub' envFull i64' deq' (evalOnnxNode opset fp16Full q i64 deq envFull nd)
  unfold evalOnnxNode at hOk ⊢
  obtain ⟨hDom, h1⟩ := except_ite_throw_any hOk; clear hOk; dsimp -zeta only at h1
  obtain ⟨_, hDI64, h2⟩ := except_bind_ok h1; clear h1
  obtain ⟨_, hDQ, h3⟩ := except_bind_ok h2; clear h2
  obtain ⟨_, hDDeq, h4⟩ := except_bind_ok h3; clear h3
  refine nodeLiftEq_ite_bool_false hDom ?_; dsimp -zeta only
  refine nodeLiftEq_bind_ok hDI64 ?_
  refine nodeLiftEq_bind_ok hDQ ?_
  refine nodeLiftEq_bind_ok hDDeq ?_
  generalize nd.opType = opStr at h4 ⊢
  split at h4
  -- Relu
  · obtain ⟨hIO, h5⟩ := except_ite_throw_any h4; clear h4; dsimp -zeta only at h5
    obtain ⟨hAt, h6⟩ := except_ite_throw_any h5; clear h5; dsimp -zeta only at h6
    obtain ⟨hNe, h7⟩ := except_ite_throw_any h6; clear h6; dsimp -zeta only at h7
    obtain ⟨_, h8⟩ := except_ite_throw_any h7; clear h7; dsimp -zeta only at h8
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => rw [hX] at h8; cases h8 | some x =>
    rw [hX] at h8; dsimp -zeta only at h8
    rcases Prod.mk.inj (except_pure_ok h8) with ⟨rfl, rfl, rfl⟩
    refine ⟨[(nd.outputs[0]!, _)], rfl, mem_outputs_singleton hOut _, ?_⟩
    refine ite_bool_false_eq hIO ?_; dsimp -zeta only
    refine ite_bool_false_eq hAt ?_; dsimp -zeta only
    refine ite_bool_false_eq hNe ?_; dsimp -zeta only
    refine ite_bool_false_eq (frOut_zero hFrOut hOut) ?_; dsimp -zeta only
    rw [hEnv _ _ hX]; rfl
  -- Clip
  · obtain ⟨hIO, h5⟩ := except_ite_throw_any h4; clear h4; dsimp -zeta only at h5
    obtain ⟨hAt, h6⟩ := except_ite_throw_any h5; clear h5; dsimp -zeta only at h6
    obtain ⟨hNe, h7⟩ := except_ite_throw_any h6; clear h6; dsimp -zeta only at h7
    obtain ⟨_, h8⟩ := except_ite_throw_any h7; clear h7; dsimp -zeta only at h8
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => rw [hX] at h8; cases h8 | some x =>
    rw [hX] at h8; dsimp -zeta only at h8
    cases hMn : onnxValEnvLookup envSub nd.inputs[1]! with | none => rw [hMn] at h8; cases h8 | some mn =>
    rw [hMn] at h8; dsimp -zeta only at h8
    cases hMx : onnxValEnvLookup envSub nd.inputs[2]! with | none => rw [hMx] at h8; cases h8 | some mx =>
    rw [hMx] at h8; dsimp -zeta only at h8
    split at h8
    · rename_i hMnSh hMxSh
      obtain ⟨⟨spec, lo, hi⟩, hRes, hP⟩ := except_bind_ok (have_elim (have_elim h8))
      rcases Prod.mk.inj (except_pure_ok hP) with ⟨rfl, rfl, rfl⟩
      refine ⟨[(nd.outputs[0]!, _)], rfl, mem_outputs_singleton hOut _, ?_⟩
      refine ite_bool_false_eq hIO ?_; dsimp -zeta only
      refine ite_bool_false_eq hAt ?_; dsimp -zeta only
      refine ite_bool_false_eq hNe ?_; dsimp -zeta only
      refine ite_bool_false_eq (frOut_zero hFrOut hOut) ?_; dsimp -zeta only
      rw [hEnv _ _ hX, hEnv _ _ hMn, hEnv _ _ hMx]; dsimp only
      split
      · rw [hRes]; rfl
      · exfalso; simp_all
    · cases h8
  -- Sub / Add / Mul / Div
  · exact node_lift_single h4 (fun _ hB => by
      unfold evalOnnxPeBinary at hB; have hIO := (except_ite_throw_any hB).1
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2)
      (fun _ hB => evalOnnxPeBinary_lift hEnv hFrOut hB)
  · exact node_lift_single h4 (fun _ hB => by
      unfold evalOnnxPeBinary at hB; have hIO := (except_ite_throw_any hB).1
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2)
      (fun _ hB => evalOnnxPeBinary_lift hEnv hFrOut hB)
  · exact node_lift_single h4 (fun _ hB => by
      unfold evalOnnxPeBinary at hB; have hIO := (except_ite_throw_any hB).1
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2)
      (fun _ hB => evalOnnxPeBinary_lift hEnv hFrOut hB)
  · exact node_lift_single h4 (fun _ hB => by
      unfold evalOnnxPeBinary at hB; have hIO := (except_ite_throw_any hB).1
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2)
      (fun _ hB => evalOnnxPeBinary_lift hEnv hFrOut hB)
  -- Sigmoid / Tanh / HardSigmoid / HardSwish / Gelu / Reciprocal / Sqrt / Neg
  · exact node_lift_single h4 (fun _ h => (evalOnnxSigmoid_lift hEnv hFrOut h).1) (fun _ h => (evalOnnxSigmoid_lift hEnv hFrOut h).2)
  · exact node_lift_single h4 (fun _ h => (evalOnnxTanh_lift hEnv hFrOut h).1) (fun _ h => (evalOnnxTanh_lift hEnv hFrOut h).2)
  · exact node_lift_single h4 (fun _ h => (evalOnnxHardSigmoid_lift hEnv hFrOut h).1) (fun _ h => (evalOnnxHardSigmoid_lift hEnv hFrOut h).2)
  · exact node_lift_single h4 (fun _ h => (evalOnnxHardSwish_lift hEnv hFrOut h).1) (fun _ h => (evalOnnxHardSwish_lift hEnv hFrOut h).2)
  · exact node_lift_single h4 (fun _ h => (evalOnnxGelu_lift hEnv hFrOut h).1) (fun _ h => (evalOnnxGelu_lift hEnv hFrOut h).2)
  · exact node_lift_single h4 (fun _ h => (evalOnnxReciprocal_lift hEnv hFrOut h).1) (fun _ h => (evalOnnxReciprocal_lift hEnv hFrOut h).2)
  · exact node_lift_single h4 (fun _ h => (evalOnnxSqrt_lift hEnv hFrOut h).1) (fun _ h => (evalOnnxSqrt_lift hEnv hFrOut h).2)
  · exact node_lift_single h4 (fun _ h => (evalOnnxNeg_lift hEnv hFrOut h).1) (fun _ h => (evalOnnxNeg_lift hEnv hFrOut h).2)
  -- DequantizeLinear / Cast / Gather
  · obtain ⟨deq1, hDq, hP⟩ := except_bind_ok h4
    rcases Prod.mk.inj (except_pure_ok hP) with ⟨rfl, rfl, rfl⟩
    exact ⟨[], rfl, (fun _ hm => by cases hm), by rw [evalOnnxDequantizeLinear_lift hFp hFrOut hDq]; rfl⟩
  · obtain ⟨i64_1, hCast, hP⟩ := except_bind_ok h4
    rcases Prod.mk.inj (except_pure_ok hP) with ⟨rfl, rfl, rfl⟩
    exact ⟨[], rfl, (fun _ hm => by cases hm), by rw [evalOnnxCastQuantToInt64_lift hFrOut hCast]; rfl⟩
  · obtain ⟨deq1, hG, hP⟩ := except_bind_ok h4
    rcases Prod.mk.inj (except_pure_ok hP) with ⟨rfl, rfl, rfl⟩
    exact ⟨[], rfl, (fun _ hm => by cases hm), by rw [evalOnnxGatherPal_lift hFp hFrOut hG]; rfl⟩
  -- Conv
  · exact evalOnnxConv_dispatch_lift hFp hEnv hFrOut h4
  -- Gemm
  · cases hDW : (decide (nd.inputs.size ≥ 2) && (onnxDeqWeightLookup deq nd.inputs[1]!).isSome) with
    | true =>
      rw [hDW] at h4
      exact node_lift_single h4 (fun _ hG => by
        unfold evalOnnxGemmQuant at hG; have hIO := (except_ite_throw_any hG).1
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2)
        (fun _ hG => evalOnnxGemmQuant_lift hFp hEnv hFrOut hG)
    | false =>
      rw [hDW] at h4
      exact node_lift_single h4 (fun _ hG => by
        unfold evalOnnxGemm at hG; have hIO := (except_ite_throw_any hG).1
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2)
        (fun _ hG => evalOnnxGemm_lift hEnv hFrOut hG)
  -- GlobalAveragePool
  · obtain ⟨hIO, h5⟩ := except_ite_throw_any h4; clear h4; dsimp -zeta only at h5
    obtain ⟨hAt, h6⟩ := except_ite_throw_any h5; clear h5; dsimp -zeta only at h6
    obtain ⟨hNe, h7⟩ := except_ite_throw_any h6; clear h6; dsimp -zeta only at h7
    obtain ⟨_, h8⟩ := except_ite_throw_any h7; clear h7; dsimp -zeta only at h8
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => rw [hX] at h8; cases h8 | some x =>
    rw [hX] at h8; dsimp -zeta only at h8
    split at h8
    · rename_i hXSh
      obtain ⟨hRng, h9⟩ := except_ite_throw_any h8; clear h8; dsimp only at h9
      split at h9
      · rename_i y hEv
        rcases Prod.mk.inj (except_pure_ok h9) with ⟨rfl, rfl, rfl⟩
        refine ⟨[(nd.outputs[0]!, y)], rfl, mem_outputs_singleton hOut y, ?_⟩
        refine ite_bool_false_eq hIO ?_; dsimp -zeta only
        refine ite_bool_false_eq hAt ?_; dsimp -zeta only
        refine ite_bool_false_eq hNe ?_; dsimp -zeta only
        refine ite_bool_false_eq (frOut_zero hFrOut hOut) ?_; dsimp -zeta only
        rw [hEnv _ _ hX]; simp [hXSh, hRng, hEv]; rfl
      · cases h9
    · cases h8
  -- ReduceMean / Softmax / LayerNormalization / RMSNormalization / GroupNormalization / BatchNormalization
  · exact node_lift_single h4 (fun _ hR => (evalOnnxReduceMean_out hR).1) (fun _ hR => evalOnnxReduceMean_lift hEnv hFrOut hR)
  · exact node_lift_single h4 (fun _ h => (evalOnnxSoftmax_lift hEnv hFrOut h).1) (fun _ h => (evalOnnxSoftmax_lift hEnv hFrOut h).2)
  · exact node_lift_single h4 (fun _ hR => by
      unfold evalOnnxLayerNorm at hR; have h5 := (except_ite_prop_throw_any hR).2; dsimp -zeta only at h5
      have hIO := (except_ite_throw_any h5).1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2)
      (fun _ hR => evalOnnxLayerNorm_lift hEnv hFrOut hR)
  · exact node_lift_single h4 (fun _ h => (evalOnnxRmsNorm_lift hEnv hFrOut h).1) (fun _ h => (evalOnnxRmsNorm_lift hEnv hFrOut h).2)
  · exact node_lift_single h4 (fun _ hR => (evalOnnxGroupNorm_out hR).1) (fun _ hR => evalOnnxGroupNorm_lift hFp hEnv hFrOut hR)
  · exact node_lift_single h4 (fun _ hR => (evalOnnxBatchNorm_out hR).1) (fun _ hR => evalOnnxBatchNorm_lift hFp hEnv hFrOut hR)
  -- MaxPool / AveragePool
  · exact node_lift_single h4 (fun _ h => (evalOnnxPool_lift "MaxPool" .max hEnv hFrOut h).1) (fun _ h => (evalOnnxPool_lift "MaxPool" .max hEnv hFrOut h).2)
  · exact node_lift_single h4 (fun _ h => (evalOnnxPool_lift "AveragePool" .avg hEnv hFrOut h).1) (fun _ h => (evalOnnxPool_lift "AveragePool" .avg hEnv hFrOut h).2)
  -- Flatten
  · obtain ⟨hIO, h5⟩ := except_ite_throw_any h4; clear h4; dsimp -zeta only at h5
    obtain ⟨ax, hAt, h6⟩ := except_bind_ok h5; clear h5
    obtain ⟨hNe, h7⟩ := except_ite_throw_any h6; clear h6; dsimp -zeta only at h7
    obtain ⟨_, h8⟩ := except_ite_throw_any h7; clear h7; dsimp -zeta only at h8
    have hOut : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => rw [hX] at h8; cases h8 | some x =>
    rw [hX] at h8; dsimp -zeta only at h8
    split at h8
    · rename_i hXSh
      obtain ⟨hC, h9⟩ := except_ite_throw_any h8; clear h8; dsimp -zeta only at h9
      obtain ⟨hAx, h10⟩ := except_ite_throw_any (have_elim h9); clear h9; dsimp -zeta only at h10
      split at h10
      · rename_i y hEv
        rcases Prod.mk.inj (except_pure_ok h10) with ⟨rfl, rfl, rfl⟩
        refine ⟨[(nd.outputs[0]!, y)], rfl, mem_outputs_singleton hOut y, ?_⟩
        refine ite_bool_false_eq hIO ?_; dsimp -zeta only
        refine except_bind_eq_ok hAt ?_
        refine ite_bool_false_eq hNe ?_; dsimp -zeta only
        refine ite_bool_false_eq (frOut_zero hFrOut hOut) ?_; dsimp -zeta only
        rw [hEnv _ _ hX]; simp [hXSh, hC, hAx, hEv]; rfl
      · cases h10
    · cases h8
  -- Concat / Reshape / Transpose / Slice
  · exact node_lift_single h4 (fun _ h => (evalOnnxConcat_lift hEnv hFrOut h).1) (fun _ h => (evalOnnxConcat_lift hEnv hFrOut h).2)
  · exact node_lift_single h4 (fun _ h => (evalOnnxReshape_lift hEnv hFrOut h).1) (fun _ h => (evalOnnxReshape_lift hEnv hFrOut h).2)
  · exact node_lift_single h4 (fun _ h => (evalOnnxTranspose_lift hEnv hFrOut h).1) (fun _ h => (evalOnnxTranspose_lift hEnv hFrOut h).2)
  · exact node_lift_single h4 (fun _ hSl => by
      unfold evalOnnxSlice at hSl; have h5 := (except_ite_prop_throw_any hSl).2; dsimp -zeta only at h5
      have hIO := (except_ite_throw_any h5).1; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2)
      (fun _ hSl => evalOnnxSlice_lift hEnv hFrOut hSl)
  -- Split
  · obtain ⟨env1, hSp, hP⟩ := except_bind_ok h4
    rcases Prod.mk.inj (except_pure_ok hP) with ⟨rfl, rfl, rfl⟩
    obtain ⟨added, rfl, hMem, hFull⟩ := evalOnnxSplit_lift hEnv hFrOut hSp
    exact ⟨added, rfl, hMem, by rw [hFull]; rfl⟩
  -- Unsqueeze / Squeeze / Pad / MatMul
  · exact node_lift_single h4 (fun _ h => (evalOnnxUnsqueeze_lift hEnv hFrOut h).1) (fun _ h => (evalOnnxUnsqueeze_lift hEnv hFrOut h).2)
  · exact node_lift_single h4 (fun _ h => (evalOnnxSqueeze_lift hEnv hFrOut h).1) (fun _ h => (evalOnnxSqueeze_lift hEnv hFrOut h).2)
  · exact node_lift_single h4 (fun _ hPd => (evalOnnxPad_out hPd).1) (fun _ hPd => evalOnnxPad_lift hFp hEnv hFrOut hPd)
  · exact node_lift_single h4 (fun _ h => (evalOnnxMatMul_lift hEnv hFrOut h).1) (fun _ h => (evalOnnxMatMul_lift hEnv hFrOut h).2)
  -- wildcard
  · cases h4


end Vane.Proofs.E2E
