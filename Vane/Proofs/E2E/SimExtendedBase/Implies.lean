module
public import Vane.Spec.OnnxGraphSem
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimExtendedBase
import Vane.Proofs.E2E.SimExtendedBase.Init
import Vane.Proofs.E2E.SimExtendedBase.Out
import Vane.Proofs.E2E.SimExtendedBase.OutNorm

public section

/-!
# Split submodule of `SimExtendedBase`/`SimDenseConvT1D` (`Vane/Proofs/E2E/SimExtendedBase/Implies.lean`)

Proves `evalOnnxGraph_of_extended`: any successful `evalOnnxGraphExtended` evaluation (opset `≥ 7`)
agrees with `evalOnnxGraph`, using root-only CPS `Except` peelers and per-op branch helpers.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Spec
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 1. Lightweight root-only `Except` / `have` / `ite` peelers
-- ============================================================================

private theorem except_map_cps {ε α β : Type} {m : Except ε α} {f : α → β} {r : β} {P : Prop}
    (hk : ∀ a, m = .ok a → f a = r → P) :
    (f <$> m) = .ok r → P := by
  cases m with
  | error _ => exact fun h => nomatch h
  | ok a => intro h; cases h; exact hk a rfl rfl

private theorem bool_or_bne_out1 {c : Bool} {n : Nat}
    (h : (c || n != 1) = false) : n = 1 := by
  simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h; exact h.2

private abbrev SingleOutPost (env env' : OnnxValEnv) (nd : OnnxNode) : Prop :=
  nd.outputs.size = 1 ∧ nd.outputs[0]!.isEmpty = false ∧
  (onnxValEnvLookup env nd.outputs[0]!).isSome = false ∧
  ∃ y, env' = (nd.outputs[0]!, y) :: env

-- ============================================================================
-- 2. Individual single-output extraction lemmas (no monolithic disjunctions)
-- ============================================================================

private theorem evalOnnxSoftmax_out {opset : Int} {env env' : OnnxValEnv} {nd : OnnxNode}
    (h : evalOnnxSoftmax opset env nd = .ok env') : SingleOutPost env env' nd := by
  unfold evalOnnxSoftmax at h; revert h
  refine except_ite_prop_throw_jp fun _ => ?_; try dsimp -zetaHave only
  refine except_ite_throw_jp fun hIO => ?_; try dsimp -zetaHave only
  refine except_bind_cps fun _ _ => ?_; try dsimp -zetaHave only
  refine have_elim_cps (have_elim_cps (except_ite_throw_jp fun hNe => ?_)); try dsimp -zetaHave only
  refine except_ite_throw_jp fun hND h5 => ?_; try dsimp -zetaHave only at h5
  cases hX : onnxValEnvLookup env nd.inputs[0]! with
  | none => rw [hX] at h5; cases h5
  | some _ =>
    simp only [hX] at h5; revert h5
    refine except_ite_throw_jp fun _ => ?_; try dsimp -zetaHave only
    refine except_bind_cps fun _ _ => except_bind_cps fun _ _ =>
      except_bind_cps fun _ _ => except_bind_cps fun _ _ => except_map_cps fun y _ hP => ?_
    exact ⟨bool_or_bne_out1 hIO, hNe, hND, y, hP.symm⟩

private theorem evalOnnxLayerNorm_out {opset : Int} {env env' : OnnxValEnv} {nd : OnnxNode}
    (h : evalOnnxLayerNorm opset env nd = .ok env') : SingleOutPost env env' nd := by
  unfold evalOnnxLayerNorm at h; revert h
  refine except_ite_prop_throw_jp fun _ => ?_; try dsimp -zetaHave only
  refine except_ite_throw_jp fun hIO => ?_; try dsimp -zetaHave only
  refine except_bind_cps fun _ _ => ?_; try dsimp -zetaHave only
  refine except_ite_throw_jp fun _ => ?_; try dsimp -zetaHave only
  refine except_ite_throw_jp fun _ => ?_; try dsimp -zetaHave only
  refine have_elim_cps (have_elim_cps (have_elim_cps (except_ite_throw_jp fun hNe => ?_))); try dsimp -zetaHave only
  refine except_ite_throw_jp fun hND h5 => ?_; try dsimp -zetaHave only at h5
  have hOut := bool_or_bne_out1 hIO
  cases hX : onnxValEnvLookup env nd.inputs[0]! with
  | none => rw [hX] at h5; cases h5
  | some _ =>
    rw [hX] at h5; dsimp -zetaHave only at h5
    cases hS : onnxValEnvLookup env nd.inputs[1]! with
    | none => rw [hS] at h5; cases h5
    | some _ =>
      rw [hS] at h5; dsimp -zetaHave only at h5
      extract_lets _rank _aNorm _ax _normAxes _coreAxes jpY jpBias at h5
      have hBiasOk : ∃ bias?, jpBias bias? = .ok env' := by
        cases hBN : (if (nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty) = true then some nd.inputs[2]! else none) with
        | none => rw [hBN] at h5; exact ⟨none, h5⟩
        | some bName =>
          rw [hBN] at h5; dsimp -zetaHave only at h5
          cases hB : onnxValEnvLookup env bName with
          | none => rw [hB] at h5; cases h5
          | some b => rw [hB] at h5; exact ⟨some b, h5⟩
      clear h5; obtain ⟨bias?, h5⟩ := hBiasOk
      dsimp -zetaHave only [jpBias] at h5; clear jpBias; revert h5
      refine except_ite_throw_jp fun _ => ?_; try dsimp -zetaHave only
      refine except_ite_throw_jp fun _ h5 => ?_; try dsimp -zetaHave only at h5
      extract_lets jpCore jpB at h5
      have hBOk : jpB () = .ok env' := by
        cases bias? with
        | none => exact h5
        | some b =>
          dsimp -zetaHave only at h5
          split at h5
          · cases h5
          · exact h5
      clear h5; dsimp -zetaHave only [jpB] at hBOk; clear jpB
      have hCoreOk : jpCore () = .ok env' := by
        split at hBOk
        · cases hBOk
        · exact hBOk
      clear hBOk; dsimp -zetaHave only [jpCore] at hCoreOk; clear jpCore; revert hCoreOk
      refine except_bind_cps fun _ _ => except_bind_cps fun _ _ => except_bind_cps fun _ _ =>
        except_bind_cps fun _ _ => except_bind_cps fun _ _ => except_bind_cps fun _ _ =>
        except_bind_cps fun _ _ => except_bind_cps fun _ _ h5 => ?_
      have hYOk : ∃ y, jpY y = .ok env' := by
        cases bias? with
        | none => exact ⟨_, h5⟩
        | some _ => exact except_bind_cps (fun y _ h => ⟨y, h⟩) h5
      obtain ⟨y, h5⟩ := hYOk
      dsimp -zetaHave only [jpY] at h5; cases h5
      exact ⟨hOut, hNe, hND, y, rfl⟩

private theorem evalOnnxRmsNorm_out {opset : Int} {env env' : OnnxValEnv} {nd : OnnxNode}
    (h : evalOnnxRmsNorm opset env nd = .ok env') : SingleOutPost env env' nd := by
  unfold evalOnnxRmsNorm at h; revert h
  refine except_ite_prop_throw_jp fun _ => ?_; try dsimp -zetaHave only
  refine except_ite_throw_jp fun hIO => ?_; try dsimp -zetaHave only
  refine except_bind_cps fun _ _ => ?_; try dsimp -zetaHave only
  refine except_ite_throw_jp fun _ => ?_; try dsimp -zetaHave only
  refine except_ite_throw_jp fun _ => ?_; try dsimp -zetaHave only
  refine have_elim_cps (have_elim_cps (have_elim_cps (except_ite_throw_jp fun hNe => ?_))); try dsimp -zetaHave only
  refine except_ite_throw_jp fun hND h5 => ?_; try dsimp -zetaHave only at h5
  cases hX : onnxValEnvLookup env nd.inputs[0]! with
  | none => rw [hX] at h5; cases h5
  | some _ =>
    simp only [hX] at h5
    cases hS : onnxValEnvLookup env nd.inputs[1]! with
    | none => rw [hS] at h5; cases h5
    | some _ =>
      simp only [hS] at h5; revert h5
      refine except_ite_throw_jp fun _ => ?_; try dsimp -zetaHave only
      refine except_ite_throw_jp fun _ => ?_; try dsimp -zetaHave only
      refine except_ite_throw_jp fun _ => ?_; try dsimp -zetaHave only
      refine except_bind_cps fun _ _ => except_bind_cps fun _ _ => except_bind_cps fun _ _ =>
        except_bind_cps fun _ _ => except_bind_cps fun _ _ => except_map_cps fun y _ hP => ?_
      exact ⟨bool_or_bne_out1 hIO, hNe, hND, y, hP.symm⟩

private theorem evalOnnxPool_out {name : String} {kind : Pool.PoolKind} {env env' : OnnxValEnv} {nd : OnnxNode}
    (h : evalOnnxPool name kind env nd = .ok env') : SingleOutPost env env' nd := by
  unfold evalOnnxPool at h; revert h
  refine except_ite_throw_jp fun hIO => ?_; try dsimp -zetaHave only
  refine have_elim_cps (have_elim_cps (except_ite_throw_jp fun hNe => ?_)); try dsimp -zetaHave only
  refine except_ite_throw_jp fun hND h3 => ?_; try dsimp -zetaHave only at h3
  cases hX : onnxValEnvLookup env nd.inputs[0]! with
  | none => rw [hX] at h3; cases h3
  | some _ =>
    simp only [hX] at h3; revert h3
    refine except_bind_cps fun _ _ => except_bind_cps fun _ _ h5 => ?_
    split at h5
    · rename_i y _; cases h5; exact ⟨bool_or_bne_out1 hIO, hNe, hND, y, rfl⟩
    · cases h5

private theorem evalOnnxTranspose_out {env env' : OnnxValEnv} {nd : OnnxNode}
    (h : evalOnnxTranspose env nd = .ok env') : SingleOutPost env env' nd := by
  unfold evalOnnxTranspose at h; revert h
  refine except_ite_throw_jp fun hIO => ?_; try dsimp -zetaHave only
  refine except_bind_cps fun _ _ => ?_; try dsimp -zetaHave only
  refine have_elim_cps (have_elim_cps (except_ite_throw_jp fun hNe => ?_)); try dsimp -zetaHave only
  refine except_ite_throw_jp fun hND h4 => ?_; try dsimp -zetaHave only at h4
  cases hX : onnxValEnvLookup env nd.inputs[0]! with
  | none => rw [hX] at h4; cases h4
  | some _ =>
    simp only [hX] at h4; revert h4
    refine except_bind_cps fun _ _ h5 => ?_
    split at h5
    · rename_i y _; cases h5; exact ⟨bool_or_bne_out1 hIO, hNe, hND, y, rfl⟩
    · cases h5

private theorem evalOnnxSigmoid_out {env env' : OnnxValEnv} {nd : OnnxNode}
    (h : evalOnnxSigmoid env nd = .ok env') : SingleOutPost env env' nd := by
  unfold evalOnnxSigmoid at h; revert h
  refine except_ite_throw_jp fun hIO => ?_; try dsimp -zetaHave only
  refine except_ite_throw_jp fun _ => ?_; try dsimp -zetaHave only
  refine have_elim_cps (have_elim_cps (except_ite_throw_jp fun hNe => ?_)); try dsimp -zetaHave only
  refine except_ite_throw_jp fun hND h8 => ?_; try dsimp -zetaHave only at h8
  have hOut := bool_or_bne_out1 hIO
  cases hX : onnxValEnvLookup env nd.inputs[0]! with
  | none => rw [hX] at h8; cases h8
  | some _ =>
    simp only [hX, except_bind_pure] at h8
    split at h8
    · split at h8
      · rename_i y _; cases h8; exact ⟨hOut, hNe, hND, y, rfl⟩
      · cases h8
    · revert h8; exact except_map_cps fun y _ hP => ⟨hOut, hNe, hND, y, hP.symm⟩

private theorem evalOnnxTanh_out {opset : Int} {env env' : OnnxValEnv} {nd : OnnxNode}
    (h : evalOnnxTanh opset env nd = .ok env') : SingleOutPost env env' nd := by
  unfold evalOnnxTanh at h; revert h
  refine except_ite_prop_throw_jp fun _ => ?_; try dsimp -zetaHave only
  refine except_ite_throw_jp fun hIO => ?_; try dsimp -zetaHave only
  refine except_ite_throw_jp fun _ => ?_; try dsimp -zetaHave only
  refine have_elim_cps (have_elim_cps (except_ite_throw_jp fun hNe => ?_)); try dsimp -zetaHave only
  refine except_ite_throw_jp fun hND h8 => ?_; try dsimp -zetaHave only at h8
  cases hX : onnxValEnvLookup env nd.inputs[0]! with
  | none => rw [hX] at h8; cases h8
  | some _ =>
    simp only [hX] at h8; revert h8
    exact except_map_cps fun y _ hP => ⟨bool_or_bne_out1 hIO, hNe, hND, y, hP.symm⟩

private theorem evalOnnxHardSigmoid_out {env env' : OnnxValEnv} {nd : OnnxNode}
    (h : evalOnnxHardSigmoid env nd = .ok env') : SingleOutPost env env' nd := by
  unfold evalOnnxHardSigmoid at h; revert h
  refine except_ite_throw_jp fun hIO => ?_; try dsimp -zetaHave only
  refine except_bind_cps fun _ _ => ?_; try dsimp -zetaHave only
  refine have_elim_cps (have_elim_cps (except_ite_throw_jp fun hNe => ?_)); try dsimp -zetaHave only
  refine except_ite_throw_jp fun hND h8 => ?_; try dsimp -zetaHave only at h8
  cases hX : onnxValEnvLookup env nd.inputs[0]! with
  | none => rw [hX] at h8; cases h8
  | some _ =>
    simp only [hX] at h8; revert h8
    refine except_bind_cps fun _ _ h8b => ?_
    split at h8b
    · rename_i y _; cases h8b; exact ⟨bool_or_bne_out1 hIO, hNe, hND, y, rfl⟩
    · cases h8b

private theorem evalOnnxHardSwish_out {env env' : OnnxValEnv} {nd : OnnxNode}
    (h : evalOnnxHardSwish env nd = .ok env') : SingleOutPost env env' nd := by
  unfold evalOnnxHardSwish at h; revert h
  refine except_ite_throw_jp fun hIO => ?_; try dsimp -zetaHave only
  refine except_ite_throw_jp fun _ => ?_; try dsimp -zetaHave only
  refine have_elim_cps (have_elim_cps (except_ite_throw_jp fun hNe => ?_)); try dsimp -zetaHave only
  refine except_ite_throw_jp fun hND h8 => ?_; try dsimp -zetaHave only at h8
  cases hX : onnxValEnvLookup env nd.inputs[0]! with
  | none => rw [hX] at h8; cases h8
  | some _ =>
    simp only [hX] at h8; revert h8
    refine except_bind_cps fun _ _ h8b => ?_
    split at h8b
    · split at h8b
      · rename_i y _; cases h8b; exact ⟨bool_or_bne_out1 hIO, hNe, hND, y, rfl⟩
      · cases h8b
    · cases h8b

private theorem evalOnnxGelu_out {opset : Int} {env env' : OnnxValEnv} {nd : OnnxNode}
    (h : evalOnnxGelu opset env nd = .ok env') : SingleOutPost env env' nd := by
  unfold evalOnnxGelu at h; revert h
  refine except_ite_prop_throw_jp fun _ => ?_; try dsimp -zetaHave only
  refine except_ite_throw_jp fun hIO => ?_; try dsimp -zetaHave only
  refine except_bind_cps fun _ _ => ?_; try dsimp -zetaHave only
  refine have_elim_cps (have_elim_cps (except_ite_throw_jp fun hNe => ?_)); try dsimp -zetaHave only
  refine except_ite_throw_jp fun hND h8 => ?_; try dsimp -zetaHave only at h8
  cases hX : onnxValEnvLookup env nd.inputs[0]! with
  | none => rw [hX] at h8; cases h8
  | some _ =>
    simp only [hX] at h8; revert h8
    exact except_map_cps fun y _ hP => ⟨bool_or_bne_out1 hIO, hNe, hND, y, hP.symm⟩

private theorem evalOnnxReciprocal_out {env env' : OnnxValEnv} {nd : OnnxNode}
    (h : evalOnnxReciprocal env nd = .ok env') : SingleOutPost env env' nd := by
  unfold evalOnnxReciprocal at h; revert h
  refine except_ite_throw_jp fun hIO => ?_; try dsimp -zetaHave only
  refine except_ite_throw_jp fun _ => ?_; try dsimp -zetaHave only
  refine have_elim_cps (have_elim_cps (except_ite_throw_jp fun hNe => ?_)); try dsimp -zetaHave only
  refine except_ite_throw_jp fun hND h8 => ?_; try dsimp -zetaHave only at h8
  cases hX : onnxValEnvLookup env nd.inputs[0]! with
  | none => rw [hX] at h8; cases h8
  | some _ =>
    simp only [hX] at h8; revert h8
    exact except_map_cps fun y _ hP => ⟨bool_or_bne_out1 hIO, hNe, hND, y, hP.symm⟩

private theorem evalOnnxSqrt_out {env env' : OnnxValEnv} {nd : OnnxNode}
    (h : evalOnnxSqrt env nd = .ok env') : SingleOutPost env env' nd := by
  unfold evalOnnxSqrt at h; revert h
  refine except_ite_throw_jp fun hIO => ?_; try dsimp -zetaHave only
  refine except_ite_throw_jp fun _ => ?_; try dsimp -zetaHave only
  refine have_elim_cps (have_elim_cps (except_ite_throw_jp fun hNe => ?_)); try dsimp -zetaHave only
  refine except_ite_throw_jp fun hND h8 => ?_; try dsimp -zetaHave only at h8
  cases hX : onnxValEnvLookup env nd.inputs[0]! with
  | none => rw [hX] at h8; cases h8
  | some _ =>
    simp only [hX] at h8; revert h8
    exact except_map_cps fun y _ hP => ⟨bool_or_bne_out1 hIO, hNe, hND, y, hP.symm⟩

private theorem evalOnnxNeg_out {opset : Int} {env env' : OnnxValEnv} {nd : OnnxNode}
    (h : evalOnnxNeg opset env nd = .ok env') : SingleOutPost env env' nd := by
  unfold evalOnnxNeg at h; revert h
  refine except_ite_prop_throw_jp fun _ => ?_; try dsimp -zetaHave only
  refine except_ite_throw_jp fun hIO => ?_; try dsimp -zetaHave only
  refine except_ite_throw_jp fun _ => ?_; try dsimp -zetaHave only
  refine have_elim_cps (have_elim_cps (except_ite_throw_jp fun hNe => ?_)); try dsimp -zetaHave only
  refine except_ite_throw_jp fun hND h8 => ?_; try dsimp -zetaHave only at h8
  cases hX : onnxValEnvLookup env nd.inputs[0]! with
  | none => rw [hX] at h8; cases h8
  | some _ =>
    simp only [hX] at h8; revert h8
    exact except_map_cps fun y _ hP => ⟨bool_or_bne_out1 hIO, hNe, hND, y, hP.symm⟩

-- ============================================================================
-- 3. Shared context & per-op branch helpers for `evalOnnxNode_implies_extended`
-- ============================================================================

private abbrev mkBaseState (fp16 : List OnnxInitSpec) (q : OnnxQuantInitMap)
    (i64 : OnnxInt64InitMap) (deq : OnnxDeqWeightMap) (env : OnnxValEnv) : OnnxEvalState :=
  { fp16Inits := fp16, quantInits := q, int64Inits := i64, f32Inits := [], deqEnv := deq, env := env }

private structure BaseNodeCtx (opset : Int) (fp16 : List OnnxInitSpec) (q : OnnxQuantInitMap)
    (i64 i64' : OnnxInt64InitMap) (deq deq' : OnnxDeqWeightMap)
    (env env' : OnnxValEnv) (nd : OnnxNode) : Prop where
  hDom : ((!nd.domain.isEmpty) && (nd.domain != "ai.onnx")) = false
  hOk : evalOnnxNode opset fp16 q i64 deq env nd = .ok (env', i64', deq')
  hI64Out : ∀ nm ∈ nd.outputs.toList, nm.isEmpty = false → (onnxInt64EnvLookup i64 nm).isSome = false
  hQOut : ∀ nm ∈ nd.outputs.toList, nm.isEmpty = false → (onnxQuantInitLookup q nm).isSome = false
  hDeqOut : ∀ nm ∈ nd.outputs.toList, nm.isEmpty = false → (onnxDeqWeightLookup deq nm).isSome = false
  hDisj : ∀ nm, (onnxValEnvLookup env nm).isSome = true → (onnxInt64EnvLookup i64 nm).isSome = false
  hFp16InEnv : ∀ nm, (onnxFp16InitLookup fp16 nm).isSome = true → (onnxValEnvLookup env nm).isSome = true

private abbrev NodeImpliesGoal (opset : Int) (fp16 : List OnnxInitSpec) (q : OnnxQuantInitMap)
    (i64 i64' : OnnxInt64InitMap) (deq deq' : OnnxDeqWeightMap)
    (env env' : OnnxValEnv) (nd : OnnxNode) : Prop :=
  evalOnnxNodeExtended opset (mkBaseState fp16 q i64 deq env) nd =
    .ok (mkBaseState fp16 q i64' deq' env') ∧
  (∀ nm, (onnxValEnvLookup env' nm).isSome = true → (onnxInt64EnvLookup i64' nm).isSome = false) ∧
  (∀ nm, (onnxFp16InitLookup fp16 nm).isSome = true → (onnxValEnvLookup env' nm).isSome = true)

private abbrev WildOpType (opType : String) : Prop :=
  opType ≠ "Constant" ∧ opType ≠ "Shape" ∧ opType ≠ "Identity" ∧
  opType ≠ "Cast" ∧ opType ≠ "ConstantOfShape" ∧ opType ≠ "Expand" ∧
  opType ≠ "Erf" ∧ opType ≠ "Pow" ∧ opType ≠ "Gather" ∧
  opType ≠ "Add" ∧ opType ≠ "Sub" ∧ opType ≠ "Mul" ∧ opType ≠ "Div" ∧
  opType ≠ "Concat" ∧ opType ≠ "Reshape" ∧ opType ≠ "Slice" ∧
  opType ≠ "Unsqueeze" ∧ opType ≠ "Squeeze" ∧ opType ≠ "Split" ∧
  opType ≠ "Conv" ∧ opType ≠ "Pad" ∧
  opType ≠ "LeakyRelu" ∧ opType ≠ "Elu" ∧ opType ≠ "Swish" ∧
  opType ≠ "Abs" ∧ opType ≠ "Exp" ∧ opType ≠ "Sin" ∧ opType ≠ "Cos" ∧
  opType ≠ "PRelu" ∧ opType ≠ "InstanceNormalization" ∧ opType ≠ "Resize" ∧
  opType ≠ "ConvTranspose"

private theorem evalOnnxNodeExtended_wild {opset fp16 q i64 i64' deq deq' env env' nd}
    (ctx : BaseNodeCtx opset fp16 q i64 i64' deq deq' env env' nd)
    (hFr : checkOutputsFreshInState (mkBaseState fp16 q i64 deq env) [] nd.outputs.toList = .ok ())
    (hOps : WildOpType nd.opType) :
    evalOnnxNodeExtended opset (mkBaseState fp16 q i64 deq env) nd =
      .ok (mkBaseState fp16 q i64' deq' env') := by
  rcases hOps with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
    h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩
  unfold evalOnnxNodeExtended
  rw [ctx.hDom]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hFr]; simp only [bind, Except.bind, pure, Except.pure, mkBaseState, ctx.hOk]

private theorem evalOnnxNode_wild_direct {opset fp16 q i64 deq env env' nd}
    (ctx : BaseNodeCtx opset fp16 q i64 i64 deq deq env env' nd)
    (hPost : SingleOutPost env env' nd) (hWild : WildOpType nd.opType) :
    NodeImpliesGoal opset fp16 q i64 i64 deq deq env env' nd := by
  obtain ⟨hOut, hNe, hND, hForm⟩ := hPost
  obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm
    ctx.hI64Out ctx.hQOut ctx.hDeqOut ctx.hDisj ctx.hFp16InEnv
  exact ⟨evalOnnxNodeExtended_wild ctx hFr hWild, hD', hF'⟩

private theorem evalOnnxNode_wild_single_out {opset fp16 q i64 i64' deq deq' env env' nd}
    {ev : Except String OnnxValEnv}
    (ctx : BaseNodeCtx opset fp16 q i64 i64' deq deq' env env' nd)
    (hBind : (ev >>= fun e => pure (e, i64, deq)) = .ok (env', i64', deq'))
    (hSingle : ∀ e, ev = .ok e → SingleOutPost env e nd)
    (hWild : WildOpType nd.opType) :
    NodeImpliesGoal opset fp16 q i64 i64' deq deq' env env' nd := by
  revert hBind
  refine except_bind_cps fun _ hEv hP => ?_
  cases hP
  exact evalOnnxNode_wild_direct ctx (hSingle env' hEv) hWild

private theorem evalOnnxNode_binary_implies {opset fp16 q i64 i64' deq deq' env env' nd}
    {opName : String} {op : ElemBinaryOp}
    (ctx : BaseNodeCtx opset fp16 q i64 i64' deq deq' env env' nd)
    (hOpSpec : (nd.opType = "Add" ∧ opName = "Add" ∧ op = .add) ∨
               (nd.opType = "Sub" ∧ opName = "Sub" ∧ op = .sub) ∨
               (nd.opType = "Mul" ∧ opName = "Mul" ∧ op = .mul) ∨
               (nd.opType = "Div" ∧ opName = "Div" ∧ op = .div))
    (h4 : (evalOnnxPeBinary opName op env nd >>= fun e => pure (e, i64, deq)) = .ok (env', i64', deq')) :
    NodeImpliesGoal opset fp16 q i64 i64' deq deq' env env' nd := by
  revert h4
  refine except_bind_cps fun _ hBin hP => ?_
  cases hP
  obtain ⟨hOut, hNe, hND, hX0, hForm⟩ := evalOnnxPeBinary_out hBin
  have hNotI64 : (onnxInt64EnvLookup i64 nd.inputs[0]!).isSome = false := ctx.hDisj _ hX0
  obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm
    ctx.hI64Out ctx.hQOut ctx.hDeqOut ctx.hDisj ctx.hFp16InEnv
  refine ⟨?_, hD', hF'⟩
  rcases hOpSpec with ⟨hOp, rfl, rfl⟩ | ⟨hOp, rfl, rfl⟩ | ⟨hOp, rfl, rfl⟩ | ⟨hOp, rfl, rfl⟩ <;>
    (unfold evalOnnxNodeExtended
     simp only [bind, Except.bind, pure, Except.pure, mkBaseState, ctx.hDom, Bool.false_eq_true, ↓reduceIte,
       hFr, hOp, hNotI64, Bool.and_false, hBin])

private theorem evalOnnxNode_dequantize_implies {opset fp16 q i64 i64' deq deq' env env' nd}
    (ctx : BaseNodeCtx opset fp16 q i64 i64' deq deq' env env' nd)
    (hOp : nd.opType = "DequantizeLinear")
    (h4 : (evalOnnxDequantizeLinear opset fp16 q env deq nd >>= fun d => pure (env, i64, d)) = .ok (env', i64', deq')) :
    NodeImpliesGoal opset fp16 q i64 i64' deq deq' env env' nd := by
  revert h4
  refine except_bind_cps fun _ hDq hP => ?_
  cases hP
  unfold evalOnnxDequantizeLinear at hDq; revert hDq
  refine except_ite_prop_throw_jp fun _ => ?_; try dsimp -zetaHave only
  refine except_ite_throw_jp fun hIO => ?_; try dsimp -zetaHave only
  refine except_bind_cps fun _ _ => ?_; try dsimp -zetaHave only
  refine have_elim_cps (except_ite_throw_jp fun hNe => ?_); try dsimp -zetaHave only
  refine except_ite_throw_jp fun hNotDup _ => ?_
  have hNotEnv : (onnxValEnvLookup env nd.outputs[0]!).isSome = false := by
    simp only [Bool.or_eq_false_iff] at hNotDup; exact hNotDup.1.1
  have hList := array_toList_singleton (bool_or_bne_out1 hIO)
  have hMem : nd.outputs[0]! ∈ nd.outputs.toList := by rw [hList]; exact List.mem_cons_self
  have hFr : checkOutputsFreshInState (mkBaseState fp16 q i64 deq env) [] nd.outputs.toList = .ok () := by
    rw [hList]
    exact checkOutputsFreshInState_singleton hNe hNotEnv (ctx.hI64Out _ hMem hNe) (ctx.hQOut _ hMem hNe)
      rfl (ctx.hDeqOut _ hMem hNe)
  exact ⟨evalOnnxNodeExtended_wild ctx hFr (by rw [hOp]; decide), ctx.hDisj, ctx.hFp16InEnv⟩

private theorem parseOnnxCastAttrsAux_implies_target (opset : Int) :
    ∀ (as : List OnnxAttribute) (seen sat : Bool),
      parseOnnxCastAttrsAux opset seen sat as = .ok () →
      parseOnnxCastTargetAttrAux opset (if seen then some (onnxInt64 : Int) else none) sat as = .ok (onnxInt64 : Int) := by
  intro as; induction as with
  | nil =>
    intro seen sat hP
    cases seen with
    | false => cases hP
    | true => rfl
  | cons a rest ih =>
    intro seen sat hP
    unfold parseOnnxCastAttrsAux at hP
    unfold parseOnnxCastTargetAttrAux
    generalize hNm : a.name = aNm at hP ⊢
    split at hP
    · cases seen with
      | true => cases hP
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Option.isSome_none] at hP ⊢
        split at hP
        · cases hP
        · split at hP
          · cases hP
          · rename_i hTy hVal
            have hTyF := Bool.eq_false_iff.mpr hTy
            have hI : a.i = (onnxInt64 : Int) :=
              bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hVal)
            simp only [hTyF, Bool.false_eq_true, ↓reduceIte, hI]
            exact ih true sat hP
    · split at hP
      · cases hP
      · rename_i hOp19
        cases sat with
        | true => cases hP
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

private theorem evalOnnxNode_cast_implies {opset fp16 q i64 i64' deq deq' env env' nd}
    (hOpset : opset ≥ 7)
    (ctx : BaseNodeCtx opset fp16 q i64 i64' deq deq' env env' nd)
    (hOp : nd.opType = "Cast")
    (h4 : (evalOnnxCastQuantToInt64 opset i64 q env deq nd >>= fun i => pure (env, i, deq)) = .ok (env', i64', deq')) :
    NodeImpliesGoal opset fp16 q i64 i64' deq deq' env env' nd := by
  revert h4
  refine except_bind_cps fun _ hCast hP => ?_
  cases hP
  have hCastUnf := hCast; unfold evalOnnxCastQuantToInt64 at hCastUnf; revert hCastUnf
  refine except_ite_throw_jp fun hIO => ?_; try dsimp -zetaHave only
  refine except_bind_cps fun _ hTo => ?_; try dsimp -zetaHave only
  refine have_elim_cps (have_elim_cps (except_ite_throw_jp fun hNe => ?_)); try dsimp -zetaHave only
  refine except_ite_throw_jp fun hNotDup h9 => ?_; try dsimp -zetaHave only at h9
  have hNotEnv : (onnxValEnvLookup env nd.outputs[0]!).isSome = false := by
    simp only [Bool.or_eq_false_iff] at hNotDup; exact hNotDup.1.1.1
  cases hQIn : onnxQuantInitLookup q nd.inputs[0]! with | none => rw [hQIn] at h9; cases h9 | some _ =>
  simp only [hQIn] at h9; revert h9
  refine except_ite_throw_jp fun _ => ?_; try dsimp -zetaHave only
  refine except_ite_throw_jp fun _ h11 => ?_; try dsimp -zetaHave only at h11
  have hList := array_toList_singleton (bool_or_bne_out1 hIO)
  have hMem : nd.outputs[0]! ∈ nd.outputs.toList := by rw [hList]; exact List.mem_cons_self
  have hFr : checkOutputsFreshInState (mkBaseState fp16 q i64 deq env) [] nd.outputs.toList = .ok () := by
    rw [hList]
    exact checkOutputsFreshInState_singleton hNe hNotEnv (ctx.hI64Out _ hMem hNe) (ctx.hQOut _ hMem hNe)
      rfl (ctx.hDeqOut _ hMem hNe)
  have hParseCast : parseOnnxCastTargetAttrAux opset none false nd.attributes.toList = .ok (onnxInt64 : Int) :=
    parseOnnxCastAttrsAux_implies_target opset nd.attributes.toList false false hTo
  have hI64Form : ∃ sp, i64' = (nd.outputs[0]!, sp) :: i64 := by cases h11; exact ⟨_, rfl⟩
  obtain ⟨sp, hI64Eq⟩ := hI64Form
  have hNotLt6 : ¬ (opset < 6) := by omega
  refine ⟨?_, ?_, ctx.hFp16InEnv⟩
  · unfold evalOnnxNodeExtended evalOnnxCastExtended
    simp only [bind, Except.bind, pure, Except.pure, mkBaseState, ctx.hDom, Bool.false_eq_true, ↓reduceIte,
      hFr, hOp, hNotLt6, hIO, hParseCast, hQIn, Option.isSome_some, hCast, beq_self_eq_true]
  · intro nm hL
    rw [hI64Eq]
    have hNeOut : (nd.outputs[0]! == nm) = false := by
      apply beq_false_of_ne; intro hEq; subst hEq; rw [hNotEnv] at hL; cases hL
    dsimp only [onnxInt64EnvLookup]
    rw [hNeOut]; exact ctx.hDisj nm hL

private theorem evalOnnxNode_gather_implies {opset fp16 q i64 i64' deq deq' env env' nd}
    (ctx : BaseNodeCtx opset fp16 q i64 i64' deq deq' env env' nd)
    (hOp : nd.opType = "Gather")
    (h4 : (evalOnnxGatherPal fp16 i64 q env deq nd >>= fun d => pure (env, i64, d)) = .ok (env', i64', deq')) :
    NodeImpliesGoal opset fp16 q i64 i64' deq deq' env env' nd := by
  revert h4
  refine except_bind_cps fun _ hG hP => ?_
  cases hP
  have hGUnf := hG; unfold evalOnnxGatherPal at hGUnf; revert hGUnf
  refine except_ite_throw_jp fun hIO => ?_; try dsimp -zetaHave only
  refine except_bind_cps fun _ _ => ?_; try dsimp -zetaHave only
  refine have_elim_cps (have_elim_cps (have_elim_cps (except_ite_throw_jp fun hNe => ?_))); try dsimp -zetaHave only
  refine except_ite_throw_jp fun hNotDup h8 => ?_; try dsimp -zetaHave only at h8
  have hNotEnv : (onnxValEnvLookup env nd.outputs[0]!).isSome = false := by
    simp only [Bool.or_eq_false_iff] at hNotDup; exact hNotDup.1.1.1
  cases hLut : onnxFp16InitLookup fp16 nd.inputs[0]! with | none => rw [hLut] at h8; cases h8 | some dataSpec =>
  rw [hLut] at h8; dsimp -zetaHave only at h8
  extract_lets _palWords jpCB at h8
  have hCBOk : ∃ x, jpCB x = .ok deq' := by
    cases hDS : dataSpec.shape with
    | nil => rw [hDS] at h8; cases h8
    | cons n rest =>
      cases rest with
      | cons _ _ => rw [hDS] at h8; cases h8
      | nil =>
        rw [hDS] at h8; dsimp -zetaHave only at h8
        cases hPB : palBitsOfCodebookLen? n with
        | none => rw [hPB] at h8; cases h8
        | some b => rw [hPB] at h8; exact ⟨(n, b), h8⟩
  clear h8; obtain ⟨_, h8⟩ := hCBOk
  dsimp -zetaHave only [jpCB] at h8; clear jpCB; revert h8
  refine except_ite_throw_jp fun _ => ?_; try dsimp -zetaHave only
  refine except_ite_throw_jp fun _ h8c => ?_; try dsimp -zetaHave only at h8c
  cases hIdx : onnxInt64EnvLookup i64 nd.inputs[1]! with | none => rw [hIdx] at h8c; cases h8c | some idxSpec =>
  rw [hIdx] at h8c; dsimp -zetaHave only at h8c
  have hIdxRank : (idxSpec.shape.length <= 1) = false := by
    cases hS : idxSpec.shape with
    | nil => rw [hS] at h8c; cases h8c
    | cons _ r0 =>
      cases r0 with
      | nil => rw [hS] at h8c; cases h8c
      | cons _ _ => exact propext ⟨by simp only [List.length_cons]; omega, fun h => nomatch h⟩
  have hDataNotI64 : (onnxInt64EnvLookup i64 nd.inputs[0]!).isSome = false :=
    ctx.hDisj _ (ctx.hFp16InEnv _ (by rw [hLut]; rfl))
  have hList := array_toList_singleton (bool_or_bne_out1 hIO)
  have hMem : nd.outputs[0]! ∈ nd.outputs.toList := by rw [hList]; exact List.mem_cons_self
  have hFr : checkOutputsFreshInState (mkBaseState fp16 q i64 deq env) [] nd.outputs.toList = .ok () := by
    rw [hList]
    exact checkOutputsFreshInState_singleton hNe hNotEnv (ctx.hI64Out _ hMem hNe) (ctx.hQOut _ hMem hNe)
      rfl (ctx.hDeqOut _ hMem hNe)
  refine ⟨?_, ctx.hDisj, ctx.hFp16InEnv⟩
  unfold evalOnnxNodeExtended evalOnnxGatherExtended
  simp only [bind, Except.bind, pure, Except.pure, mkBaseState, ctx.hDom, Bool.false_eq_true, ↓reduceIte,
    hFr, hOp, hIO, hDataNotI64, hIdx, hIdxRank, hG]

private theorem evalOnnxNode_conv_implies {opset fp16 q i64 i64' deq deq' env env' nd}
    (ctx : BaseNodeCtx opset fp16 q i64 i64' deq deq' env env' nd)
    (hOp : nd.opType = "Conv")
    (h4 : (let is3D :=
        if nd.inputs.size ≥ 1 then
          match onnxValEnvLookup env nd.inputs[0]! with
          | some x => x.shape.length == 3
          | none => false
        else false
      if is3D = true then
        if (decide (nd.inputs.size ≥ 2) && (onnxDeqWeightLookup deq nd.inputs[1]!).isSome) = true then
          evalOnnxConvQuant1D fp16 env deq nd >>= fun e => pure (e, i64, deq)
        else evalOnnxConv1D fp16 env nd >>= fun e => pure (e, i64, deq)
      else
        if (decide (nd.inputs.size ≥ 2) && (onnxDeqWeightLookup deq nd.inputs[1]!).isSome) = true then
          evalOnnxConvQuant fp16 env deq nd >>= fun e => pure (e, i64, deq)
        else evalOnnxConv2D env nd >>= fun e => pure (e, i64, deq)) = .ok (env', i64', deq')) :
    NodeImpliesGoal opset fp16 q i64 i64' deq deq' env env' nd := by
  have hConv3D : ∀ (hG1 : nd.inputs.size ≥ 1) (x0 : TensorVal UInt16)
      (hX0 : onnxValEnvLookup env nd.inputs[0]! = some x0) (hL3 : (x0.shape.length == 3) = true),
      (if (decide (nd.inputs.size ≥ 2) && (onnxDeqWeightLookup deq nd.inputs[1]!).isSome) = true then
        evalOnnxConvQuant1D fp16 env deq nd >>= fun e => pure (e, i64, deq)
       else evalOnnxConv1D fp16 env nd >>= fun e => pure (e, i64, deq)) = .ok (env', i64', deq') →
      NodeImpliesGoal opset fp16 q i64 i64' deq deq' env env' nd := by
    intro hG1 x0 hX0 hL3 hC3
    have hFinish3D : SingleOutPost env env' nd → i64' = i64 → deq' = deq →
        NodeImpliesGoal opset fp16 q i64 i64' deq deq' env env' nd := by
      rintro ⟨hOut, hNe, hND, hForm⟩ rfl rfl
      obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm
        ctx.hI64Out ctx.hQOut ctx.hDeqOut ctx.hDisj ctx.hFp16InEnv
      refine ⟨?_, hD', hF'⟩
      unfold evalOnnxNodeExtended
      simp only [bind, Except.bind, pure, Except.pure, mkBaseState, ctx.hDom, Bool.false_eq_true, ↓reduceIte,
        hFr, hOp, ctx.hOk, hG1, hX0, hL3, Bool.true_or]
    rcases except_ite_cases hC3 with ⟨_, hC3⟩ | ⟨_, hC3⟩
    · revert hC3; refine except_bind_cps fun _ hC hP => ?_; cases hP
      exact hFinish3D (evalOnnxConvQuant1D_out hC) rfl rfl
    · revert hC3; refine except_bind_cps fun _ hC hP => ?_; cases hP
      exact hFinish3D (evalOnnxConv1D_out hC) rfl rfl
  have hConv2D : ∀ (hNot3D : (¬ nd.inputs.size ≥ 1) ∨ onnxValEnvLookup env nd.inputs[0]! = none ∨
      ∃ x0, onnxValEnvLookup env nd.inputs[0]! = some x0 ∧ (x0.shape.length == 3) = false),
      (if (decide (nd.inputs.size ≥ 2) && (onnxDeqWeightLookup deq nd.inputs[1]!).isSome) = true then
        evalOnnxConvQuant fp16 env deq nd >>= fun e => pure (e, i64, deq)
       else evalOnnxConv2D env nd >>= fun e => pure (e, i64, deq)) = .ok (env', i64', deq') →
      NodeImpliesGoal opset fp16 q i64 i64' deq deq' env env' nd := by
    intro hNot3D hC2
    rcases except_ite_cases hC2 with ⟨hDeqW, hC2⟩ | ⟨hDeqF, hC2⟩
    · revert hC2; refine except_bind_cps fun _ hC hP => ?_; cases hP
      obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxConvQuant_out hC
      obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm
        ctx.hI64Out ctx.hQOut ctx.hDeqOut ctx.hDisj ctx.hFp16InEnv
      refine ⟨?_, hD', hF'⟩
      unfold evalOnnxNodeExtended
      simp only [bind, Except.bind, pure, Except.pure, mkBaseState, ctx.hDom, Bool.false_eq_true, ↓reduceIte,
        hFr, hOp, ctx.hOk, hDeqW, Bool.or_true]
    · revert hC2; refine except_bind_cps fun _ hC hP => ?_; cases hP
      obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxConv2D_out hC
      obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm
        ctx.hI64Out ctx.hQOut ctx.hDeqOut ctx.hDisj ctx.hFp16InEnv
      refine ⟨?_, hD', hF'⟩
      unfold evalOnnxNodeExtended
      rcases hNot3D with hNG1 | hNone | ⟨x0, hX0, hL3F⟩
      · simp only [bind, Except.bind, pure, Except.pure, mkBaseState, ctx.hDom, Bool.false_eq_true, ↓reduceIte,
          hFr, hOp, hC, hNG1, hDeqF, Bool.or_false]
      · by_cases hG1 : nd.inputs.size ≥ 1 <;>
          simp only [bind, Except.bind, pure, Except.pure, mkBaseState, ctx.hDom, Bool.false_eq_true, ↓reduceIte,
            hFr, hOp, hC, hG1, hNone, hDeqF, Bool.or_false]
      · by_cases hG1 : nd.inputs.size ≥ 1 <;>
          simp only [bind, Except.bind, pure, Except.pure, mkBaseState, ctx.hDom, Bool.false_eq_true, ↓reduceIte,
            hFr, hOp, hC, hG1, hX0, hL3F, hDeqF, Bool.or_false]
  by_cases hG1 : nd.inputs.size ≥ 1
  · cases hX0 : onnxValEnvLookup env nd.inputs[0]! with
    | none => simp only [hG1, ↓reduceIte, hX0, Bool.false_eq_true] at h4; exact hConv2D (Or.inr (Or.inl hX0)) h4
    | some x0 =>
      cases hL3 : (x0.shape.length == 3) with
      | true => simp only [hG1, ↓reduceIte, hX0, hL3] at h4; exact hConv3D hG1 x0 hX0 hL3 h4
      | false => simp only [hG1, ↓reduceIte, hX0, hL3, Bool.false_eq_true] at h4; exact hConv2D (Or.inr (Or.inr ⟨x0, hX0, hL3⟩)) h4
  · simp only [hG1, ↓reduceIte, Bool.false_eq_true] at h4; exact hConv2D (Or.inl hG1) h4

private theorem evalOnnxNode_gemm_implies {opset fp16 q i64 i64' deq deq' env env' nd}
    (ctx : BaseNodeCtx opset fp16 q i64 i64' deq deq' env env' nd)
    (hOp : nd.opType = "Gemm")
    (h4 : (if (decide (nd.inputs.size ≥ 2) && (onnxDeqWeightLookup deq nd.inputs[1]!).isSome) = true then
        evalOnnxGemmQuant fp16 env deq nd >>= fun e => pure (e, i64, deq)
      else evalOnnxGemm env nd >>= fun e => pure (e, i64, deq)) = .ok (env', i64', deq')) :
    NodeImpliesGoal opset fp16 q i64 i64' deq deq' env env' nd := by
  rcases except_ite_cases h4 with ⟨_, hG⟩ | ⟨_, hG⟩
  · exact evalOnnxNode_wild_single_out ctx hG (fun _ => evalOnnxGemmQuant_out) (by rw [hOp]; decide)
  · exact evalOnnxNode_wild_single_out ctx hG (fun _ => evalOnnxGemm_out) (by rw [hOp]; decide)

private theorem evalOnnxNode_concat_implies {opset fp16 q i64 i64' deq deq' env env' nd}
    (ctx : BaseNodeCtx opset fp16 q i64 i64' deq deq' env env' nd)
    (hOp : nd.opType = "Concat")
    (h4 : (evalOnnxConcat env nd >>= fun e => pure (e, i64, deq)) = .ok (env', i64', deq')) :
    NodeImpliesGoal opset fp16 q i64 i64' deq deq' env env' nd := by
  revert h4
  refine except_bind_cps fun _ hC hP => ?_
  cases hP
  have hCUnf := hC; unfold evalOnnxConcat at hCUnf; revert hCUnf
  refine except_ite_throw_jp fun hIO => ?_; try dsimp -zetaHave only
  refine except_bind_cps fun _ _ => ?_; try dsimp -zetaHave only
  refine have_elim_cps (except_ite_throw_jp fun hNe => ?_); try dsimp -zetaHave only
  refine except_ite_throw_jp fun hND => ?_; try dsimp -zetaHave only
  refine except_bind_cps fun ts hLu h9 => ?_; try dsimp -zetaHave only at h9
  have hNotI64 : (onnxInt64EnvLookup i64 nd.inputs[0]!).isSome = false := by
    cases hL : nd.inputs.toList with
    | nil =>
      have hEmp : nd.inputs.isEmpty = true := by
        cases hA : nd.inputs with | mk l => simp only [hA] at hL; subst hL; rfl
      rw [hEmp, Bool.true_or] at hIO; cases hIO
    | cons nm0 _ =>
      rw [hL] at hLu; dsimp only [lookupOnnxInputs] at hLu
      cases hX0 : onnxValEnvLookup env nm0 with
      | none => rw [hX0] at hLu; cases hLu
      | some _ =>
        have hEq0 : nd.inputs[0]! = nm0 := by
          cases hA : nd.inputs with | mk l => simp only [hA] at hL; subst hL; rfl
        rw [hEq0]; exact ctx.hDisj nm0 (by rw [hX0]; rfl)
  have hForm : ∃ y, env' = (nd.outputs[0]!, y) :: env := by
    cases ts with
    | nil => cases h9
    | cons _ _ =>
      try dsimp -zetaHave only at h9; revert h9
      refine except_ite_throw_jp fun _ => ?_; try dsimp -zetaHave only
      refine except_ite_throw_jp fun _ h11 => ?_; dsimp only at h11
      split at h11
      · rename_i y _; cases h11; exact ⟨y, rfl⟩
      · cases h11
  obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common (bool_or_bne_out1 hIO) hNe hND hForm
    ctx.hI64Out ctx.hQOut ctx.hDeqOut ctx.hDisj ctx.hFp16InEnv
  refine ⟨?_, hD', hF'⟩
  unfold evalOnnxNodeExtended
  simp only [bind, Except.bind, pure, Except.pure, mkBaseState, ctx.hDom, Bool.false_eq_true, ↓reduceIte,
    hFr, hOp, hNotI64, Bool.and_false, hC]

private theorem evalOnnxNode_reshape_implies {opset fp16 q i64 i64' deq deq' env env' nd}
    (ctx : BaseNodeCtx opset fp16 q i64 i64' deq deq' env env' nd)
    (hOp : nd.opType = "Reshape")
    (h4 : (evalOnnxReshape opset i64 env nd >>= fun e => pure (e, i64, deq)) = .ok (env', i64', deq')) :
    NodeImpliesGoal opset fp16 q i64 i64' deq deq' env env' nd := by
  revert h4
  refine except_bind_cps fun _ hR hP => ?_
  cases hP
  have hRUnf := hR; unfold evalOnnxReshape at hRUnf; revert hRUnf
  refine except_ite_prop_throw_jp fun _ => ?_; try dsimp -zetaHave only
  refine except_ite_throw_jp fun hIO => ?_; try dsimp -zetaHave only
  refine except_bind_cps fun _ _ => ?_; try dsimp -zetaHave only
  refine have_elim_cps (have_elim_cps (have_elim_cps (except_ite_throw_jp fun hNe => ?_))); try dsimp -zetaHave only
  refine except_ite_throw_jp fun hND h9 => ?_; try dsimp -zetaHave only at h9
  have hND' : (onnxValEnvLookup env nd.outputs[0]!).isSome = false := by
    simp only [Bool.or_eq_false_iff] at hND; exact hND.1
  cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => rw [hX] at h9; cases h9 | some _ =>
  simp only [hX] at h9
  cases hS : onnxInt64EnvLookup i64 nd.inputs[1]! with | none => rw [hS] at h9; cases h9 | some _ =>
  simp only [hS] at h9; revert h9
  refine except_ite_throw_jp fun _ => ?_; try dsimp -zetaHave only
  refine except_bind_cps fun _ _ h11 => ?_; try dsimp -zetaHave only at h11
  have hForm : ∃ y, env' = (nd.outputs[0]!, y) :: env := by
    split at h11
    · rename_i y _; cases h11; exact ⟨y, rfl⟩
    · cases h11
  have hNotI64 : (onnxInt64EnvLookup i64 nd.inputs[0]!).isSome = false := ctx.hDisj _ (by rw [hX]; rfl)
  obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common (bool_or_bne_out1 hIO) hNe hND' hForm
    ctx.hI64Out ctx.hQOut ctx.hDeqOut ctx.hDisj ctx.hFp16InEnv
  refine ⟨?_, hD', hF'⟩
  unfold evalOnnxNodeExtended
  simp only [bind, Except.bind, pure, Except.pure, mkBaseState, ctx.hDom, Bool.false_eq_true, ↓reduceIte,
    hFr, hOp, hNotI64, Bool.and_false, hR]

private theorem evalOnnxNode_slice_implies {opset fp16 q i64 i64' deq deq' env env' nd}
    (ctx : BaseNodeCtx opset fp16 q i64 i64' deq deq' env env' nd)
    (hOp : nd.opType = "Slice")
    (h4 : (evalOnnxSlice opset i64 env nd >>= fun e => pure (e, i64, deq)) = .ok (env', i64', deq')) :
    NodeImpliesGoal opset fp16 q i64 i64' deq deq' env env' nd := by
  revert h4
  refine except_bind_cps fun _ hSl hP => ?_
  cases hP
  have hSlUnf := hSl; unfold evalOnnxSlice at hSlUnf; revert hSlUnf
  refine except_ite_prop_throw_jp fun _ => ?_; try dsimp -zetaHave only
  refine except_ite_throw_jp fun hIO => ?_; try dsimp -zetaHave only
  refine except_ite_throw_jp fun _ => ?_; try dsimp -zetaHave only
  refine have_elim_cps (have_elim_cps (except_ite_throw_jp fun hNe => ?_)); try dsimp -zetaHave only
  refine except_ite_throw_jp fun hND h9 => ?_; try dsimp -zetaHave only at h9
  have hND' : (onnxValEnvLookup env nd.outputs[0]!).isSome = false := by
    simp only [Bool.or_eq_false_iff] at hND; exact hND.1
  cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => rw [hX] at h9; cases h9 | some x =>
  simp only [hX] at h9; revert h9
  refine except_bind_cps fun _ _ => except_bind_cps fun _ _ => ?_; try dsimp -zetaHave only
  refine except_ite_throw_jp fun _ => ?_; try dsimp -zetaHave only
  refine except_ite_prop_throw_jp fun _ h11 => ?_; try dsimp -zetaHave only at h11
  have hSliceTail : ∀ {m : Except String (Array Nat × Array Nat × Array Nat)},
      (m >>= fun p =>
        match evalSlice p.1 p.2.1 p.2.2 x with
        | some y => pure ((nd.outputs[0]!, y) :: env)
        | none => throw s!"evalOnnxNode: Slice evaluation failed for shape {x.shape}") = .ok env' →
      ∃ y, env' = (nd.outputs[0]!, y) :: env := by
    intro m hm; revert hm
    refine except_bind_cps fun _ _ h12 => ?_
    split at h12
    · rename_i y _; cases h12; exact ⟨y, rfl⟩
    · cases h12
  have hForm : ∃ y, env' = (nd.outputs[0]!, y) :: env := by
    split at h11
    · revert h11
      refine except_bind_cps fun _ _ => ?_; try dsimp -zetaHave only
      refine except_ite_throw_jp fun _ ha2 => ?_; (try simp only [except_bind_pure] at ha2)
      split at ha2
      · revert ha2
        refine except_bind_cps fun _ _ => ?_; try dsimp -zetaHave only
        refine except_ite_throw_jp fun _ hs2 => ?_; (try simp only [except_bind_pure] at hs2)
        exact hSliceTail hs2
      · (try simp only [except_bind_pure] at ha2); exact hSliceTail ha2
    · (try simp only [except_bind_pure] at h11)
      split at h11
      · revert h11
        refine except_bind_cps fun _ _ => ?_; try dsimp -zetaHave only
        refine except_ite_throw_jp fun _ hs2 => ?_; (try simp only [except_bind_pure] at hs2)
        exact hSliceTail hs2
      · (try simp only [except_bind_pure] at h11); exact hSliceTail h11
  have hNotI64 : (onnxInt64EnvLookup i64 nd.inputs[0]!).isSome = false := ctx.hDisj _ (by rw [hX]; rfl)
  obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common (bool_or_bne_out1 hIO) hNe hND' hForm
    ctx.hI64Out ctx.hQOut ctx.hDeqOut ctx.hDisj ctx.hFp16InEnv
  refine ⟨?_, hD', hF'⟩
  unfold evalOnnxNodeExtended
  simp only [bind, Except.bind, pure, Except.pure, mkBaseState, ctx.hDom, Bool.false_eq_true, ↓reduceIte,
    hFr, hOp, hNotI64, Bool.and_false, hSl]

private theorem evalOnnxNode_split_implies {opset fp16 q i64 i64' deq deq' env env' nd}
    (ctx : BaseNodeCtx opset fp16 q i64 i64' deq deq' env env' nd)
    (hOp : nd.opType = "Split")
    (h4 : (evalOnnxSplit opset i64 q deq env nd >>= fun e => pure (e, i64, deq)) = .ok (env', i64', deq')) :
    NodeImpliesGoal opset fp16 q i64 i64' deq deq' env env' nd := by
  revert h4
  refine except_bind_cps fun _ hSp hP => ?_
  cases hP
  unfold evalOnnxSplit at hSp; revert hSp
  refine except_ite_prop_throw_jp fun hOp13 => ?_; try dsimp -zetaHave only
  refine except_ite_throw_jp fun hInSz => ?_; try dsimp -zetaHave only
  refine except_ite_throw_jp fun hOutNe => ?_; try dsimp -zetaHave only
  refine except_bind_cps fun attrs hAttrs => except_bind_cps fun _ hSpFr h8b => ?_; try dsimp -zetaHave only at h8b
  cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => simp only [hX] at h8b; cases h8b | some x =>
  simp only [hX] at h8b; revert h8b
  refine except_ite_throw_jp fun hRank => ?_; try dsimp -zetaHave only
  refine have_elim_cps (have_elim_cps (except_ite_throw_jp fun hAxRng => ?_)); try dsimp -zetaHave only
  refine have_elim_cps (except_ite_throw_jp fun _ h10b => ?_); try dsimp -zetaHave only at h10b
  obtain ⟨hFr, hMemOut⟩ := checkSplitOutputsFresh_implies_state (fp16 := fp16) [] nd.outputs.toList hSpFr
  have hRankOk : (x.shape.length == 0 || !x.shape.all (· > 0)) = false := by
    cases hD : onnxShapeToDims? x.shape with
    | none => rw [hD] at hRank; cases hRank
    | some _ =>
      have hPos := onnxShapeToDims?_all_pos hD
      cases hS : x.shape with
      | nil => rw [hS] at hD; cases hD
      | cons _ _ =>
        rw [hS] at hPos
        rw [hPos]; rfl
  split at h10b
  · rename_i hHasSp
    cases hSpI : onnxInt64EnvLookup i64 nd.inputs[1]! with
    | none => rw [hSpI] at h10b; cases h10b
    | some _ =>
      simp only [hSpI] at h10b; revert h10b
      refine except_ite_throw_jp fun hSp1D h10c => ?_
      simp only [except_bind_pure] at h10c; revert h10c
      refine except_bind_cps fun _ hSizes h12 => ?_
      obtain ⟨hExtOut, hDomOut, hMonoOut⟩ := evalOnnxSplitOutputsAux_eq_extended _ _ _ _ _ _ h12
      refine ⟨?_, fun nm hL => (hDomOut nm hL).elim (ctx.hDisj nm) (fun hIn => (hMemOut nm hIn).2),
        fun nm hF => hMonoOut nm (ctx.hFp16InEnv nm hF)⟩
      unfold evalOnnxNodeExtended evalOnnxSplitExtended
      simp only [bind, Except.bind, pure, Except.pure, mkBaseState, ctx.hDom, Bool.false_eq_true, ↓reduceIte,
        hFr, hOp, hOp13, hInSz, hOutNe, hAttrs, hX, hRankOk, hAxRng, hHasSp, hSpI, hSp1D]
      rw [hSizes]; simp only [hExtOut]
  · rename_i hNoSp
    simp only [except_bind_pure] at h10b; revert h10b
    refine except_bind_cps fun _ hSizes h12 => ?_
    obtain ⟨hExtOut, hDomOut, hMonoOut⟩ := evalOnnxSplitOutputsAux_eq_extended _ _ _ _ _ _ h12
    refine ⟨?_, fun nm hL => (hDomOut nm hL).elim (ctx.hDisj nm) (fun hIn => (hMemOut nm hIn).2),
      fun nm hF => hMonoOut nm (ctx.hFp16InEnv nm hF)⟩
    unfold evalOnnxNodeExtended evalOnnxSplitExtended
    simp only [bind, Except.bind, pure, Except.pure, mkBaseState, ctx.hDom, Bool.false_eq_true, ↓reduceIte,
      hFr, hOp, hOp13, hInSz, hOutNe, hAttrs, hX, hRankOk, hAxRng, hNoSp]
    rw [hSizes]; simp only [hExtOut]

private theorem evalOnnxNode_unsqueeze_implies {opset fp16 q i64 i64' deq deq' env env' nd}
    (ctx : BaseNodeCtx opset fp16 q i64 i64' deq deq' env env' nd)
    (hOp : nd.opType = "Unsqueeze")
    (h4 : (evalOnnxUnsqueeze opset i64 env nd >>= fun e => pure (e, i64, deq)) = .ok (env', i64', deq')) :
    NodeImpliesGoal opset fp16 q i64 i64' deq deq' env env' nd := by
  revert h4
  refine except_bind_cps fun _ hU hP => ?_
  cases hP
  unfold evalOnnxUnsqueeze at hU; revert hU
  refine except_ite_prop_throw_jp fun hOp13 => ?_; try dsimp -zetaHave only
  refine except_ite_throw_jp fun hIO => ?_; try dsimp -zetaHave only
  refine except_ite_throw_jp fun hAttr0 => ?_; try dsimp -zetaHave only
  refine have_elim_cps (have_elim_cps (have_elim_cps (except_ite_throw_jp fun hNe => ?_))); try dsimp -zetaHave only
  refine except_ite_throw_jp fun hND h9 => ?_; try dsimp -zetaHave only at h9
  have hND' : (onnxValEnvLookup env nd.outputs[0]!).isSome = false := by
    simp only [Bool.or_eq_false_iff] at hND; exact hND.1
  cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => rw [hX] at h9; cases h9 | some x =>
  simp only [hX] at h9
  cases hAx : onnxInt64EnvLookup i64 nd.inputs[1]! with | none => rw [hAx] at h9; cases h9 | some axSpec =>
  simp only [hAx] at h9; revert h9
  refine except_ite_throw_jp fun hAx1D => ?_; try dsimp -zetaHave only
  refine except_bind_cps fun _ hResSh h11 => ?_; try dsimp -zetaHave only at h11
  unfold resolveOnnxUnsqueezeShape at hResSh; revert hResSh
  refine except_ite_throw_jp fun _ => ?_; try dsimp -zetaHave only
  refine except_ite_throw_jp fun hAxNe => ?_; try dsimp -zetaHave only
  refine have_elim_cps (except_ite_throw_jp fun _ => ?_); try dsimp -zetaHave only
  refine except_bind_cps fun sorted hSort => ?_; try dsimp -zetaHave only
  refine have_elim_cps (except_ite_throw_jp fun _ hR5 => ?_)
  cases hR5
  cases hEr : evalReshape (insertUnitAxesAux 0 sorted (x.shape.length + axSpec.values.size) x.shape).toArray x with
  | none => rw [hEr] at h11; cases h11
  | some y =>
    simp only [hEr, pure, Except.pure, Except.ok.injEq] at h11; subst h11
    have hNotI64 : (onnxInt64EnvLookup i64 nd.inputs[0]!).isSome = false := ctx.hDisj _ (by rw [hX]; rfl)
    obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common (bool_or_bne_out1 hIO) hNe hND' ⟨y, rfl⟩
      ctx.hI64Out ctx.hQOut ctx.hDeqOut ctx.hDisj ctx.hFp16InEnv
    have hExtAx : extractOnnxUnsqueezeAxes opset i64 nd = .ok axSpec.values := by
      unfold extractOnnxUnsqueezeAxes
      have hGe13 : opset ≥ 13 := by omega
      simp only [hGe13, ↓reduceIte, hIO, hAttr0, Bool.false_eq_true, hAx, hAx1D]; rfl
    refine ⟨?_, hD', hF'⟩
    unfold evalOnnxNodeExtended evalOnnxUnsqueezeExtended
    simp only [bind, Except.bind, pure, Except.pure, mkBaseState, ctx.hDom, Bool.false_eq_true, ↓reduceIte,
      hFr, hOp, hNotI64, Bool.and_false, hExtAx, hAxNe, hX, hSort, hEr]

private theorem evalOnnxNode_squeeze_implies {opset fp16 q i64 i64' deq deq' env env' nd}
    (ctx : BaseNodeCtx opset fp16 q i64 i64' deq deq' env env' nd)
    (hOp : nd.opType = "Squeeze")
    (h4 : (evalOnnxSqueeze opset i64 env nd >>= fun e => pure (e, i64, deq)) = .ok (env', i64', deq')) :
    NodeImpliesGoal opset fp16 q i64 i64' deq deq' env env' nd := by
  revert h4
  refine except_bind_cps fun _ hSq hP => ?_
  cases hP
  unfold evalOnnxSqueeze at hSq; revert hSq
  refine except_ite_prop_throw_jp fun hOp13 => ?_; try dsimp -zetaHave only
  refine except_ite_throw_jp fun hIO => ?_; try dsimp -zetaHave only
  refine except_ite_throw_jp fun hAttr0 => ?_; try dsimp -zetaHave only
  refine have_elim_cps (have_elim_cps (except_ite_throw_jp fun hNe => ?_)); try dsimp -zetaHave only
  refine except_ite_throw_jp fun hND h9 => ?_; try dsimp -zetaHave only at h9
  have hND' : (onnxValEnvLookup env nd.outputs[0]!).isSome = false := by
    simp only [Bool.or_eq_false_iff] at hND; exact hND.1
  cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => rw [hX] at h9; cases h9 | some x =>
  simp only [hX] at h9
  have hOut := bool_or_bne_out1 hIO
  have hNotI64 : (onnxInt64EnvLookup i64 nd.inputs[0]!).isSome = false := ctx.hDisj _ (by rw [hX]; rfl)
  have hGe13 : opset ≥ 13 := by omega
  split at h9
  · rename_i hHasAx
    cases hAx : onnxInt64EnvLookup i64 nd.inputs[1]! with
    | none => rw [hAx] at h9; cases h9
    | some axSpec =>
      simp only [hAx] at h9; revert h9
      refine except_ite_throw_jp fun hAx1D h9b => ?_
      simp only [except_bind_pure] at h9b; revert h9b
      refine except_bind_cps fun _ hResSh h11 => ?_
      unfold resolveOnnxSqueezeShape at hResSh; revert hResSh
      refine except_ite_throw_jp fun _ => ?_; try dsimp -zetaHave only
      refine except_ite_throw_jp fun hAxNe => ?_; try dsimp -zetaHave only
      refine except_bind_cps fun sorted hSort => ?_; try dsimp -zetaHave only
      refine except_ite_throw_jp fun hAll1 hR4 => ?_
      simp only [except_bind_pure] at hR4; revert hR4
      refine except_ite_throw_jp fun _ => ?_; try dsimp -zetaHave only
      refine except_ite_throw_jp fun _ hR6 => ?_
      cases hR6
      cases hEr : evalReshape (dropAxesFromShapeAux 0 sorted x.shape).toArray x with
      | none => rw [hEr] at h11; cases h11
      | some y =>
        simp only [hEr, pure, Except.pure, Except.ok.injEq] at h11; subst h11
        obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND' ⟨y, rfl⟩
          ctx.hI64Out ctx.hQOut ctx.hDeqOut ctx.hDisj ctx.hFp16InEnv
        have hExtAx : extractOnnxSqueezeAxes opset i64 nd = .ok (some axSpec.values) := by
          unfold extractOnnxSqueezeAxes
          simp only [hGe13, ↓reduceIte, hIO, hAttr0, Bool.false_eq_true, hHasAx, hAx, hAx1D]; rfl
        refine ⟨?_, hD', hF'⟩
        unfold evalOnnxNodeExtended evalOnnxSqueezeExtended
        simp only [bind, Except.bind, pure, Except.pure, mkBaseState, ctx.hDom, Bool.false_eq_true, Bool.and_false,
          ↓reduceIte, hFr, hOp, hNotI64, hExtAx, hAxNe, hX, hSort, hAll1, hEr]
  · rename_i hNoAx
    simp only [except_bind_pure] at h9; revert h9
    refine except_bind_cps fun _ hResSh h11 => ?_
    unfold resolveOnnxSqueezeShape at hResSh; revert hResSh
    refine except_ite_throw_jp fun _ hR1 => ?_
    simp only [except_bind_pure] at hR1; revert hR1
    refine except_ite_throw_jp fun _ => ?_; try dsimp -zetaHave only
    refine except_ite_throw_jp fun _ hR3 => ?_
    cases hR3
    cases hEr : evalReshape (x.shape.filter (· != 1)).toArray x with
    | none => rw [hEr] at h11; cases h11
    | some y =>
      simp only [hEr, pure, Except.pure, Except.ok.injEq] at h11; subst h11
      obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND' ⟨y, rfl⟩
        ctx.hI64Out ctx.hQOut ctx.hDeqOut ctx.hDisj ctx.hFp16InEnv
      have hExtAx : extractOnnxSqueezeAxes opset i64 nd = .ok none := by
        unfold extractOnnxSqueezeAxes
        simp only [hGe13, ↓reduceIte, hIO, hAttr0, Bool.false_eq_true, hNoAx]; rfl
      refine ⟨?_, hD', hF'⟩
      unfold evalOnnxNodeExtended evalOnnxSqueezeExtended
      simp only [bind, Except.bind, pure, Except.pure, mkBaseState, ctx.hDom, Bool.false_eq_true, ↓reduceIte,
        hFr, hOp, hNotI64, Bool.and_false, hExtAx, hX, hEr]

private theorem evalOnnxNode_pad_implies {opset fp16 q i64 i64' deq deq' env env' nd}
    (ctx : BaseNodeCtx opset fp16 q i64 i64' deq deq' env env' nd)
    (hOp : nd.opType = "Pad")
    (h4 : (evalOnnxPad opset fp16 i64 env nd >>= fun e => pure (e, i64, deq)) = .ok (env', i64', deq')) :
    NodeImpliesGoal opset fp16 q i64 i64' deq deq' env env' nd := by
  revert h4
  refine except_bind_cps fun _ hEv hP => ?_
  cases hP
  obtain ⟨hOut, hNe, hND, hForm⟩ := evalOnnxPad_out hEv
  obtain ⟨hFr, hD', hF'⟩ := extractOnnxSingleOut_common hOut hNe hND hForm
    ctx.hI64Out ctx.hQOut ctx.hDeqOut ctx.hDisj ctx.hFp16InEnv
  refine ⟨?_, hD', hF'⟩
  unfold evalOnnxNodeExtended
  simp only [bind, Except.bind, pure, Except.pure, mkBaseState, ctx.hDom, Bool.false_eq_true, ↓reduceIte, hFr, hOp, ctx.hOk]

-- ============================================================================
-- 4. Node & Graph Implication Theorems
-- ============================================================================

private theorem evalOnnxNode_implies_extended
    {opset : Int} {fp16 : List OnnxInitSpec} {q : OnnxQuantInitMap}
    {i64 i64' : OnnxInt64InitMap} {deq deq' : OnnxDeqWeightMap}
    {env env' : OnnxValEnv} {nd : OnnxNode}
    (hOpset : opset ≥ 7)
    (hDisj : ∀ nm, (onnxValEnvLookup env nm).isSome = true → (onnxInt64EnvLookup i64 nm).isSome = false)
    (hFp16InEnv : ∀ nm, (onnxFp16InitLookup fp16 nm).isSome = true → (onnxValEnvLookup env nm).isSome = true)
    (hOk : evalOnnxNode opset fp16 q i64 deq env nd = .ok (env', i64', deq')) :
    NodeImpliesGoal opset fp16 q i64 i64' deq deq' env env' nd := by
  have hUnf := hOk
  unfold evalOnnxNode at hUnf; revert hUnf
  refine except_ite_throw_jp fun hDom => ?_; try dsimp -zetaHave only
  refine except_bind_cps fun _ hDI64 => except_bind_cps fun _ hDQ => except_bind_cps fun _ hDDeq h4 => ?_
  have ctx : BaseNodeCtx opset fp16 q i64 i64' deq deq' env env' nd := {
    hDom, hOk,
    hI64Out := checkOutputsDisjointFromInt64_mem hDI64,
    hQOut := checkOutputsDisjointFromQuant_mem hDQ,
    hDeqOut := checkOutputsDisjointFromDeq_mem hDDeq,
    hDisj, hFp16InEnv
  }
  generalize hOp : nd.opType = opStr at h4
  split at h4
  -- Relu
  · revert h4
    refine except_ite_throw_jp fun hIO => ?_; try dsimp -zetaHave only
    refine except_ite_throw_jp fun _ => ?_; try dsimp -zetaHave only
    refine have_elim_cps (have_elim_cps (except_ite_throw_jp fun hNe => ?_)); try dsimp -zetaHave only
    refine except_ite_throw_jp fun hND h8 => ?_; try dsimp -zetaHave only at h8
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => rw [hX] at h8; cases h8 | some _ =>
    simp only [hX, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h8
    rcases h8 with ⟨rfl, rfl, rfl⟩
    exact evalOnnxNode_wild_direct ctx ⟨bool_or_bne_out1 hIO, hNe, hND, _, rfl⟩ (by rw [hOp]; decide)
  -- Clip
  · revert h4
    refine except_ite_throw_jp fun hIO => ?_; try dsimp -zetaHave only
    refine except_ite_throw_jp fun _ => ?_; try dsimp -zetaHave only
    refine have_elim_cps (have_elim_cps (have_elim_cps (have_elim_cps (except_ite_throw_jp fun hNe => ?_)))); try dsimp -zetaHave only
    refine except_ite_throw_jp fun hND h8 => ?_; try dsimp -zetaHave only at h8
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => rw [hX] at h8; cases h8 | some _ =>
    simp only [hX] at h8
    cases hMn : onnxValEnvLookup env nd.inputs[1]! with | none => rw [hMn] at h8; cases h8 | some _ =>
    simp only [hMn] at h8
    cases hMx : onnxValEnvLookup env nd.inputs[2]! with | none => rw [hMx] at h8; cases h8 | some _ =>
    simp only [hMx] at h8
    split at h8
    · revert h8; refine have_elim_cps (have_elim_cps (except_bind_cps fun _ _ hP => ?_)); cases hP
      exact evalOnnxNode_wild_direct ctx ⟨bool_or_bne_out1 hIO, hNe, hND, _, rfl⟩ (by rw [hOp]; decide)
    · cases h8
  · exact evalOnnxNode_binary_implies ctx (Or.inr (Or.inl ⟨hOp, rfl, rfl⟩)) h4
  · exact evalOnnxNode_binary_implies ctx (Or.inl ⟨hOp, rfl, rfl⟩) h4
  · exact evalOnnxNode_binary_implies ctx (Or.inr (Or.inr (Or.inl ⟨hOp, rfl, rfl⟩))) h4
  · exact evalOnnxNode_binary_implies ctx (Or.inr (Or.inr (Or.inr ⟨hOp, rfl, rfl⟩))) h4
  · exact evalOnnxNode_wild_single_out ctx h4 (fun _ => evalOnnxSigmoid_out) (by rw [hOp]; decide)
  · exact evalOnnxNode_wild_single_out ctx h4 (fun _ => evalOnnxTanh_out) (by rw [hOp]; decide)
  · exact evalOnnxNode_wild_single_out ctx h4 (fun _ => evalOnnxHardSigmoid_out) (by rw [hOp]; decide)
  · exact evalOnnxNode_wild_single_out ctx h4 (fun _ => evalOnnxHardSwish_out) (by rw [hOp]; decide)
  · exact evalOnnxNode_wild_single_out ctx h4 (fun _ => evalOnnxGelu_out) (by rw [hOp]; decide)
  · exact evalOnnxNode_wild_single_out ctx h4 (fun _ => evalOnnxReciprocal_out) (by rw [hOp]; decide)
  · exact evalOnnxNode_wild_single_out ctx h4 (fun _ => evalOnnxSqrt_out) (by rw [hOp]; decide)
  · exact evalOnnxNode_wild_single_out ctx h4 (fun _ => evalOnnxNeg_out) (by rw [hOp]; decide)
  · exact evalOnnxNode_dequantize_implies ctx hOp h4
  · exact evalOnnxNode_cast_implies hOpset ctx hOp h4
  · exact evalOnnxNode_gather_implies ctx hOp h4
  · exact evalOnnxNode_conv_implies ctx hOp h4
  · exact evalOnnxNode_gemm_implies ctx hOp h4
  -- GlobalAveragePool
  · revert h4
    refine except_ite_throw_jp fun hIO => ?_; try dsimp -zetaHave only
    refine except_ite_throw_jp fun _ => ?_; try dsimp -zetaHave only
    refine have_elim_cps (have_elim_cps (except_ite_throw_jp fun hNe => ?_)); try dsimp -zetaHave only
    refine except_ite_throw_jp fun hND h8 => ?_; try dsimp -zetaHave only at h8
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => rw [hX] at h8; cases h8 | some _ =>
    simp only [hX] at h8
    split at h8
    · revert h8; refine except_ite_throw_jp fun _ h9 => ?_; try dsimp -zetaHave only at h9
      split at h9
      · rename_i y _; cases h9
        exact evalOnnxNode_wild_direct ctx ⟨bool_or_bne_out1 hIO, hNe, hND, y, rfl⟩ (by rw [hOp]; decide)
      · cases h9
    · cases h8
  · exact evalOnnxNode_wild_single_out ctx h4 (fun _ => evalOnnxReduceMean_out) (by rw [hOp]; decide)
  · exact evalOnnxNode_wild_single_out ctx h4 (fun _ => evalOnnxSoftmax_out) (by rw [hOp]; decide)
  · exact evalOnnxNode_wild_single_out ctx h4 (fun _ => evalOnnxLayerNorm_out) (by rw [hOp]; decide)
  · exact evalOnnxNode_wild_single_out ctx h4 (fun _ => evalOnnxRmsNorm_out) (by rw [hOp]; decide)
  · exact evalOnnxNode_wild_single_out ctx h4 (fun _ => evalOnnxGroupNorm_out) (by rw [hOp]; decide)
  · exact evalOnnxNode_wild_single_out ctx h4 (fun _ => evalOnnxBatchNorm_out) (by rw [hOp]; decide)
  · exact evalOnnxNode_wild_single_out ctx h4 (fun _ => evalOnnxPool_out) (by rw [hOp]; decide)
  · exact evalOnnxNode_wild_single_out ctx h4 (fun _ => evalOnnxPool_out) (by rw [hOp]; decide)
  -- Flatten
  · revert h4
    refine except_ite_throw_jp fun hIO => ?_; try dsimp -zetaHave only
    refine except_bind_cps fun _ _ => ?_; try dsimp -zetaHave only
    refine have_elim_cps (have_elim_cps (except_ite_throw_jp fun hNe => ?_)); try dsimp -zetaHave only
    refine except_ite_throw_jp fun hND h8 => ?_; try dsimp -zetaHave only at h8
    cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => rw [hX] at h8; cases h8 | some _ =>
    simp only [hX] at h8
    split at h8
    · revert h8
      refine except_ite_throw_jp fun _ => ?_; try dsimp -zetaHave only
      refine have_elim_cps (except_ite_throw_jp fun _ h10 => ?_); try dsimp -zetaHave only at h10
      split at h10
      · rename_i y _; cases h10
        exact evalOnnxNode_wild_direct ctx ⟨bool_or_bne_out1 hIO, hNe, hND, y, rfl⟩ (by rw [hOp]; decide)
      · cases h10
    · cases h8
  · exact evalOnnxNode_concat_implies ctx hOp h4
  · exact evalOnnxNode_reshape_implies ctx hOp h4
  · exact evalOnnxNode_wild_single_out ctx h4 (fun _ => evalOnnxTranspose_out) (by rw [hOp]; decide)
  · exact evalOnnxNode_slice_implies ctx hOp h4
  · exact evalOnnxNode_split_implies ctx hOp h4
  · exact evalOnnxNode_unsqueeze_implies ctx hOp h4
  · exact evalOnnxNode_squeeze_implies ctx hOp h4
  · exact evalOnnxNode_pad_implies ctx hOp h4
  · exact evalOnnxNode_wild_single_out ctx h4 (fun _ => evalOnnxMatMul_out) (by rw [hOp]; decide)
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
    evalOnnxNodesExtended opset (mkBaseState fp16 q i64 deq env) nodes =
      .ok (mkBaseState fp16 q i64F deqF envF) := by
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
    unfold evalOnnxGraphExtended at hExtUnf; revert hExtUnf
    refine except_bind_cps fun ⟨fp16', i64', q', f32'⟩ hF32' => ?_
    rw [hF32] at hF32'; cases hF32'
    refine except_bind_cps fun inSpecs hInSpecs => ?_; try dsimp -zetaHave only
    refine except_ite_throw_jp fun hOutsNe => ?_; try dsimp -zetaHave only
    refine except_bind_cps fun envIn hBuildIn => ?_; try dsimp -zetaHave only
    refine have_elim_cps (have_elim_cps (except_bind_cps fun stF hNodesExt => ?_))
    refine except_bind_cps fun outList hCollect hPure => ?_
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
        | some _ =>
          have hMemI64 : nm ∈ int64Inits.map (·.1) := onnxInt64EnvLookup_isSome_mem int64Inits nm (by rw [hI]; rfl)
          have hF32Copy := hF32
          unfold extractOnnxAllInitSpecsWithF32 at hF32Copy
          obtain ⟨⟨fp16L, i64L, qL, f32L⟩, hAux, hP⟩ := except_bind_ok hF32Copy
          cases hP
          have hNotFp16 : nm ∉ fp16L.map (·.name) := fun hM =>
            (extractOnnxAllInitSpecsWithF32Aux_props _ _ hAux).2.2 nm hM hMemI64
          unfold extractOnnxInputSpecs at hInSpecs
          rw [hF32] at hInSpecs; revert hInSpecs
          refine except_bind_cps fun _ hEq => ?_; cases hEq
          refine except_ite_throw_jp fun _ => ?_; try dsimp -zetaHave only
          refine have_elim_cps (except_bind_cps fun inL hInAux hInP => ?_)
          cases hInP
          have hNotInSpecs : nm ∉ inL.map (·.name) :=
            extractOnnxInputSpecsAux_disjoint _ _ hInAux nm
              (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hMemI64)))
          have hNoneIn : onnxValEnvLookup envIn nm = none :=
            onnxValEnvLookup_buildOnnxInputEnv_none _ _ _ hBuildIn rfl hNotInSpecs
          have hNone0 : onnxValEnvLookup (buildOnnxInitEnv fp16L envIn) nm = none :=
            onnxValEnvLookup_buildOnnxInitEnv_none _ _ hNoneIn hNotFp16
          rw [hNone0] at hL; cases hL
      have hFp16_0 : ∀ nm, (onnxFp16InitLookup fp16Inits.toList nm).isSome = true →
          (onnxValEnvLookup (buildOnnxInitEnv fp16Inits.toList envIn) nm).isSome = true :=
        fun nm hM => onnxValEnvLookup_buildOnnxInitEnv_isSome_of_mem fp16Inits.toList envIn nm hM
      have hNodesEq := evalOnnxNodes_implies_extended opset fp16Inits.toList quantInits int64Inits []
        (buildOnnxInitEnv fp16Inits.toList envIn) g.nodes.toList hOpset hDisj0 hFp16_0 hStd
      rw [hNodesEq] at hNodesExt
      cases hNodesExt
      simp only [hCollect, pure, Except.pure]

end Vane.Proofs.E2E
