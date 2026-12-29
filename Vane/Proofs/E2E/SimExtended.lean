module

import Vane.Proofs.E2E.SimExtendedViews
import Vane.Proofs.E2E.SimExtendedRuntime
import Vane.Proofs.E2E.SimDenseAct
import Vane.Proofs.E2E.SimDenseNorm
import Vane.Proofs.E2E.SimDenseResize
import Vane.Proofs.E2E.SimDenseConvT1DSim
import Vane.Proofs.E2E.SimTrig
import Vane.Proofs.E2E.SimReflectPad
import Vane.Proofs.E2E.SimDilatedConv1D
import Vane.Proofs.E2E.Sim
import Vane.Proofs.E2E.SimExtendedBase
import Vane.Proofs.E2E.SimExtendedBaseLiftFinal
import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimExtendedBaseImplies
import Vane.Proofs.E2E.SimExtendedHelpers.MaterializeCoords
public import Vane.Proofs.E2E.SimExtendedOps.Core
import Vane.Proofs.E2E.SimExtendedOps

public section

/-!
# Master Extended ONNX Lowering Simulation (`Vane.Proofs.E2E.SimExtended`)

Unifies all extended ONNX lowering proofs (`SimExtendedOps`, `SimExtendedRuntime`,
`SimExtendedViews`, `SimDense*`, `SimTrig`, `SimReflectPad`, `SimDeinterleave1D`,
`SimDilatedConv1D`, and legacy `Sim.lowerOnnxNode_step_sim`) into:
- `lowerOnnxNodeExtended_sim` (single-node simulation against `evalOnnxNodeExtended`),
- `lowerOnnxNodesExtended_sim` (whole-list induction against `evalOnnxNodesExtended`),
- `resolveOnnxOutputs_ext_sim` (output resolution lifting `collectOnnxOutputs`).
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 1. General Helpers for Legacy Delegation & Materialization Composition
-- ============================================================================

private theorem checkOutputsFreshInLowerState_of_eval {st : LowerState} {evalSt : OnnxEvalState}
    {envCore : Env CoreQuantScalar}
    (hRel : LowerStateRel st evalSt envCore) (seen outs : List String)
    (hFresh : checkOutputsFreshInState evalSt seen outs = .ok ()) :
    checkOutputsFreshInLowerState st seen outs = .ok () := by
  induction outs generalizing seen with
  | nil => rfl
  | cons nm rest ih =>
    unfold checkOutputsFreshInState at hFresh
    unfold checkOutputsFreshInLowerState
    by_cases hE : nm.isEmpty = true
    · simp only [hE, ↓reduceIte] at hFresh; cases hFresh
    · have hEF := Bool.eq_false_iff.mpr hE
      simp only [hEF, Bool.false_eq_true, ↓reduceIte] at hFresh ⊢
      have hBoundEq : isNameBoundInLowerState st nm = isNameBoundInState evalSt nm := by
        unfold isNameBoundInLowerState isNameBoundInState
        rw [hRel.envDom nm, hRel.int64InitsEq, hRel.quantInitsEq, hRel.f32InitsEq, hRel.deqRel.1 nm]
      by_cases hDup : (seen.contains nm || isNameBoundInState evalSt nm) = true
      · simp only [hDup, ↓reduceIte] at hFresh; cases hFresh
      · have hDupF := Bool.eq_false_iff.mpr hDup
        simp only [hDupF, Bool.false_eq_true, ↓reduceIte] at hFresh
        rw [hBoundEq, hDupF]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih (nm :: seen) hFresh

private theorem onnxFp16InitLookup_filter_sub (mp : OnnxLowerMap) (inits : List OnnxInitSpec)
    (nm : String) (sp : OnnxInitSpec)
    (h : onnxFp16InitLookup (filterInitSpecsInMp mp inits) nm = some sp) :
    onnxFp16InitLookup inits nm = some sp := by
  have hEq : ∀ l : List OnnxInitSpec, onnxFp16InitLookup l nm = lookupOnnxInitSpec l nm := by
    intro l
    induction l with
    | nil => rfl
    | cons s rest ih =>
      unfold onnxFp16InitLookup lookupOnnxInitSpec
      by_cases hN : (s.name == nm) = true
      · simp [hN]
      · simp [Bool.eq_false_iff.mpr hN, ih]
  rw [hEq] at h ⊢
  unfold filterInitSpecsInMp at h
  rw [lookupOnnxInitSpec_filter_name inits (fun n => (lookupLowerMap mp n).isSome) nm] at h
  cases hIn : (lookupLowerMap mp nm).isSome with
  | false => simp [hIn] at h
  | true => simp only [hIn, ↓reduceIte] at h; exact h

/-- `evalOnnxNode` is independent of `fp16Inits` for all ops that do not inspect `fp16Inits`
    (everything outside `DequantizeLinear`, `Gather`, `Conv`, `GroupNormalization`,
    `BatchNormalization`, `Pad`, and quantized `Gemm`). -/
private theorem evalOnnxNode_fp16Inits_irrel
    {opset : Int} {fp16_1 fp16_2 : List OnnxInitSpec}
    {q : OnnxQuantInitMap} {i64 : OnnxInt64InitMap} {deq : OnnxDeqWeightMap}
    {env : OnnxValEnv} {nd : OnnxNode}
    (hIrrel :
      (nd.opType ≠ "DequantizeLinear" ∧ nd.opType ≠ "Gather" ∧ nd.opType ≠ "Conv" ∧
       nd.opType ≠ "Gemm" ∧ nd.opType ≠ "GroupNormalization" ∧ nd.opType ≠ "BatchNormalization" ∧
       nd.opType ≠ "Pad") ∨
      (nd.opType = "Gemm" ∧ (decide (nd.inputs.size ≥ 2) && (onnxDeqWeightLookup deq nd.inputs[1]!).isSome) = false)) :
    evalOnnxNode opset fp16_1 q i64 deq env nd = evalOnnxNode opset fp16_2 q i64 deq env nd := by
  unfold evalOnnxNode
  cases hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases h1 : checkOutputsDisjointFromInt64 i64 nd.outputs.toList with
    | error _ => rfl
    | ok _ =>
      cases h2 : checkOutputsDisjointFromQuant q nd.outputs.toList with
      | error _ => rfl
      | ok _ =>
        cases h3 : checkOutputsDisjointFromDeq deq nd.outputs.toList with
        | error _ => rfl
        | ok _ =>
          simp only [bind, Except.bind]
          rcases hIrrel with ⟨h1', h2', h3', h4', h5', h6', h7'⟩ | ⟨hGemm, hNoDeq⟩
          · generalize hOp : nd.opType = opStr at h1' h2' h3' h4' h5' h6' h7' ⊢
            split
            all_goals first
              | rfl
              | exact absurd rfl h1'
              | exact absurd rfl h2'
              | exact absurd rfl h3'
              | exact absurd rfl h4'
              | exact absurd rfl h5'
              | exact absurd rfl h6'
              | exact absurd rfl h7'
          · rw [hGemm]
            simp only [hNoDeq, Bool.false_eq_true, ↓reduceIte]

private theorem ite_bool_eq_of {α : Type} {c : Bool} {t e r : α}
    (ht : c = true → t = r) (he : c = false → e = r) :
    (if c = true then t else e) = r := by
  cases hc : c
  · simp [he hc]
  · simp [ht hc]

/-- Whenever legacy `evalOnnxNode` succeeds on any op routed to the legacy lowering path,
    `evalOnnxNodeExtended` succeeds with the exact same updated state. -/
private theorem evalOnnxNode_implies_extended
    {opset : Int} {evalSt : OnnxEvalState} {nd : OnnxNode}
    {env' : OnnxValEnv} {i64' : OnnxInt64InitMap} {deq' : OnnxDeqWeightMap}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInState evalSt [] nd.outputs.toList = .ok ())
    (hNotI64 : (decide (nd.inputs.size ≥ 1) && (onnxInt64EnvLookup evalSt.int64Inits nd.inputs[0]!).isSome) = false)
    (hNotExt : nd.opType ≠ "Constant" ∧ nd.opType ≠ "Shape" ∧ nd.opType ≠ "Identity" ∧
      nd.opType ≠ "Cast" ∧ nd.opType ≠ "ConstantOfShape" ∧ nd.opType ≠ "Expand" ∧
      nd.opType ≠ "Erf" ∧ nd.opType ≠ "Pow" ∧ nd.opType ≠ "Reshape" ∧
      nd.opType ≠ "Unsqueeze" ∧ nd.opType ≠ "Squeeze" ∧ nd.opType ≠ "Split" ∧
      nd.opType ≠ "Slice")
    (hGatherCond : nd.opType = "Gather" →
      match onnxInt64EnvLookup evalSt.int64Inits nd.inputs[1]! with
      | some idxSpec => ¬(idxSpec.shape.length ≤ 1)
      | none => True)
    (hEv : evalOnnxNode opset evalSt.fp16Inits evalSt.quantInits evalSt.int64Inits evalSt.deqEnv evalSt.env nd =
      .ok (env', i64', deq')) :
    evalOnnxNodeExtended opset evalSt nd =
      .ok { evalSt with env := env', int64Inits := i64', deqEnv := deq' } := by
  have hUnf := hEv
  unfold evalOnnxNode at hUnf
  obtain ⟨_, ha1⟩ := except_ite_throw_any hUnf
  obtain ⟨_, _, ha2⟩ := except_bind_ok ha1
  obtain ⟨_, _, ha3⟩ := except_bind_ok ha2
  obtain ⟨_, _, ha4⟩ := except_bind_ok ha3
  unfold evalOnnxNodeExtended
  simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte, hFresh]
  rcases hNotExt with ⟨hC, hSh, hId, hCa, hCos, hEx, hEr, hPo, hRs, hUn, hSq, hSp, hSl⟩
  generalize hOp : nd.opType = opStr at hC hSh hId hCa hCos hEx hEr hPo hRs hUn hSq hSp hSl hGatherCond hEv ha4 ⊢
  split
  · exact absurd rfl hC
  · exact absurd rfl hSh
  · exact absurd rfl hId
  · exact absurd rfl hCa
  · exact absurd rfl hCos
  · exact absurd rfl hEx
  · exact absurd rfl hEr
  · exact absurd rfl hPo
  -- Gather
  · obtain ⟨deq1, hPal, hP⟩ := except_bind_ok ha4
    cases hP
    have hIO : (nd.inputs.size != 2 || nd.outputs.size != 1) = false := by
      have hU := hPal; unfold evalOnnxGatherPal at hU; exact (except_ite_throw_any hU).1
    have hIn2 : nd.inputs.size = 2 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.1
    have hNotI64_0 : (onnxInt64EnvLookup evalSt.int64Inits nd.inputs[0]!).isSome = false := by
      have hG1 : nd.inputs.size ≥ 1 := by omega
      simpa [hG1] using hNotI64
    have hGC := hGatherCond rfl
    unfold evalOnnxGatherExtended
    simp only [bind, Except.bind, pure, Except.pure, hIO, hNotI64_0, Bool.false_eq_true, ↓reduceIte]
    cases hIdx : onnxInt64EnvLookup evalSt.int64Inits nd.inputs[1]! with
    | none => simp only [hPal]
    | some idxSpec =>
      rw [hIdx] at hGC
      simp only [hGC, ↓reduceIte, hPal]
  -- Add
  · obtain ⟨env1, hBin, hP⟩ := except_bind_ok ha4; cases hP
    simp only [hNotI64, Bool.false_eq_true, ↓reduceIte, hBin]
  -- Sub
  · obtain ⟨env1, hBin, hP⟩ := except_bind_ok ha4; cases hP
    simp only [hNotI64, Bool.false_eq_true, ↓reduceIte, hBin]
  -- Mul
  · obtain ⟨env1, hBin, hP⟩ := except_bind_ok ha4; cases hP
    simp only [hNotI64, Bool.false_eq_true, ↓reduceIte, hBin]
  -- Div
  · obtain ⟨env1, hBin, hP⟩ := except_bind_ok ha4; cases hP
    simp only [hNotI64, Bool.false_eq_true, ↓reduceIte, hBin]
  -- Concat
  · obtain ⟨env1, hCat, hP⟩ := except_bind_ok ha4; cases hP
    simp only [hNotI64, Bool.false_eq_true, ↓reduceIte, hCat]
  · exact absurd rfl hRs
  · exact absurd rfl hSl
  · exact absurd rfl hUn
  · exact absurd rfl hSq
  · exact absurd rfl hSp
  -- Conv
  · refine ite_bool_eq_of (fun _ => ?_) (fun h3QF => ?_)
    · rw [hEv]
    · have hBoth := Bool.or_eq_false_iff.mp h3QF
      have h3F := hBoth.1
      have hQF := hBoth.2
      simp only [h3F, hQF, Bool.false_eq_true, ↓reduceIte] at ha4
      obtain ⟨env1, hC2, hP⟩ := except_bind_ok ha4; cases hP
      simp only [hC2]
  -- Pad
  · rw [hEv]
  -- Dense/spatial/trigonometric extended ops (rejected by legacy `evalOnnxNode`)
  · cases ha4
  · cases ha4
  · cases ha4
  · cases ha4
  · cases ha4
  · cases ha4
  · cases ha4
  · cases ha4
  · cases ha4
  · cases ha4
  · cases ha4
  -- Wildcard (all other ops call `evalOnnxNode` directly)
  · rw [hEv]

/-- Compose `materializeStaticListToMp` with a legacy `lowerOnnxNode` step. -/
private theorem delegateLegacyLower_sim
    {opset : Int} {st stM : LowerState} {matNds nds : List (IRNode CoreOp)} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    {nv1 : Nat} {mp1 : OnnxLowerMap} {i64' : OnnxInt64InitMap} {deq1 : OnnxDeqLowerMap}
    {initsForOp : List OnnxInitSpec}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hNotI64 : (decide (nd.inputs.size ≥ 1) && (onnxInt64EnvLookup st.int64Inits nd.inputs[0]!).isSome) = false)
    (hNotExt : nd.opType ≠ "Constant" ∧ nd.opType ≠ "Shape" ∧ nd.opType ≠ "Identity" ∧
      nd.opType ≠ "Cast" ∧ nd.opType ≠ "ConstantOfShape" ∧ nd.opType ≠ "Expand" ∧
      nd.opType ≠ "Erf" ∧ nd.opType ≠ "Pow" ∧ nd.opType ≠ "Reshape" ∧
      nd.opType ≠ "Unsqueeze" ∧ nd.opType ≠ "Squeeze" ∧ nd.opType ≠ "Split" ∧
      nd.opType ≠ "Slice")
    (hGatherCond : nd.opType = "Gather" →
      match onnxInt64EnvLookup st.int64Inits nd.inputs[1]! with
      | some idxSpec => ¬(idxSpec.shape.length ≤ 1)
      | none => True)
    (hMat : materializeStaticListToMp st nd.inputs.toList = (stM, matNds))
    (hInits :
      (initsForOp = filterInitSpecsInMp stM.mp stM.fp16Inits) ∨
      (initsForOp = filterInitSpecsInMp stM.mp (stM.constSpecs ++ stM.fp16Inits) ∧
        ((nd.opType ≠ "DequantizeLinear" ∧ nd.opType ≠ "Gather" ∧ nd.opType ≠ "Conv" ∧
          nd.opType ≠ "Gemm" ∧ nd.opType ≠ "GroupNormalization" ∧ nd.opType ≠ "BatchNormalization" ∧
          nd.opType ≠ "Pad") ∨
         (nd.opType = "Gemm" ∧ (decide (nd.inputs.size ≥ 2) && (onnxDeqWeightLookup evalSt.deqEnv nd.inputs[1]!).isSome) = false))))
    (hStep : lowerOnnxNode opset initsForOp stM.int64Inits stM.quantInits stM.nextVid stM.mp stM.deqMp nd =
      .ok (nv1, mp1, i64', deq1, nds))
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st
      { stM with nextVid := nv1, mp := mp1, int64Inits := i64', deqMp := deq1 }
      nd (matNds ++ nds) evalSt envCore := by
  obtain ⟨hFreshEval, hOutProps⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  obtain ⟨envCoreM, _, hNoLutM, hEvMat, _, hRelM, hNNM⟩ := materializeStaticListToMp_sim hMat hRel
  have hFreshM : checkOutputsFreshInLowerState stM [] nd.outputs.toList = .ok () :=
    checkOutputsFreshInLowerState_of_eval hRelM [] nd.outputs.toList hFreshEval
  have hInitSub : InitEnvMatch initsForOp (restrictOnnxValEnv stM.mp evalSt.env) := by
    rcases hInits with rfl | ⟨rfl, _⟩
    · exact initEnvMatch_filter_restricted hRelM.fp16InitsMatch
    · exact initEnvMatch_filter_restricted (initEnvMatch_append hRelM.constSpecsMatch hRelM.fp16InitsMatch)
  have hNotI64E : (decide (nd.inputs.size ≥ 1) && (onnxInt64EnvLookup evalSt.int64Inits nd.inputs[0]!).isSome) = false := by
    rw [← hRel.int64InitsEq]; exact hNotI64
  have hGatherCondE : nd.opType = "Gather" →
      match onnxInt64EnvLookup evalSt.int64Inits nd.inputs[1]! with
      | some idxSpec => ¬(idxSpec.shape.length ≤ 1)
      | none => True := by
    rw [← hRel.int64InitsEq]; exact hGatherCond
  have hLift : LowerOnnxNodeExtResult opset stM
      { stM with nextVid := nv1, mp := mp1, int64Inits := i64', deqMp := deq1 }
      nd nds evalSt envCoreM :=
    liftLegacyStep_sim hRelM hFreshM hInitSub hStep (fun {envSub' deqEnv1} hEvSub => by
      have hEvSub2 : ∃ fp16Sub,
          (∀ nm sp, onnxFp16InitLookup fp16Sub nm = some sp → onnxFp16InitLookup evalSt.fp16Inits nm = some sp) ∧
          evalOnnxNode opset fp16Sub stM.quantInits stM.int64Inits evalSt.deqEnv
            (restrictOnnxValEnv stM.mp evalSt.env) nd = .ok (envSub', i64', deqEnv1) := by
        rcases hInits with rfl | ⟨rfl, hIrrel⟩
        · refine ⟨filterInitSpecsInMp stM.mp stM.fp16Inits, fun nm sp hLu => ?_, hEvSub⟩
          rw [← hRelM.fp16InitsEq]
          exact onnxFp16InitLookup_filter_sub stM.mp stM.fp16Inits nm sp hLu
        · refine ⟨[], (fun _ _ h => by cases h), ?_⟩
          rw [evalOnnxNode_fp16Inits_irrel hIrrel] at hEvSub
          exact hEvSub
      obtain ⟨fp16Sub, hFpSub, hEvSub'⟩ := hEvSub2
      have hExt : OnnxNodeEnvExtends fp16Sub evalSt.fp16Inits
          (restrictOnnxValEnv stM.mp evalSt.env) evalSt.env nd.outputs.toList := by
        unfold OnnxNodeEnvExtends
        exact ⟨hFpSub,
          (fun nm tv h => by rw [onnxValEnvLookup_restrictOnnxValEnv] at h; split at h <;> first | exact h | cases h),
          (fun nm hm => by rw [(isNameBoundInState_false_parts (hOutProps nm hm).2).1]; rfl)⟩
      obtain ⟨added, hSubEq, hMem, hEvFull⟩ := evalOnnxNode_env_lift hExt hEvSub'
      refine ⟨added, hSubEq, hMem, ?_⟩
      rw [hRelM.quantInitsEq, hRelM.int64InitsEq] at hEvFull
      have hEvExt := evalOnnxNode_implies_extended hDom hFreshEval hNotI64E hNotExt hGatherCondE hEvFull
      exact hEvExt)
  rcases hLift with ⟨evalSt', envCore', hEvExt, hEvNds, hRel', hNN'⟩
  refine ⟨evalSt', envCore', hEvExt, ?_, hRel', fun hNN => ?_⟩
  · rw [evalNodes_append, hEvMat]; exact hEvNds
  · obtain ⟨hCoreNds, hNNOut⟩ := hNN' (hNNM hNN)
    refine ⟨?_, hNNOut⟩
    rw [evalNodes_append, evalNodes_onnx_eq_core_of_no_lut envCore matNds hNoLutM, hEvMat]
    exact hCoreNds

-- ============================================================================
-- 2. Master Single-Node Simulation (`lowerOnnxNodeExtended_sim`)
-- ============================================================================

/-- Complete 0-ULP single-node simulation of `lowerOnnxNodeExtended` against `evalOnnxNodeExtended`
    covering all compile-time ops, static INT64 shape-graph ops, zero-Float FP16 constant folding,
    new extended runtime ops, rank-5 symbolic view chains, patchify Conv2D, and all 38 legacy ops. -/
theorem lowerOnnxNodeExtended_sim
    {opset : Int} {st st' : LowerState} {nds : List (IRNode CoreOp)} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hStep : lowerOnnxNodeExtended opset st nd = .ok (st', nds))
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st st' nd nds evalSt envCore := by
  unfold lowerOnnxNodeExtended at hStep
  obtain ⟨hDom, h1⟩ := except_ite_throw_any hStep
  obtain ⟨⟨⟩, hFresh, h2⟩ := except_bind_ok h1
  -- Section 1: Pure compile-time metadata / shape / constant / identity / cast ops
  split at h2
  · rename_i hC
    obtain ⟨st1, hSub, hP⟩ := except_bind_ok h2; cases hP
    exact lowerConstant_sim hDom hFresh hC hSub hRel
  · rename_i hSh
    obtain ⟨st1, hSub, hP⟩ := except_bind_ok h2; cases hP
    exact lowerShape_sim hDom hFresh hSh hSub hRel
  · rename_i hId
    obtain ⟨st1, hSub, hP⟩ := except_bind_ok h2; cases hP
    exact lowerIdentity_sim hDom hFresh hId hSub hRel
  · rename_i hCa
    obtain ⟨st1, hSub, hP⟩ := except_bind_ok h2; cases hP
    exact lowerCastExtended_sim hDom hFresh hCa hSub hRel
  · rename_i hCos
    obtain ⟨st1, hSub, hP⟩ := except_bind_ok h2; cases hP
    exact lowerConstantOfShape_sim hDom hFresh hCos hSub hRel
  rename_i _ hC hSh hId hCa hCos
  -- Section 2: Static INT64 shape-graph ops
  by_cases hI64 : (decide (nd.inputs.size ≥ 1) && (onnxInt64EnvLookup st.int64Inits nd.inputs[0]!).isSome) = true
  · simp only [hI64, ↓reduceIte] at h2
    have hNdsNil : nds = [] := by
      split at h2
      all_goals first
        | (obtain ⟨_, _, hP⟩ := except_bind_ok h2; cases hP; rfl)
        | cases h2
    subst hNdsNil
    exact lowerInt64Op_sim hDom hFresh hI64 ⟨hC, hSh, hId, hCa, hCos⟩ h2 hRel
  have hNotI64 := Bool.eq_false_iff.mpr hI64
  simp only [hNotI64, Bool.false_eq_true, ↓reduceIte] at h2
  -- Section 3: Zero-Float compile-time FP16 constant folding
  cases hFold : tryFoldFp16Const opset st nd with
  | some stFolded =>
    simp only [hFold, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
    rcases h2 with ⟨rfl, rfl⟩
    exact tryFoldFp16Const_sim hDom hFresh hNotI64 hFold hRel
  | none =>
    simp only [hFold] at h2
    -- Section 4: Runtime ops
    have hDirectLegacy : ∀ (opName : String), nd.opType = opName →
        opName ≠ "Constant" ∧ opName ≠ "Shape" ∧ opName ≠ "Identity" ∧
        opName ≠ "Cast" ∧ opName ≠ "ConstantOfShape" ∧ opName ≠ "Expand" ∧
        opName ≠ "Erf" ∧ opName ≠ "Pow" ∧ opName ≠ "Reshape" ∧
        opName ≠ "Unsqueeze" ∧ opName ≠ "Squeeze" ∧ opName ≠ "Split" ∧
        opName ≠ "Slice" ∧ opName ≠ "Gather" →
        (let (stM, matNds) := materializeStaticListToMp st nd.inputs.toList
         let initsM := filterInitSpecsInMp stM.mp stM.fp16Inits
         do
           let (nv1, mp1, i64', deq1, nds1) ←
             lowerOnnxNode opset initsM stM.int64Inits stM.quantInits stM.nextVid stM.mp stM.deqMp nd
           pure ({ stM with nextVid := nv1, mp := mp1, int64Inits := i64', deqMp := deq1 }, matNds ++ nds1)) =
          .ok (st', nds) →
        LowerOnnxNodeExtResult opset st st' nd nds evalSt envCore := by
      intro opName hOp ⟨h1, h2', h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ hStep
      have hNotExt : nd.opType ≠ "Constant" ∧ nd.opType ≠ "Shape" ∧ nd.opType ≠ "Identity" ∧
          nd.opType ≠ "Cast" ∧ nd.opType ≠ "ConstantOfShape" ∧ nd.opType ≠ "Expand" ∧
          nd.opType ≠ "Erf" ∧ nd.opType ≠ "Pow" ∧ nd.opType ≠ "Reshape" ∧
          nd.opType ≠ "Unsqueeze" ∧ nd.opType ≠ "Squeeze" ∧ nd.opType ≠ "Split" ∧
          nd.opType ≠ "Slice" := by
        rw [hOp]; exact ⟨h1, h2', h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
      cases hMat : materializeStaticListToMp st nd.inputs.toList with
      | mk stM matNds =>
        simp only [hMat] at hStep
        obtain ⟨⟨nv1, mp1, i64', deq1, nds1⟩, hLeg, hP⟩ := except_bind_ok hStep; cases hP
        exact delegateLegacyLower_sim hDom hFresh hNotI64 hNotExt
          (fun h => False.elim (h14 (hOp.symm.trans h))) hMat (Or.inl rfl) hLeg hRel
    split at h2
    · rename_i hEr
      obtain ⟨⟨nv1, mp1, nds1⟩, hSub, hP⟩ := except_bind_ok h2; cases hP
      exact lowerErf_sim hDom hFresh hEr hSub hRel
    · rename_i hPo
      exact lowerPow_sim hDom hFresh hPo h2 hRel
    · rename_i hEx
      exact lowerExpandFp16_sim hDom hFresh hNotI64 hEx h2 hRel
    · rename_i hGa
      by_cases hIn2 : (nd.inputs.size == 2) = true
      · simp only [hIn2, ↓reduceIte] at h2
        cases hIdx : onnxInt64EnvLookup st.int64Inits nd.inputs[1]! with
        | some idxSpec =>
          simp only [hIdx] at h2
          by_cases hLe1 : idxSpec.shape.length ≤ 1
          · simp only [hLe1, ↓reduceIte] at h2
            exact lowerGatherAct_sim hDom hFresh hNotI64 hGa h2 hRel
          · simp only [hLe1, ↓reduceIte] at h2
            cases hMat : materializeStaticListToMp st nd.inputs.toList with
            | mk stM matNds =>
              simp only [hMat] at h2
              obtain ⟨⟨nv1, mp1, i64', deq1, nds1⟩, hLeg, hP⟩ := except_bind_ok h2; cases hP
              exact delegateLegacyLower_sim hDom hFresh hNotI64
                ⟨hC, hSh, hId, hCa, hCos, by rw [hGa]; decide, by rw [hGa]; decide, by rw [hGa]; decide,
                 by rw [hGa]; decide, by rw [hGa]; decide, by rw [hGa]; decide, by rw [hGa]; decide,
                 by rw [hGa]; decide⟩
                (fun _ => by rw [hIdx]; exact hLe1) hMat (Or.inl rfl) hLeg hRel
        | none =>
          simp only [hIdx] at h2
          cases hMat : materializeStaticListToMp st nd.inputs.toList with
          | mk stM matNds =>
            simp only [hMat] at h2
            obtain ⟨⟨nv1, mp1, i64', deq1, nds1⟩, hLeg, hP⟩ := except_bind_ok h2; cases hP
            exact delegateLegacyLower_sim hDom hFresh hNotI64
              ⟨hC, hSh, hId, hCa, hCos, by rw [hGa]; decide, by rw [hGa]; decide, by rw [hGa]; decide,
               by rw [hGa]; decide, by rw [hGa]; decide, by rw [hGa]; decide, by rw [hGa]; decide,
               by rw [hGa]; decide⟩
              (fun _ => by rw [hIdx]; trivial) hMat (Or.inl rfl) hLeg hRel
      · simp only [Bool.eq_false_iff.mpr hIn2, Bool.false_eq_true, ↓reduceIte] at h2; cases h2
    · rename_i hRs
      exact lowerReshapeExtended_sim hDom hFresh hNotI64 hRs h2 hRel
    · rename_i hTr
      exact lowerTransposeExtended_sim hDom hFresh hTr h2 hRel
    · rename_i hUn
      exact lowerUnsqueezeExtended_sim hDom hFresh hNotI64 hUn h2 hRel
    · rename_i hSq
      exact lowerSqueezeExtended_sim hDom hFresh hNotI64 hSq h2 hRel
    · rename_i hSp
      exact lowerSplitExtended_sim hDom hFresh hSp h2 hRel
    · rename_i hSl
      exact lowerSliceExtended_sim hDom hFresh hNotI64 hSl h2 hRel
    · rename_i hCv
      have hNotExt : nd.opType ≠ "Constant" ∧ nd.opType ≠ "Shape" ∧ nd.opType ≠ "Identity" ∧
          nd.opType ≠ "Cast" ∧ nd.opType ≠ "ConstantOfShape" ∧ nd.opType ≠ "Expand" ∧
          nd.opType ≠ "Erf" ∧ nd.opType ≠ "Pow" ∧ nd.opType ≠ "Reshape" ∧
          nd.opType ≠ "Unsqueeze" ∧ nd.opType ≠ "Squeeze" ∧ nd.opType ≠ "Split" ∧
          nd.opType ≠ "Slice" := by
        rw [hCv]; exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
      cases hMat : materializeStaticListToMp st nd.inputs.toList with
      | mk stM matNds =>
        simp only [hMat] at h2
        rcases except_ite_cases h2 with ⟨_, h2⟩ | ⟨h3QF, h2⟩
        · cases hLeg : lowerOnnxNode opset (filterInitSpecsInMp stM.mp stM.fp16Inits)
              stM.int64Inits stM.quantInits stM.nextVid stM.mp stM.deqMp nd with
          | ok res =>
            rcases res with ⟨nv1, mp1, i64', deq1, nds1⟩
            simp only [hLeg, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
            rcases h2 with ⟨rfl, rfl⟩
            exact delegateLegacyLower_sim hDom hFresh hNotI64 hNotExt
              (fun h => by rw [hCv] at h; exact absurd h (by decide)) hMat (Or.inl rfl) hLeg hRel
          | error baseErr =>
            simp only [hLeg] at h2
            rcases except_ite_cases h2 with ⟨h3NotQ, h2⟩ | ⟨_, h2⟩
            · cases hDil : lowerConv1DDilated stM nd with
              | error _ => simp only [hDil] at h2; cases h2
              | ok dRes =>
                rcases dRes with ⟨stD, dNds⟩
                simp only [hDil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
                rcases h2 with ⟨rfl, rfl⟩
                have hNotQ : (decide (nd.inputs.size ≥ 2) && (lookupDeqLowerMap stM.deqMp nd.inputs[1]!).isSome) = false := by
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h3NotQ; exact h3NotQ.2
                obtain ⟨hFreshEval, _⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
                obtain ⟨envCoreM, _, hNoLutM, hEvMat, _, hRelM, hNNM⟩ := materializeStaticListToMp_sim hMat hRel
                have hFreshM := checkOutputsFreshInLowerState_of_eval hRelM [] nd.outputs.toList hFreshEval
                obtain ⟨evalSt', envCore', hEvExt, hEvD, hRel', hNN'⟩ :=
                  lowerConv1DDilated_sim hDom hFreshM hCv hNotQ hDil hRelM
                refine ⟨evalSt', envCore', hEvExt, ?_, hRel', fun hNN => ?_⟩
                · rw [evalNodes_append, hEvMat]; exact hEvD
                · obtain ⟨hCoreD, hNNOut⟩ := hNN' (hNNM hNN)
                  refine ⟨?_, hNNOut⟩
                  rw [evalNodes_append, evalNodes_onnx_eq_core_of_no_lut envCore matNds hNoLutM, hEvMat]
                  exact hCoreD
            · cases h2
        · cases hLeg : lowerOnnxNode opset (filterInitSpecsInMp stM.mp stM.fp16Inits)
              stM.int64Inits stM.quantInits stM.nextVid stM.mp stM.deqMp nd with
          | ok res =>
            rcases res with ⟨nv1, mp1, i64', deq1, nds1⟩
            simp only [hLeg, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
            rcases h2 with ⟨rfl, rfl⟩
            exact delegateLegacyLower_sim hDom hFresh hNotI64 hNotExt
              (fun h => by rw [hCv] at h; exact absurd h (by decide)) hMat (Or.inl rfl) hLeg hRel
          | error baseErr =>
            simp only [hLeg] at h2
            cases hPat : lowerConv2DPatchify stM nd with
            | error _ => simp only [hPat] at h2; cases h2
            | ok pRes =>
              rcases pRes with ⟨stP, pNds⟩
              simp only [hPat, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
              rcases h2 with ⟨rfl, rfl⟩
              have hNotQ : (decide (nd.inputs.size ≥ 2) && (lookupDeqLowerMap stM.deqMp nd.inputs[1]!).isSome) = false :=
                (Bool.or_eq_false_iff.mp h3QF).2
              obtain ⟨hFreshEval, _⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
              obtain ⟨envCoreM, _, hNoLutM, hEvMat, _, hRelM, hNNM⟩ := materializeStaticListToMp_sim hMat hRel
              have hFreshM := checkOutputsFreshInLowerState_of_eval hRelM [] nd.outputs.toList hFreshEval
              obtain ⟨evalSt', envCore', hEvExt, hEvP, hRel', hNN'⟩ :=
                lowerConv2DPatchify_sim hDom hFreshM hCv hNotQ hPat hRelM
              refine ⟨evalSt', envCore', hEvExt, ?_, hRel', fun hNN => ?_⟩
              · rw [evalNodes_append, hEvMat]; exact hEvP
              · obtain ⟨hCoreP, hNNOut⟩ := hNN' (hNNM hNN)
                refine ⟨?_, hNNOut⟩
                rw [evalNodes_append, evalNodes_onnx_eq_core_of_no_lut envCore matNds hNoLutM, hEvMat]
                exact hCoreP
    · rename_i hLr
      obtain ⟨⟨nv1, mp1, nds1⟩, hSub, hP⟩ := except_bind_ok h2; cases hP
      exact lowerLeakyRelu_sim hDom hFresh hLr hSub hRel
    · rename_i hEl
      obtain ⟨⟨nv1, mp1, nds1⟩, hSub, hP⟩ := except_bind_ok h2; cases hP
      exact lowerElu_sim hDom hFresh hEl hSub hRel
    · rename_i hSw
      obtain ⟨⟨nv1, mp1, nds1⟩, hSub, hP⟩ := except_bind_ok h2; cases hP
      exact lowerSwish_sim hDom hFresh hSw hSub hRel
    · rename_i hAb
      obtain ⟨⟨nv1, mp1, nds1⟩, hSub, hP⟩ := except_bind_ok h2; cases hP
      exact lowerAbs_sim hDom hFresh hAb hSub hRel
    · rename_i hExOp
      obtain ⟨⟨nv1, mp1, nds1⟩, hSub, hP⟩ := except_bind_ok h2; cases hP
      exact lowerExp_sim hDom hFresh hExOp hSub hRel
    · rename_i hSn
      obtain ⟨⟨nv1, mp1, nds1⟩, hSub, hP⟩ := except_bind_ok h2; cases hP
      exact lowerSin_sim hDom hFresh hSn hSub hRel
    · rename_i hCs
      obtain ⟨⟨nv1, mp1, nds1⟩, hSub, hP⟩ := except_bind_ok h2; cases hP
      exact lowerCos_sim hDom hFresh hCs hSub hRel
    · rename_i hPr
      exact lowerPReLU_sim hDom hFresh hPr h2 hRel
    · rename_i hIn
      exact lowerInstanceNorm_sim hDom hFresh hIn h2 hRel
    · rename_i hRz
      exact lowerResize_sim hDom hFresh hRz h2 hRel
    · rename_i hCt
      exact lowerConvTranspose_sim hDom hFresh hCt h2 hRel
    · rename_i hPd
      have hNotExt : nd.opType ≠ "Constant" ∧ nd.opType ≠ "Shape" ∧ nd.opType ≠ "Identity" ∧
          nd.opType ≠ "Cast" ∧ nd.opType ≠ "ConstantOfShape" ∧ nd.opType ≠ "Expand" ∧
          nd.opType ≠ "Erf" ∧ nd.opType ≠ "Pow" ∧ nd.opType ≠ "Reshape" ∧
          nd.opType ≠ "Unsqueeze" ∧ nd.opType ≠ "Squeeze" ∧ nd.opType ≠ "Split" ∧
          nd.opType ≠ "Slice" := by
        rw [hPd]; exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
      cases hMat : materializeStaticListToMp st nd.inputs.toList with
      | mk stM matNds =>
        simp only [hMat] at h2
        cases hLeg : lowerOnnxNode opset (filterInitSpecsInMp stM.mp stM.fp16Inits)
            stM.int64Inits stM.quantInits stM.nextVid stM.mp stM.deqMp nd with
        | ok res =>
          rcases res with ⟨nv1, mp1, i64', deq1, nds1⟩
          simp only [hLeg, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
          rcases h2 with ⟨rfl, rfl⟩
          exact delegateLegacyLower_sim hDom hFresh hNotI64 hNotExt
            (fun h => by rw [hPd] at h; exact absurd h (by decide)) hMat (Or.inl rfl) hLeg hRel
        | error baseErr =>
          simp only [hLeg] at h2
          cases hRef : lowerPadReflect opset stM nd with
          | error _ => simp only [hRef] at h2; cases h2
          | ok pRes =>
            rcases pRes with ⟨stP, pNds⟩
            simp only [hRef, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
            rcases h2 with ⟨rfl, rfl⟩
            obtain ⟨hFreshEval, _⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
            obtain ⟨envCoreM, _, hNoLutM, hEvMat, _, hRelM, hNNM⟩ := materializeStaticListToMp_sim hMat hRel
            have hFreshM := checkOutputsFreshInLowerState_of_eval hRelM [] nd.outputs.toList hFreshEval
            obtain ⟨evalSt', envCore', hEvExt, hEvP, hRel', hNN'⟩ :=
              lowerPadReflect_sim hDom hFreshM hPd hRef hRelM
            refine ⟨evalSt', envCore', hEvExt, ?_, hRel', fun hNN => ?_⟩
            · rw [evalNodes_append, hEvMat]; exact hEvP
            · obtain ⟨hCoreP, hNNOut⟩ := hNN' (hNNM hNN)
              refine ⟨?_, hNNOut⟩
              rw [evalNodes_append, evalNodes_onnx_eq_core_of_no_lut envCore matNds hNoLutM, hEvMat]
              exact hCoreP
    · rename_i hOp; exact hDirectLegacy _ hOp (by decide) h2
    · rename_i hOp; exact hDirectLegacy _ hOp (by decide) h2
    · rename_i hOp; exact hDirectLegacy _ hOp (by decide) h2
    · rename_i hGm
      have hNotExt : nd.opType ≠ "Constant" ∧ nd.opType ≠ "Shape" ∧ nd.opType ≠ "Identity" ∧
          nd.opType ≠ "Cast" ∧ nd.opType ≠ "ConstantOfShape" ∧ nd.opType ≠ "Expand" ∧
          nd.opType ≠ "Erf" ∧ nd.opType ≠ "Pow" ∧ nd.opType ≠ "Reshape" ∧
          nd.opType ≠ "Unsqueeze" ∧ nd.opType ≠ "Squeeze" ∧ nd.opType ≠ "Split" ∧
          nd.opType ≠ "Slice" := by
        rw [hGm]; exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
      cases hMat : materializeStaticListToMp st nd.inputs.toList with
      | mk stM matNds =>
        simp only [hMat] at h2
        obtain ⟨⟨nv1, mp1, i64', deq1, nds1⟩, hLeg, hP⟩ := except_bind_ok h2; cases hP
        split at hLeg
        · exact delegateLegacyLower_sim hDom hFresh hNotI64 hNotExt
            (fun h => by rw [hGm] at h; exact absurd h (by decide)) hMat (Or.inl rfl) hLeg hRel
        · rename_i hQ
          have hQF : (decide (nd.inputs.size ≥ 2) && (lookupDeqLowerMap stM.deqMp nd.inputs[1]!).isSome) = false :=
            Bool.eq_false_iff.mpr hQ
          obtain ⟨_, _, _, _, _, hRelM, _⟩ := materializeStaticListToMp_sim hMat hRel
          have hNoDeq : (decide (nd.inputs.size ≥ 2) && (onnxDeqWeightLookup evalSt.deqEnv nd.inputs[1]!).isSome) = false := by
            rw [← hRelM.deqRel.1]; exact hQF
          exact delegateLegacyLower_sim hDom hFresh hNotI64 hNotExt
            (fun h => by rw [hGm] at h; exact absurd h (by decide)) hMat (Or.inr ⟨rfl, Or.inr ⟨hGm, hNoDeq⟩⟩) hLeg hRel
    · rename_i _ hEr hPo hEx hGa hRs hTr hUn hSq hSp hSl hCv hLr hEl hSw hAb hExOp hSn hCs hPr hIn hRz hCt hPd hDeq hGn hBn hGm
      cases hMat : materializeStaticListToMp st nd.inputs.toList with
      | mk stM matNds =>
        simp only [hMat] at h2
        obtain ⟨⟨nv1, mp1, i64', deq1, nds1⟩, hLeg, hP⟩ := except_bind_ok h2; cases hP
        exact delegateLegacyLower_sim hDom hFresh hNotI64
          ⟨hC, hSh, hId, hCa, hCos, hEx, hEr, hPo, hRs, hUn, hSq, hSp, hSl⟩
          (fun h => absurd h hGa) hMat
          (Or.inr ⟨rfl, Or.inl ⟨hDeq, hGa, hCv, hGm, hGn, hBn, hPd⟩⟩) hLeg hRel

-- ============================================================================
-- 3. Whole-Graph Node-List Simulation (`lowerOnnxNodesExtended_sim`)
-- ============================================================================

/-- Induction lifting `lowerOnnxNodeExtended_sim` across an entire topological ONNX node list,
    preserving accumulator order (`acc.reverse ++ emitted`). -/
theorem lowerOnnxNodesExtended_sim
    (opset : Int) (nodes : List OnnxNode)
    (st stF : LowerState) (acc coreNodes : List (IRNode CoreOp))
    (evalSt : OnnxEvalState) (envCore0 envCore : Env CoreQuantScalar)
    (hLower : lowerOnnxNodesExtended opset st nodes acc = .ok (stF, coreNodes))
    (hAcc : evalNodes onnxCoreQuantSem envCore0 acc.reverse = some envCore)
    (hRel : LowerStateRel st evalSt envCore) :
    ∃ (evalStF : OnnxEvalState) (envCoreF : Env CoreQuantScalar),
      evalOnnxNodesExtended opset evalSt nodes = .ok evalStF ∧
      evalNodes onnxCoreQuantSem envCore0 coreNodes = some envCoreF ∧
      LowerStateRel stF evalStF envCoreF ∧
      (evalNodes coreFp16QuantSem envCore0 acc.reverse = some envCore →
        AllNonNaNExt st evalSt →
        evalNodes coreFp16QuantSem envCore0 coreNodes = some envCoreF ∧
        AllNonNaNExt stF evalStF) := by
  induction nodes generalizing st acc evalSt envCore with
  | nil =>
    unfold lowerOnnxNodesExtended at hLower
    cases hLower
    exact ⟨evalSt, envCore, rfl, hAcc, hRel, fun hAccC hNN => ⟨hAccC, hNN⟩⟩
  | cons nd rest ih =>
    unfold lowerOnnxNodesExtended at hLower
    obtain ⟨⟨st1, coreNds⟩, hStep, hRest⟩ := except_bind_ok hLower
    obtain ⟨evalSt1, envCore1, hEv1, hCore1, hRel1, hNN1⟩ :=
      lowerOnnxNodeExtended_sim hStep hRel
    have hAcc1 : evalNodes onnxCoreQuantSem envCore0 (coreNds.reverse ++ acc).reverse = some envCore1 := by
      rw [List.reverse_append, List.reverse_reverse, evalNodes_append, hAcc]
      exact hCore1
    obtain ⟨evalStF, envCoreF, hEvRest, hCoreF, hRelF, hNNF⟩ :=
      ih st1 (coreNds.reverse ++ acc) evalSt1 envCore1 hRest hAcc1 hRel1
    refine ⟨evalStF, envCoreF, ?_, hCoreF, hRelF, fun hAccC hNN => ?_⟩
    · unfold evalOnnxNodesExtended
      rw [hEv1]; exact hEvRest
    · obtain ⟨hCore1Fp, hNN1Out⟩ := hNN1 hNN
      have hAccC1 : evalNodes coreFp16QuantSem envCore0 (coreNds.reverse ++ acc).reverse = some envCore1 := by
        rw [List.reverse_append, List.reverse_reverse, evalNodes_append, hAccC]
        exact hCore1Fp
      exact hNNF hAccC1 hNN1Out

-- ============================================================================
-- 4. Output Resolution Lifting (`resolveOnnxOutputs_ext_sim`)
-- ============================================================================

private theorem collectOnnxOutputs_lift {envSub envFull : OnnxValEnv}
    (hSub : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (vis : List OnnxValueInfo) {outs : List (Machine.Surface UInt16)}
    (hOk : collectOnnxOutputs envSub vis = .ok outs) :
    collectOnnxOutputs envFull vis = .ok outs := by
  induction vis generalizing outs with
  | nil => exact hOk
  | cons vi rest ih =>
    unfold collectOnnxOutputs at hOk ⊢
    cases hLu : onnxValEnvLookup envSub vi.name with
    | none => simp [hLu] at hOk
    | some tv =>
      simp only [hLu] at hOk
      rw [hSub vi.name tv hLu]
      obtain ⟨⟨⟩, hInfo, h1⟩ := except_bind_ok hOk
      simp only [bind, Except.bind, pure, Except.pure, hInfo]
      split
      · rename_i d hsh
        split at h1
        · rename_i d' hsh'
          have hEq : d' = d := Option.some.inj (hsh'.symm.trans hsh); subst hEq
          obtain ⟨tail, hTail, hP⟩ := except_bind_ok h1; cases hP
          simp only [ih hTail]
        · rename_i hNone'; rw [hsh] at hNone'; cases hNone'
      · rename_i hNone
        split at h1
        · rename_i _ hsh'; rw [hNone] at hsh'; cases hsh'
        · split
          · rename_i d hsh
            split at h1
            · rename_i d' hsh'
              have hEq : d' = d := Option.some.inj (hsh'.symm.trans hsh); subst hEq
              obtain ⟨tail, hTail, hP⟩ := except_bind_ok h1; cases hP
              simp only [ih hTail]
            · rename_i hNone'; rw [hsh] at hNone'; cases hNone'
          · rename_i hNone2
            split at h1
            · rename_i _ hsh'; rw [hNone2] at hsh'; cases hsh'
            · cases h1

/-- Lift `resolveOnnxOutputs_sim` from `restrictOnnxValEnv st.mp evalSt.env` to full `evalSt.env`. -/
theorem resolveOnnxOutputs_ext_sim
    (vis : List OnnxValueInfo) (outVids : List ValueId)
    {st : LowerState} {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hRes : resolveOnnxOutputs st.mp vis = .ok outVids)
    (hRel : LowerStateRel st evalSt envCore) :
    ∃ (ysCore : List (TensorVal UInt16)) (outSurfs : List (Machine.Surface UInt16)),
      lookupAll envCore outVids = some (ysCore.map liftFp16Tensor) ∧
      collectOnnxOutputs evalSt.env vis = .ok outSurfs ∧
      ∃ hLen : outSurfs.length = ysCore.length,
        ∀ (i : Nat) (hi : i < ysCore.length),
          ∃ (d : TensorDims) (hsh : logicalToDims? ysCore[i].shape = some d),
            outSurfs[i]'(hLen.symm ▸ hi) = surfaceOf d (tensorValToTensorLogical d ysCore[i] hsh) := by
  obtain ⟨ysCore, outSurfs, hLu, hColSub, hLen, hAt⟩ :=
    resolveOnnxOutputs_sim vis outVids st.nextVid st.mp
      (restrictOnnxValEnv st.mp evalSt.env) envCore hRes hRel.to_lowerEnvRel_restricted
  have hColFull := collectOnnxOutputs_lift
    (fun nm tv h => by rw [onnxValEnvLookup_restrictOnnxValEnv] at h; split at h <;> first | exact h | cases h)
    vis hColSub
  exact ⟨ysCore, outSurfs, hLu, hColFull, hLen, hAt⟩

end Vane.Proofs.E2E
