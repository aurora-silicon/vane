module

import Vane.Proofs.E2E.Sim
import Vane.Proofs.E2E.SimExtendedBase
import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers

import Vane.Proofs.E2E.SimExtendedOps
public import Vane.Proofs.E2E.SimExtendedOps.Core

public section

/-!
# Extended Views Legacy Bridge (`Vane.Proofs.E2E.SimExtendedViews.Legacy`)

Freshness / lookup helpers, `evalOnnxSplit_implies_extended`, and `liftLegacyStep_sim`. Split from `Vane.Proofs.E2E.SimExtendedViews`.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Proofs.ProofHelpers


theorem checkOutputsDisjointFromInt64_of_fresh (i64 : OnnxInt64InitMap) (outs : List String)
    (h : ∀ nm ∈ outs, (onnxInt64EnvLookup i64 nm).isSome = false) :
    checkOutputsDisjointFromInt64 i64 outs = .ok () := by
  induction outs with
  | nil => rfl
  | cons nm rest ih =>
    unfold checkOutputsDisjointFromInt64
    simp only [h nm List.mem_cons_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))


theorem checkOutputsDisjointFromQuant_of_fresh (q : OnnxQuantInitMap) (outs : List String)
    (h : ∀ nm ∈ outs, (onnxQuantInitLookup q nm).isSome = false) :
    checkOutputsDisjointFromQuant q outs = .ok () := by
  induction outs with
  | nil => rfl
  | cons nm rest ih =>
    unfold checkOutputsDisjointFromQuant
    simp only [h nm List.mem_cons_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))


theorem checkOutputsDisjointFromDeq_of_fresh (d : OnnxDeqWeightMap) (outs : List String)
    (h : ∀ nm ∈ outs, (onnxDeqWeightLookup d nm).isSome = false) :
    checkOutputsDisjointFromDeq d outs = .ok () := by
  induction outs with
  | nil => rfl
  | cons nm rest ih =>
    unfold checkOutputsDisjointFromDeq
    simp only [h nm List.mem_cons_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))


theorem checkOutputsDisjointFromDeqLower_of_fresh (d : OnnxDeqLowerMap) (outs : List String)
    (h : ∀ nm ∈ outs, (lookupDeqLowerMap d nm).isSome = false) :
    checkOutputsDisjointFromDeqLower d outs = .ok () := by
  induction outs with
  | nil => rfl
  | cons nm rest ih =>
    unfold checkOutputsDisjointFromDeqLower
    simp only [h nm List.mem_cons_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))


private theorem onnxValEnvLookup_append_eq {added env : OnnxValEnv} (nm : String) :
    onnxValEnvLookup (added ++ env) nm =
      match onnxValEnvLookup added nm with
      | some v => some v
      | none => onnxValEnvLookup env nm := by
  induction added with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    change (if (k == nm) = true then some v else onnxValEnvLookup (rest ++ env) nm) =
      match (if (k == nm) = true then some v else onnxValEnvLookup rest nm) with
      | some v => some v
      | none => onnxValEnvLookup env nm
    by_cases hEq : (k == nm) = true
    · simp only [hEq, ↓reduceIte]
    · have hF := Bool.eq_false_iff.mpr hEq
      simp only [hF, Bool.false_eq_true, ↓reduceIte]
      exact ih


private theorem onnxValEnvLookup_none_of_not_mem {added : OnnxValEnv} {nm : String}
    (hNot : ∀ p ∈ added, p.1 ≠ nm) :
    onnxValEnvLookup added nm = none := by
  induction added with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    unfold onnxValEnvLookup
    have hNe : (k == nm) = false := beq_false_of_ne (hNot (k, v) List.mem_cons_self)
    simp only [hNe, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun q hq => hNot q (List.mem_cons_of_mem _ hq))


private theorem evalOnnxSplitOutputsAux_implies_extended
    {x : TensorVal UInt16} {ax offset : Nat} {env env' : OnnxValEnv}
    {names : List String} {sizes : List Nat}
    (h : evalOnnxSplitOutputsAux x ax offset env names sizes = .ok env') :
    evalOnnxSplitOutputsExtendedAux x ax offset env names sizes = .ok env' := by
  induction names generalizing offset env sizes with
  | nil =>
    cases sizes with
    | nil => cases h; rfl
    | cons _ _ => cases h
  | cons nm rest ih =>
    cases sizes with
    | nil => cases h
    | cons sz restSz =>
      unfold evalOnnxSplitOutputsAux at h
      unfold evalOnnxSplitOutputsExtendedAux
      dsimp only at h ⊢
      cases hSl : evalSlice ((Array.replicate x.shape.length 0).set! ax offset)
          (x.shape.toArray.set! ax (offset + sz)) (Array.replicate x.shape.length 1) x with
      | none => rw [hSl] at h; cases h
      | some y =>
        rw [hSl] at h; dsimp only at h
        obtain ⟨_, h1⟩ := except_ite_throw_any h
        exact ih h1


/-- If legacy `evalOnnxSplit` succeeds, then `evalOnnxSplitExtended` succeeds with the exact same state. -/
theorem evalOnnxSplit_implies_extended {opset : Int} {evalSt : OnnxEvalState} {nd : OnnxNode}
    {env' : OnnxValEnv}
    (hOk : evalOnnxSplit opset evalSt.int64Inits evalSt.quantInits evalSt.deqEnv evalSt.env nd = .ok env') :
    evalOnnxSplitExtended opset evalSt nd = .ok { evalSt with env := env' } := by
  unfold evalOnnxSplit at hOk
  obtain ⟨hOp13, h1⟩ := except_ite_prop_throw_any hOk
  obtain ⟨hIO, h2⟩ := except_ite_throw_any h1
  obtain ⟨hOuts, h3⟩ := except_ite_throw_any h2
  obtain ⟨attrs, hAttrs, h4⟩ := except_bind_ok h3
  obtain ⟨⟨⟩, _, h5⟩ := except_bind_ok h4
  cases hX : onnxValEnvLookup evalSt.env nd.inputs[0]! with | none => simp [hX] at h5 | some x =>
  simp only [hX] at h5
  obtain ⟨hDims, h6⟩ := except_ite_throw_any h5
  obtain ⟨hAxBnd, h7⟩ := except_ite_throw_any h6
  obtain ⟨_, h7b⟩ := except_ite_throw_any h7
  have hDimsSome : (onnxShapeToDims? x.shape).isSome = true := by
    cases hD : onnxShapeToDims? x.shape with | none => simp [hD] at hDims | some _ => rfl
  obtain ⟨dX, hDX⟩ := Option.isSome_iff_exists.mp hDimsSome
  have hXPos : x.shape.all (· > 0) = true := onnxShapeToDims?_all_pos hDX
  have hRkNe0 : (x.shape.length == 0) = false := by
    cases hSh : x.shape with
    | nil => rw [hSh] at hDX; simp [onnxShapeToDims?, logicalToDims?, onnxShapeToCoreShape] at hDX
    | cons _ _ => rfl
  unfold evalOnnxSplitExtended
  simp only [bind, Except.bind, pure, Except.pure, hOp13, hIO, hOuts, hAttrs, hX, hRkNe0, hXPos,
    Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hAxBnd]
  by_cases h2In : (nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty) = true
  · simp only [h2In, ↓reduceIte] at h7b ⊢
    cases hSp : onnxInt64EnvLookup evalSt.int64Inits nd.inputs[1]! with
    | none => simp [hSp, throw, MonadExcept.throw, bind, Except.bind] at h7b
    | some sp =>
      simp only [hSp] at h7b ⊢
      obtain ⟨h1D, h7c⟩ := except_ite_throw_any h7b
      simp only [h1D, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h7c ⊢
      obtain ⟨sizes, hSizes, h9⟩ := except_bind_ok h7c
      rw [hSizes]; dsimp only
      rw [evalOnnxSplitOutputsAux_implies_extended h9]
  · have h2F := Bool.eq_false_iff.mpr h2In
    simp only [h2F, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h7b ⊢
    obtain ⟨sizes, hSizes, h9⟩ := except_bind_ok h7b
    rw [hSizes]; dsimp only
    rw [evalOnnxSplitOutputsAux_implies_extended h9]


/-- Lift a single legacy `lowerOnnxNode` step (operating on `restrictOnnxValEnv st.mp evalSt.env`)
    into `LowerStateRel` + `AllNonNaNExt` on full `evalSt`. -/
theorem liftLegacyStep_sim
    {opset : Int} {st : LowerState} {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    {nd : OnnxNode} {initsForOp : List OnnxInitSpec}
    {nv1 : Nat} {mp1 : OnnxLowerMap} {i64' : OnnxInt64InitMap}
    {deq1 : OnnxDeqLowerMap} {nds : List (IRNode CoreOp)}
    (hRel : LowerStateRel st evalSt envCore)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hInitSub : InitEnvMatch initsForOp (restrictOnnxValEnv st.mp evalSt.env))
    (hStep : lowerOnnxNode opset initsForOp st.int64Inits st.quantInits st.nextVid st.mp st.deqMp nd =
      .ok (nv1, mp1, i64', deq1, nds))
    (hLiftSpec : ∀ {envSub' deqEnv1},
      evalOnnxNode opset initsForOp st.quantInits st.int64Inits evalSt.deqEnv
        (restrictOnnxValEnv st.mp evalSt.env) nd = .ok (envSub', i64', deqEnv1) →
      ∃ added,
        envSub' = added ++ restrictOnnxValEnv st.mp evalSt.env ∧
        (∀ p ∈ added, p.1 ∈ nd.outputs.toList) ∧
        evalOnnxNodeExtended opset evalSt nd =
          .ok { evalSt with env := added ++ evalSt.env, int64Inits := i64', deqEnv := deqEnv1 }) :
    LowerOnnxNodeExtResult opset st
      { st with nextVid := nv1, mp := mp1, int64Inits := i64', deqMp := deq1 }
      nd nds evalSt envCore := by
  obtain ⟨_, hOutProps⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  have hStep' : lowerOnnxNode opset initsForOp evalSt.int64Inits evalSt.quantInits
      st.nextVid st.mp st.deqMp nd = .ok (nv1, mp1, i64', deq1, nds) := by
    rw [← hRel.int64InitsEq, ← hRel.quantInitsEq]; exact hStep
  obtain ⟨envSub', deqEnv1, envCore1, hLe, hPres, hEvSub, hEvCore, hRel1, hDeq1, hNNSub⟩ :=
    lowerOnnxNode_step_sim opset initsForOp evalSt.int64Inits i64' evalSt.quantInits nd
      st.nextVid nv1 st.mp mp1 st.deqMp deq1 nds
      (restrictOnnxValEnv st.mp evalSt.env) evalSt.deqEnv envCore
      hStep' hRel.to_lowerEnvRel_restricted hRel.deqRel hInitSub
  have hEvSub' : evalOnnxNode opset initsForOp st.quantInits st.int64Inits evalSt.deqEnv
      (restrictOnnxValEnv st.mp evalSt.env) nd = .ok (envSub', i64', deqEnv1) := by
    rw [hRel.quantInitsEq, hRel.int64InitsEq]; exact hEvSub
  obtain ⟨added, hSubEq, hAddedMem, hEvExt⟩ := hLiftSpec hEvSub'
  have hAddedNotBound : ∀ nm, (onnxValEnvLookup evalSt.env nm).isSome = true →
      onnxValEnvLookup added nm = none := by
    intro nm hSome
    apply onnxValEnvLookup_none_of_not_mem
    intro p hp hEq
    have hOut := hAddedMem p hp
    rw [hEq] at hOut
    have hNB := (isNameBoundInState_false_parts (hOutProps nm hOut).2).1
    rw [hNB] at hSome; cases hSome
  have hLookupAddedEnv : ∀ nm tv, onnxValEnvLookup (added ++ restrictOnnxValEnv st.mp evalSt.env) nm = some tv →
      onnxValEnvLookup (added ++ evalSt.env) nm = some tv := by
    intro nm tv hLu
    rw [onnxValEnvLookup_append_eq] at hLu ⊢
    cases hA : onnxValEnvLookup added nm with
    | some v => simp only [hA] at hLu ⊢; exact hLu
    | none =>
      simp only [hA] at hLu ⊢
      rw [onnxValEnvLookup_restrictOnnxValEnv] at hLu
      split at hLu
      · exact hLu
      · cases hLu
  have hLookupOldPres : ∀ nm tv, onnxValEnvLookup evalSt.env nm = some tv →
      onnxValEnvLookup (added ++ evalSt.env) nm = some tv := by
    intro nm tv hLu
    rw [onnxValEnvLookup_append_eq, hAddedNotBound nm (by simp [hLu])]; exact hLu
  refine ⟨{ evalSt with env := added ++ evalSt.env, int64Inits := i64', deqEnv := deqEnv1 },
    envCore1, hEvExt, hEvCore, ?_, ?_⟩
  · refine {
      fp16InitsEq := hRel.fp16InitsEq
      quantInitsEq := hRel.quantInitsEq
      int64InitsEq := rfl
      f32InitsEq := hRel.f32InitsEq
      deqRel := hDeq1
      envDom := fun nm => by
        rw [onnxValEnvLookup_append_eq]
        have hDom1 := hRel1.1 nm
        rw [hSubEq, onnxValEnvLookup_append_eq] at hDom1
        cases hA : onnxValEnvLookup added nm with
        | some v =>
          simp only [hA, Option.isSome_some] at hDom1 ⊢
          rw [hDom1]; rfl
        | none =>
          simp only [hA] at hDom1 ⊢
          rw [onnxValEnvLookup_restrictOnnxValEnv] at hDom1
          have hMpEq : (lookupLowerMap mp1 nm).isSome = (lookupLowerMap st.mp nm).isSome := by
            rw [hDom1]
            cases hM : (lookupLowerMap st.mp nm).isSome with
            | false => simp
            | true =>
              simp only [↓reduceIte]
              have hDom0 := hRel.envDom nm
              rw [hM] at hDom0; simp at hDom0; exact hDom0
          rw [hMpEq]; exact hRel.envDom nm
      mpValid := fun nm vid sh isC hLu => by
        obtain ⟨hLt, tv, hOnnxSub, hCore, hSh, hDims⟩ := hRel1.2.1 nm vid sh isC hLu
        rw [hSubEq] at hOnnxSub
        exact ⟨hLt, tv, hLookupAddedEnv nm tv hOnnxSub, hCore, hSh, hDims⟩
      freshCore := hRel1.2.2
      staticValid := fun nm e hLu => hLookupOldPres nm e.toTensorVal (hRel.staticValid nm e hLu)
      symValid := fun nm sv hLu => by
        obtain ⟨tv, hOnnx, hValid, hNotFp⟩ := hRel.symValid nm sv hLu
        exact ⟨tv, hLookupOldPres nm tv hOnnx, hValid.mono hLe hPres, hNotFp⟩
      fp16InitsMatch := fun s hs hLu => hLookupOldPres s _ (hRel.fp16InitsMatch s hs hLu)
      constSpecsMatch := fun s hs hLu => hLookupOldPres s _ (hRel.constSpecsMatch s hs hLu)
    }
  · intro hNN
    obtain ⟨hCoreNN, hMpNN⟩ := hNNSub hNN.to_restricted
    refine ⟨hCoreNN, ?_, ?_⟩
    · intro nm vid sh hLu
      obtain ⟨tv, hOnnxSub, hNoNaN⟩ := hMpNN nm vid sh false hLu rfl
      rw [hSubEq] at hOnnxSub
      exact ⟨tv, hLookupAddedEnv nm tv hOnnxSub, hNoNaN⟩
    · intro nm sv hLu
      obtain ⟨tv, hOnnx, hNoNaN⟩ := hNN.2 nm sv hLu
      exact ⟨tv, hLookupOldPres nm tv hOnnx, hNoNaN⟩

end Vane.Proofs.E2E
