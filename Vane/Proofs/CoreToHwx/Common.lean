module

public import Vane.Proofs.CoreToHwx.MatmulView
import Vane.Proofs.ProofHelpers
import Vane.Proofs.ViewSimplify

public section

/-!
# Shared CoreIR → `DagAneNode` Invariants & Helpers for `Vane.Proofs.CoreToHwx`

Defines `coreFp16Sem_viewLaw`, `CoreEnvTyped`, `CoreConstEnvTyped`, `CoreConcatInputs`,
`CoreNodeSatisfied`, shape/indexing helpers, and value-ID monotonicity lemmas shared by
`Extract.lean`, `Validate.lean`, and `CoreToHwx.lean`.
-/

namespace Vane.Proofs

open Vane.Float16
open Vane.Pe
open Vane.Lut
open Vane.IR
open Vane.Ane
open Vane.Backend.ValidateCoreToAne
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 1. CoreIR Semantic Laws for `coreFp16Sem`
-- ============================================================================

theorem coreFp16Sem_viewLaw : CoreViewLawful coreFp16Sem :=
  mkCoreSemantics_lawful coreFp16EvalCompute coreFp16EvalCompute_len

theorem coreFp16QuantSem_viewLaw : CoreViewLawful coreFp16QuantSem :=
  mkCoreSemantics_lawful coreFp16QuantEvalCompute coreFp16QuantEvalCompute_len

theorem isAllFp16Tensor_lift (t : TensorVal UInt16) : isAllFp16Tensor (liftFp16Tensor t) = true := by
  unfold isAllFp16Tensor liftFp16Tensor
  rw [List.all_eq_true]; intro i _; split <;> rfl

theorem unliftFp16Tensor_lift (t : TensorVal UInt16) :
    unliftFp16Tensor? (liftFp16Tensor t) = some t := by
  unfold unliftFp16Tensor?; rw [isAllFp16Tensor_lift]; rfl

theorem liftFp16Tensor_of_unlift {t : TensorVal CoreQuantScalar} {u : TensorVal UInt16}
    (h : unliftFp16Tensor? t = some u) : t = liftFp16Tensor u := by
  unfold unliftFp16Tensor? isAllFp16Tensor at h
  split at h <;> cases h
  rename_i hall
  cases t with | mk sh data =>
  congr 1; funext i
  have hi := (List.all_eq_true.mp hall) i.val (List.mem_range.mpr i.isLt)
  simp only [i.isLt, ↓reduceDIte] at hi
  cases hd : data i <;> simp [hd] at hi ⊢

theorem unliftFp16Tensors_lift (ts : List (TensorVal UInt16)) :
    unliftFp16Tensors? (ts.map liftFp16Tensor) = some ts := by
  induction ts with
  | nil => rfl
  | cons _ _ ih => simp [unliftFp16Tensors?, unliftFp16Tensor_lift, ih]

theorem liftFp16Tensors_of_unlift :
    ∀ {ts : List (TensorVal CoreQuantScalar)} {us : List (TensorVal UInt16)},
      unliftFp16Tensors? ts = some us → ts = us.map liftFp16Tensor
  | [], _, h => by cases h; rfl
  | t :: rest, _, h => by
    unfold unliftFp16Tensors? at h
    cases h1 : unliftFp16Tensor? t <;> simp [h1] at h
    cases h2 : unliftFp16Tensors? rest <;> simp [h2] at h
    subst h; rw [liftFp16Tensor_of_unlift h1, liftFp16Tensors_of_unlift h2]; rfl

theorem unliftFp16Env_lift (env : Env UInt16) :
    unliftFp16Env (liftFp16Env env) = env := by
  funext v; unfold unliftFp16Env liftFp16Env; cases env v <;> simp [unliftFp16Tensor_lift]

theorem unliftFp16Env_set_lift (qEnv : Env CoreQuantScalar) (v : ValueId) (t : TensorVal UInt16) :
    unliftFp16Env (Env.set qEnv v (liftFp16Tensor t)) = Env.set (unliftFp16Env qEnv) v t := by
  funext k; unfold unliftFp16Env Env.set; by_cases hk : k = v <;> simp [hk, unliftFp16Tensor_lift]

theorem evalReshape_lift (targetShape : Array Nat) (t : TensorVal UInt16) :
    evalReshape targetShape (liftFp16Tensor t) = (evalReshape targetShape t).map liftFp16Tensor := by
  unfold evalReshape liftFp16Tensor; dsimp only
  split <;> first | rfl | (split <;> rfl)

theorem evalTranspose_lift (perm : Array Nat) (t : TensorVal UInt16) :
    evalTranspose perm (liftFp16Tensor t) = (evalTranspose perm t).map liftFp16Tensor := by
  unfold evalTranspose liftFp16Tensor; dsimp only
  split <;> try rfl
  split <;> try rfl
  simp only [Option.map_some, Option.some.injEq]; congr 1; funext _; split <;> rfl

theorem evalSlice_lift (beg en st : Array Nat) (t : TensorVal UInt16) :
    evalSlice beg en st (liftFp16Tensor t) = (evalSlice beg en st t).map liftFp16Tensor := by
  unfold evalSlice liftFp16Tensor; dsimp only
  split <;> try rfl
  split <;> try rfl
  simp only [Option.map_some, Option.some.injEq]; congr 1; funext _; split <;> rfl

private theorem concatLookup_lift (ax : Nat) :
    ∀ (ts : List (TensorVal UInt16)) (coord : Nat),
      concatLookup ax (ts.map liftFp16Tensor) coord =
        (concatLookup ax ts coord).map fun p => (liftFp16Tensor p.1, p.2)
  | [], _ => rfl
  | _ :: rest, _ => by
    simp only [List.map_cons, concatLookup, liftFp16Tensor]
    split
    · rfl
    · exact concatLookup_lift ax rest _

private theorem tensorVal_ext {α : Type} {t1 t2 : TensorVal α}
    (hSh : t1.shape = t2.shape)
    (hData : ∀ (i : Nat) (h1 : i < shapeProd t1.shape) (h2 : i < shapeProd t2.shape),
      t1.data ⟨i, h1⟩ = t2.data ⟨i, h2⟩) : t1 = t2 := by
  cases t1; cases t2; dsimp only at hSh hData; subst hSh
  congr 1; funext ⟨i, hi⟩; exact hData i hi hi

theorem evalConcat_lift (ax : Nat) (ts : List (TensorVal UInt16)) :
    evalConcat ax (ts.map liftFp16Tensor) = (evalConcat ax ts).map liftFp16Tensor := by
  cases ts with
  | nil => rfl
  | cons t0 rest =>
    unfold evalConcat
    have hAll : ∀ p : List Nat → Bool,
        ({ shape := t0.shape, data := fun i => CoreQuantScalar.fp16 (t0.data i) } :: rest.map liftFp16Tensor).all
          (fun t => p t.shape) = (t0 :: rest).all (fun t => p t.shape) := fun p => by
      simp [List.all_map, Function.comp_def, liftFp16Tensor]
    have hSum0 :
        ((t0 :: rest).map liftFp16Tensor).foldl (fun acc t => acc + t.shape.getD ax 0) 0 =
        (t0 :: rest).foldl (fun acc t => acc + t.shape.getD ax 0) 0 := by
      rw [List.foldl_map]; rfl
    have hSum :
        ({ shape := t0.shape, data := fun i => CoreQuantScalar.fp16 (t0.data i) } :: rest.map liftFp16Tensor).foldl
          (fun acc t => acc + t.shape.getD ax 0) 0 =
        (t0 :: rest).foldl (fun acc t => acc + t.shape.getD ax 0) 0 := by
      simpa [List.map_cons, liftFp16Tensor] using hSum0
    simp only [List.map_cons, liftFp16Tensor]
    cases h1 : (decide (ax ≥ t0.shape.length) || !t0.shape.all (· > 0))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hAll (fun sh =>
        sh.length == t0.shape.length && sh.all (· > 0) &&
        (List.range t0.shape.length).all fun i => i == ax || sh.getD i 0 == t0.shape.getD i 0)]
      cases h2 : (!(t0 :: rest).all fun t =>
          t.shape.length == t0.shape.length && t.shape.all (· > 0) &&
          (List.range t0.shape.length).all fun i => i == ax || t.shape.getD i 0 == t0.shape.getD i 0)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hn0 : 0 < shapeProd t0.shape
        · simp only [hn0, ↓reduceDIte, Option.map_some, Option.some.injEq]
          apply tensorVal_ext
          · dsimp only [liftFp16Tensor]; simp only [hSum0]
          · intro idx _ _
            dsimp only [liftFp16Tensor]; simp only [hSum]
            have hCL : ∀ coord, concatLookup ax
                ({ shape := t0.shape, data := fun i => CoreQuantScalar.fp16 (t0.data i) } :: rest.map liftFp16Tensor) coord =
                (concatLookup ax (t0 :: rest) coord).map fun p => (liftFp16Tensor p.1, p.2) :=
              fun c => by simpa [List.map_cons, liftFp16Tensor] using concatLookup_lift ax (t0 :: rest) c
            rw [hCL]
            generalize concatLookup ax (t0 :: rest) _ = cl
            cases cl with
            | none => rfl
            | some _ => simp only [Option.map_some, liftFp16Tensor]; split <;> rfl
        · simp only [hn0, ↓reduceDIte, Option.map_none]
      · simp
    · simp

theorem lookupAll_lift {qEnv : Env CoreQuantScalar} :
    ∀ {vs : List ValueId} {vals : List (TensorVal CoreQuantScalar)},
      lookupAll qEnv vs = some vals →
      (∀ v ∈ vs, (unliftFp16Env qEnv v).isSome = true) →
      ∃ us : List (TensorVal UInt16),
        vals = us.map liftFp16Tensor ∧ lookupAll (unliftFp16Env qEnv) vs = some us
  | [], _, h, _ => by cases h; exact ⟨[], rfl, rfl⟩
  | v :: vs, _, h, hall => by
    unfold lookupAll at h
    cases hv : qEnv v <;> simp [hv] at h
    cases hr : lookupAll qEnv vs <;> simp [hr] at h
    subst h
    rename_i tv _
    have hvU := hall v (List.mem_cons_self ..)
    simp only [unliftFp16Env, hv] at hvU
    cases hu : unliftFp16Tensor? tv <;> simp [hu] at hvU
    rename_i u
    obtain ⟨us, rfl, hLuRest⟩ := lookupAll_lift hr (fun w hw => hall w (List.mem_cons_of_mem _ hw))
    exact ⟨u :: us, by rw [liftFp16Tensor_of_unlift hu]; rfl,
      by simp [lookupAll, unliftFp16Env, hv, hu, hLuRest]⟩

private theorem bindOutputs_lift :
    ∀ {outs : List (ValueId × TensorType)} {us : List (TensorVal UInt16)} {qEnv : Env CoreQuantScalar},
      outs.length = us.length →
      unliftFp16Env (bindOutputs qEnv outs (us.map liftFp16Tensor)) =
        bindOutputs (unliftFp16Env qEnv) outs us ∧
      ∀ v, v ∉ outs.map Prod.fst → bindOutputs qEnv outs (us.map liftFp16Tensor) v = qEnv v
  | [], [], _, _ => ⟨rfl, fun _ _ => rfl⟩
  | (vid, _) :: outs, u :: us, qEnv, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [List.map_cons, bindOutputs]
    have ⟨hU, hPres⟩ := bindOutputs_lift (outs := outs) (us := us) (qEnv := Env.set qEnv vid (liftFp16Tensor u)) hlen
    rw [unliftFp16Env_set_lift] at hU
    refine ⟨hU, fun v hv => ?_⟩
    simp only [List.mem_cons, not_or] at hv
    rw [hPres v hv.2]; simp [Env.set, beq_false_of_ne hv.1]
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp at h

private theorem shapesMatch_lift :
    ∀ (outs : List (ValueId × TensorType)) (us : List (TensorVal UInt16)),
      shapesMatch outs (us.map liftFp16Tensor) = shapesMatch outs us
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | (_, _) :: os, u :: us => by simp [shapesMatch, liftFp16Tensor, shapesMatch_lift os us]

private theorem shapesMatch_len {α : Type} :
    ∀ {outs : List (ValueId × TensorType)} {us : List (TensorVal α)},
      shapesMatch outs us = true → outs.length = us.length
  | [], [], _ => rfl
  | (_, _) :: os, u :: us, h => by
    simp only [shapesMatch, Bool.and_eq_true] at h; simp [shapesMatch_len h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [shapesMatch] at h

private theorem evalCompute_fallback_lift (op : CoreOp) (fIns : List (TensorVal UInt16))
    (outTys : List TensorType)
    (h : coreFp16QuantEvalCompute op (fIns.map liftFp16Tensor) outTys =
      match unliftFp16Tensors? (fIns.map liftFp16Tensor) with
      | some insF16 => (coreFp16EvalCompute op insF16 outTys).map (·.map liftFp16Tensor)
      | none => none) :
    coreFp16QuantEvalCompute op (fIns.map liftFp16Tensor) outTys =
      (coreFp16EvalCompute op fIns outTys).map (·.map liftFp16Tensor) := by
  rw [h, unliftFp16Tensors_lift]

private theorem evalOp_quant_lift {op : CoreOp} {fIns : List (TensorVal UInt16)}
    {outTys : List TensorType}
    (hNotQConst : ∀ q, op ≠ .const (.quant q))
    (hNotDeq : ∀ fmt, op ≠ .dequantize fmt) :
    coreFp16QuantSem.evalOp op (fIns.map liftFp16Tensor) outTys =
      (coreFp16Sem.evalOp op fIns outTys).map (·.map liftFp16Tensor) := by
  unfold coreFp16QuantSem coreFp16Sem mkCoreSemantics; dsimp only
  cases op with
  | transpose perm =>
    have hFb := evalCompute_fallback_lift (.transpose perm) fIns outTys rfl
    rcases fIns with _ | ⟨t, _ | _⟩ <;> rcases outTys with _ | ⟨_, _ | _⟩
    all_goals first
      | (simp only [List.map_cons, List.map_nil]; simp only [evalTranspose_lift, Option.map_map, Function.comp_def]; rfl)
      | exact hFb
  | reshape sh =>
    have hFb := evalCompute_fallback_lift (.reshape sh) fIns outTys rfl
    rcases fIns with _ | ⟨t, _ | _⟩ <;> rcases outTys with _ | ⟨_, _ | _⟩
    all_goals first
      | (simp only [List.map_cons, List.map_nil]; simp only [evalReshape_lift, Option.map_map, Function.comp_def]; rfl)
      | exact hFb
  | slice beg en st =>
    have hFb := evalCompute_fallback_lift (.slice beg en st) fIns outTys rfl
    rcases fIns with _ | ⟨t, _ | _⟩ <;> rcases outTys with _ | ⟨_, _ | _⟩
    all_goals first
      | (simp only [List.map_cons, List.map_nil]; simp only [evalSlice_lift, Option.map_map, Function.comp_def]; rfl)
      | exact hFb
  | concat ax =>
    have hFb := evalCompute_fallback_lift (.concat ax) fIns outTys rfl
    rcases outTys with _ | ⟨_, _ | _⟩
    all_goals first
      | (simp only [evalConcat_lift, Option.map_map, Function.comp_def]; rfl)
      | exact hFb
  | const payload =>
    cases payload with
    | quant q => exact absurd rfl (hNotQConst q)
    | fp16 _ | f32 _ => simp [coreFp16QuantEvalCompute, unliftFp16Tensors_lift]
  | dequantize fmt => exact absurd rfl (hNotDeq fmt)
  | conv _ _ _ _ _ _ hasBias _ =>
    rcases outTys with _ | ⟨_, _ | _⟩
    · simp [coreFp16QuantEvalCompute, unliftFp16Tensors_lift]
    · rcases fIns with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩
      · simp [coreFp16QuantEvalCompute, coreFp16EvalCompute]
      · simp [coreFp16QuantEvalCompute, coreFp16EvalCompute]
      · cases hasBias <;> simp [coreFp16QuantEvalCompute, coreFp16EvalCompute, unliftFp16Tensor_lift]
      · cases hasBias <;> simp [coreFp16QuantEvalCompute, coreFp16EvalCompute, unliftFp16Tensor_lift]
      · simp [coreFp16QuantEvalCompute, coreFp16EvalCompute]
    · simp [coreFp16QuantEvalCompute, unliftFp16Tensors_lift]
  | elemUnary _ | elemBinary _ | lut _ | pool _ _ _ _ _ _ _ | reduce _ _ _ _ | matmul _ _ _ =>
    simp [coreFp16QuantEvalCompute, unliftFp16Tensors_lift]

theorem evalNode_quant_to_fp16 {nd : IRNode CoreOp} {qEnv qEnv' : Env CoreQuantScalar}
    (hNotQConst : ∀ q, nd.op ≠ .const (.quant q))
    (hNotDeq : ∀ fmt, nd.op ≠ .dequantize fmt)
    (hInsFp16 : ∀ v ∈ nd.inputs.toList, (unliftFp16Env qEnv v).isSome = true)
    (hEv : evalNode coreFp16QuantSem qEnv nd = some qEnv') :
    evalNode coreFp16Sem (unliftFp16Env qEnv) nd = some (unliftFp16Env qEnv') ∧
    ∀ v, v ∉ nd.outputIds → qEnv' v = qEnv v := by
  unfold evalNode at hEv ⊢
  cases hlu : lookupAll qEnv nd.inputs.toList <;> simp only [hlu] at hEv
  · cases hEv
  · obtain ⟨fIns, rfl, hLuF⟩ := lookupAll_lift hlu hInsFp16
    rw [hLuF]; dsimp only
    rw [evalOp_quant_lift hNotQConst hNotDeq] at hEv
    cases hFOp : coreFp16Sem.evalOp nd.op fIns (nd.outputs.toList.map Prod.snd) <;>
      simp only [hFOp, Option.map_none, Option.map_some] at hEv ⊢
    · cases hEv
    · rename_i fOuts
      rw [shapesMatch_lift] at hEv
      cases hsm : shapesMatch nd.outputs.toList fOuts <;> simp only [hsm, ↓reduceIte, Bool.false_eq_true] at hEv ⊢
      · cases hEv
      · cases hEv
        have ⟨hU, hPres⟩ := bindOutputs_lift (outs := nd.outputs.toList) (us := fOuts) (qEnv := qEnv) (shapesMatch_len hsm)
        exact ⟨congrArg some hU.symm, fun v hv => hPres v (by simpa [IRNode.outputIds] using hv)⟩

private theorem inputShapesMatch_lift (env : Env UInt16) :
    ∀ (ins : List (ValueId × String × TensorType)),
      inputShapesMatch (liftFp16Env env) ins = inputShapesMatch env ins
  | [] => rfl
  | (v, _, _) :: rest => by
    unfold inputShapesMatch
    cases hv : env v with
    | none => simp [liftFp16Env, hv]
    | some _ => simp [liftFp16Env, hv, liftFp16Tensor, inputShapesMatch_lift env rest]

private theorem lookupAll_liftFp16Env (env : Env UInt16) :
    ∀ {vs : List ValueId} {vals : List (TensorVal UInt16)},
      lookupAll env vs = some vals →
      lookupAll (liftFp16Env env) vs = some (vals.map liftFp16Tensor)
  | [], _, h => by cases h; rfl
  | v :: vs, _, h => by
    unfold lookupAll at h ⊢
    cases hv : env v <;> simp [hv] at h
    cases hr : lookupAll env vs <;> simp [hr] at h
    subst h; simp [liftFp16Env, hv, lookupAll_liftFp16Env env hr]

private theorem envSet_liftFp16Env (env : Env UInt16) (v : ValueId) (t : TensorVal UInt16) :
    Env.set (liftFp16Env env) v (liftFp16Tensor t) = liftFp16Env (Env.set env v t) := by
  funext k; unfold Env.set liftFp16Env; by_cases hk : (k == v) = true <;> simp [hk]

private theorem bindOutputs_liftFp16Env :
    ∀ {outs : List (ValueId × TensorType)} {us : List (TensorVal UInt16)} {env : Env UInt16},
      outs.length = us.length →
      bindOutputs (liftFp16Env env) outs (us.map liftFp16Tensor) =
        liftFp16Env (bindOutputs env outs us)
  | [], [], _, _ => rfl
  | (_, _) :: _, _ :: _, _, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [List.map_cons, bindOutputs, envSet_liftFp16Env]
    exact bindOutputs_liftFp16Env hlen
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp at h

private theorem evalOp_fp16_to_quant {op : CoreOp} {fIns fOuts : List (TensorVal UInt16)}
    {outTys : List TensorType}
    (h : coreFp16Sem.evalOp op fIns outTys = some fOuts) :
    coreFp16QuantSem.evalOp op (fIns.map liftFp16Tensor) outTys = some (fOuts.map liftFp16Tensor) := by
  have hNotQ : ∀ q, op ≠ .const (.quant q) := by
    intro q heq; subst heq
    unfold coreFp16Sem mkCoreSemantics at h; dsimp only at h
    rcases fIns with _ | _ <;> rcases outTys with _ | ⟨o0, _ | _⟩ <;> simp [coreFp16EvalCompute] at h
    split at h
    · rename_i heq; cases o0.dtype <;> simp [constPayloadToF16Words?] at heq
    · cases h.2
  have hNotD : ∀ fmt, op ≠ .dequantize fmt := by
    intro fmt heq; subst heq; simp [coreFp16Sem, mkCoreSemantics, coreFp16EvalCompute] at h
  rw [evalOp_quant_lift hNotQ hNotD, h]; rfl

private theorem evalNode_fp16_to_quant {nd : IRNode CoreOp} {env env' : Env UInt16}
    (h : evalNode coreFp16Sem env nd = some env') :
    evalNode coreFp16QuantSem (liftFp16Env env) nd = some (liftFp16Env env') := by
  unfold evalNode at h ⊢
  cases hlu : lookupAll env nd.inputs.toList <;> simp only [hlu] at h
  · cases h
  · rename_i fIns
    rw [lookupAll_liftFp16Env env hlu]; dsimp only
    cases hOp : coreFp16Sem.evalOp nd.op fIns (nd.outputs.toList.map Prod.snd) <;> simp only [hOp] at h
    · cases h
    · rename_i fOuts
      rw [evalOp_fp16_to_quant hOp]; dsimp only
      rw [shapesMatch_lift]
      cases hsm : shapesMatch nd.outputs.toList fOuts <;> simp only [hsm, ↓reduceIte, Bool.false_eq_true] at h ⊢
      · cases h
      · cases h; exact congrArg some (bindOutputs_liftFp16Env (shapesMatch_len hsm))

private theorem evalNodes_fp16_to_quant :
    ∀ {nds : List (IRNode CoreOp)} {env env' : Env UInt16},
      evalNodes coreFp16Sem env nds = some env' →
      evalNodes coreFp16QuantSem (liftFp16Env env) nds = some (liftFp16Env env')
  | [], _, _, h => by cases h; rfl
  | nd :: _, env, _, h => by
    unfold evalNodes at h ⊢
    cases h1 : evalNode coreFp16Sem env nd <;> simp only [h1] at h
    · cases h
    · rw [evalNode_fp16_to_quant h1]; exact evalNodes_fp16_to_quant h

private theorem evalGraph_fp16_to_quant {g : SSAGraph CoreOp} {env env' : Env UInt16}
    (h : evalGraph coreFp16Sem g env = some env') :
    evalGraph coreFp16QuantSem g (liftFp16Env env) = some (liftFp16Env env') := by
  unfold evalGraph at h ⊢
  rw [inputShapesMatch_lift]
  split at h <;> try cases h
  rename_i hm; simp only [hm, ↓reduceIte]; exact evalNodes_fp16_to_quant h

/-- Bridge theorem proving `evalCoreFp16Outputs` strictly extends `evalGraphOutputs coreFp16Sem`:
    every CoreIR graph that evaluates under pure-fp16 `coreFp16Sem` evaluates to the exact same
    output tensors under `evalCoreFp16Outputs`. -/
theorem evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs
    (g : SSAGraph CoreOp) (env : Env UInt16) (ys : List (TensorVal UInt16))
    (h : evalGraphOutputs coreFp16Sem g env = some ys) :
    evalCoreFp16Outputs g env = some ys := by
  unfold evalGraphOutputs at h
  cases hg : evalGraph coreFp16Sem g env <;> simp only [hg] at h
  · cases h
  · unfold evalCoreFp16Outputs evalGraphOutputs
    rw [evalGraph_fp16_to_quant hg]; dsimp only
    rw [lookupAll_liftFp16Env _ h]
    exact unliftFp16Tensors_lift ys

@[expose] def CoreQuantEnvTyped (qEnvMap : CoreQuantEnv) (qEnv : Env CoreQuantScalar) : Prop :=
  ∀ v isDeq qShape qWeights,
    lookupCoreQuant qEnvMap v = some (isDeq, qShape, qWeights) →
    ∃ cout cin kh kw,
      qShape = [cout, cin, kh, kw] ∧
      0 < cout ∧ 0 < cin ∧ 0 < kh ∧ 0 < kw ∧
      qWeights.Valid cout cin (kh * kw) ∧
      if isDeq then
        ∃ t, qEnv v = some t ∧
          t.shape = [cout, cin, kh, kw] ∧
          ∀ (i : Fin (shapeProd t.shape)),
            t.data i =
              match qWeights with
              | .pal wWidth pal codes =>
                let code := codes.getD i.val 0
                .deqPal wWidth code (pal.getD code.toNat 0x0000)
              | .int wKind codes storedScales scalePexp zeroPoints? forcedBiasShift? =>
                let stride := cin * kh * kw
                let oc := if stride == 0 then 0 else i.val / stride
                let sc := if storedScales.size == 1 then storedScales.getD 0 0x3c00 else storedScales.getD oc 0x3c00
                let zp? := zeroPoints?.map fun zps => zps.getD oc 0
                .deqInt wKind (codes.getD i.val 0) zp? sc scalePexp forcedBiasShift?
      else
        qEnv v = some (quantWeightsToTensorVal cout cin kh kw qWeights)

theorem coreQuantEnvTyped_nil (qEnv : Env CoreQuantScalar) : CoreQuantEnvTyped [] qEnv :=
  fun _ _ _ _ h => by cases h

-- ============================================================================
-- 2. Small Decidability & Lookup Helpers
-- ============================================================================

theorem except_bind_ok_c2a {α β : Type} {x : Except String α} {f : α → Except String β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b :=
  except_bind_ok h

theorem parseDims4D_props {sh : Array Nat} {d : TensorDims}
    (h : parseDims4D? sh = some d) :
    sh.toList = [1, d.c, d.h, d.w] ∧ 0 < d.c ∧ 0 < d.h ∧ 0 < d.w := by
  unfold parseDims4D? at h
  split at h
  · rename_i c hh w hlist
    split at h <;> cases h
    rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hlist, hc.1.1, hc.1.2, hc.2⟩
  · cases h

theorem parseDims4DList_of_pos {d : TensorDims} (hp : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w) :
    parseDims4DList? [1, d.c, d.h, d.w] = some d := by
  simp [parseDims4DList?, hp.1, hp.2.1, hp.2.2]

theorem tensorDims_eq_of_not_bne_c2a {a b : TensorDims} (h : ¬((a != b) = true)) : a = b :=
  tensorDims_eq_of_beq (by cases hb : (a == b) with | true => rfl | false => exact absurd (by simp [bne, hb]) h)

theorem bcastCompatible_props {dx dz outD : TensorDims}
    (hxp : 0 < dx.c ∧ 0 < dx.h ∧ 0 < dx.w)
    (hzp : 0 < dz.c ∧ 0 < dz.h ∧ 0 < dz.w)
    (hbc : bcastCompatible dx dz outD = true) :
    outD = bcastDims dx dz ∧ BcastValid dx outD ∧ BcastValid dz outD := by
  unfold bcastCompatible at hbc
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hbc
  rcases hbc with ⟨⟨⟨⟨⟨⟨⟨⟨hoc, hoh⟩, how⟩, hxc⟩, hxh⟩, hxw⟩, hzc⟩, hzh⟩, hzw⟩
  refine ⟨?_, ⟨hxp.1, hxp.2.1, hxp.2.2, hxc, hxh, hxw⟩, ⟨hzp.1, hzp.2.1, hzp.2.2, hzc, hzh, hzw⟩⟩
  cases outD; simp [bcastDims] at hoc hoh how ⊢; exact ⟨hoc, hoh, how⟩

private theorem lookupShape_mem :
    ∀ {env : List (ValueId × TensorDims)} {v : ValueId} {d : TensorDims},
      lookupShape env v = some d → (v, d) ∈ env
  | [], _, _, h => by cases h
  | p :: rest, v, d, h => by
    unfold lookupShape at h
    split at h
    · rename_i heq; cases h; rw [← beq_iff_eq.mp heq]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (lookupShape_mem h)

private theorem lookupLogicalShape_mem :
    ∀ {env : CoreShapeEnv} {v : ValueId} {logSh : List Nat} {d : TensorDims},
      lookupLogicalShape env v = some (logSh, d) → (v, logSh, d) ∈ env
  | [], _, _, _, h => by cases h
  | p :: rest, v, logSh, d, h => by
    unfold lookupLogicalShape at h
    split at h
    · rename_i heq; cases h; rw [← beq_iff_eq.mp heq]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (lookupLogicalShape_mem h)

theorem lookupShape_pos {env : List (ValueId × TensorDims)}
    (hall : ∀ p ∈ env, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w)
    {v : ValueId} {d : TensorDims} (hl : lookupShape env v = some d) :
    0 < d.c ∧ 0 < d.h ∧ 0 < d.w :=
  hall (v, d) (lookupShape_mem hl)

theorem list_eq_of_beq {α : Type} [DecidableEq α] {a b : List α} (h : (a == b) = true) :
    a = b :=
  beq_iff_eq.mp h

private theorem not_mem_map_id_of_not_any {id : ValueId} {inps : List DagAneInput}
    (h : ¬(inps.any (fun i => i.id == id) = true)) : id ∉ inps.map (·.id) := by
  intro hmem
  rcases List.mem_map.mp hmem with ⟨inp, hinp, hid⟩
  exact h (List.any_eq_true.mpr ⟨inp, hinp, beq_iff_eq.mpr hid⟩)

private theorem extractDagInputs_cons_inv {id : ValueId} {nm : String} {ty : TensorType}
    {rest : List (ValueId × String × TensorType)} {inps : List DagAneInput}
    (h : extractDagInputs ((id, nm, ty) :: rest) = some inps) :
    ∃ d inps', ¬((ty.dtype != .fp16) = true) ∧ parseDims4D? ty.shape = some d ∧
      extractDagInputs rest = some inps' ∧ ¬(inps'.any (fun inp => inp.id == id) = true) ∧
      inps = { id := id, dims := d } :: inps' := by
  unfold extractDagInputs at h
  split at h; · cases h
  rename_i hfp
  cases hd : parseDims4D? ty.shape <;> simp only [hd] at h
  · cases h
  cases hr : extractDagInputs rest <;> simp only [hr] at h
  · cases h
  split at h; · cases h
  cases h; exact ⟨_, _, hfp, rfl, rfl, ‹_›, rfl⟩

private theorem extractDagInputsLogical_cons_inv {id : ValueId} {nm : String} {ty : TensorType}
    {rest : List (ValueId × String × TensorType)} {inps : List DagAneInput} {shs : List (List Nat)}
    (h : extractDagInputsLogical ((id, nm, ty) :: rest) = some (inps, shs)) :
    ∃ d inps' shs', ¬((ty.dtype != .fp16) = true) ∧ logicalToDims? ty.shape.toList = some d ∧
      extractDagInputsLogical rest = some (inps', shs') ∧
      ¬(inps'.any (fun inp => inp.id == id) = true) ∧
      inps = { id := id, dims := d } :: inps' ∧ shs = ty.shape.toList :: shs' := by
  unfold extractDagInputsLogical at h
  split at h; · cases h
  rename_i hfp
  cases hd : logicalToDims? ty.shape.toList <;> simp only [hd] at h
  · cases h
  cases hr : extractDagInputsLogical rest <;> simp only [hr] at h
  · cases h
  rename_i d pair; rcases pair with ⟨inps', shs'⟩
  split at h; · cases h
  cases h; exact ⟨d, inps', shs', hfp, rfl, rfl, ‹_›, rfl, rfl⟩

theorem extractDagInputs_props_c2a :
    ∀ {raw : List (ValueId × String × TensorType)} {inps : List DagAneInput},
      extractDagInputs raw = some inps →
      inps.length = raw.length ∧
      (inps.map (·.id)).Nodup ∧
      (∀ inp ∈ inps, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w) ∧
      ∀ {env : Env UInt16}, inputShapesMatch env raw = true →
        ∀ v d, lookupShape (dagInputShapeEnv inps) v = some d →
          ∃ t, env v = some t ∧ t.shape = [1, d.c, d.h, d.w]
  | [], _, h => by
    cases h
    exact ⟨rfl, List.nodup_nil, (fun _ hm => by cases hm), (fun _ _ _ hl => by cases hl)⟩
  | (id, _, ty) :: rest, _, h => by
    obtain ⟨d, inps', _, hd, hr, hnot, rfl⟩ := extractDagInputs_cons_inv h
    have ⟨hlen, hnd, hpos, htyped⟩ := extractDagInputs_props_c2a hr
    have ⟨hshD, hposD⟩ := parseDims4D_props hd
    refine ⟨by simp [hlen], List.nodup_cons.mpr ⟨not_mem_map_id_of_not_any hnot, hnd⟩,
      fun inp hm => (List.mem_cons.mp hm).elim (fun h => h ▸ hposD) (hpos inp), ?_⟩
    intro env hm v dv hl
    unfold inputShapesMatch at hm
    cases hev : env id <;> simp [hev] at hm
    rename_i t0
    unfold dagInputShapeEnv lookupShape at hl
    by_cases heq : id == v
    · simp only [heq, ↓reduceIte, Option.some.injEq] at hl
      subst hl; rw [← beq_iff_eq.mp heq]
      exact ⟨t0, hev, hm.1.trans hshD⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hl
      exact htyped hm.2 v dv hl

theorem dagInputShapeEnv_pos_c2a {inps : List DagAneInput}
    (h : ∀ inp ∈ inps, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w) :
    ∀ p ∈ dagInputShapeEnv inps, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w := by
  induction inps with
  | nil => intro _ hm; cases hm
  | cons inp _ ih =>
    intro p hm
    exact (List.mem_cons.mp hm).elim (fun e => e ▸ h inp (List.mem_cons_self ..))
      (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) p)

theorem lookupLogicalShape_ok {env : CoreShapeEnv}
    (hall : ∀ p ∈ env, logicalToDims? p.2.1 = some p.2.2)
    {v : ValueId} {logSh : List Nat} {d : TensorDims}
    (hl : lookupLogicalShape env v = some (logSh, d)) :
    logicalToDims? logSh = some d :=
  hall (v, logSh, d) (lookupLogicalShape_mem hl)

theorem lookupLogicalShape_pos {env : CoreShapeEnv}
    (hall : ∀ p ∈ env, logicalToDims? p.2.1 = some p.2.2)
    {v : ValueId} {logSh : List Nat} {d : TensorDims}
    (hl : lookupLogicalShape env v = some (logSh, d)) :
    0 < d.c ∧ 0 < d.h ∧ 0 < d.w :=
  logicalToDims_pos (lookupLogicalShape_ok hall hl)

theorem lookupLogicalShape_mem_id :
    ∀ {env : CoreShapeEnv} {v : ValueId} {logSh : List Nat} {d : TensorDims},
      lookupLogicalShape env v = some (logSh, d) → ∃ p ∈ env, p.1 = v
  | _, _, _, _, h => ⟨(_, _, _), lookupLogicalShape_mem h, rfl⟩

theorem extractDagInputsLogical_props :
    ∀ {raw : List (ValueId × String × TensorType)} {inps : List DagAneInput} {shs : List (List Nat)},
      extractDagInputsLogical raw = some (inps, shs) →
      inps.length = raw.length ∧
      shs.length = inps.length ∧
      (inps.map (·.id)).Nodup ∧
      (∀ (i : Nat) (hi : i < inps.length) (hs : i < shs.length), logicalToDims? shs[i] = some inps[i].dims) ∧
      (∀ p ∈ dagInputLogicalShapeEnv inps shs, logicalToDims? p.2.1 = some p.2.2) ∧
      (∀ p ∈ dagInputLogicalShapeEnv inps shs, ∃ nm ty, (p.1, nm, ty) ∈ raw) ∧
      ∀ {env : Env UInt16}, inputShapesMatch env raw = true →
        ∀ v logSh d, lookupLogicalShape (dagInputLogicalShapeEnv inps shs) v = some (logSh, d) →
          ∃ t, env v = some t ∧ t.shape = logSh ∧ logicalToDims? t.shape = some d
  | [], _, _, h => by
    cases h
    exact ⟨rfl, rfl, List.nodup_nil, (fun _ hi _ => by cases hi), (fun _ hm => by cases hm),
      (fun _ hm => by cases hm), (fun _ _ _ _ hl => by cases hl)⟩
  | (id, nm, ty) :: rest, _, _, h => by
    obtain ⟨d, inps', shs', _, hd, hr, hnot, rfl, rfl⟩ := extractDagInputsLogical_cons_inv h
    have ⟨hlen, hslen, hnd, hIdx, hEnvOk, hRaw, htyped⟩ := extractDagInputsLogical_props hr
    refine ⟨by simp [hlen], by simp [hslen], List.nodup_cons.mpr ⟨not_mem_map_id_of_not_any hnot, hnd⟩,
      fun i hi hs => by cases i with | zero => exact hd | succ k => exact hIdx k (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hs),
      fun p hm => (List.mem_cons.mp hm).elim (fun e => e ▸ hd) (hEnvOk p),
      fun p hm => (List.mem_cons.mp hm).elim (fun e => e ▸ ⟨nm, ty, List.mem_cons_self ..⟩)
        (fun hm' => let ⟨nm', ty', hm''⟩ := hRaw p hm'; ⟨nm', ty', List.mem_cons_of_mem _ hm''⟩), ?_⟩
    intro env hm v logSh dv hl
    unfold inputShapesMatch at hm
    cases hev : env id <;> simp [hev] at hm
    rename_i t0
    unfold dagInputLogicalShapeEnv lookupLogicalShape at hl
    by_cases heq : id == v
    · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hl
      rcases hl with ⟨rfl, rfl⟩; rw [← beq_iff_eq.mp heq]
      exact ⟨t0, hev, hm.1, hm.1.symm ▸ hd⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hl
      exact htyped hm.2 v logSh dv hl

theorem extractDagInputs_to_logical :
    ∀ {raw : List (ValueId × String × TensorType)} {inps : List DagAneInput},
      extractDagInputs raw = some inps →
      extractDagInputsLogical raw = some (inps, inps.map fun i => [1, i.dims.c, i.dims.h, i.dims.w])
  | [], _, h => by cases h; rfl
  | (id, _, ty) :: rest, _, h => by
    obtain ⟨d, inps', hfp, hd, hr, hnot, rfl⟩ := extractDagInputs_cons_inv h
    have ⟨hsh, hpos⟩ := parseDims4D_props hd
    have hlog : logicalToDims? ty.shape.toList = some d := hsh ▸ logicalToDims_of_4D hpos
    unfold extractDagInputsLogical
    rw [ite_eq_right_of_eq_false (h := eq_false hfp), hlog, extractDagInputs_to_logical hr]
    dsimp only
    rw [ite_eq_right_of_eq_false (h := eq_false hnot)]
    simp [hsh]

-- ============================================================================
-- 3. CoreIR Evaluation Invariant vs `CoreDagDesc`
-- ============================================================================

@[expose] def CoreEnvTyped (sEnv : CoreShapeEnv) (cEnv : Env UInt16) : Prop :=
  ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) →
    ∃ t, cEnv v = some t ∧ t.shape = logSh ∧ logicalToDims? t.shape = some d

@[expose] def CoreConstEnvTyped (constEnv : CoreConstEnv) (cEnv : Env UInt16) : Prop :=
  ∀ v sh ws, lookupCoreConst constEnv v = some (sh, ws) →
    ws.size = shapeProd sh ∧
    ∃ t, cEnv v = some t ∧ t.shape = sh ∧
      ∀ (idx : Fin (shapeProd t.shape)), t.data idx = ws.getD idx.val 0x0000

@[expose] def CoreConcatInputs (cEnv : Env UInt16) :
    List ValueId → List TensorDims → List ((d : TensorDims) × Tensor UInt16 d) → Prop
  | [], [], [] => True
  | v :: vs, d :: ds, ⟨d', t⟩ :: ts =>
    d' = d ∧
    (∃ (tVal : TensorVal UInt16) (hsh : logicalToDims? tVal.shape = some d'),
      cEnv v = some tVal ∧ ∀ ch r col, t ch r col = tensorValToTensorLogical d' tVal hsh ch r col) ∧
    CoreConcatInputs cEnv vs ds ts
  | _, _, _ => False

@[expose] def CoreNodeSatisfied (cEnvFinal : Env UInt16) : DagAneNode → Prop
  | .unary cIn cOut dims dagOp =>
    ∃ (txVal tyVal : TensorVal UInt16)
      (hx : logicalToDims? txVal.shape = some dims)
      (hy : logicalToDims? tyVal.shape = some dims),
      cEnvFinal cIn = some txVal ∧
      cEnvFinal cOut = some tyVal ∧
      ∀ (ch : Fin dims.c) (r : Fin dims.h) (col : Fin dims.w),
        tensorValToTensorLogical dims tyVal hy ch r col =
          evalDagUnaryOp dagOp (tensorValToTensorLogical dims txVal hx ch r col)
  | .binary cX cZ cOut xDims zDims outDims peBin rev =>
    rev = false ∧
    ∃ (txVal tzVal tyVal : TensorVal UInt16)
      (hx : logicalToDims? txVal.shape = some xDims)
      (hz : logicalToDims? tzVal.shape = some zDims)
      (hy : logicalToDims? tyVal.shape = some outDims)
      (hbx : BcastValid xDims outDims)
      (hbz : BcastValid zDims outDims),
      cEnvFinal cX = some txVal ∧
      cEnvFinal cZ = some tzVal ∧
      cEnvFinal cOut = some tyVal ∧
      ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        tensorValToTensorLogical outDims tyVal hy ch r col =
          peF16Binary (peBinOpToMachine peBin)
            ((tensorValToTensorLogical xDims txVal hx).bget hbx ch r col)
            ((tensorValToTensorLogical zDims tzVal hz).bget hbz ch r col)
  | .neConv cIn cOut inDims outDims kh kw sy sx pt pl isDw weights bias? act 1 1 false =>
    ∃ (effBias? : Option (Array UInt16)),
      effectiveConvBias? outDims.c bias? act = some effBias? ∧
      ∃ (txVal tyVal : TensorVal UInt16)
        (hxSh : logicalToDims? txVal.shape = some inDims)
        (hySh : logicalToDims? tyVal.shape = some outDims),
        cEnvFinal cIn = some txVal ∧
        cEnvFinal cOut = some tyVal ∧
        ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
          let cinW := if isDw then 1 else inDims.c
          let taps := kh * kw
          let tx := tensorValToTensorLogical inDims txVal hxSh
          let readIn (c y x : Nat) : UInt16 :=
            if hc : c < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
              tx ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
            else 0x0000
          let weightAt (oc ci tp : Nat) : UInt16 :=
            weights.getD ((oc * cinW + ci) * taps + tp) 0x0000
          let biasAt (oc : Nat) : UInt16 :=
            match effBias? with
            | none => 0x0000
            | some b => b.getD oc 0x0000
          tensorValToTensorLogical outDims tyVal hySh ch r col =
            act.eval (evalNeConvPixel inDims.h inDims.w cinW kh kw sy sx pt pl isDw
              readIn weightAt biasAt ch.val r.val col.val)
  | .neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => False
  | .neConvQuant cIn cOut inDims outDims kh kw pt pl qWeights bias? act =>
    ∃ (txVal tyVal : TensorVal UInt16)
      (hx : logicalToDims? txVal.shape = some inDims)
      (hy : logicalToDims? tyVal.shape = some outDims),
      cEnvFinal cIn = some txVal ∧
      cEnvFinal cOut = some tyVal ∧
      evalNeConvQuantTensor inDims outDims kh kw pt pl qWeights bias? act
        (tensorValToTensorLogical inDims txVal hx) =
        some (tensorValToTensorLogical outDims tyVal hy)
  | .pePool cIn cOut inDims outDims kh kw sy sx pt pl kind =>
    ∃ (txVal tyVal : TensorVal UInt16)
      (hx : logicalToDims? txVal.shape = some inDims)
      (hy : logicalToDims? tyVal.shape = some outDims),
      cEnvFinal cIn = some txVal ∧
      cEnvFinal cOut = some tyVal ∧
      ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        let tx := tensorValToTensorLogical inDims txVal hx
        let readIn (c y x : Nat) : UInt16 :=
          if hc : c < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
            tx ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
          else 0x0000
        tensorValToTensorLogical outDims tyVal hy ch r col =
          evalPePoolPixel inDims.h inDims.w kh kw sy sx pt pl kind readIn ch.val r.val col.val
  | .nePool cIn cOut inDims outDims kh kw sy sx pt pl kind =>
    ∃ (txVal tyVal : TensorVal UInt16)
      (hx : logicalToDims? txVal.shape = some inDims)
      (hy : logicalToDims? tyVal.shape = some outDims),
      cEnvFinal cIn = some txVal ∧
      cEnvFinal cOut = some tyVal ∧
      ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        let tx := tensorValToTensorLogical inDims txVal hx
        let readIn (c y x : Nat) : UInt16 :=
          if hc : c < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
            tx ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
          else 0x0000
        tensorValToTensorLogical outDims tyVal hy ch r col =
          evalNePoolPixel inDims.h inDims.w kh kw sy sx pt pl kind readIn ch.val r.val col.val
  | .cSlice cIn cOut inDims outDims cStart =>
    ∃ (hH : outDims.h = inDims.h) (hW : outDims.w = inDims.w) (hCB : cStart + outDims.c ≤ inDims.c)
      (txVal tyVal : TensorVal UInt16)
      (hx : logicalToDims? txVal.shape = some inDims)
      (hy : logicalToDims? tyVal.shape = some outDims),
      cEnvFinal cIn = some txVal ∧
      cEnvFinal cOut = some tyVal ∧
      ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        tensorValToTensorLogical outDims tyVal hy ch r col =
          tensorValToTensorLogical inDims txVal hx
            ⟨cStart + ch.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left ch.isLt cStart) hCB⟩
            ⟨r.val, hH ▸ r.isLt⟩ ⟨col.val, hW ▸ col.isLt⟩
  | .cConcat cInIds cOut cInDims outDims =>
    ∃ (tyVal : TensorVal UInt16)
      (hy : logicalToDims? tyVal.shape = some outDims)
      (ts : List ((d : TensorDims) × Tensor UInt16 d)),
      cEnvFinal cOut = some tyVal ∧
      CoreConcatInputs cEnvFinal cInIds cInDims ts ∧
      ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        tensorValToTensorLogical outDims tyVal hy ch r col =
          evalConcatPixel outDims.h outDims.w ts ch.val r col
  | .peReduce cIn cOut inDims outDims rc rh kind =>
    ∃ (txVal tyVal : TensorVal UInt16)
      (hx : logicalToDims? txVal.shape = some inDims)
      (hy : logicalToDims? tyVal.shape = some outDims),
      cEnvFinal cIn = some txVal ∧
      cEnvFinal cOut = some tyVal ∧
      ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        tensorValToTensorLogical outDims tyVal hy ch r col =
          peReduceEvalTensor inDims outDims rc rh kind (tensorValToTensorLogical inDims txVal hx) ch r col
  | .neChannelReduce cIn cOut inDims outDims kind =>
    ∃ (txVal tyVal : TensorVal UInt16)
      (hx : logicalToDims? txVal.shape = some inDims)
      (hy : logicalToDims? tyVal.shape = some outDims),
      cEnvFinal cIn = some txVal ∧
      cEnvFinal cOut = some tyVal ∧
      ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        let tx := tensorValToTensorLogical inDims txVal hx
        let readIn (c y x : Nat) : UInt16 :=
          if hc : c < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
            tx ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
          else 0x0000
        tensorValToTensorLogical outDims tyVal hy ch r col =
          evalNeChannelReducePixel inDims.c kind readIn r.val col.val
  | .reshape cIn cOut inDims outDims applyNorm =>
    ReshapeSatisfied cEnvFinal cIn cOut inDims outDims applyNorm
  | .transpose cIn cOut inDims outDims perm =>
    TransposeSatisfied cEnvFinal cIn cOut inDims outDims perm
  | .matmulTr cIn cOut heads rows cols =>
    MatmulTrSatisfied cEnvFinal cIn cOut heads rows cols
  | .neMatmul cA cB cOut heads m k n m0 totalM scaleBits =>
    NeMatmulSatisfied cEnvFinal cA cB cOut heads m k n m0 totalM scaleBits
  | .matmulJoin cIns cOut heads totalM n sliceMs =>
    MatmulJoinSatisfied cEnvFinal cIns cOut heads totalM n sliceMs
  | .constAnchor cIn cOut inDims =>
    ∃ (hc : 0 < inDims.c) (hh : 0 < inDims.h) (hw : 0 < inDims.w)
      (txVal tyVal : TensorVal UInt16)
      (hx : logicalToDims? txVal.shape = some inDims)
      (hy : logicalToDims? tyVal.shape = some { c := 1, h := 1, w := 1 }),
      cEnvFinal cIn = some txVal ∧
      cEnvFinal cOut = some tyVal ∧
      ∀ (ch : Fin 1) (r : Fin 1) (col : Fin 1),
        tensorValToTensorLogical { c := 1, h := 1, w := 1 } tyVal hy ch r col =
          neNorm (tensorValToTensorLogical inDims txVal hx ⟨0, hc⟩ ⟨0, hh⟩ ⟨0, hw⟩)
  | .slice4D cIn cOut inDims outDims c0 h0 w0 cStep hStep =>
    ∃ (hCB : c0 + (outDims.c - 1) * cStep < inDims.c)
      (hHB : h0 + (outDims.h - 1) * hStep < inDims.h)
      (hWB : w0 + outDims.w ≤ inDims.w)
      (txVal tyVal : TensorVal UInt16)
      (hx : logicalToDims? txVal.shape = some inDims)
      (hy : logicalToDims? tyVal.shape = some outDims),
      cEnvFinal cIn = some txVal ∧
      cEnvFinal cOut = some tyVal ∧
      ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        have hch : c0 + ch.val * cStep < inDims.c :=
          Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right cStep (Nat.le_sub_one_of_lt ch.isLt)) c0) hCB
        have hr : h0 + r.val * hStep < inDims.h :=
          Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right hStep (Nat.le_sub_one_of_lt r.isLt)) h0) hHB
        tensorValToTensorLogical outDims tyVal hy ch r col =
          tensorValToTensorLogical inDims txVal hx ⟨c0 + ch.val * cStep, hch⟩
            ⟨h0 + r.val * hStep, hr⟩
            ⟨w0 + col.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left col.isLt w0) hWB⟩
  | .hwConcat cInIds cOut cInDims outDims axis =>
    ∃ (tyVal : TensorVal UInt16)
      (hy : logicalToDims? tyVal.shape = some outDims)
      (ts : List ((d : TensorDims) × Tensor UInt16 d)),
      cEnvFinal cOut = some tyVal ∧
      CoreConcatInputs cEnvFinal cInIds cInDims ts ∧
      ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        tensorValToTensorLogical outDims tyVal hy ch r col =
          evalHwConcatPixel axis outDims ts ch r col (if axis == 2 then r.val else col.val)

theorem flatIndex_4d (d : TensorDims) (ch r col : Nat) :
    flatIndex [1, d.c, d.h, d.w] [0, ch, r, col] = flatIdx4D d ch r col := by
  simp only [flatIndex, shapeProd, flatIdx4D, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
  rw [Nat.add_assoc]

theorem unflatten_flatIdx4D (d : TensorDims) (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    unflatten [1, d.c, d.h, d.w] (flatIdx4D d ch.val r.val col.val) = [0, ch.val, r.val, col.val] := by
  have hremLt : r.val * d.w + col.val < d.h * d.w := mul_add_lt_mul r.isLt col.isLt
  have hflatEq : flatIdx4D d ch.val r.val col.val = ch.val * (d.h * d.w) + (r.val * d.w + col.val) := by
    unfold flatIdx4D; rw [Nat.add_assoc]
  have hidxLt : flatIdx4D d ch.val r.val col.val < d.c * (d.h * d.w) :=
    hflatEq ▸ mul_add_lt_mul ch.isLt hremLt
  simp only [unflatten, shapeProd, Nat.mul_one, Nat.div_one]
  rw [Nat.div_eq_of_lt hidxLt, Nat.mod_eq_of_lt hidxLt, hflatEq,
    mul_add_div hremLt, mul_add_mod hremLt, mul_add_div col.isLt, mul_add_mod col.isLt]

theorem flatIndex_2d (c ch : Nat) :
    flatIndex [1, c] [0, ch] = flatIdx4D { c := c, h := 1, w := 1 } ch 0 0 := by
  simp [flatIndex, shapeProd, flatIdx4D]

theorem flatIndex_3d (h0 m0 k0 bi mi ki : Nat) :
    flatIndex [h0, m0, k0] [bi, mi, ki] = flatIdx4D { c := h0 * m0, h := 1, w := k0 } (bi * m0 + mi) 0 ki := by
  simp only [flatIndex, shapeProd, flatIdx4D, Nat.mul_one, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rw [← Nat.add_assoc, ← Nat.mul_assoc, ← Nat.add_mul]

theorem unflatten_flatIdx4D_2d (c : Nat) (ch : Fin c) :
    unflatten [1, c] (flatIdx4D { c := c, h := 1, w := 1 } ch.val 0 0) = [0, ch.val] := by
  simp only [flatIdx4D, Nat.mul_one, Nat.add_zero, unflatten, shapeProd, Nat.div_one,
    Nat.div_eq_of_lt ch.isLt, Nat.mod_eq_of_lt ch.isLt]

theorem unflatten_flatIdx4D_3d (h0 m0 k0 : Nat) (ch : Fin (h0 * m0)) (col : Fin k0) :
    unflatten [h0, m0, k0] (flatIdx4D { c := h0 * m0, h := 1, w := k0 } ch.val 0 col.val) =
      [ch.val / m0, ch.val % m0, col.val] := by
  have hm0Pos : 0 < m0 := Nat.pos_of_ne_zero fun h => by have := ch.isLt; simp [h] at this
  have hremLt : ch.val % m0 * k0 + col.val < m0 * k0 := mul_add_lt_mul (Nat.mod_lt _ hm0Pos) col.isLt
  have hRec : ch.val / m0 * m0 + ch.val % m0 = ch.val := by rw [Nat.mul_comm, Nat.div_add_mod]
  have hFlat : flatIdx4D { c := h0 * m0, h := 1, w := k0 } ch.val 0 col.val =
      (ch.val / m0) * (m0 * k0) + (ch.val % m0 * k0 + col.val) := by
    unfold flatIdx4D; simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
    conv => lhs; rw [← hRec]
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  simp only [unflatten, shapeProd, Nat.mul_one, Nat.div_one, hFlat,
    mul_add_div hremLt, mul_add_mod hremLt, mul_add_div col.isLt, mul_add_mod col.isLt]

/-- Pointwise correspondence between evaluated concat input `TensorVal`s, logical shape entries,
    and physical `Tensor`s. -/
@[expose] def ConcatValsMatch :
    List (TensorVal UInt16) → List (List Nat × TensorDims) → List ((d : TensorDims) × Tensor UInt16 d) → Prop
  | [], [], [] => True
  | tVal :: vals, (logSh, d) :: entries, ⟨d', t⟩ :: ts =>
    d' = d ∧ tVal.shape = logSh ∧
    (∃ hsh : logicalToDims? tVal.shape = some d',
      ∀ (ch : Fin d'.c) (r : Fin d'.h) (col : Fin d'.w),
        t ch r col = tensorValToTensorLogical d' tVal hsh ch r col) ∧
    ConcatValsMatch vals entries ts
  | _, _, _ => False

theorem lookupLogicalShapeList_base {sEnv : CoreShapeEnv} {cEnv : Env UInt16}
    (htyped : CoreEnvTyped sEnv cEnv) :
    ∀ {vs : List ValueId} {entries : List (List Nat × TensorDims)},
      lookupLogicalShapeList sEnv vs = some entries →
      (∀ v ∈ vs, (lookupLogicalShape sEnv v).isSome = true) ∧
      ∃ (vals : List (TensorVal UInt16)) (ts : List ((d : TensorDims) × Tensor UInt16 d)),
        lookupAll cEnv vs = some vals ∧
        CoreConcatInputs cEnv vs (entries.map Prod.snd) ts ∧
        ConcatValsMatch vals entries ts ∧
        vals.length = entries.length ∧
        (∀ (i : Nat) (hi1 : i < vals.length) (hi2 : i < entries.length),
          vals[i].shape = entries[i].1)
  | [], _, hl => by
    cases hl
    exact ⟨(fun _ hm => by cases hm), [], [], rfl, trivial, trivial, rfl, (fun _ h1 _ => by cases h1)⟩
  | v :: vs, _, hl => by
    unfold lookupLogicalShapeList at hl
    cases hv : lookupLogicalShape sEnv v <;> simp [hv] at hl
    cases hrest : lookupLogicalShapeList sEnv vs <;> simp [hrest] at hl
    subst hl
    rename_i entry0 entriesRest; rcases entry0 with ⟨logSh0, d0⟩
    obtain ⟨tVal0, htEnv0, htSh0, htLog0⟩ := htyped v logSh0 d0 hv
    obtain ⟨hMemRest, valsRest, tsRest, hLuRest, hCciRest, hMatchRest, hLenRest, hShRest⟩ :=
      lookupLogicalShapeList_base htyped hrest
    refine ⟨fun x hx => (List.mem_cons.mp hx).elim (fun e => by simp [e, hv]) (hMemRest x),
      tVal0 :: valsRest, ⟨d0, tensorValToTensorLogical d0 tVal0 htLog0⟩ :: tsRest,
      by simp [lookupAll, htEnv0, hLuRest],
      ⟨rfl, ⟨tVal0, htLog0, htEnv0, fun _ _ _ => rfl⟩, hCciRest⟩,
      ⟨rfl, htSh0, ⟨htLog0, fun _ _ _ => rfl⟩, hMatchRest⟩,
      by simp [hLenRest],
      fun i hi1 hi2 => by
        cases i with
        | zero => exact htSh0
        | succ k => exact hShRest k (Nat.lt_of_succ_lt_succ hi1) (Nat.lt_of_succ_lt_succ hi2)⟩

private theorem logicalToDims_len4 {sh : List Nat} {d : TensorDims}
    (hlog : logicalToDims? sh = some d) (hlen : sh.length = 4) :
    sh = [1, d.c, d.h, d.w] := by
  unfold logicalToDims? at hlog
  split at hlog <;> try simp at hlen
  · split at hlog <;> cases hlog; rfl
  · cases hlog

private theorem logicalToDims_len2 {sh : List Nat} {d : TensorDims}
    (hlog : logicalToDims? sh = some d) (hlen : sh.length = 2) :
    sh = [1, d.c] ∧ d.h = 1 ∧ d.w = 1 := by
  unfold logicalToDims? at hlog
  split at hlog <;> try simp at hlen
  · split at hlog <;> cases hlog; exact ⟨rfl, rfl, rfl⟩
  · cases hlog

private theorem concat_hit {d : TensorDims} {tVal : TensorVal UInt16}
    {t : Tensor UInt16 d} {hsh : logicalToDims? tVal.shape = some d}
    (htEq : ∀ ch r col, t ch r col = tensorValToTensorLogical d tVal hsh ch r col)
    {coords : List Nat} {ch : Fin d.c} {r : Fin d.h} {col : Fin d.w}
    (hFlat : flatIndex tVal.shape coords = flatIdx4D d ch.val r.val col.val) :
    ∃ hlt : flatIndex tVal.shape coords < shapeProd tVal.shape,
      tVal.data ⟨flatIndex tVal.shape coords, hlt⟩ = t ch r col :=
  ⟨hFlat ▸ flatIdx4D_lt_of_logicalToDims hsh ch r col, by
    rw [htEq]; dsimp only [tensorValToTensorLogical]; congr 1; exact Fin.ext hFlat⟩

theorem concatValsMatch_4d_c :
    ∀ {vals : List (TensorVal UInt16)} {entries : List (List Nat × TensorDims)}
      {ts : List ((d : TensorDims) × Tensor UInt16 d)},
      ConcatValsMatch vals entries ts →
      ∀ (hOut wOut ch : Nat) (r : Fin hOut) (col : Fin wOut),
        (∀ p ∈ entries, p.1.length = 4 ∧ p.2.h = hOut ∧ p.2.w = wOut) →
        ch < cConcatSumC (entries.map Prod.snd) →
        ∃ (srcT : TensorVal UInt16) (localAx : Nat)
          (hlt : flatIndex srcT.shape [0, localAx, r.val, col.val] < shapeProd srcT.shape),
          concatLookup 1 vals ch = some (srcT, localAx) ∧
          srcT.data ⟨flatIndex srcT.shape [0, localAx, r.val, col.val], hlt⟩ =
            evalConcatPixel hOut wOut ts ch r col
  | [], [], [], _, _, _, _, _, _, _, hch => by simp [cConcatSumC] at hch
  | tVal0 :: valsRest, (logSh0, d0) :: entriesRest, ⟨d0', t0⟩ :: tsRest,
    ⟨hd0Eq, htSh0, ⟨htLog0, htEq0⟩, hMatchRest⟩, hOut, wOut, ch, r, col, hAll, hch => by
    subst d0'
    have ⟨hLen0, hh0, hw0⟩ := hAll (logSh0, d0) (List.mem_cons_self ..)
    dsimp only at hLen0 hh0 hw0
    have htSh4D : tVal0.shape = [1, d0.c, d0.h, d0.w] := logicalToDims_len4 htLog0 (htSh0 ▸ hLen0)
    unfold concatLookup
    simp only [htSh4D, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    by_cases hlt0 : ch < d0.c
    · simp only [hlt0, ↓reduceIte]
      obtain ⟨hFlt, hData⟩ := concat_hit htEq0 (ch := ⟨ch, hlt0⟩) (r := ⟨r.val, hh0.symm ▸ r.isLt⟩)
        (col := ⟨col.val, hw0.symm ▸ col.isLt⟩) (by rw [htSh4D, flatIndex_4d])
      refine ⟨tVal0, ch, hFlt, rfl, ?_⟩
      unfold evalConcatPixel
      simp only [hlt0, hh0, hw0, and_self, ↓reduceDIte]
      exact hData
    · simp only [hlt0, ↓reduceIte]
      have hch' : ch - d0.c < cConcatSumC (entriesRest.map Prod.snd) :=
        Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt0) (by simpa [cConcatSumC] using hch)
      obtain ⟨srcT, localAx, hlt, hCL, hEq⟩ :=
        concatValsMatch_4d_c hMatchRest hOut wOut (ch - d0.c) r col
          (fun p hp => hAll p (List.mem_cons_of_mem _ hp)) hch'
      refine ⟨srcT, localAx, hlt, hCL, ?_⟩
      rw [hEq]; conv => rhs; unfold evalConcatPixel
      simp only [hlt0, false_and, ↓reduceDIte]
  | [], _ :: _, _, h, _, _, _, _, _, _, _ | [], [], _ :: _, h, _, _, _, _, _, _, _
  | _ :: _, [], _, h, _, _, _, _, _, _, _ | _ :: _, _ :: _, [], h, _, _, _, _, _, _, _ => False.elim h

theorem concatValsMatch_2d_c :
    ∀ {vals : List (TensorVal UInt16)} {entries : List (List Nat × TensorDims)}
      {ts : List ((d : TensorDims) × Tensor UInt16 d)},
      ConcatValsMatch vals entries ts →
      ∀ (ch : Nat) (r : Fin 1) (col : Fin 1),
        (∀ p ∈ entries, p.1.length = 2) →
        ch < cConcatSumC (entries.map Prod.snd) →
        ∃ (srcT : TensorVal UInt16) (localAx : Nat)
          (hlt : flatIndex srcT.shape [0, localAx] < shapeProd srcT.shape),
          concatLookup 1 vals ch = some (srcT, localAx) ∧
          srcT.data ⟨flatIndex srcT.shape [0, localAx], hlt⟩ =
            evalConcatPixel 1 1 ts ch r col
  | [], [], [], _, _, _, _, _, hch => by simp [cConcatSumC] at hch
  | tVal0 :: valsRest, (logSh0, d0) :: entriesRest, ⟨d0', t0⟩ :: tsRest,
    ⟨hd0Eq, htSh0, ⟨htLog0, htEq0⟩, hMatchRest⟩, ch, r, col, hAll, hch => by
    subst d0'
    obtain ⟨htSh2D, hh0, hw0⟩ := logicalToDims_len2 htLog0 (htSh0 ▸ hAll (logSh0, d0) (List.mem_cons_self ..))
    unfold concatLookup
    simp only [htSh2D, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    by_cases hlt0 : ch < d0.c
    · simp only [hlt0, ↓reduceIte]
      obtain ⟨hFlt, hData⟩ := concat_hit htEq0 (ch := ⟨ch, hlt0⟩) (r := ⟨r.val, hh0.symm ▸ r.isLt⟩)
        (col := ⟨col.val, hw0.symm ▸ col.isLt⟩)
        (by dsimp only; rw [htSh2D, Nat.lt_one_iff.mp r.isLt, Nat.lt_one_iff.mp col.isLt, flatIndex_2d d0.c ch]; simp [flatIdx4D, hh0, hw0])
      refine ⟨tVal0, ch, hFlt, rfl, ?_⟩
      unfold evalConcatPixel
      simp only [hlt0, hh0, hw0, and_self, ↓reduceDIte]
      exact hData
    · simp only [hlt0, ↓reduceIte]
      have hch' : ch - d0.c < cConcatSumC (entriesRest.map Prod.snd) :=
        Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt0) (by simpa [cConcatSumC] using hch)
      obtain ⟨srcT, localAx, hlt, hCL, hEq⟩ :=
        concatValsMatch_2d_c hMatchRest (ch - d0.c) r col
          (fun p hp => hAll p (List.mem_cons_of_mem _ hp)) hch'
      refine ⟨srcT, localAx, hlt, hCL, ?_⟩
      rw [hEq]; conv => rhs; unfold evalConcatPixel
      simp only [hlt0, false_and, ↓reduceDIte]
  | [], _ :: _, _, h, _, _, _, _, _ | [], [], _ :: _, h, _, _, _, _, _
  | _ :: _, [], _, h, _, _, _, _, _ | _ :: _, _ :: _, [], h, _, _, _, _, _ => False.elim h

theorem concatValsMatch_4d_hw :
    ∀ {vals : List (TensorVal UInt16)} {entries : List (List Nat × TensorDims)}
      {ts : List ((d : TensorDims) × Tensor UInt16 d)},
      ConcatValsMatch vals entries ts →
      ∀ (axis : Nat) (outDims : TensorDims) (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w)
        (coord : Nat),
        (axis = 2 ∨ axis = 3) →
        (∀ p ∈ entries, p.1.length = 4 ∧ p.2.c = outDims.c ∧ (axis = 2 → p.2.w = outDims.w) ∧ (axis = 3 → p.2.h = outDims.h)) →
        coord < hwConcatSumAxis axis (entries.map Prod.snd) →
        ∃ (srcT : TensorVal UInt16) (localAx : Nat)
          (hlt : flatIndex srcT.shape (if axis == 2 then [0, ch.val, localAx, col.val] else [0, ch.val, r.val, localAx]) < shapeProd srcT.shape),
          concatLookup axis vals coord = some (srcT, localAx) ∧
          srcT.data ⟨flatIndex srcT.shape (if axis == 2 then [0, ch.val, localAx, col.val] else [0, ch.val, r.val, localAx]), hlt⟩ =
            evalHwConcatPixel axis outDims ts ch r col coord
  | [], [], [], _, _, _, _, _, _, _, _, _, hcoord => by simp [hwConcatSumAxis] at hcoord
  | tVal0 :: valsRest, (logSh0, d0) :: entriesRest, ⟨d0', t0⟩ :: tsRest,
    ⟨hd0Eq, htSh0, ⟨htLog0, htEq0⟩, hMatchRest⟩, axis, outDims, ch, r, col, coord, hAxis, hAll, hcoord => by
    subst d0'
    have ⟨hLen0, hc0, hw2, hh3⟩ := hAll (logSh0, d0) (List.mem_cons_self ..)
    dsimp only at hLen0 hc0 hw2 hh3
    have htSh4D : tVal0.shape = [1, d0.c, d0.h, d0.w] := logicalToDims_len4 htLog0 (htSh0 ▸ hLen0)
    rcases hAxis with rfl | rfl
    · have hw0 := hw2 rfl
      unfold concatLookup
      simp only [htSh4D, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
        beq_self_eq_true, ↓reduceIte]
      by_cases hlt0 : coord < d0.h
      · simp only [hlt0, ↓reduceIte]
        obtain ⟨hFlt, hData⟩ := concat_hit htEq0 (ch := ⟨ch.val, hc0.symm ▸ ch.isLt⟩)
          (r := ⟨coord, hlt0⟩) (col := ⟨col.val, hw0.symm ▸ col.isLt⟩) (by rw [htSh4D, flatIndex_4d])
        refine ⟨tVal0, coord, hFlt, rfl, ?_⟩
        unfold evalHwConcatPixel
        simp only [hlt0, hc0, hw0, and_self, ↓reduceIte, ↓reduceDIte]
        exact hData
      · simp only [hlt0, ↓reduceIte]
        have hcoord' : coord - d0.h < hwConcatSumAxis 2 (entriesRest.map Prod.snd) :=
          Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt0) (by simpa [hwConcatSumAxis] using hcoord)
        obtain ⟨srcT, localAx, hlt, hCL, hEq⟩ :=
          concatValsMatch_4d_hw hMatchRest 2 outDims ch r col (coord - d0.h) (Or.inl rfl)
            (fun p hp => hAll p (List.mem_cons_of_mem _ hp)) hcoord'
        simp only [beq_self_eq_true, ↓reduceIte] at hlt hEq
        refine ⟨srcT, localAx, hlt, hCL, ?_⟩
        rw [hEq]; conv => rhs; unfold evalHwConcatPixel
        simp only [hlt0, false_and, ↓reduceDIte, ↓reduceIte]
    · have hh0 := hh3 rfl
      unfold concatLookup
      simp only [htSh4D, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
        show ((3 : Nat) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt0 : coord < d0.w
      · simp only [hlt0, ↓reduceIte]
        obtain ⟨hFlt, hData⟩ := concat_hit htEq0 (ch := ⟨ch.val, hc0.symm ▸ ch.isLt⟩)
          (r := ⟨r.val, hh0.symm ▸ r.isLt⟩) (col := ⟨coord, hlt0⟩) (by rw [htSh4D, flatIndex_4d])
        refine ⟨tVal0, coord, hFlt, rfl, ?_⟩
        unfold evalHwConcatPixel
        simp only [show ((3 : Nat) = 2) = False by decide, hlt0, hc0, hh0, and_self, ↓reduceIte, ↓reduceDIte]
        exact hData
      · simp only [hlt0, ↓reduceIte]
        have hcoord' : coord - d0.w < hwConcatSumAxis 3 (entriesRest.map Prod.snd) :=
          Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt0) (by simpa [hwConcatSumAxis] using hcoord)
        obtain ⟨srcT, localAx, hlt, hCL, hEq⟩ :=
          concatValsMatch_4d_hw hMatchRest 3 outDims ch r col (coord - d0.w) (Or.inr rfl)
            (fun p hp => hAll p (List.mem_cons_of_mem _ hp)) hcoord'
        simp only [show ((3 : Nat) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hlt hEq
        refine ⟨srcT, localAx, hlt, hCL, ?_⟩
        rw [hEq]; conv => rhs; unfold evalHwConcatPixel
        simp only [show ((3 : Nat) = 2) = False by decide, hlt0, false_and, ↓reduceDIte, ↓reduceIte]
  | [], _ :: _, _, h, _, _, _, _, _, _, _, _, _ | [], [], _ :: _, h, _, _, _, _, _, _, _, _, _
  | _ :: _, [], _, h, _, _, _, _, _, _, _, _, _ | _ :: _, _ :: _, [], h, _, _, _, _, _, _, _, _, _ => False.elim h

theorem concatValsMatch_3d_w :
    ∀ {vals : List (TensorVal UInt16)} {entries : List (List Nat × TensorDims)}
      {ts : List ((d : TensorDims) × Tensor UInt16 d)},
      ConcatValsMatch vals entries ts →
      ∀ (hO mO kO : Nat) (ch : Fin (hO * mO)) (r : Fin 1) (col : Fin kO) (coord : Nat),
        (∀ p ∈ entries, ∃ kI, p.1 = [hO, mO, kI] ∧ p.2 = { c := hO * mO, h := 1, w := kI }) →
        coord < hwConcatSumAxis 3 (entries.map Prod.snd) →
        ∃ (srcT : TensorVal UInt16) (localAx : Nat)
          (hlt : flatIndex srcT.shape [ch.val / mO, ch.val % mO, localAx] < shapeProd srcT.shape),
          concatLookup 2 vals coord = some (srcT, localAx) ∧
          srcT.data ⟨flatIndex srcT.shape [ch.val / mO, ch.val % mO, localAx], hlt⟩ =
            evalHwConcatPixel 3 { c := hO * mO, h := 1, w := kO } ts ch r col coord
  | [], [], [], _, _, _, _, _, _, _, _, _, hcoord => by simp [hwConcatSumAxis] at hcoord
  | tVal0 :: valsRest, (logSh0, d0) :: entriesRest, ⟨d0', t0⟩ :: tsRest,
    ⟨hd0Eq, htSh0, ⟨htLog0, htEq0⟩, hMatchRest⟩, hO, mO, kO, ch, r, col, coord, hAll, hcoord => by
    subst d0'
    obtain ⟨k0, hLog0, hd0Eq⟩ := hAll (logSh0, d0) (List.mem_cons_self ..)
    dsimp only at hLog0 hd0Eq
    have htSh3D : tVal0.shape = [hO, mO, k0] := htSh0.trans hLog0
    have hRec : ch.val / mO * mO + ch.val % mO = ch.val := by rw [Nat.mul_comm, Nat.div_add_mod]
    unfold concatLookup
    simp only [htSh3D, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    by_cases hlt0 : coord < k0
    · simp only [hlt0, ↓reduceIte]
      obtain ⟨hFlt, hData⟩ := concat_hit htEq0 (ch := ⟨ch.val, hd0Eq ▸ ch.isLt⟩)
        (r := ⟨r.val, hd0Eq ▸ r.isLt⟩) (col := ⟨coord, hd0Eq ▸ hlt0⟩)
        (by dsimp only; rw [htSh3D, flatIndex_3d, hRec, Nat.lt_one_iff.mp r.isLt, hd0Eq])
      refine ⟨tVal0, coord, hFlt, rfl, ?_⟩
      unfold evalHwConcatPixel
      simp only [show ((3 : Nat) = 2) = False by decide, hd0Eq, hlt0, and_self, ↓reduceIte, ↓reduceDIte]
      exact hData
    · simp only [hlt0, ↓reduceIte]
      have hcoord' : coord - k0 < hwConcatSumAxis 3 (entriesRest.map Prod.snd) :=
        Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt0) (by simpa [hwConcatSumAxis, hd0Eq] using hcoord)
      obtain ⟨srcT, localAx, hlt, hCL, hEq⟩ :=
        concatValsMatch_3d_w hMatchRest hO mO kO ch r col (coord - k0)
          (fun p hp => hAll p (List.mem_cons_of_mem _ hp)) hcoord'
      refine ⟨srcT, localAx, hlt, hCL, ?_⟩
      rw [hEq]; conv => rhs; unfold evalHwConcatPixel
      simp only [show ((3 : Nat) = 2) = False by decide, hd0Eq, hlt0, false_and, ↓reduceIte, ↓reduceDIte]
  | [], _ :: _, _, h, _, _, _, _, _, _, _, _, _ | [], [], _ :: _, h, _, _, _, _, _, _, _, _, _
  | _ :: _, [], _, h, _, _, _, _, _, _, _, _, _ | _ :: _, _ :: _, [], h, _, _, _, _, _, _, _, _, _ => False.elim h

theorem coreConcatInputs_of_agree {cEnv1 cEnv2 : Env UInt16} :
    ∀ {vs : List ValueId} {ds : List TensorDims} {ts : List ((d : TensorDims) × Tensor UInt16 d)},
      CoreConcatInputs cEnv1 vs ds ts →
      (∀ v ∈ vs, cEnv2 v = cEnv1 v) →
      CoreConcatInputs cEnv2 vs ds ts
  | [], [], [], _, _ => trivial
  | v :: _, _ :: _, ⟨_, _⟩ :: _, ⟨hd, ⟨tVal, hsh, h1, hEq⟩, hRest⟩, hAgree =>
    ⟨hd, ⟨tVal, hsh, (hAgree v (List.mem_cons_self ..)).trans h1, hEq⟩,
      coreConcatInputs_of_agree hRest (fun x hx => hAgree x (List.mem_cons_of_mem _ hx))⟩
  | [], _ :: _, _, h, _ | [], [], _ :: _, h, _ | _ :: _, [], _, h, _ | _ :: _, _ :: _, [], h, _ => False.elim h

private theorem shapeProd_4d_eq (a b c d : Nat) :
    shapeProd [a, b, c, d] = a * (b * (c * d)) := by
  simp [shapeProd, Nat.mul_one]

theorem shapeProd_1d_eq (a : Nat) : shapeProd [a] = a := by
  simp [shapeProd, Nat.mul_one]

theorem conv_weight_idx_lt {cout cinW kh kw oc ci tp : Nat}
    (hoc : oc < cout) (hci : ci < cinW) (htp : tp < kh * kw) :
    (oc * cinW + ci) * (kh * kw) + tp < shapeProd [cout, cinW, kh, kw] := by
  rw [shapeProd_4d_eq, ← Nat.mul_assoc cout]
  exact mul_add_lt_mul (mul_add_lt_mul hoc hci) htp

theorem constPayloadToF16Words?_size {p : ConstPayload} {dt : DType} {nElems : Nat}
    {ws : Array UInt16} (h : constPayloadToF16Words? p dt nElems = some ws) :
    ws.size = nElems := by
  unfold constPayloadToF16Words? at h
  cases p <;> cases dt <;> simp only at h <;> try cases h
  · split at h <;> cases h
    rename_i hsz; simp [f16BytesToWords, beq_iff_eq.mp hsz]
  · split at h; · cases h
    split at h
    · split at h <;> cases h
      rename_i hsz; simp [f16BytesToWords, beq_iff_eq.mp hsz]
    · cases h

theorem tensorValToTensor_tensorToTensorVal (d : TensorDims) (t : Tensor UInt16 d) :
    tensorValToTensor d (tensorToTensorVal d t) rfl = t := by
  funext ch r col
  exact tensorToTensorVal_data_flatIdx4D d t ch r col

private theorem maxValIdList_ge : ∀ {vs : List ValueId} {v : ValueId}, v ∈ vs → v ≤ maxValIdList vs
  | [], _, h => by cases h
  | _ :: _, _, h =>
    (List.mem_cons.mp h).elim (fun e => e ▸ Nat.le_max_left _ _)
      (fun hm => Nat.le_trans (maxValIdList_ge hm) (Nat.le_max_right _ _))

theorem maxGraphNodeValueId_ge_out {nd : IRNode CoreOp} {v : ValueId} {ty : TensorType}
    (h : (v, ty) ∈ nd.outputs.toList) : v ≤ maxGraphNodeValueId nd :=
  Nat.le_trans (maxValIdList_ge (List.mem_map.mpr ⟨(v, ty), h, rfl⟩)) (Nat.le_max_right _ _)

private theorem maxGraphNodesValueId_ge :
    ∀ {nds : List (IRNode CoreOp)} {nd : IRNode CoreOp}, nd ∈ nds → maxGraphNodeValueId nd ≤ maxGraphNodesValueId nds
  | [], _, h => by cases h
  | _ :: _, _, h =>
    (List.mem_cons.mp h).elim (fun e => e ▸ Nat.le_max_left _ _)
      (fun hm => Nat.le_trans (maxGraphNodesValueId_ge hm) (Nat.le_max_right _ _))

theorem maxGraphValueId_ge_input {g : SSAGraph CoreOp} {v : ValueId} {nm : String} {ty : TensorType}
    (h : (v, nm, ty) ∈ g.inputs.toList) : v ≤ maxGraphValueId g :=
  Nat.le_trans (maxValIdList_ge (List.mem_map.mpr ⟨(v, nm, ty), h, rfl⟩)) (Nat.le_max_left _ _)

theorem maxGraphValueId_ge_node {g : SSAGraph CoreOp} {nd : IRNode CoreOp}
    (h : nd ∈ g.nodes.toList) : maxGraphNodeValueId nd ≤ maxGraphValueId g :=
  Nat.le_trans (maxGraphNodesValueId_ge h) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))

theorem maxGraphValueId_ge_output {g : SSAGraph CoreOp} {v : ValueId}
    (h : v ∈ g.outputs.toList) : v ≤ maxGraphValueId g :=
  Nat.le_trans (maxValIdList_ge h) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))

theorem lookupShape_mem_id :
    ∀ {env : List (ValueId × TensorDims)} {v : ValueId} {d : TensorDims},
      lookupShape env v = some d → ∃ p ∈ env, p.1 = v
  | _, _, _, h => ⟨(_, _), lookupShape_mem h, rfl⟩

theorem extractDagInputs_mem_raw :
    ∀ {raw : List (ValueId × String × TensorType)} {inps : List DagAneInput},
      extractDagInputs raw = some inps →
      ∀ inp ∈ inps, ∃ nm ty, (inp.id, nm, ty) ∈ raw
  | [], _, h => by cases h; intro _ hm; cases hm
  | (_, nm, ty) :: _, _, h => by
    obtain ⟨_, _, _, _, hr, _, rfl⟩ := extractDagInputs_cons_inv h
    intro inp hm
    exact (List.mem_cons.mp hm).elim (fun e => e ▸ ⟨nm, ty, List.mem_cons_self ..⟩)
      (fun hm' => let ⟨nm', ty', hm''⟩ := extractDagInputs_mem_raw hr inp hm'; ⟨nm', ty', List.mem_cons_of_mem _ hm''⟩)

theorem extractDagInputsLogical_mem_raw :
    ∀ {raw : List (ValueId × String × TensorType)} {inps : List DagAneInput} {shs : List (List Nat)},
      extractDagInputsLogical raw = some (inps, shs) →
      ∀ inp ∈ inps, ∃ nm ty, (inp.id, nm, ty) ∈ raw
  | [], _, _, h => by cases h; intro _ hm; cases hm
  | (_, nm, ty) :: _, _, _, h => by
    obtain ⟨_, _, _, _, _, hr, _, rfl, rfl⟩ := extractDagInputsLogical_cons_inv h
    intro inp hm
    exact (List.mem_cons.mp hm).elim (fun e => e ▸ ⟨nm, ty, List.mem_cons_self ..⟩)
      (fun hm' => let ⟨nm', ty', hm''⟩ := extractDagInputsLogical_mem_raw hr inp hm'; ⟨nm', ty', List.mem_cons_of_mem _ hm''⟩)

theorem coreNodeSatisfied_of_agree {cEnv1 cEnv2 : Env UInt16} {cn : DagAneNode}
    (hsat : CoreNodeSatisfied cEnv1 cn)
    (hOut : cEnv2 cn.outId = cEnv1 cn.outId)
    (hIn : ∀ v ∈ cn.inIds, cEnv2 v = cEnv1 v) :
    CoreNodeSatisfied cEnv2 cn := by
  cases cn with
  | unary cIn _ _ _ | neConvQuant cIn _ _ _ _ _ _ _ _ _ _
  | pePool cIn _ _ _ _ _ _ _ _ _ _ | nePool cIn _ _ _ _ _ _ _ _ _ _
  | peReduce cIn _ _ _ _ _ _ | neChannelReduce cIn _ _ _ _ | transpose cIn _ _ _ _ =>
    rcases hsat with ⟨txVal, tyVal, hx, hy, h1, h2, heq⟩
    exact ⟨txVal, tyVal, hx, hy, (hIn cIn (by simp [DagAneNode.inIds])).trans h1, hOut.trans h2, heq⟩
  | binary cX cZ _ _ _ _ _ _ =>
    rcases hsat with ⟨hrev, txVal, tzVal, tyVal, hx, hz, hy, hbx, hbz, h1, h2, h3, heq⟩
    exact ⟨hrev, txVal, tzVal, tyVal, hx, hz, hy, hbx, hbz,
      (hIn cX (by simp [DagAneNode.inIds])).trans h1, (hIn cZ (by simp [DagAneNode.inIds])).trans h2, hOut.trans h3, heq⟩
  | neConv cIn _ _ _ _ _ _ _ _ _ _ _ _ _ hx' vy' ep' =>
    rcases hx' with _ | _ | _ <;> rcases vy' with _ | _ | _ <;> rcases ep' with _ | _
    all_goals try exact False.elim hsat
    rcases hsat with ⟨effBias?, hEff, txVal, tyVal, hx, hy, h1, h2, heq⟩
    exact ⟨effBias?, hEff, txVal, tyVal, hx, hy, (hIn cIn (by simp [DagAneNode.inIds])).trans h1, hOut.trans h2, heq⟩
  | cSlice cIn _ _ _ _ | constAnchor cIn _ _ | slice4D cIn _ _ _ _ _ _ _ _ =>
    rcases hsat with ⟨p1, p2, p3, txVal, tyVal, hx, hy, h1, h2, heq⟩
    exact ⟨p1, p2, p3, txVal, tyVal, hx, hy, (hIn cIn (by simp [DagAneNode.inIds])).trans h1, hOut.trans h2, heq⟩
  | cConcat _ _ _ _ | hwConcat _ _ _ _ _ =>
    rcases hsat with ⟨tyVal, hy, ts, hOut1, hCci, heq⟩
    exact ⟨tyVal, hy, ts, hOut.trans hOut1, coreConcatInputs_of_agree hCci (fun v hv => hIn v hv), heq⟩
  | reshape cIn cOut inDims outDims applyNorm =>
    exact matmulSubNodeSatisfied_of_agree (cn := .reshape cIn cOut inDims outDims applyNorm) hsat hOut hIn
  | matmulTr cIn cOut heads rows cols =>
    exact matmulSubNodeSatisfied_of_agree (cn := .matmulTr cIn cOut heads rows cols) hsat hOut hIn
  | neMatmul cA cB cOut heads m k n m0 totalM scaleBits =>
    exact matmulSubNodeSatisfied_of_agree (cn := .neMatmul cA cB cOut heads m k n m0 totalM scaleBits) hsat hOut hIn
  | matmulJoin cIns cOut heads totalM n sliceMs =>
    exact matmulSubNodeSatisfied_of_agree (cn := .matmulJoin cIns cOut heads totalM n sliceMs) hsat hOut hIn

-- ============================================================================
-- 4. Alias Environment Invariant, Extensionality & Op-Validity Helpers
-- ============================================================================

/-- Invariant on `CoreAliasEnv` threaded through `extractCoreDagNodes`:
    every aliased key is bound in `sEnv`, and for every `v` bound in `sEnv` with physical
    `TensorDims` `d`, `resolveAlias aEnv v` is bound in `sEnv` with the SAME physical `d`
    and pixel-for-pixel identical `Tensor UInt16 d` in `cEnv` (allowing cross-rank no-op
    reshapes such as `[1, C] ↔ [1, C, 1, 1]` and `[H, M, K] ↔ [1, H*M, 1, K]`). -/
@[expose] def CoreAliasEnvValid (sEnv : CoreShapeEnv) (aEnv : CoreAliasEnv)
    (cEnv : Env UInt16) : Prop :=
  (∀ p ∈ aEnv, (lookupLogicalShape sEnv p.1).isSome = true) ∧
  ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) →
    ∃ rLogSh, lookupLogicalShape sEnv (resolveAlias aEnv v) = some (rLogSh, d) ∧
      ∀ (txVal : TensorVal UInt16) (hx : logicalToDims? txVal.shape = some d),
        cEnv v = some txVal →
        ∃ (rxVal : TensorVal UInt16) (hrx : logicalToDims? rxVal.shape = some d),
          cEnv (resolveAlias aEnv v) = some rxVal ∧
          ∀ (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w),
            tensorValToTensorLogical d rxVal hrx ch r col =
              tensorValToTensorLogical d txVal hx ch r col

theorem coreAliasEnvValid_nil (sEnv : CoreShapeEnv) (cEnv : Env UInt16) :
    CoreAliasEnvValid sEnv [] cEnv :=
  ⟨fun _ h => (by cases h), fun _ logSh _ hl => ⟨logSh, hl, fun txVal hx hEnv => ⟨txVal, hx, hEnv, fun _ _ _ => rfl⟩⟩⟩

theorem resolveAlias_fresh {sEnv : CoreShapeEnv} {aEnv : CoreAliasEnv} {outId : ValueId}
    (hKeys : ∀ p ∈ aEnv, (lookupLogicalShape sEnv p.1).isSome = true)
    (hFresh : lookupLogicalShape sEnv outId = none) :
    resolveAlias aEnv outId = outId := by
  induction aEnv with
  | nil => rfl
  | cons p _ ih =>
    unfold resolveAlias
    split
    · rename_i heq
      have hs := hKeys p (List.mem_cons_self ..)
      rw [beq_iff_eq.mp heq, hFresh] at hs; cases hs
    · exact ih (fun q hq => hKeys q (List.mem_cons_of_mem _ hq))

private theorem alias_keys_lift {sEnv sEnv' : CoreShapeEnv} {p : ValueId × ValueId}
    (hs : (lookupLogicalShape sEnv p.1).isSome = true)
    (hPresShape : ∀ w l d, lookupLogicalShape sEnv w = some (l, d) → lookupLogicalShape sEnv' w = some (l, d)) :
    (lookupLogicalShape sEnv' p.1).isSome = true := by
  cases hl : lookupLogicalShape sEnv p.1 with
  | none => simp [hl] at hs
  | some entry => rw [hPresShape p.1 entry.1 entry.2 hl]; rfl

private theorem alias_lift_existing {sEnv sEnv' : CoreShapeEnv} {aEnv : CoreAliasEnv}
    {cEnv cEnv' : Env UInt16} {v : ValueId} {logSh : List Nat} {d : TensorDims}
    (hAlias : CoreAliasEnvValid sEnv aEnv cEnv)
    (hlv : lookupLogicalShape sEnv v = some (logSh, d))
    (hPresS : ∀ w l d', lookupLogicalShape sEnv w = some (l, d') → cEnv' w = cEnv w)
    (hPresShape : ∀ w l d', lookupLogicalShape sEnv w = some (l, d') → lookupLogicalShape sEnv' w = some (l, d')) :
    ∃ rLogSh, lookupLogicalShape sEnv' (resolveAlias aEnv v) = some (rLogSh, d) ∧
      ∀ (txVal : TensorVal UInt16) (hx : logicalToDims? txVal.shape = some d),
        cEnv' v = some txVal →
        ∃ (rxVal : TensorVal UInt16) (hrx : logicalToDims? rxVal.shape = some d),
          cEnv' (resolveAlias aEnv v) = some rxVal ∧
          ∀ (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w),
            tensorValToTensorLogical d rxVal hrx ch r col =
              tensorValToTensorLogical d txVal hx ch r col := by
  obtain ⟨rLogSh, hRSh, hREnv⟩ := hAlias.2 v logSh d hlv
  refine ⟨rLogSh, hPresShape _ rLogSh d hRSh, fun txVal hx hEnv => ?_⟩
  obtain ⟨rxVal, hrx, hRE, hPix⟩ := hREnv txVal hx ((hPresS v logSh d hlv).symm.trans hEnv)
  exact ⟨rxVal, hrx, (hPresS _ rLogSh d hRSh).trans hRE, hPix⟩

theorem coreAliasEnvValid_const {sEnv : CoreShapeEnv} {aEnv : CoreAliasEnv}
    {cEnv : Env UInt16} {outId : ValueId} {tyVal : TensorVal UInt16}
    (hAlias : CoreAliasEnvValid sEnv aEnv cEnv)
    (hPresS : ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → Env.set cEnv outId tyVal v = cEnv v) :
    CoreAliasEnvValid sEnv aEnv (Env.set cEnv outId tyVal) :=
  ⟨hAlias.1, fun _ _ _ hlv => alias_lift_existing hAlias hlv hPresS (fun _ _ _ h => h)⟩

theorem coreAliasEnvValid_step {sEnv : CoreShapeEnv} {aEnv : CoreAliasEnv}
    {cEnv : Env UInt16} {outId : ValueId} {outLog : List Nat} {outDims : TensorDims} {tyVal : TensorVal UInt16}
    (hAlias : CoreAliasEnvValid sEnv aEnv cEnv)
    (hFresh : lookupLogicalShape sEnv outId = none)
    (hPresS : ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → Env.set cEnv outId tyVal v = cEnv v)
    (hPresShape : ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) →
      lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v = some (logSh, d)) :
    CoreAliasEnvValid ((outId, outLog, outDims) :: sEnv) aEnv (Env.set cEnv outId tyVal) := by
  refine ⟨fun p hp => alias_keys_lift (hAlias.1 p hp) hPresShape, fun v logSh d hlv => ?_⟩
  unfold lookupLogicalShape at hlv
  by_cases heq : outId == v
  · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlv
    rcases hlv with ⟨rfl, rfl⟩; rw [← beq_iff_eq.mp heq, resolveAlias_fresh hAlias.1 hFresh]
    exact ⟨outLog, by simp [lookupLogicalShape], fun txVal hx hEnv => ⟨txVal, hx, hEnv, fun _ _ _ => rfl⟩⟩
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
    exact alias_lift_existing hAlias hlv hPresS hPresShape

theorem coreAliasEnvValid_alias {sEnv : CoreShapeEnv} {aEnv : CoreAliasEnv}
    {cEnv : Env UInt16} {inId outId : ValueId} {inLog outLog : List Nat} {outDims : TensorDims}
    {txVal tyVal : TensorVal UInt16}
    (hAlias : CoreAliasEnvValid sEnv aEnv cEnv)
    (hInSh : lookupLogicalShape sEnv inId = some (inLog, outDims))
    (hInEnv : cEnv inId = some txVal)
    (hInLog : logicalToDims? txVal.shape = some outDims)
    (hOutLog : logicalToDims? tyVal.shape = some outDims)
    (hPix : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      tensorValToTensorLogical outDims tyVal hOutLog ch r col =
        tensorValToTensorLogical outDims txVal hInLog ch r col)
    (hPresS : ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → Env.set cEnv outId tyVal v = cEnv v)
    (hPresShape : ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) →
      lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v = some (logSh, d)) :
    CoreAliasEnvValid ((outId, outLog, outDims) :: sEnv) ((outId, resolveAlias aEnv inId) :: aEnv)
      (Env.set cEnv outId tyVal) := by
  refine ⟨fun p hp => (List.mem_cons.mp hp).elim (fun e => by simp [e, lookupLogicalShape])
      (fun hp' => alias_keys_lift (hAlias.1 p hp') hPresShape), fun v logSh d hlv => ?_⟩
  unfold lookupLogicalShape at hlv
  by_cases heq : outId == v
  · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlv
    rcases hlv with ⟨rfl, rfl⟩; rw [← beq_iff_eq.mp heq]
    simp only [resolveAlias, beq_self_eq_true, ↓reduceIte]
    obtain ⟨rLogSh, hRInSh, hRInEnv⟩ := hAlias.2 inId inLog outDims hInSh
    refine ⟨rLogSh, hPresShape _ rLogSh outDims hRInSh, fun _ _ hEnv' => ?_⟩
    simp only [Env.set, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hEnv'; subst hEnv'
    obtain ⟨rxVal, hrx, hRE, hRPix⟩ := hRInEnv txVal hInLog hInEnv
    exact ⟨rxVal, hrx, (hPresS _ rLogSh outDims hRInSh).trans hRE, fun ch r col =>
      (hRPix ch r col).trans (hPix ch r col).symm⟩
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
    simp only [resolveAlias, heq, Bool.false_eq_true, ↓reduceIte]
    exact alias_lift_existing hAlias hlv hPresS hPresShape

theorem tensorVal_eq_of_4d_pixel_eq {d : TensorDims} {t1 t2 : TensorVal UInt16}
    (hPos : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w)
    (h1 : t1.shape = [1, d.c, d.h, d.w])
    (h2 : t2.shape = [1, d.c, d.h, d.w])
    (hPix : ∀ (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w),
      tensorValToTensor d t1 h1 ch r col = tensorValToTensor d t2 h2 ch r col) :
    t1 = t2 := by
  cases t1; cases t2; dsimp only at h1 h2 hPix; subst h1
  have hsh : _ = [1, d.c, d.h, d.w] := h2; subst hsh
  congr 1; funext idx
  have hHwPos : 0 < d.h * d.w := Nat.mul_pos hPos.2.1 hPos.2.2
  have hIdxLt : idx.val < d.c * (d.h * d.w) := Nat.lt_of_lt_of_eq idx.isLt (shapeProd_dimsToShape4D d)
  let ch : Fin d.c := ⟨idx.val / (d.h * d.w), Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
  let r : Fin d.h := ⟨(idx.val % (d.h * d.w)) / d.w,
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (Nat.mod_lt _ hHwPos) (Nat.mul_comm d.h d.w))⟩
  let col : Fin d.w := ⟨(idx.val % (d.h * d.w)) % d.w, Nat.mod_lt _ hPos.2.2⟩
  have hP := hPix ch r col
  dsimp only [tensorValToTensor] at hP
  rwa [show (⟨flatIdx4D d ch.val r.val col.val, flatIdx4D_lt d ch r col⟩ : Fin (shapeProd [1, d.c, d.h, d.w])) = idx
    from Fin.ext (flatIdx4D_recomb d hPos hIdxLt)] at hP

theorem coreConcatInputs_resolveAlias {sEnv : CoreShapeEnv} {aEnv : CoreAliasEnv}
    {cEnv : Env UInt16} (hAlias : CoreAliasEnvValid sEnv aEnv cEnv) :
    ∀ {vs : List ValueId} {entries : List (List Nat × TensorDims)} {ts : List ((d : TensorDims) × Tensor UInt16 d)},
      lookupLogicalShapeList sEnv vs = some entries →
      CoreConcatInputs cEnv vs (entries.map Prod.snd) ts →
      CoreConcatInputs cEnv (vs.map (resolveAlias aEnv)) (entries.map Prod.snd) ts ∧
      (∀ v ∈ vs.map (resolveAlias aEnv), (lookupLogicalShape sEnv v).isSome = true)
  | [], [], [], _, _ => ⟨trivial, fun _ h => by cases h⟩
  | v :: vs, (logSh, d) :: entries, ⟨d', t⟩ :: ts, hLu, ⟨hdEq, ⟨tVal, hsh, hEnv, hEq⟩, hRest⟩ => by
    unfold lookupLogicalShapeList at hLu
    cases hv : lookupLogicalShape sEnv v <;> simp [hv] at hLu
    cases hr : lookupLogicalShapeList sEnv vs <;> simp [hr] at hLu
    rcases hLu with ⟨⟨rfl, rfl⟩, rfl⟩
    cases hdEq
    obtain ⟨_, hRSh, hREnv⟩ := hAlias.2 v logSh d hv
    obtain ⟨rxVal, hrx, hRE, hRPix⟩ := hREnv tVal hsh hEnv
    obtain ⟨hCciRest, hMemRest⟩ := coreConcatInputs_resolveAlias hAlias hr hRest
    refine ⟨⟨rfl, ⟨rxVal, hrx, hRE, fun ch r col => (hEq ch r col).trans (hRPix ch r col).symm⟩, hCciRest⟩,
      fun w hw => ?_⟩
    exact (List.mem_cons.mp hw).elim (fun e => by simp [e, hRSh]) (hMemRest w)
  | [], _ :: _, _, hLu, _ => by cases hLu
  | _ :: _, [], _, hLu, _ => by unfold lookupLogicalShapeList at hLu; split at hLu <;> cases hLu
  | [], [], _ :: _, _, hCci | _ :: _, _ :: _, [], _, hCci => False.elim hCci

private theorem floatToFiniteNormF16?_valid {v : Float} {lbl : String} {h : UInt16}
    (heq : floatToFiniteNormF16? v lbl = some h) :
    isFiniteNormF16 h = true := by
  unfold floatToFiniteNormF16? at heq
  cases hf : floatToFiniteF16? v lbl <;> simp [hf] at heq
  exact heq.2 ▸ heq.1

theorem extractNeActOp?_valid {spec : NeActSpec} {op : NeActOpDesc}
    (h : extractNeActOp? spec = some op) : op.Valid := by
  unfold extractNeActOp? at h
  split at h
  · cases h; trivial
  · cases h; trivial
  · cases h; trivial
  · rename_i lo hi
    split at h; · cases h
    cases hlo : floatToFiniteNormF16? lo "clip.lo" <;> simp only [hlo] at h
    · cases h
    cases hhi : floatToFiniteNormF16? hi "clip.hi" <;> simp only [hhi] at h
    · cases h
    split at h <;> cases h
    exact ⟨floatToFiniteNormF16?_valid hlo, floatToFiniteNormF16?_valid hhi, of_decide_eq_true ‹_›⟩
  · cases h; trivial
  · cases h; trivial
  · rename_i a; cases hf : floatToFiniteNormF16? a "threshold.a" <;> simp [hf] at h; subst h; exact floatToFiniteNormF16?_valid hf
  · rename_i a; cases hf : floatToFiniteNormF16? a "thresholded_relu.a" <;> simp [hf] at h; subst h; exact floatToFiniteNormF16?_valid hf
  · rename_i v; cases hf : floatToFiniteNormF16? v "clamp_max.v" <;> simp [hf] at h; subst h; exact floatToFiniteNormF16?_valid hf
  · rename_i v; cases hf : floatToFiniteNormF16? v "clamp_min.v" <;> simp [hf] at h; subst h; exact floatToFiniteNormF16?_valid hf
  · rename_i lspec _ _ _ _ _ _ _ _
    cases hb : buildLutTable lspec <;> simp only [hb] at h
    · cases h
    rename_i lp
    split at h; · cases h
    rename_i hps
    have hpsTrue : isFiniteNormF16 lp.preScaleBits = true := by
      cases hp : isFiniteNormF16 lp.preScaleBits with
      | true => rfl
      | false => simp [hp] at hps
    have hShift : (match lp.inputShiftBits with | none => True | some sh => isFiniteNormF16 sh = true) ∧
        (match decodeLutBytes lp.bytes 0 with
         | .error _ => none
         | .ok tbl => some (.generalLut tbl lp.preScaleBits lp.inputShiftBits)) = some op := by
      cases hs : lp.inputShiftBits with
      | none => simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h; exact ⟨trivial, h⟩
      | some sh =>
        simp only [hs] at h; split at h; · cases h
        rename_i hsh
        exact ⟨by cases hok : isFiniteNormF16 sh with | true => exact hok | false => simp [hok] at hsh, h⟩
    cases hd : decodeLutBytes lp.bytes 0 <;> simp only [hd] at hShift
    · cases hShift.2
    cases hShift.2
    exact ⟨hpsTrue, by cases hs : lp.inputShiftBits with | none => simp | some _ => simpa [hs] using hShift.1⟩

theorem extractConvAct?_valid {act : Vane.Conv.ConvActivation} {desc : ConvActDesc}
    (h : extractConvAct? act = some desc) : desc.Valid := by
  cases act with
  | none | relu => cases h; trivial
  | lut lspec =>
    unfold extractConvAct? at h
    cases ho : extractNeActOp? (.lut lspec) <;> simp [ho] at h
    rename_i op; cases op <;> cases h
    all_goals exact ⟨extractNeActOp?_valid ho, (by intro hc; cases hc), (by intro hc; cases hc)⟩

theorem coreUnaryToDagOp?_valid {uop : ElemUnaryOp} {dagOp : DagNodeOp}
    (h : coreUnaryToDagOp? uop = some dagOp) : dagOp.Valid := by
  cases uop with
  | log | softplus => cases h
  | scalarDiv c =>
    unfold coreUnaryToDagOp? at h
    cases hd : PeOp.scalarDiv c <;> simp [hd] at h
    rename_i pop; cases pop <;> try simp at h
    rename_i inS bi sc; cases inS <;> cases bi <;> cases sc <;> simp at h
    subst h; rfl
  | _ => cases h; first | trivial | rfl

end Vane.Proofs
