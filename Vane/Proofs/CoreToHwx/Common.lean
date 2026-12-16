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
  unfold isAllFp16Tensor liftFp16Tensor; rw [List.all_eq_true]; intro i _
  by_cases hi : i < shapeProd t.shape <;> simp only [hi, ↓reduceDIte]

theorem unliftFp16Tensor_lift (t : TensorVal UInt16) :
    unliftFp16Tensor? (liftFp16Tensor t) = some t := by
  unfold unliftFp16Tensor?; rw [isAllFp16Tensor_lift]; rfl

theorem liftFp16Tensor_of_unlift {t : TensorVal CoreQuantScalar} {u : TensorVal UInt16}
    (h : unliftFp16Tensor? t = some u) : t = liftFp16Tensor u := by
  unfold unliftFp16Tensor? at h; have ⟨hall, hu⟩ := option_ite_some_none h; cases hu
  cases t with | mk sh data =>
  congr 1; funext i
  have hi := (List.all_eq_true.mp hall) i.val (List.mem_range.mpr i.isLt)
  simp only [i.isLt, ↓reduceDIte] at hi; dsimp only [liftFp16Tensor]
  cases hd : data i with | fp16 _ => rfl | _ => rw [hd] at hi; cases hi

theorem unliftFp16Tensors_lift (ts : List (TensorVal UInt16)) :
    unliftFp16Tensors? (ts.map liftFp16Tensor) = some ts := by
  induction ts with | nil => rfl | cons _ _ ih => simp only [List.map_cons, unliftFp16Tensors?, unliftFp16Tensor_lift, ih]

theorem liftFp16Tensors_of_unlift :
    ∀ {ts : List (TensorVal CoreQuantScalar)} {us : List (TensorVal UInt16)},
      unliftFp16Tensors? ts = some us → ts = us.map liftFp16Tensor := by
  intro ts; induction ts with
  | nil => intro _ h; cases h; rfl
  | cons t rest ih =>
    intro _ h; dsimp only [unliftFp16Tensors?] at h
    cases h1 : unliftFp16Tensor? t with | none => rw [h1] at h; cases h | some u =>
    cases h2 : unliftFp16Tensors? rest with | none => rw [h1, h2] at h; cases h | some us' =>
    rw [h1, h2] at h; cases h; rw [liftFp16Tensor_of_unlift h1, ih h2]; rfl

theorem unliftFp16Env_lift (env : Env UInt16) :
    unliftFp16Env (liftFp16Env env) = env := by
  funext v; unfold unliftFp16Env liftFp16Env
  cases env v with | none => rfl | some t => exact unliftFp16Tensor_lift t

theorem unliftFp16Env_set_lift (qEnv : Env CoreQuantScalar) (v : ValueId) (t : TensorVal UInt16) :
    unliftFp16Env (Env.set qEnv v (liftFp16Tensor t)) = Env.set (unliftFp16Env qEnv) v t := by
  funext k; unfold unliftFp16Env Env.set
  cases (k == v) with | true => exact unliftFp16Tensor_lift t | false => rfl

theorem evalReshape_lift (targetShape : Array Nat) (t : TensorVal UInt16) :
    evalReshape targetShape (liftFp16Tensor t) = (evalReshape targetShape t).map liftFp16Tensor := by
  unfold evalReshape liftFp16Tensor; dsimp only
  by_cases h : shapeProd targetShape.toList = shapeProd t.shape
  · simp only [h, ↓reduceDIte]; cases targetShape.all (· > 0) <;> rfl
  · simp only [h, ↓reduceDIte, Option.map_none]

private theorem ite_else_none_map {α β : Type} {p : Prop} [Decidable p] {a : Option α} {f : α → β} :
    (if p then a else none).map f = if p then a.map f else none := by by_cases hp : p <;> simp only [hp, ↓reduceIte, Option.map_none]

private theorem dite_none_map {α β : Type} {p : Prop} [Decidable p] {a : p → Option α} {f : α → β} :
    (if h : p then a h else none).map f = if h : p then (a h).map f else none := by by_cases hp : p <;> simp only [hp, ↓reduceDIte, Option.map_none]

private theorem dite_apply {α β : Type} {p : Prop} [Decidable p] {a : p → α} {b : α} {f : α → β} :
    f (if h : p then a h else b) = if h : p then f (a h) else f b := by by_cases hp : p <;> simp only [hp, ↓reduceDIte]

theorem evalTranspose_lift (perm : Array Nat) (t : TensorVal UInt16) :
    evalTranspose perm (liftFp16Tensor t) = (evalTranspose perm t).map liftFp16Tensor := by
  unfold evalTranspose liftFp16Tensor; dsimp only; rw [ite_else_none_map, dite_none_map]
  congr 1; congr 1; funext _; simp only [Option.map_some, Option.some.injEq]; congr 1; funext _; exact (dite_apply (f := CoreQuantScalar.fp16)).symm

theorem evalSlice_lift (beg en st : Array Nat) (t : TensorVal UInt16) :
    evalSlice beg en st (liftFp16Tensor t) = (evalSlice beg en st t).map liftFp16Tensor := by
  unfold evalSlice liftFp16Tensor; dsimp only; rw [ite_else_none_map, dite_none_map]
  congr 1; congr 1; funext _; simp only [Option.map_some, Option.some.injEq]; congr 1; funext _; exact (dite_apply (f := CoreQuantScalar.fp16)).symm

private theorem concatLookup_lift (ax : Nat) (ts : List (TensorVal UInt16)) :
    ∀ (coord : Nat), concatLookup ax (ts.map liftFp16Tensor) coord =
      (concatLookup ax ts coord).map fun p => (liftFp16Tensor p.1, p.2) := by
  induction ts with
  | nil => intro _; rfl
  | cons t rest ih =>
    intro coord; simp only [List.map_cons, concatLookup, liftFp16Tensor]
    by_cases hlt : coord < t.shape.getD ax 0
    · simp only [hlt, ↓reduceIte, Option.map_some]
    · simp only [hlt, ↓reduceIte]; exact ih _

private theorem tensorVal_ext {α : Type} {t1 t2 : TensorVal α} (hSh : t1.shape = t2.shape)
    (hData : ∀ (i : Nat) (h1 : i < shapeProd t1.shape) (h2 : i < shapeProd t2.shape), t1.data ⟨i, h1⟩ = t2.data ⟨i, h2⟩) : t1 = t2 := by
  cases t1; cases t2; dsimp only at hSh hData; subst hSh; congr 1; funext ⟨i, hi⟩; exact hData i hi hi

theorem evalConcat_lift (ax : Nat) (ts : List (TensorVal UInt16)) :
    evalConcat ax (ts.map liftFp16Tensor) = (evalConcat ax ts).map liftFp16Tensor := by
  cases ts with | nil => rfl | cons t0 rest =>
  unfold evalConcat
  have hAll : ∀ p : List Nat → Bool,
      ({ shape := t0.shape, data := fun i => CoreQuantScalar.fp16 (t0.data i) } :: rest.map liftFp16Tensor).all (fun t => p t.shape) =
      (t0 :: rest).all (fun t => p t.shape) := fun p => by simp only [List.all_cons, List.all_map, Function.comp_def, liftFp16Tensor]
  have hSum0 : ((t0 :: rest).map liftFp16Tensor).foldl (fun acc t => acc + t.shape.getD ax 0) 0 =
      (t0 :: rest).foldl (fun acc t => acc + t.shape.getD ax 0) 0 := by rw [List.foldl_map]; rfl
  have hSum : ({ shape := t0.shape, data := fun i => CoreQuantScalar.fp16 (t0.data i) } :: rest.map liftFp16Tensor).foldl
      (fun acc t => acc + t.shape.getD ax 0) 0 = (t0 :: rest).foldl (fun acc t => acc + t.shape.getD ax 0) 0 := hSum0
  simp only [List.map_cons, liftFp16Tensor]
  cases (decide (ax ≥ t0.shape.length) || !t0.shape.all (· > 0)) with | true => rfl | false =>
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hAll (fun sh => sh.length == t0.shape.length && sh.all (· > 0) &&
    (List.range t0.shape.length).all fun i => i == ax || sh.getD i 0 == t0.shape.getD i 0)]
  cases (!(t0 :: rest).all fun t => t.shape.length == t0.shape.length && t.shape.all (· > 0) &&
      (List.range t0.shape.length).all fun i => i == ax || t.shape.getD i 0 == t0.shape.getD i 0) with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hn0 : 0 < shapeProd t0.shape
    · simp only [hn0, ↓reduceDIte, Option.map_some, Option.some.injEq]
      apply tensorVal_ext
      · dsimp only [liftFp16Tensor]; rw [hSum0]
      · intro _ _ _; dsimp only [liftFp16Tensor]; simp only [hSum]
        rw [show ∀ coord, concatLookup ax ({ shape := t0.shape, data := fun i => CoreQuantScalar.fp16 (t0.data i) } :: rest.map liftFp16Tensor) coord =
            (concatLookup ax (t0 :: rest) coord).map fun p => (liftFp16Tensor p.1, p.2) from concatLookup_lift ax (t0 :: rest)]
        generalize concatLookup ax (t0 :: rest) _ = cl
        cases cl with | none => rfl | some _ => dsimp only [Option.map_some, liftFp16Tensor]; exact (dite_apply (f := CoreQuantScalar.fp16)).symm
    · simp only [hn0, ↓reduceDIte, Option.map_none]

theorem lookupAll_lift {qEnv : Env CoreQuantScalar} :
    ∀ {vs : List ValueId} {vals : List (TensorVal CoreQuantScalar)},
      lookupAll qEnv vs = some vals →
      (∀ v ∈ vs, (unliftFp16Env qEnv v).isSome = true) →
      ∃ us : List (TensorVal UInt16),
        vals = us.map liftFp16Tensor ∧ lookupAll (unliftFp16Env qEnv) vs = some us := by
  intro vs; induction vs with
  | nil => intro _ h _; cases h; exact ⟨[], rfl, rfl⟩
  | cons v vs ih =>
    intro _ h hall; dsimp only [lookupAll] at h
    cases hv : qEnv v with | none => rw [hv] at h; cases h | some tv =>
    cases hr : lookupAll qEnv vs with | none => rw [hv, hr] at h; cases h | some rest =>
    rw [hv, hr] at h; cases h
    have hvU := hall v (List.mem_cons_self ..); simp only [unliftFp16Env, hv, Option.bind_some] at hvU
    cases hu : unliftFp16Tensor? tv with | none => rw [hu] at hvU; cases hvU | some u =>
    obtain ⟨us, rfl, hLuRest⟩ := ih hr (fun w hw => hall w (List.mem_cons_of_mem _ hw))
    exact ⟨u :: us, by rw [liftFp16Tensor_of_unlift hu]; rfl, by simp only [lookupAll, unliftFp16Env, hv, Option.bind_some, hu, hLuRest]⟩

private theorem bindOutputs_lift :
    ∀ {outs : List (ValueId × TensorType)} {us : List (TensorVal UInt16)} {qEnv : Env CoreQuantScalar},
      outs.length = us.length →
      unliftFp16Env (bindOutputs qEnv outs (us.map liftFp16Tensor)) = bindOutputs (unliftFp16Env qEnv) outs us ∧
      ∀ v, v ∉ outs.map Prod.fst → bindOutputs qEnv outs (us.map liftFp16Tensor) v = qEnv v := by
  intro outs; induction outs with
  | nil => intro us _ h; cases us with | nil => exact ⟨rfl, fun _ _ => rfl⟩ | cons _ _ => cases h
  | cons hd _ ih =>
    rcases hd with ⟨vid, _⟩; intro us qEnv hlen; cases us with | nil => cases hlen | cons u us =>
    dsimp only [List.map_cons, bindOutputs]
    have ⟨hU, hPres⟩ := ih (us := us) (qEnv := Env.set qEnv vid (liftFp16Tensor u)) (Nat.succ.inj hlen)
    rw [unliftFp16Env_set_lift] at hU
    refine ⟨hU, fun v hv => ?_⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hv
    simp only [List.map_cons, bindOutputs]; rw [hPres v hv.2]; unfold Env.set; simp only [beq_false_of_ne hv.1, Bool.false_eq_true, ↓reduceIte]

private theorem shapesMatch_lift (outs : List (ValueId × TensorType)) :
    ∀ (us : List (TensorVal UInt16)), shapesMatch outs (us.map liftFp16Tensor) = shapesMatch outs us := by
  induction outs with
  | nil => intro us; cases us <;> rfl
  | cons hd _ ih => rcases hd with ⟨_, _⟩; intro us; cases us with | nil => rfl | cons u us => simp only [List.map_cons, shapesMatch, liftFp16Tensor, ih us]

private theorem shapesMatch_len {α : Type} :
    ∀ {outs : List (ValueId × TensorType)} {us : List (TensorVal α)}, shapesMatch outs us = true → outs.length = us.length := by
  intro outs; induction outs with
  | nil => intro us h; cases us with | nil => rfl | cons _ _ => cases h
  | cons hd _ ih => rcases hd with ⟨_, _⟩; intro us h; cases us with | nil => cases h | cons _ _ =>
    dsimp only [shapesMatch] at h; exact congrArg Nat.succ (ih (Bool.and_eq_true _ _ |>.mp h).2)

private theorem evalCompute_fallback_lift (op : CoreOp) (fIns : List (TensorVal UInt16)) (outTys : List TensorType)
    (h : coreFp16QuantEvalCompute op (fIns.map liftFp16Tensor) outTys =
      match unliftFp16Tensors? (fIns.map liftFp16Tensor) with
      | some insF16 => (coreFp16EvalCompute op insF16 outTys).map (·.map liftFp16Tensor) | none => none) :
    coreFp16QuantEvalCompute op (fIns.map liftFp16Tensor) outTys = (coreFp16EvalCompute op fIns outTys).map (·.map liftFp16Tensor) := by
  rw [h, unliftFp16Tensors_lift]

private theorem evalOp_quant_lift {op : CoreOp} {fIns : List (TensorVal UInt16)} {outTys : List TensorType}
    (hNotQConst : ∀ q, op ≠ .const (.quant q)) (hNotDeq : ∀ fmt, op ≠ .dequantize fmt) :
    coreFp16QuantSem.evalOp op (fIns.map liftFp16Tensor) outTys = (coreFp16Sem.evalOp op fIns outTys).map (·.map liftFp16Tensor) := by
  unfold coreFp16QuantSem coreFp16Sem mkCoreSemantics; dsimp only
  cases op with
  | transpose perm =>
    have hFb := evalCompute_fallback_lift (.transpose perm) fIns outTys rfl
    cases fIns with | nil => exact hFb | cons _ tl => cases tl with | cons _ _ => exact hFb | nil =>
    cases outTys with | nil => exact hFb | cons _ otl => cases otl with | cons _ _ => exact hFb | nil =>
    simp only [List.map_cons, List.map_nil, evalTranspose_lift, Option.map_map, Function.comp_def]
  | reshape sh =>
    have hFb := evalCompute_fallback_lift (.reshape sh) fIns outTys rfl
    cases fIns with | nil => exact hFb | cons _ tl => cases tl with | cons _ _ => exact hFb | nil =>
    cases outTys with | nil => exact hFb | cons _ otl => cases otl with | cons _ _ => exact hFb | nil =>
    simp only [List.map_cons, List.map_nil, evalReshape_lift, Option.map_map, Function.comp_def]
  | slice beg en st =>
    have hFb := evalCompute_fallback_lift (.slice beg en st) fIns outTys rfl
    cases fIns with | nil => exact hFb | cons _ tl => cases tl with | cons _ _ => exact hFb | nil =>
    cases outTys with | nil => exact hFb | cons _ otl => cases otl with | cons _ _ => exact hFb | nil =>
    simp only [List.map_cons, List.map_nil, evalSlice_lift, Option.map_map, Function.comp_def]
  | concat ax =>
    have hFb := evalCompute_fallback_lift (.concat ax) fIns outTys rfl
    cases outTys with | nil => exact hFb | cons _ otl => cases otl with | cons _ _ => exact hFb | nil =>
    simp only [evalConcat_lift, Option.map_map, Function.comp_def]; rfl
  | const payload => cases payload with | quant q => exact absurd rfl (hNotQConst q) | _ => exact evalCompute_fallback_lift _ fIns outTys rfl
  | dequantize fmt => exact absurd rfl (hNotDeq fmt)
  | conv kh kw sh sw pads groups hasBias act =>
    cases outTys with | nil => exact evalCompute_fallback_lift _ fIns [] rfl | cons o0 otl =>
    cases otl with | cons _ _ => exact evalCompute_fallback_lift _ fIns _ rfl | nil =>
    cases fIns with | nil => rfl | cons x tl1 => cases tl1 with | nil => rfl | cons w tl2 =>
    cases tl2 with
    | nil =>
      cases hasBias with
      | true => rfl
      | false =>
        change (match unliftFp16Tensor? (liftFp16Tensor x) with
          | none => none
          | some xF16 => match unliftFp16Tensor? (liftFp16Tensor w) with
            | some wF16 => (evalCoreConvVal kh kw sh sw pads groups act xF16 wF16 none o0).map (List.map liftFp16Tensor)
            | none => evalCoreConvQuantVal kh kw sh sw pads groups act xF16 (liftFp16Tensor w) none o0) = _
        rw [unliftFp16Tensor_lift, unliftFp16Tensor_lift]; rfl
    | cons b tl3 =>
      cases tl3 with
      | cons _ _ => rfl
      | nil =>
        cases hasBias with
        | false => rfl
        | true =>
          change (match unliftFp16Tensor? (liftFp16Tensor x), unliftFp16Tensor? (liftFp16Tensor b) with
            | some xF16, some bF16 => match unliftFp16Tensor? (liftFp16Tensor w) with
              | some wF16 => (evalCoreConvVal kh kw sh sw pads groups act xF16 wF16 (some bF16) o0).map (List.map liftFp16Tensor)
              | none => evalCoreConvQuantVal kh kw sh sw pads groups act xF16 (liftFp16Tensor w) (some bF16) o0
            | _, _ => none) = _
          rw [unliftFp16Tensor_lift, unliftFp16Tensor_lift, unliftFp16Tensor_lift]; rfl
  | elemUnary _ | elemBinary _ | lut _ | pool _ _ _ _ _ _ _ | reduce _ _ _ _ | matmul _ _ _ =>
    exact evalCompute_fallback_lift _ fIns outTys rfl

theorem evalNode_quant_to_fp16 {nd : IRNode CoreOp} {qEnv qEnv' : Env CoreQuantScalar}
    (hNotQConst : ∀ q, nd.op ≠ .const (.quant q))
    (hNotDeq : ∀ fmt, nd.op ≠ .dequantize fmt)
    (hInsFp16 : ∀ v ∈ nd.inputs.toList, (unliftFp16Env qEnv v).isSome = true)
    (hEv : evalNode coreFp16QuantSem qEnv nd = some qEnv') :
    evalNode coreFp16Sem (unliftFp16Env qEnv) nd = some (unliftFp16Env qEnv') ∧
    ∀ v, v ∉ nd.outputIds → qEnv' v = qEnv v := by
  unfold evalNode at hEv ⊢
  cases hlu : lookupAll qEnv nd.inputs.toList with | none => rw [hlu] at hEv; cases hEv | some qIns =>
  rw [hlu] at hEv; dsimp only at hEv; obtain ⟨fIns, rfl, hLuF⟩ := lookupAll_lift hlu hInsFp16
  rw [hLuF]; dsimp only; rw [evalOp_quant_lift hNotQConst hNotDeq] at hEv
  cases hFOp : coreFp16Sem.evalOp nd.op fIns (nd.outputs.toList.map Prod.snd) with | none => rw [hFOp] at hEv; cases hEv | some fOuts =>
  rw [hFOp] at hEv; dsimp only [Option.map_some] at hEv ⊢; rw [shapesMatch_lift] at hEv
  have ⟨hsm, hEq⟩ := option_ite_some_none hEv; cases hEq; rw [hsm]
  have ⟨hU, hPres⟩ := bindOutputs_lift (outs := nd.outputs.toList) (us := fOuts) (qEnv := qEnv) (shapesMatch_len hsm)
  exact ⟨congrArg some hU.symm, fun v hv => hPres v hv⟩

private theorem inputShapesMatch_lift (env : Env UInt16) (ins : List (ValueId × String × TensorType)) :
    inputShapesMatch (liftFp16Env env) ins = inputShapesMatch env ins := by
  induction ins with
  | nil => rfl
  | cons hd _ ih => rcases hd with ⟨v, _, _⟩; dsimp only [inputShapesMatch, liftFp16Env]
                    cases env v with | none => rfl | some _ => simp only [Option.map_some, liftFp16Tensor, ih]

private theorem lookupAll_liftFp16Env (env : Env UInt16) :
    ∀ {vs : List ValueId} {vals : List (TensorVal UInt16)},
      lookupAll env vs = some vals → lookupAll (liftFp16Env env) vs = some (vals.map liftFp16Tensor) := by
  intro vs; induction vs with
  | nil => intro _ h; cases h; rfl
  | cons v vs ih =>
    intro _ h; dsimp only [lookupAll] at h ⊢
    cases hv : env v with | none => rw [hv] at h; cases h | some _ =>
    cases hr : lookupAll env vs with | none => rw [hv, hr] at h; cases h | some _ =>
    rw [hv, hr] at h; cases h; dsimp only [liftFp16Env]; rw [hv, ih hr]; rfl

private theorem envSet_liftFp16Env (env : Env UInt16) (v : ValueId) (t : TensorVal UInt16) :
    Env.set (liftFp16Env env) v (liftFp16Tensor t) = liftFp16Env (Env.set env v t) := by
  funext k; unfold Env.set liftFp16Env; dsimp only; cases (k == v) <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some]

private theorem bindOutputs_liftFp16Env :
    ∀ {outs : List (ValueId × TensorType)} {us : List (TensorVal UInt16)} {env : Env UInt16},
      outs.length = us.length → bindOutputs (liftFp16Env env) outs (us.map liftFp16Tensor) = liftFp16Env (bindOutputs env outs us) := by
  intro outs; induction outs with
  | nil => intro us _ h; cases us with | nil => rfl | cons _ _ => cases h
  | cons hd _ ih => rcases hd with ⟨_, _⟩; intro us _ hlen; cases us with | nil => cases hlen | cons _ _ =>
    simp only [List.map_cons, bindOutputs, envSet_liftFp16Env]; exact ih (Nat.succ.inj hlen)

private theorem evalOp_fp16_to_quant {op : CoreOp} {fIns fOuts : List (TensorVal UInt16)} {outTys : List TensorType}
    (h : coreFp16Sem.evalOp op fIns outTys = some fOuts) :
    coreFp16QuantSem.evalOp op (fIns.map liftFp16Tensor) outTys = some (fOuts.map liftFp16Tensor) := by
  have hNotQ : ∀ q, op ≠ .const (.quant q) := fun q heq => by
    subst heq; cases fIns with | cons _ _ => cases h | nil =>
    cases outTys with | nil => cases h | cons o0 tl => cases tl with | cons _ _ => cases h | nil =>
    have ⟨_, h⟩ := option_ite_none_some h; cases o0.dtype <;> cases h
  rw [evalOp_quant_lift hNotQ (fun _ heq => by subst heq; cases h), h]; rfl

private theorem evalNode_fp16_to_quant {nd : IRNode CoreOp} {env env' : Env UInt16}
    (h : evalNode coreFp16Sem env nd = some env') :
    evalNode coreFp16QuantSem (liftFp16Env env) nd = some (liftFp16Env env') := by
  unfold evalNode at h ⊢
  cases hlu : lookupAll env nd.inputs.toList with | none => rw [hlu] at h; cases h | some fIns =>
  rw [hlu] at h; dsimp only at h; rw [lookupAll_liftFp16Env env hlu]; dsimp only
  cases hOp : coreFp16Sem.evalOp nd.op fIns (nd.outputs.toList.map Prod.snd) with | none => rw [hOp] at h; cases h | some fOuts =>
  rw [hOp] at h; dsimp only at h; rw [evalOp_fp16_to_quant hOp]; dsimp only; rw [shapesMatch_lift]
  have ⟨hsm, hEq⟩ := option_ite_some_none h; cases hEq; rw [hsm]; exact congrArg some (bindOutputs_liftFp16Env (shapesMatch_len hsm))

private theorem evalNodes_fp16_to_quant :
    ∀ {nds : List (IRNode CoreOp)} {env env' : Env UInt16},
      evalNodes coreFp16Sem env nds = some env' → evalNodes coreFp16QuantSem (liftFp16Env env) nds = some (liftFp16Env env') := by
  intro nds; induction nds with
  | nil => intro _ _ h; cases h; rfl
  | cons nd _ ih => intro env _ h; dsimp only [evalNodes] at h ⊢
                    cases h1 : evalNode coreFp16Sem env nd with | none => rw [h1] at h; cases h | some _ =>
                    rw [h1] at h; rw [evalNode_fp16_to_quant h1]; exact ih h

private theorem evalGraph_fp16_to_quant {g : SSAGraph CoreOp} {env env' : Env UInt16}
    (h : evalGraph coreFp16Sem g env = some env') :
    evalGraph coreFp16QuantSem g (liftFp16Env env) = some (liftFp16Env env') := by
  unfold evalGraph at h ⊢; rw [inputShapesMatch_lift]; have ⟨hm, h⟩ := option_ite_some_none h; rw [hm]; exact evalNodes_fp16_to_quant h

/-- Bridge theorem proving `evalCoreFp16Outputs` strictly extends `evalGraphOutputs coreFp16Sem`:
    every CoreIR graph that evaluates under pure-fp16 `coreFp16Sem` evaluates to the exact same
    output tensors under `evalCoreFp16Outputs`. -/
theorem evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs
    (g : SSAGraph CoreOp) (env : Env UInt16) (ys : List (TensorVal UInt16))
    (h : evalGraphOutputs coreFp16Sem g env = some ys) :
    evalCoreFp16Outputs g env = some ys := by
  unfold evalGraphOutputs at h
  cases hg : evalGraph coreFp16Sem g env with | none => rw [hg] at h; cases h | some _ =>
  rw [hg] at h; unfold evalCoreFp16Outputs evalGraphOutputs
  rw [evalGraph_fp16_to_quant hg]; dsimp only; rw [lookupAll_liftFp16Env _ h]; exact unliftFp16Tensors_lift ys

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
  cases hlist : sh.toList with | nil => rw [hlist] at h; cases h | cons a l1 =>
  rw [hlist] at h
  cases a with | zero => cases h | succ a' => cases a' with | succ _ => cases h | zero =>
  cases l1 with | nil => cases h | cons c l2 => cases l2 with | nil => cases h | cons hh l3 =>
  cases l3 with | nil => cases h | cons w l4 => cases l4 with | cons _ _ => cases h | nil =>
    have ⟨hc, hd⟩ := option_ite_some_none h; cases hd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨rfl, hc.1.1, hc.1.2, hc.2⟩

theorem parseDims4DList_of_pos {d : TensorDims} (hp : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w) :
    parseDims4DList? [1, d.c, d.h, d.w] = some d := by
  simp only [parseDims4DList?, hp.1, hp.2.1, hp.2.2, decide_true, Bool.and_self, ↓reduceIte]

theorem tensorDims_eq_of_not_bne_c2a {a b : TensorDims} (h : ¬((a != b) = true)) : a = b :=
  tensorDims_eq_of_beq (by
    cases hb : (a == b) with
    | true => rfl
    | false => exact absurd (show (a != b) = true by simp only [bne, hb]; rfl) h)

theorem bcastCompatible_props {dx dz outD : TensorDims}
    (hxp : 0 < dx.c ∧ 0 < dx.h ∧ 0 < dx.w)
    (hzp : 0 < dz.c ∧ 0 < dz.h ∧ 0 < dz.w)
    (hbc : bcastCompatible dx dz outD = true) :
    outD = bcastDims dx dz ∧ BcastValid dx outD ∧ BcastValid dz outD := by
  unfold bcastCompatible at hbc
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hbc
  rcases hbc with ⟨⟨⟨⟨⟨⟨⟨⟨hoc, hoh⟩, how⟩, hxc⟩, hxh⟩, hxw⟩, hzc⟩, hzh⟩, hzw⟩
  refine ⟨?_, ⟨hxp.1, hxp.2.1, hxp.2.2, hxc, hxh, hxw⟩, ⟨hzp.1, hzp.2.1, hzp.2.2, hzc, hzh, hzw⟩⟩
  cases outD; dsimp only at hoc hoh how; rw [hoc, hoh, how]; rfl

private theorem lookupShape_mem :
    ∀ {env : List (ValueId × TensorDims)} {v : ValueId} {d : TensorDims}, lookupShape env v = some d → (v, d) ∈ env := by
  intro env; induction env with
  | nil => intro _ _ h; cases h
  | cons p _ ih => intro v d h; dsimp only [lookupShape] at h
                   cases heq : (p.1 == v) with
                   | true => rw [heq] at h; cases h; rw [← beq_iff_eq.mp heq]; exact List.mem_cons_self ..
                   | false => rw [heq] at h; exact List.mem_cons_of_mem _ (ih h)

private theorem lookupLogicalShape_mem :
    ∀ {env : CoreShapeEnv} {v : ValueId} {logSh : List Nat} {d : TensorDims},
      lookupLogicalShape env v = some (logSh, d) → (v, logSh, d) ∈ env := by
  intro env; induction env with
  | nil => intro _ _ _ h; cases h
  | cons p _ ih => intro v logSh d h; dsimp only [lookupLogicalShape] at h
                   cases heq : (p.1 == v) with
                   | true => rw [heq] at h; cases h; rw [← beq_iff_eq.mp heq]; exact List.mem_cons_self ..
                   | false => rw [heq] at h; exact List.mem_cons_of_mem _ (ih h)

theorem lookupShape_pos {env : List (ValueId × TensorDims)}
    (hall : ∀ p ∈ env, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w)
    {v : ValueId} {d : TensorDims} (hl : lookupShape env v = some d) :
    0 < d.c ∧ 0 < d.h ∧ 0 < d.w :=
  hall (v, d) (lookupShape_mem hl)

theorem list_eq_of_beq {α : Type} [DecidableEq α] {a b : List α} (h : (a == b) = true) :
    a = b :=
  beq_iff_eq.mp h

private theorem not_mem_map_id_of_not_any {id : ValueId} {inps : List DagAneInput}
    (h : ¬(inps.any (fun i => i.id == id) = true)) : id ∉ inps.map (·.id) := fun hmem =>
  let ⟨inp, hinp, hid⟩ := List.mem_map.mp hmem; h (List.any_eq_true.mpr ⟨inp, hinp, beq_iff_eq.mpr hid⟩)

private theorem extractDagInputs_cons_inv {id : ValueId} {nm : String} {ty : TensorType}
    {rest : List (ValueId × String × TensorType)} {inps : List DagAneInput}
    (h : extractDagInputs ((id, nm, ty) :: rest) = some inps) :
    ∃ d inps', ¬((ty.dtype != .fp16) = true) ∧ parseDims4D? ty.shape = some d ∧
      extractDagInputs rest = some inps' ∧ ¬(inps'.any (fun inp => inp.id == id) = true) ∧
      inps = { id := id, dims := d } :: inps' := by
  have ⟨hfp, h⟩ := option_ite_none_some h
  cases hd : parseDims4D? ty.shape with | none => rw [hd] at h; cases h | some d =>
  cases hr : extractDagInputs rest with | none => rw [hd, hr] at h; cases h | some inps' =>
  rw [hd, hr] at h; have ⟨hnot, heq⟩ := option_ite_none_some h; cases heq
  exact ⟨d, inps', by rw [hfp]; exact Bool.false_ne_true, rfl, rfl, by rw [hnot]; exact Bool.false_ne_true, rfl⟩

private theorem extractDagInputsLogical_cons_inv {id : ValueId} {nm : String} {ty : TensorType}
    {rest : List (ValueId × String × TensorType)} {inps : List DagAneInput} {shs : List (List Nat)}
    (h : extractDagInputsLogical ((id, nm, ty) :: rest) = some (inps, shs)) :
    ∃ d inps' shs', ¬((ty.dtype != .fp16) = true) ∧ logicalToDims? ty.shape.toList = some d ∧
      extractDagInputsLogical rest = some (inps', shs') ∧ ¬(inps'.any (fun inp => inp.id == id) = true) ∧
      inps = { id := id, dims := d } :: inps' ∧ shs = ty.shape.toList :: shs' := by
  have ⟨hfp, h⟩ := option_ite_none_some h
  cases hd : logicalToDims? ty.shape.toList with | none => rw [hd] at h; cases h | some d =>
  cases hr : extractDagInputsLogical rest with | none => rw [hd, hr] at h; cases h | some pair =>
  rcases pair with ⟨inps', shs'⟩; rw [hd, hr] at h; have ⟨hnot, heq⟩ := option_ite_none_some h; cases heq
  exact ⟨d, inps', shs', by rw [hfp]; exact Bool.false_ne_true, rfl, rfl, by rw [hnot]; exact Bool.false_ne_true, rfl, rfl⟩

theorem extractDagInputs_props_c2a :
    ∀ {raw : List (ValueId × String × TensorType)} {inps : List DagAneInput},
      extractDagInputs raw = some inps →
      inps.length = raw.length ∧
      (inps.map (·.id)).Nodup ∧
      (∀ inp ∈ inps, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w) ∧
      ∀ {env : Env UInt16}, inputShapesMatch env raw = true →
        ∀ v d, lookupShape (dagInputShapeEnv inps) v = some d →
          ∃ t, env v = some t ∧ t.shape = [1, d.c, d.h, d.w] := by
  intro raw; induction raw with
  | nil => intro _ h; cases h; exact ⟨rfl, List.nodup_nil, (fun _ hm => by cases hm), (fun _ _ _ hl => by cases hl)⟩
  | cons hd _ ih =>
    rcases hd with ⟨id, _, ty⟩; intro _ h
    obtain ⟨d, inps', _, hd, hr, hnot, rfl⟩ := extractDagInputs_cons_inv h
    have ⟨hlen, hnd, hpos, htyped⟩ := ih hr; have ⟨hshD, hposD⟩ := parseDims4D_props hd
    refine ⟨congrArg Nat.succ hlen, List.nodup_cons.mpr ⟨not_mem_map_id_of_not_any hnot, hnd⟩,
      fun inp hm => (List.mem_cons.mp hm).elim (fun h => h ▸ hposD) (hpos inp), fun {env} hm v dv hl => ?_⟩
    dsimp only [inputShapesMatch] at hm
    cases hev : env id with | none => rw [hev] at hm; cases hm | some t0 =>
    rw [hev] at hm; simp only [Bool.and_eq_true, beq_iff_eq] at hm; dsimp only [dagInputShapeEnv, lookupShape] at hl
    cases heq : (id == v) with
    | true => rw [heq] at hl; cases hl; rw [← beq_iff_eq.mp heq]; exact ⟨t0, hev, hm.1.trans hshD⟩
    | false => rw [heq] at hl; exact htyped hm.2 v dv hl

theorem dagInputShapeEnv_pos_c2a {inps : List DagAneInput}
    (h : ∀ inp ∈ inps, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w) :
    ∀ p ∈ dagInputShapeEnv inps, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w := by
  induction inps with
  | nil => intro _ hm; cases hm
  | cons inp _ ih => intro p hm; exact (List.mem_cons.mp hm).elim (fun e => e ▸ h inp (List.mem_cons_self ..)) (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) p)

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
          ∃ t, env v = some t ∧ t.shape = logSh ∧ logicalToDims? t.shape = some d := by
  intro raw; induction raw with
  | nil => intro _ _ h; cases h; exact ⟨rfl, rfl, List.nodup_nil, (fun _ hi _ => by cases hi), (fun _ hm => by cases hm), (fun _ hm => by cases hm), (fun _ _ _ _ hl => by cases hl)⟩
  | cons entry _ ih =>
    rcases entry with ⟨id, nm, ty⟩; intro _ _ h
    obtain ⟨d, inps', shs', _, hd, hr, hnot, rfl, rfl⟩ := extractDagInputsLogical_cons_inv h
    have ⟨hlen, hslen, hnd, hIdx, hEnvOk, hRaw, htyped⟩ := ih hr
    refine ⟨congrArg Nat.succ hlen, congrArg Nat.succ hslen, List.nodup_cons.mpr ⟨not_mem_map_id_of_not_any hnot, hnd⟩,
      fun i hi hs => by cases i with | zero => exact hd | succ k => exact hIdx k (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hs),
      fun p hm => (List.mem_cons.mp hm).elim (fun e => e ▸ hd) (hEnvOk p),
      fun p hm => (List.mem_cons.mp hm).elim (fun e => e ▸ ⟨nm, ty, List.mem_cons_self ..⟩)
        (fun hm' => let ⟨nm', ty', hm''⟩ := hRaw p hm'; ⟨nm', ty', List.mem_cons_of_mem _ hm''⟩), fun {env} hm v logSh dv hl => ?_⟩
    dsimp only [inputShapesMatch] at hm
    cases hev : env id with | none => rw [hev] at hm; cases hm | some t0 =>
    rw [hev] at hm; simp only [Bool.and_eq_true, beq_iff_eq] at hm; dsimp only [dagInputLogicalShapeEnv, lookupLogicalShape] at hl
    cases heq : (id == v) with
    | true => rw [heq] at hl; cases hl; rw [← beq_iff_eq.mp heq]; exact ⟨t0, hev, hm.1, hm.1.symm ▸ hd⟩
    | false => rw [heq] at hl; exact htyped hm.2 v logSh dv hl

theorem extractDagInputs_to_logical :
    ∀ {raw : List (ValueId × String × TensorType)} {inps : List DagAneInput},
      extractDagInputs raw = some inps →
      extractDagInputsLogical raw = some (inps, inps.map fun i => [1, i.dims.c, i.dims.h, i.dims.w]) := by
  intro raw; induction raw with
  | nil => intro _ h; cases h; rfl
  | cons entry _ ih =>
    rcases entry with ⟨_, _, ty⟩; intro _ h
    obtain ⟨d, _, hfp, hd, hr, hnot, rfl⟩ := extractDagInputs_cons_inv h
    have ⟨hsh, hpos⟩ := parseDims4D_props hd
    have hlog : logicalToDims? ty.shape.toList = some d := hsh ▸ logicalToDims_of_4D hpos
    dsimp only [extractDagInputsLogical]
    rw [ite_eq_right_of_eq_false (h := eq_false hfp), hlog, ih hr]; dsimp only
    rw [ite_eq_right_of_eq_false (h := eq_false hnot), hsh]; rfl

-- ============================================================================
-- 3. CoreIR Evaluation Invariant vs `MultiCoreDagDesc`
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
  simp only [flatIndex, shapeProd, flatIdx4D, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero]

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
  have hm0Pos : 0 < m0 := Nat.pos_of_ne_zero fun h =>
    Nat.not_lt_zero ch.val (Nat.lt_of_lt_of_eq ch.isLt (by rw [h, Nat.mul_zero]))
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
          vals[i].shape = entries[i].1) := by
  intro vs; induction vs with
  | nil =>
    intro _ hl; cases hl
    exact ⟨(fun _ hm => by cases hm), [], [], rfl, trivial, trivial, rfl, (fun _ h1 _ => by cases h1)⟩
  | cons v vs ih =>
    intro _ hl; dsimp only [lookupLogicalShapeList] at hl
    cases hv : lookupLogicalShape sEnv v with | none => rw [hv] at hl; cases hl | some entry0 =>
    cases hrest : lookupLogicalShapeList sEnv vs with | none => rw [hv, hrest] at hl; cases hl | some _ =>
    rw [hv, hrest] at hl; cases hl; rcases entry0 with ⟨logSh0, d0⟩
    obtain ⟨tVal0, htEnv0, htSh0, htLog0⟩ := htyped v logSh0 d0 hv
    obtain ⟨hMemRest, valsRest, tsRest, hLuRest, hCciRest, hMatchRest, hLenRest, hShRest⟩ := ih hrest
    refine ⟨fun x hx => (List.mem_cons.mp hx).elim (fun e => by rw [e, hv]; rfl) (hMemRest x),
      tVal0 :: valsRest, ⟨d0, tensorValToTensorLogical d0 tVal0 htLog0⟩ :: tsRest,
      by dsimp only [lookupAll]; rw [htEnv0, hLuRest],
      ⟨rfl, ⟨tVal0, htLog0, htEnv0, fun _ _ _ => rfl⟩, hCciRest⟩,
      ⟨rfl, htSh0, ⟨htLog0, fun _ _ _ => rfl⟩, hMatchRest⟩,
      congrArg Nat.succ hLenRest,
      fun i hi1 hi2 => by
        cases i with | zero => exact htSh0 | succ k => exact hShRest k (Nat.lt_of_succ_lt_succ hi1) (Nat.lt_of_succ_lt_succ hi2)⟩

private theorem logicalToDims_len4 {sh : List Nat} {d : TensorDims} (hlog : logicalToDims? sh = some d) (hlen : sh.length = 4) :
    sh = [1, d.c, d.h, d.w] := by
  cases sh with | nil => cases hlen | cons a l1 => cases l1 with | nil => cases hlen | cons c l2 =>
  cases l2 with | nil => cases hlen | cons h l3 => cases l3 with | nil => cases hlen | cons w l4 =>
  cases l4 with | cons _ _ => cases hlen | nil => cases a with | zero => cases hlog | succ a' => cases a' with | succ _ => cases hlog | zero =>
  change (if (decide (c > 0) && decide (h > 0) && decide (w > 0)) = true then some { c := c, h := h, w := w } else none) = some d at hlog
  have ⟨_, hd⟩ := option_ite_some_none hlog; cases hd; rfl

private theorem logicalToDims_len2 {sh : List Nat} {d : TensorDims} (hlog : logicalToDims? sh = some d) (hlen : sh.length = 2) :
    sh = [1, d.c] ∧ d.h = 1 ∧ d.w = 1 := by
  cases sh with | nil => cases hlen | cons a l1 => cases l1 with | nil => cases hlen | cons c l2 =>
  cases l2 with | cons _ _ => cases hlen | nil => cases a with | zero => cases hlog | succ a' => cases a' with | succ _ => cases hlog | zero =>
  change (if c > 0 then some { c := c, h := 1, w := 1 } else none) = some d at hlog
  by_cases hc : c > 0 <;> simp only [hc, ↓reduceIte, Option.some.injEq] at hlog
  · cases hlog; exact ⟨rfl, rfl, rfl⟩
  · cases hlog

private theorem concat_hit {d : TensorDims} {tVal : TensorVal UInt16} {t : Tensor UInt16 d}
    {hsh : logicalToDims? tVal.shape = some d} (htEq : ∀ ch r col, t ch r col = tensorValToTensorLogical d tVal hsh ch r col)
    {coords : List Nat} {ch : Fin d.c} {r : Fin d.h} {col : Fin d.w}
    (hFlat : flatIndex tVal.shape coords = flatIdx4D d ch.val r.val col.val) :
    ∃ hlt : flatIndex tVal.shape coords < shapeProd tVal.shape, tVal.data ⟨flatIndex tVal.shape coords, hlt⟩ = t ch r col :=
  ⟨hFlat ▸ flatIdx4D_lt_of_logicalToDims hsh ch r col, by rw [htEq]; dsimp only [tensorValToTensorLogical]; congr 1; exact Fin.ext hFlat⟩

private theorem three_ne_two : (3 : Nat) ≠ 2 := fun h => nomatch h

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
            evalConcatPixel hOut wOut ts ch r col := by
  intro vals; induction vals with
  | nil => intro entries ts hm _ _ _ _ _ _ hch; cases entries with | cons _ _ => exact False.elim hm | nil => cases ts with | cons _ _ => exact False.elim hm | nil => exact absurd hch (Nat.not_lt_zero _)
  | cons tVal0 _ ih =>
    intro entries ts hm hOut wOut ch r col hAll hch
    cases entries with | nil => exact False.elim hm | cons entry0 entriesRest =>
    rcases entry0 with ⟨logSh0, d0⟩
    cases ts with | nil => exact False.elim hm | cons elem0 tsRest =>
    rcases elem0 with ⟨d0', t0⟩
    rcases hm with ⟨rfl, htSh0, ⟨htLog0, htEq0⟩, hMatchRest⟩
    have ⟨hLen0, hh0, hw0⟩ := hAll (logSh0, d0') (List.mem_cons_self ..); dsimp only at hLen0 hh0 hw0
    have htSh4D : tVal0.shape = [1, d0'.c, d0'.h, d0'.w] := logicalToDims_len4 htLog0 (htSh0 ▸ hLen0)
    dsimp only [concatLookup]; rw [htSh4D]; dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    by_cases hlt0 : ch < d0'.c
    · simp only [hlt0, ↓reduceIte]
      obtain ⟨hFlt, hData⟩ := concat_hit htEq0 (ch := ⟨ch, hlt0⟩) (r := ⟨r.val, hh0.symm ▸ r.isLt⟩) (col := ⟨col.val, hw0.symm ▸ col.isLt⟩) (by rw [htSh4D, flatIndex_4d])
      exact ⟨tVal0, ch, hFlt, rfl, by dsimp only [evalConcatPixel]; simp only [hlt0, hh0, hw0, and_self, ↓reduceDIte]; exact hData⟩
    · simp only [hlt0, ↓reduceIte]
      obtain ⟨srcT, localAx, hlt, hCL, hEq⟩ := ih hMatchRest hOut wOut (ch - d0'.c) r col
        (fun p hp => hAll p (List.mem_cons_of_mem _ hp)) (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt0) hch)
      exact ⟨srcT, localAx, hlt, hCL, by rw [hEq]; dsimp only [evalConcatPixel]; simp only [hlt0, false_and, ↓reduceDIte]⟩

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
            evalConcatPixel 1 1 ts ch r col := by
  intro vals; induction vals with
  | nil => intro entries ts hm _ _ _ _ hch; cases entries with | cons _ _ => exact False.elim hm | nil => cases ts with | cons _ _ => exact False.elim hm | nil => exact absurd hch (Nat.not_lt_zero _)
  | cons tVal0 _ ih =>
    intro entries ts hm ch r col hAll hch
    cases entries with | nil => exact False.elim hm | cons entry0 entriesRest =>
    rcases entry0 with ⟨logSh0, d0⟩
    cases ts with | nil => exact False.elim hm | cons elem0 tsRest =>
    rcases elem0 with ⟨d0', t0⟩
    rcases hm with ⟨rfl, htSh0, ⟨htLog0, htEq0⟩, hMatchRest⟩
    obtain ⟨htSh2D, hh0, hw0⟩ := logicalToDims_len2 htLog0 (htSh0 ▸ hAll (logSh0, d0') (List.mem_cons_self ..))
    dsimp only [concatLookup]; rw [htSh2D]; dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    by_cases hlt0 : ch < d0'.c
    · simp only [hlt0, ↓reduceIte]
      obtain ⟨hFlt, hData⟩ := concat_hit htEq0 (ch := ⟨ch, hlt0⟩) (r := ⟨r.val, hh0.symm ▸ r.isLt⟩) (col := ⟨col.val, hw0.symm ▸ col.isLt⟩)
        (by rw [htSh2D, Nat.lt_one_iff.mp r.isLt, Nat.lt_one_iff.mp col.isLt, flatIndex_2d d0'.c ch]; simp only [flatIdx4D, hh0, hw0])
      exact ⟨tVal0, ch, hFlt, rfl, by dsimp only [evalConcatPixel]; simp only [hlt0, hh0, hw0, and_self, ↓reduceDIte]; exact hData⟩
    · simp only [hlt0, ↓reduceIte]
      obtain ⟨srcT, localAx, hlt, hCL, hEq⟩ := ih hMatchRest (ch - d0'.c) r col
        (fun p hp => hAll p (List.mem_cons_of_mem _ hp)) (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt0) hch)
      exact ⟨srcT, localAx, hlt, hCL, by rw [hEq]; dsimp only [evalConcatPixel]; simp only [hlt0, false_and, ↓reduceDIte]⟩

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
            evalHwConcatPixel axis outDims ts ch r col coord := by
  intro vals; induction vals with
  | nil => intro entries ts hm _ _ _ _ _ _ _ _ hcoord; cases entries with | cons _ _ => exact False.elim hm | nil => cases ts with | cons _ _ => exact False.elim hm | nil => exact absurd hcoord (Nat.not_lt_zero _)
  | cons tVal0 _ ih =>
    intro entries ts hm axis outDims ch r col coord hAxis hAll hcoord
    cases entries with | nil => exact False.elim hm | cons entry0 entriesRest =>
    rcases entry0 with ⟨logSh0, d0⟩
    cases ts with | nil => exact False.elim hm | cons elem0 tsRest =>
    rcases elem0 with ⟨d0', t0⟩
    rcases hm with ⟨rfl, htSh0, ⟨htLog0, htEq0⟩, hMatchRest⟩
    have ⟨hLen0, hc0, hw2, hh3⟩ := hAll (logSh0, d0') (List.mem_cons_self ..); dsimp only at hLen0 hc0 hw2 hh3
    have htSh4D : tVal0.shape = [1, d0'.c, d0'.h, d0'.w] := logicalToDims_len4 htLog0 (htSh0 ▸ hLen0)
    rcases hAxis with rfl | rfl
    · have hw0 := hw2 rfl; dsimp only [concatLookup]
      rw [htSh4D]; simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, beq_self_eq_true, ↓reduceIte]
      by_cases hlt0 : coord < d0'.h
      · simp only [hlt0, ↓reduceIte]
        obtain ⟨hFlt, hData⟩ := concat_hit htEq0 (ch := ⟨ch.val, hc0.symm ▸ ch.isLt⟩) (r := ⟨coord, hlt0⟩) (col := ⟨col.val, hw0.symm ▸ col.isLt⟩) (by rw [htSh4D, flatIndex_4d])
        exact ⟨tVal0, coord, hFlt, rfl, by dsimp only [evalHwConcatPixel]; simp only [hlt0, hc0, hw0, and_self, ↓reduceIte, ↓reduceDIte]; exact hData⟩
      · simp only [hlt0, ↓reduceIte]
        obtain ⟨srcT, localAx, hlt, hCL, hEq⟩ := ih hMatchRest 2 outDims ch r col (coord - d0'.h) (Or.inl rfl)
          (fun p hp => hAll p (List.mem_cons_of_mem _ hp)) (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt0) hcoord)
        simp only [beq_self_eq_true, ↓reduceIte] at hlt hEq
        exact ⟨srcT, localAx, hlt, hCL, by rw [hEq]; dsimp only [evalHwConcatPixel]; simp only [hlt0, false_and, ↓reduceIte, ↓reduceDIte]⟩
    · have hh0 := hh3 rfl; dsimp only [concatLookup]
      rw [htSh4D]; simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
        show ((3 : Nat) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt0 : coord < d0'.w
      · simp only [hlt0, ↓reduceIte]
        obtain ⟨hFlt, hData⟩ := concat_hit htEq0 (ch := ⟨ch.val, hc0.symm ▸ ch.isLt⟩) (r := ⟨r.val, hh0.symm ▸ r.isLt⟩) (col := ⟨coord, hlt0⟩) (by rw [htSh4D, flatIndex_4d])
        exact ⟨tVal0, coord, hFlt, rfl, by dsimp only [evalHwConcatPixel]; simp only [three_ne_two, hlt0, hc0, hh0, and_self, ↓reduceIte, ↓reduceDIte]; exact hData⟩
      · simp only [hlt0, ↓reduceIte]
        obtain ⟨srcT, localAx, hlt, hCL, hEq⟩ := ih hMatchRest 3 outDims ch r col (coord - d0'.w) (Or.inr rfl)
          (fun p hp => hAll p (List.mem_cons_of_mem _ hp)) (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt0) hcoord)
        simp only [show ((3 : Nat) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hlt hEq
        exact ⟨srcT, localAx, hlt, hCL, by rw [hEq]; dsimp only [evalHwConcatPixel]; simp only [three_ne_two, hlt0, false_and, ↓reduceIte, ↓reduceDIte]⟩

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
            evalHwConcatPixel 3 { c := hO * mO, h := 1, w := kO } ts ch r col coord := by
  intro vals; induction vals with
  | nil => intro entries ts hm _ _ _ _ _ _ _ _ hcoord; cases entries with | cons _ _ => exact False.elim hm | nil => cases ts with | cons _ _ => exact False.elim hm | nil => exact absurd hcoord (Nat.not_lt_zero _)
  | cons tVal0 _ ih =>
    intro entries ts hm hO mO kO ch r col coord hAll hcoord
    cases entries with | nil => exact False.elim hm | cons entry0 entriesRest =>
    rcases entry0 with ⟨logSh0, d0⟩
    cases ts with | nil => exact False.elim hm | cons elem0 tsRest =>
    rcases elem0 with ⟨d0', t0⟩
    rcases hm with ⟨rfl, htSh0, ⟨htLog0, htEq0⟩, hMatchRest⟩
    obtain ⟨k0, hLog0, hd0Eq⟩ := hAll (logSh0, d0') (List.mem_cons_self ..); dsimp only at hLog0 hd0Eq
    have htSh3D : tVal0.shape = [hO, mO, k0] := htSh0.trans hLog0
    have hRec : ch.val / mO * mO + ch.val % mO = ch.val := by rw [Nat.mul_comm, Nat.div_add_mod]
    dsimp only [concatLookup]; rw [htSh3D]; dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    by_cases hlt0 : coord < k0
    · simp only [hlt0, ↓reduceIte]
      obtain ⟨hFlt, hData⟩ := concat_hit htEq0 (ch := ⟨ch.val, hd0Eq ▸ ch.isLt⟩) (r := ⟨r.val, hd0Eq ▸ r.isLt⟩) (col := ⟨coord, hd0Eq ▸ hlt0⟩)
        (by dsimp only; rw [htSh3D, flatIndex_3d, hRec, Nat.lt_one_iff.mp r.isLt, hd0Eq])
      exact ⟨tVal0, coord, hFlt, rfl, by dsimp only [evalHwConcatPixel]; simp only [three_ne_two, hd0Eq, hlt0, and_self, ↓reduceIte, ↓reduceDIte]; exact hData⟩
    · simp only [hlt0, ↓reduceIte]
      have hcoord' : coord - k0 < hwConcatSumAxis 3 (entriesRest.map Prod.snd) := by
        simp only [List.map_cons, hwConcatSumAxis, hd0Eq] at hcoord; exact Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt0) hcoord
      obtain ⟨srcT, localAx, hlt, hCL, hEq⟩ := ih hMatchRest hO mO kO ch r col (coord - k0) (fun p hp => hAll p (List.mem_cons_of_mem _ hp)) hcoord'
      exact ⟨srcT, localAx, hlt, hCL, by rw [hEq]; dsimp only [evalHwConcatPixel]; simp only [three_ne_two, hd0Eq, hlt0, false_and, ↓reduceIte, ↓reduceDIte]⟩

theorem concatValsMatch_3d_h1_m :
    ∀ {vals : List (TensorVal UInt16)} {entries : List (List Nat × TensorDims)}
      {ts : List ((d : TensorDims) × Tensor UInt16 d)},
      ConcatValsMatch vals entries ts →
      ∀ (kO ch : Nat) (r : Fin 1) (col : Fin kO),
        (∀ p ∈ entries, ∃ mI, p.1 = [1, mI, kO] ∧ p.2 = { c := mI, h := 1, w := kO }) →
        ch < cConcatSumC (entries.map Prod.snd) →
        ∃ (srcT : TensorVal UInt16) (localAx : Nat)
          (hlt : flatIndex srcT.shape [0, localAx, col.val] < shapeProd srcT.shape),
          concatLookup 1 vals ch = some (srcT, localAx) ∧
          srcT.data ⟨flatIndex srcT.shape [0, localAx, col.val], hlt⟩ =
            evalConcatPixel 1 kO ts ch r col := by
  intro vals; induction vals with
  | nil => intro entries ts hm _ _ _ _ _ hch; cases entries with | cons _ _ => exact False.elim hm | nil => cases ts with | cons _ _ => exact False.elim hm | nil => exact absurd hch (Nat.not_lt_zero _)
  | cons tVal0 _ ih =>
    intro entries ts hm kO ch r col hAll hch
    cases entries with | nil => exact False.elim hm | cons entry0 entriesRest =>
    rcases entry0 with ⟨logSh0, d0⟩
    cases ts with | nil => exact False.elim hm | cons elem0 tsRest =>
    rcases elem0 with ⟨d0', t0⟩
    rcases hm with ⟨rfl, htSh0, ⟨htLog0, htEq0⟩, hMatchRest⟩
    obtain ⟨m0, hLog0, hd0Eq⟩ := hAll (logSh0, d0') (List.mem_cons_self ..); dsimp only at hLog0 hd0Eq
    have htSh3D : tVal0.shape = [1, m0, kO] := htSh0.trans hLog0
    dsimp only [concatLookup]; rw [htSh3D]; dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    by_cases hlt0 : ch < m0
    · simp only [hlt0, ↓reduceIte]
      obtain ⟨hFlt, hData⟩ := concat_hit htEq0 (ch := ⟨ch, hd0Eq ▸ hlt0⟩) (r := ⟨r.val, hd0Eq ▸ r.isLt⟩) (col := ⟨col.val, hd0Eq ▸ col.isLt⟩)
        (by dsimp only; rw [htSh3D, flatIndex_3d, Nat.zero_mul, Nat.zero_add, Nat.one_mul, Nat.lt_one_iff.mp r.isLt, hd0Eq])
      exact ⟨tVal0, ch, hFlt, rfl, by dsimp only [evalConcatPixel]; simp only [hd0Eq, hlt0, and_self, ↓reduceDIte]; exact hData⟩
    · simp only [hlt0, ↓reduceIte]
      have hch' : ch - m0 < cConcatSumC (entriesRest.map Prod.snd) := by
        simp only [List.map_cons, cConcatSumC, hd0Eq] at hch; exact Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt0) hch
      obtain ⟨srcT, localAx, hlt, hCL, hEq⟩ := ih hMatchRest kO (ch - m0) r col
        (fun p hp => hAll p (List.mem_cons_of_mem _ hp)) hch'
      exact ⟨srcT, localAx, hlt, hCL, by rw [hEq]; dsimp only [evalConcatPixel]; simp only [hd0Eq, hlt0, false_and, ↓reduceDIte]⟩

theorem coreConcatInputs_of_agree {cEnv1 cEnv2 : Env UInt16} :
    ∀ {vs : List ValueId} {ds : List TensorDims} {ts : List ((d : TensorDims) × Tensor UInt16 d)},
      CoreConcatInputs cEnv1 vs ds ts →
      (∀ v ∈ vs, cEnv2 v = cEnv1 v) →
      CoreConcatInputs cEnv2 vs ds ts := by
  intro vs; induction vs with
  | nil => intro ds ts h _; cases ds with | cons _ _ => exact False.elim h | nil => cases ts with | cons _ _ => exact False.elim h | nil => exact trivial
  | cons v _ ih =>
    intro ds ts h hAgree
    cases ds with | nil => exact False.elim h | cons _ _ =>
    cases ts with | nil => exact False.elim h | cons elem _ =>
    rcases elem with ⟨_, _⟩
    rcases h with ⟨hd, ⟨tVal, hsh, h1, hEq⟩, hRest⟩
    exact ⟨hd, ⟨tVal, hsh, (hAgree v (List.mem_cons_self ..)).trans h1, hEq⟩, ih hRest (fun x hx => hAgree x (List.mem_cons_of_mem _ hx))⟩

private theorem shapeProd_4d_eq (a b c d : Nat) : shapeProd [a, b, c, d] = a * (b * (c * d)) := by simp only [shapeProd, Nat.mul_one]

theorem shapeProd_1d_eq (a : Nat) : shapeProd [a] = a := by simp only [shapeProd, Nat.mul_one]

theorem conv_weight_idx_lt {cout cinW kh kw oc ci tp : Nat}
    (hoc : oc < cout) (hci : ci < cinW) (htp : tp < kh * kw) :
    (oc * cinW + ci) * (kh * kw) + tp < shapeProd [cout, cinW, kh, kw] := by
  rw [shapeProd_4d_eq, ← Nat.mul_assoc cout]; exact mul_add_lt_mul (mul_add_lt_mul hoc hci) htp

theorem constPayloadToF16Words?_size {p : ConstPayload} {dt : DType} {nElems : Nat}
    {ws : Array UInt16} (h : constPayloadToF16Words? p dt nElems = some ws) :
    ws.size = nElems := by
  unfold constPayloadToF16Words? at h
  cases p with
  | quant _ => cases dt <;> cases h
  | fp16 _ => cases dt with
    | fp16 => have ⟨hsz, hws⟩ := option_ite_some_none h; cases hws; dsimp only [f16BytesToWords]; rw [Array.size_ofFn, beq_iff_eq.mp hsz, Nat.mul_div_cancel_left _ Nat.zero_lt_two]
    | _ => cases h
  | f32 vals => cases dt with
    | f32 =>
      have ⟨_, h⟩ := option_ite_none_some h
      cases hto : (ConstPayload.f32 vals).toFp16Bytes "const" with | error _ => rw [hto] at h; cases h | ok _ =>
      rw [hto] at h; have ⟨hsz, hws⟩ := option_ite_some_none h; cases hws
      dsimp only [f16BytesToWords]; rw [Array.size_ofFn, beq_iff_eq.mp hsz, Nat.mul_div_cancel_left _ Nat.zero_lt_two]
    | _ => cases h

theorem tensorValToTensor_tensorToTensorVal (d : TensorDims) (t : Tensor UInt16 d) :
    tensorValToTensor d (tensorToTensorVal d t) rfl = t := by
  funext ch r col; exact tensorToTensorVal_data_flatIdx4D d t ch r col

private theorem maxValIdList_ge : ∀ {vs : List ValueId} {v : ValueId}, v ∈ vs → v ≤ maxValIdList vs := by
  intro vs; induction vs with
  | nil => intro _ h; cases h
  | cons _ _ ih => intro _ h; exact (List.mem_cons.mp h).elim (fun e => e ▸ Nat.le_max_left _ _) (fun hm => Nat.le_trans (ih hm) (Nat.le_max_right _ _))

theorem maxGraphNodeValueId_ge_out {nd : IRNode CoreOp} {v : ValueId} {ty : TensorType}
    (h : (v, ty) ∈ nd.outputs.toList) : v ≤ maxGraphNodeValueId nd :=
  Nat.le_trans (maxValIdList_ge (List.mem_map.mpr ⟨(v, ty), h, rfl⟩)) (Nat.le_max_right _ _)

private theorem maxGraphNodesValueId_ge :
    ∀ {nds : List (IRNode CoreOp)} {nd : IRNode CoreOp}, nd ∈ nds → maxGraphNodeValueId nd ≤ maxGraphNodesValueId nds := by
  intro nds; induction nds with
  | nil => intro _ h; cases h
  | cons _ _ ih => intro _ h; exact (List.mem_cons.mp h).elim (fun e => e ▸ Nat.le_max_left _ _) (fun hm => Nat.le_trans (ih hm) (Nat.le_max_right _ _))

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
      ∀ inp ∈ inps, ∃ nm ty, (inp.id, nm, ty) ∈ raw := by
  intro raw; induction raw with
  | nil => intro _ h _ hm; cases h; cases hm
  | cons entry _ ih =>
    rcases entry with ⟨_, nm, ty⟩; intro _ h inp hm
    obtain ⟨_, _, _, _, hr, _, rfl⟩ := extractDagInputs_cons_inv h
    exact (List.mem_cons.mp hm).elim (fun e => e ▸ ⟨nm, ty, List.mem_cons_self ..⟩) (fun hm' => let ⟨nm', ty', hm''⟩ := ih hr inp hm'; ⟨nm', ty', List.mem_cons_of_mem _ hm''⟩)

theorem extractDagInputsLogical_mem_raw :
    ∀ {raw : List (ValueId × String × TensorType)} {inps : List DagAneInput} {shs : List (List Nat)},
      extractDagInputsLogical raw = some (inps, shs) →
      ∀ inp ∈ inps, ∃ nm ty, (inp.id, nm, ty) ∈ raw := by
  intro raw; induction raw with
  | nil => intro _ _ h _ hm; cases h; cases hm
  | cons entry _ ih =>
    rcases entry with ⟨_, nm, ty⟩; intro _ _ h inp hm
    obtain ⟨_, _, _, _, _, hr, _, rfl, rfl⟩ := extractDagInputsLogical_cons_inv h
    exact (List.mem_cons.mp hm).elim (fun e => e ▸ ⟨nm, ty, List.mem_cons_self ..⟩) (fun hm' => let ⟨nm', ty', hm''⟩ := ih hr inp hm'; ⟨nm', ty', List.mem_cons_of_mem _ hm''⟩)

theorem coreNodeSatisfied_of_agree {cEnv1 cEnv2 : Env UInt16} {cn : DagAneNode}
    (hsat : CoreNodeSatisfied cEnv1 cn)
    (hOut : cEnv2 cn.outId = cEnv1 cn.outId)
    (hIn : ∀ v ∈ cn.inIds, cEnv2 v = cEnv1 v) :
    CoreNodeSatisfied cEnv2 cn := by
  cases cn with
  | unary cIn _ _ _ | neConvQuant cIn _ _ _ _ _ _ _ _ _ _ | pePool cIn _ _ _ _ _ _ _ _ _ _ | nePool cIn _ _ _ _ _ _ _ _ _ _
  | peReduce cIn _ _ _ _ _ _ | neChannelReduce cIn _ _ _ _ | transpose cIn _ _ _ _ =>
    rcases hsat with ⟨txVal, tyVal, hx, hy, h1, h2, heq⟩; exact ⟨txVal, tyVal, hx, hy, (hIn cIn List.mem_cons_self).trans h1, hOut.trans h2, heq⟩
  | binary cX cZ _ _ _ _ _ _ =>
    rcases hsat with ⟨hrev, txVal, tzVal, tyVal, hx, hz, hy, hbx, hbz, h1, h2, h3, heq⟩
    exact ⟨hrev, txVal, tzVal, tyVal, hx, hz, hy, hbx, hbz, (hIn cX List.mem_cons_self).trans h1, (hIn cZ (List.mem_cons_of_mem _ List.mem_cons_self)).trans h2, hOut.trans h3, heq⟩
  | neConv cIn _ _ _ _ _ _ _ _ _ _ _ _ _ hx' vy' ep' =>
    cases hx' with | zero => exact False.elim hsat | succ n1 => cases n1 with | succ _ => exact False.elim hsat | zero =>
    cases vy' with | zero => exact False.elim hsat | succ n2 => cases n2 with | succ _ => exact False.elim hsat | zero =>
    cases ep' with | true => exact False.elim hsat | false =>
    rcases hsat with ⟨effBias?, hEff, txVal, tyVal, hx, hy, h1, h2, heq⟩; exact ⟨effBias?, hEff, txVal, tyVal, hx, hy, (hIn cIn List.mem_cons_self).trans h1, hOut.trans h2, heq⟩
  | cSlice cIn _ _ _ _ | constAnchor cIn _ _ | slice4D cIn _ _ _ _ _ _ _ _ =>
    rcases hsat with ⟨p1, p2, p3, txVal, tyVal, hx, hy, h1, h2, heq⟩; exact ⟨p1, p2, p3, txVal, tyVal, hx, hy, (hIn cIn List.mem_cons_self).trans h1, hOut.trans h2, heq⟩
  | cConcat _ _ _ _ | hwConcat _ _ _ _ _ =>
    rcases hsat with ⟨tyVal, hy, ts, hOut1, hCci, heq⟩; exact ⟨tyVal, hy, ts, hOut.trans hOut1, coreConcatInputs_of_agree hCci (fun v hv => hIn v hv), heq⟩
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
    dsimp only [resolveAlias]
    cases heq : (p.1 == outId) with
    | true =>
      have hs := hKeys p (List.mem_cons_self ..)
      rw [beq_iff_eq.mp heq, hFresh] at hs; cases hs
    | false => exact ih (fun q hq => hKeys q (List.mem_cons_of_mem _ hq))

private theorem alias_keys_lift {sEnv sEnv' : CoreShapeEnv} {p : ValueId × ValueId}
    (hs : (lookupLogicalShape sEnv p.1).isSome = true)
    (hPresShape : ∀ w l d, lookupLogicalShape sEnv w = some (l, d) → lookupLogicalShape sEnv' w = some (l, d)) :
    (lookupLogicalShape sEnv' p.1).isSome = true := by
  cases hl : lookupLogicalShape sEnv p.1 with
  | none => rw [hl] at hs; cases hs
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
  dsimp only [lookupLogicalShape] at hlv
  cases heq : (outId == v) with
  | true =>
    rw [heq] at hlv; cases hlv
    rw [← beq_iff_eq.mp heq, resolveAlias_fresh hAlias.1 hFresh]
    exact ⟨outLog, by dsimp only [lookupLogicalShape]; rw [beq_self_eq_true]; rfl,
      fun txVal hx hEnv => ⟨txVal, hx, hEnv, fun _ _ _ => rfl⟩⟩
  | false =>
    rw [heq] at hlv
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
  refine ⟨fun p hp => (List.mem_cons.mp hp).elim
      (fun e => by rw [e]; dsimp only [lookupLogicalShape]; rw [beq_self_eq_true]; rfl)
      (fun hp' => alias_keys_lift (hAlias.1 p hp') hPresShape), fun v logSh d hlv => ?_⟩
  dsimp only [lookupLogicalShape] at hlv
  cases heq : (outId == v) with
  | true =>
    rw [heq] at hlv; cases hlv
    rw [← beq_iff_eq.mp heq]
    simp only [resolveAlias, beq_self_eq_true, ↓reduceIte]
    obtain ⟨rLogSh, hRInSh, hRInEnv⟩ := hAlias.2 inId inLog outDims hInSh
    refine ⟨rLogSh, hPresShape _ rLogSh outDims hRInSh, fun _ _ hEnv' => ?_⟩
    dsimp only [Env.set] at hEnv'; rw [beq_self_eq_true] at hEnv'; cases hEnv'
    obtain ⟨rxVal, hrx, hRE, hRPix⟩ := hRInEnv txVal hInLog hInEnv
    exact ⟨rxVal, hrx, (hPresS _ rLogSh outDims hRInSh).trans hRE, fun ch r col =>
      (hRPix ch r col).trans (hPix ch r col).symm⟩
  | false =>
    rw [heq] at hlv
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
      (∀ v ∈ vs.map (resolveAlias aEnv), (lookupLogicalShape sEnv v).isSome = true) := by
  intro vs; induction vs with
  | nil =>
    intro _ ts hLu hCci; cases hLu
    cases ts with | cons _ _ => exact False.elim hCci | nil => exact ⟨trivial, fun _ h => by cases h⟩
  | cons v vs ih =>
    intro _ ts hLu hCci; dsimp only [lookupLogicalShapeList] at hLu
    cases hv : lookupLogicalShape sEnv v with | none => rw [hv] at hLu; cases hLu | some entry =>
    cases hr : lookupLogicalShapeList sEnv vs with | none => rw [hv, hr] at hLu; cases hLu | some _ =>
    rw [hv, hr] at hLu; cases hLu; rcases entry with ⟨logSh, d⟩
    cases ts with | nil => exact False.elim hCci | cons elem tsRest =>
    rcases elem with ⟨d', t⟩
    rcases hCci with ⟨rfl, ⟨tVal, hsh, hEnv, hEq⟩, hRest⟩
    obtain ⟨_, hRSh, hREnv⟩ := hAlias.2 v logSh d' hv
    obtain ⟨rxVal, hrx, hRE, hRPix⟩ := hREnv tVal hsh hEnv
    obtain ⟨hCciRest, hMemRest⟩ := ih hr hRest
    refine ⟨⟨rfl, ⟨rxVal, hrx, hRE, fun ch r col => (hEq ch r col).trans (hRPix ch r col).symm⟩, hCciRest⟩,
      fun w hw => (List.mem_cons.mp hw).elim (fun e => by rw [e, hRSh]; rfl) (hMemRest w)⟩

private theorem floatToFiniteNormF16?_valid {v : Float} {lbl : String} {h : UInt16}
    (heq : floatToFiniteNormF16? v lbl = some h) : isFiniteNormF16 h = true := by
  unfold floatToFiniteNormF16? at heq
  cases hf : floatToFiniteF16? v lbl with
  | error _ => rw [hf] at heq; cases heq
  | ok _ => rw [hf] at heq; have ⟨hfn, hw⟩ := option_ite_some_none heq; cases hw; exact hfn

private theorem extractNeActOp_map_valid {v : Float} {lbl : String} {ctor : UInt16 → NeActOpDesc} {op : NeActOpDesc}
    (h : (floatToFiniteNormF16? v lbl).map ctor = some op) (hCtor : ∀ x, isFiniteNormF16 x = true → (ctor x).Valid) : op.Valid := by
  cases hf : floatToFiniteNormF16? v lbl with
  | none => rw [hf] at h; cases h
  | some x => rw [hf] at h; cases h; exact hCtor x (floatToFiniteNormF16?_valid hf)

private theorem extractNeActOp_lut_valid {lspec : LutSpec} {op : NeActOpDesc}
    (h : (match buildLutTable lspec with
          | .error _ => none
          | .ok lp => if !isFiniteNormF16 lp.preScaleBits then none
            else if !(match lp.inputShiftBits with | none => true | some sh => isFiniteNormF16 sh) then none
            else match decodeLutBytes lp.bytes 0 with | .error _ => none | .ok tbl => some (.generalLut tbl lp.preScaleBits lp.inputShiftBits)) = some op) :
    op.Valid := by
  cases hb : buildLutTable lspec with | error _ => rw [hb] at h; cases h | ok lp =>
  rw [hb] at h; have ⟨hps, h⟩ := option_ite_none_some h; have ⟨hsh, h⟩ := option_ite_none_some h
  have hshTrue : (match lp.inputShiftBits with | none => true | some sh => isFiniteNormF16 sh) = true := Bool.not_eq_eq_eq_not.mp hsh
  cases hd : decodeLutBytes lp.bytes 0 with | error _ => rw [hd] at h; cases h | ok _ =>
  rw [hd] at h; cases h; refine ⟨Bool.not_eq_eq_eq_not.mp hps, ?_⟩
  cases hs : lp.inputShiftBits with | none => trivial | some _ => rw [hs] at hshTrue; exact hshTrue

theorem extractNeActOp?_valid {spec : NeActSpec} {op : NeActOpDesc}
    (h : extractNeActOp? spec = some op) : op.Valid := by
  cases spec with
  | copy | relu => cases h; trivial
  | lut lspec =>
    cases lspec with
    | relu6 | abs | sign => cases h; trivial
    | clip lo hi =>
      dsimp only [extractNeActOp?] at h; have ⟨_, h⟩ := option_ite_none_some h
      cases hlo : floatToFiniteNormF16? lo "clip.lo" with | none => rw [hlo] at h; cases h | some _ =>
      rw [hlo] at h; cases hhi : floatToFiniteNormF16? hi "clip.hi" with | none => rw [hhi] at h; cases h | some _ =>
      rw [hhi] at h; have ⟨hle, hop⟩ := option_ite_some_none h; cases hop
      exact ⟨floatToFiniteNormF16?_valid hlo, floatToFiniteNormF16?_valid hhi, of_decide_eq_true hle⟩
    | threshold _ | thresholdedRelu _ | clampMax _ | clampMin _ => exact extractNeActOp_map_valid h (fun _ hx => hx)
    | _ => exact extractNeActOp_lut_valid h

theorem extractConvAct?_valid {act : Vane.Conv.ConvActivation} {desc : ConvActDesc}
    (h : extractConvAct? act = some desc) : desc.Valid := by
  cases act with
  | none | relu => cases h; trivial
  | lut lspec =>
    dsimp only [extractConvAct?] at h
    cases ho : extractNeActOp? (.lut lspec) with | none => rw [ho] at h; cases h | some op =>
    rw [ho] at h; cases op with | copy | relu => cases h | _ => cases h; exact ⟨extractNeActOp?_valid ho, (fun hc => nomatch hc), (fun hc => nomatch hc)⟩

theorem coreUnaryToDagOp?_valid {uop : ElemUnaryOp} {dagOp : DagNodeOp}
    (h : coreUnaryToDagOp? uop = some dagOp) : dagOp.Valid := by
  cases uop with
  | log | softplus => cases h
  | scalarDiv c =>
    dsimp only [coreUnaryToDagOp?] at h
    cases hd : PeOp.scalarDiv c with | error _ => rw [hd] at h; cases h | ok pop =>
    rw [hd] at h; cases pop with
    | chain inS bi sc => cases inS with | some _ => cases h | none => cases bi with | some _ => cases h | none => cases sc with | none => cases h | some _ => cases h; rfl
    | _ => cases h
  | _ => cases h; first | trivial | rfl

end Vane.Proofs
