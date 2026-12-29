module

import Vane.Proofs.ProofHelpers
import Vane.Proofs.ViewSimplify
public import Vane.Spec.CoreFp16Sem

public section

/-!
# CoreIR FP16 Lift & Lookup Helpers (`Vane.Proofs.CoreToHwx.Common.Fp16Lift`)

CoreIR semantic laws for `coreFp16Sem`, FP16/quant evaluation lift lemmas, and small decidability & lookup helpers. Split from `Vane.Proofs.CoreToHwx.Common`.
-/

namespace Vane.Proofs

open Vane.Float16
open Vane.Pe
open Vane.Lut
open Vane.IR
open Vane.Ane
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
  | phaseConv _ _ _ _ _ _ _ _ _ _ _ => exact evalCompute_fallback_lift _ fIns outTys rfl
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
                .deqInt wKind (Vane.Spec.Machine.intCodeAt codes i.val) zp? sc scalePexp forcedBiasShift?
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

theorem lookupShape_mem :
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

theorem extractDagInputs_cons_inv {id : ValueId} {nm : String} {ty : TensorType}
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

theorem extractDagInputsLogical_cons_inv {id : ValueId} {nm : String} {ty : TensorType}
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


end Vane.Proofs
