module

public import Vane.IR.Validate
public import Vane.IR.Passes.Decompose
import Vane.Proofs.ProofHelpers

public section

/-! # Backend Pass — `Ssa` (`Vane.Proofs.BackendPass.Ssa`)

Local arithmetic/collection/monadic-peeling helpers and HighOp → CoreOp decompose well-formedness & SSA monotonicity (1A); first submodule of `Vane.Proofs.BackendPass`. -/

namespace Vane.Proofs.BackendPass

open Vane.Binary
open Vane.TaskStream
open Vane.Tiling
open Vane.IR
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- Local Private Arithmetic, Collection & Monadic Peeling Helpers
-- ============================================================================

theorem eq_of_le_of_sub_eq_zero {a b : Nat} (hle : a ≤ b) (h : 0 = b - a) : a = b :=
  Nat.le_antisymm hle (Nat.le_of_sub_eq_zero h.symm)
theorem ge_of_not_lt_bool {a b : Nat} (h : decide (a < b) = false) : b ≤ a :=
  Nat.le_of_not_lt (decide_eq_false_iff_not.mp h)
theorem ite_bool_cases {α : Type} {c : Bool} {t f r : α}
    (h : (if c = true then t else f) = r) : (c = true ∧ t = r) ∨ (c = false ∧ f = r) := by
  cases c with | true => exact Or.inl ⟨rfl, h⟩ | false => exact Or.inr ⟨rfl, h⟩
theorem have_elim {α β : Type} {a : α} {f : α → β} {r : β} (h : (have x := a; f x) = r) : f a = r :=
  ProofHelpers.have_elim h

theorem nil_void {α : Type} {P : α → Prop} : ∀ v ∈ ([] : List α), P v :=
  fun _ h => False.elim (List.not_mem_nil h)
theorem forall_mem_nil {α : Type} {P : α → Prop} : ∀ x ∈ (#[] : Array α).toList, P x := nil_void
theorem forall_mem_1 {α : Type} {P : α → Prop} {a : α} (ha : P a) : ∀ x ∈ (#[a] : Array α).toList, P x :=
  fun _ h => (List.mem_singleton.mp h) ▸ ha
theorem forall_mem_2 {α : Type} {P : α → Prop} {a b : α} (ha : P a) (hb : P b) :
    ∀ x ∈ (#[a, b] : Array α).toList, P x :=
  fun _ h => (List.mem_cons.mp h).elim (· ▸ ha) (forall_mem_1 hb _)
theorem forall_mem_3 {α : Type} {P : α → Prop} {a b c : α} (ha : P a) (hb : P b) (hc : P c) :
    ∀ x ∈ (#[a, b, c] : Array α).toList, P x :=
  fun _ h => (List.mem_cons.mp h).elim (· ▸ ha) (forall_mem_2 hb hc _)
theorem forall_mem_4 {α : Type} {P : α → Prop} {a b c d : α} (ha : P a) (hb : P b) (hc : P c) (hd : P d) :
    ∀ x ∈ (#[a, b, c, d] : Array α).toList, P x :=
  fun _ h => (List.mem_cons.mp h).elim (· ▸ ha) (forall_mem_3 hb hc hd _)

theorem fin_cases_2 {n : Nat} {P : ∀ idx, idx < n → Prop} (hn : n ≤ 2)
    (h0 : ∀ h, P 0 h) (h1 : ∀ h, P 1 h) : ∀ idx h, P idx h
  | 0, h => h0 h | 1, h => h1 h
  | k + 2, h => False.elim (Nat.not_lt_of_ge (Nat.le_trans hn (Nat.le_add_left 2 k)) h)

theorem fin_cases_3 {n : Nat} {P : ∀ idx, idx < n → Prop} (hn : n ≤ 3)
    (h0 : ∀ h, P 0 h) (h1 : ∀ h, P 1 h) (h2 : ∀ h, P 2 h) : ∀ idx h, P idx h
  | 0, h => h0 h | 1, h => h1 h | 2, h => h2 h
  | k + 3, h => False.elim (Nat.not_lt_of_ge (Nat.le_trans hn (Nat.le_add_left 3 k)) h)

theorem optOutId_eq {outs : Array (ValueId × TensorType)} {idx fallback : Nat} (h : idx < outs.size) :
    (if outs.size ≥ idx + 1 then outs[idx]!.1 else fallback) = outs[idx].1 := by
  simp only [show outs.size ≥ idx + 1 from h, ↓reduceIte, getElem!_pos outs idx h]

theorem match_int_1_3_ok {α : Type} {ax : Int} {t1 t3 : Except String α} {e : String} {r : α}
    (h : (match ax with | (1 : Int) => t1 | (3 : Int) => t3 | _ => throw e) = .ok r) :
    t1 = .ok r ∨ t3 = .ok r := by
  rcases ax with (_ | _ | _ | _ | _) | _
  all_goals first | exact Or.inl h | exact Or.inr h | cases h

theorem getType_ok {inputs : Array (ValueId × String × TensorType)}
    {nodes : Array (IRNode CoreOp)} {v : ValueId} {ctx : String} {ty : TensorType}
    (h : (match lookupTypeInCore inputs nodes v with
          | some ty => (pure ty : Except String TensorType)
          | _ => throw s!"{ctx}: unknown SSA value %{v}") = .ok ty) :
    lookupTypeInCore inputs nodes v = some ty := by
  cases hL : lookupTypeInCore inputs nodes v <;> rw [hL] at h
  · cases h
  · rw [except_pure_ok h]

theorem forall_mem_array_set! {α : Type} [Inhabited α] {P : α → Prop}
    (arr : Array α) (idx : Nat) (val : α) (hArr : ∀ x ∈ arr.toList, P x) (hVal : P val) :
    ∀ x ∈ (arr.set! idx val).toList, P x := by
  intro x hx
  rw [Array.set!_eq_setIfInBounds, Array.setIfInBounds] at hx
  by_cases hlt : idx < arr.size
  · rw [dite_eq_left_of_eq_true (eq_true hlt), Array.toList_set] at hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    by_cases hji : j = idx
    · subst hji; rw [List.getElem_set_self]; exact hVal
    · rw [List.getElem_set_ne (Ne.symm hji)]; exact hArr _ (List.getElem_mem _)
  · rw [dite_eq_right_of_eq_false (eq_false hlt)] at hx; exact hArr x hx

-- ============================================================================
-- Pillar 1: L1/L2 Semantic & Structural Preservation
-- ============================================================================

-- ============================================================================
-- 1A. HighOp → CoreOp Decompose Well-Formedness & SSA Monotonicity
-- ============================================================================

/-- Every `ValueId` defined in an `SSAGraph` is strictly smaller than `g.nextValueId`. -/
theorem nextValueId_gt_allDefinedIds {Op : Type} (g : SSAGraph Op) :
    ∀ v ∈ g.allDefinedIds, v < g.nextValueId := by
  intro v hv
  unfold SSAGraph.allDefinedIds SSAGraph.inputIds at hv
  unfold SSAGraph.nextValueId; dsimp only
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  have hNodeMono : ∀ acc (nd : IRNode Op),
      acc ≤ nd.outputs.foldl (fun a o => max a (o.1 + 1)) acc := fun acc nd => by
    rw [← Array.foldl_toList]
    exact list_foldl_max_ge_init (fun x => x.1 + 1) nd.outputs.toList acc
  rcases List.mem_append.mp hv with hIn | hNd
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hIn
    exact Nat.lt_of_succ_le <| Nat.le_trans
      (list_foldl_max_ge_mem (fun x => x.1 + 1) g.inputs.toList 0 he)
      (list_foldl_ge_init _ hNodeMono g.nodes.toList _)
  · obtain ⟨nd, hnd, ho⟩ := List.mem_flatMap.mp hNd
    obtain ⟨o, hoMem, rfl⟩ := List.mem_map.mp ho
    exact Nat.lt_of_succ_le <| list_foldl_ge_of_mem _ hNodeMono hnd (fun acc => by
      rw [← Array.foldl_toList]
      exact list_foldl_max_ge_mem (fun x => x.1 + 1) nd.outputs.toList acc hoMem) _

/-- Any `ValueId ≥ g.nextValueId` is guaranteed fresh (absent from `g.allDefinedIds`). -/
theorem fresh_id_not_mem_allDefinedIds {Op : Type} (g : SSAGraph Op) (vid : ValueId)
    (hge : g.nextValueId ≤ vid) : vid ∉ g.allDefinedIds :=
  fun hmem => Nat.not_lt_of_ge hge (nextValueId_gt_allDefinedIds g vid hmem)

/-- Appending a node with fresh, pairwise-distinct output IDs, defined inputs, and positive
    output shapes preserves SSA `WellFormed`ness and monotonically extends `allDefinedIds`. -/
theorem pushNode_preservesWF {Op : Type} (g : SSAGraph Op) (nd : IRNode Op)
    (hwf : WellFormed g)
    (hOutNodup : nd.outputIds.Nodup)
    (hOutFresh : ∀ v ∈ nd.outputIds, v ∉ g.allDefinedIds)
    (hInDef : ∀ v ∈ nd.inputs.toList, v ∈ g.allDefinedIds)
    (hOutPos : ∀ o ∈ nd.outputs.toList, ∀ d ∈ o.2.shape.toList, d > 0) :
    WellFormed { g with nodes := g.nodes.push nd } := by
  let g' : SSAGraph Op := { g with nodes := g.nodes.push nd }
  have hNodesList : g'.nodes.toList = g.nodes.toList ++ [nd] := Array.toList_push
  have hDefEq : g'.allDefinedIds = g.allDefinedIds ++ nd.outputIds := by
    unfold SSAGraph.allDefinedIds SSAGraph.inputIds
    rw [hNodesList, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  have hPushAt : ∀ {P : Nat → IRNode Op → Prop},
      (∀ i (h : i < g.nodes.size), P i g.nodes[i]) → P g.nodes.size nd →
      ∀ i (h : i < g'.nodes.size), P i g'.nodes[i] := fun hOld hNew i hi => by
    by_cases hlt : i < g.nodes.size
    · rw [Array.getElem_push_lt hlt]; exact hOld i hlt
    · have hiEq : i = g.nodes.size := Nat.eq_of_le_of_lt_succ (Nat.le_of_not_lt hlt) (Array.size_push nd ▸ hi)
      subst hiEq; rw [Array.getElem_push_eq]; exact hNew
  refine ⟨hwf.inputsDense, hwf.inputsPositive,
    by rw [hDefEq, List.nodup_append]; exact ⟨hwf.uniqueIds, hOutNodup, fun a ha b hb hab => hOutFresh b hb (hab ▸ ha)⟩,
    hPushAt (P := fun i n => ∀ v ∈ n.inputs.toList, v ∈ g'.allDefinedIdsBefore i)
      (fun i hlt v hv => by
        unfold SSAGraph.allDefinedIdsBefore
        rw [hNodesList, List.take_append_of_le_length (Array.length_toList.symm ▸ Nat.le_of_lt hlt)]
        exact hwf.defBeforeUse i hlt v hv)
      (fun v hv => by unfold SSAGraph.allDefinedIdsBefore; rw [hNodesList, List.take_left' Array.length_toList]; exact hInDef v hv),
    hPushAt (P := fun _ n => ∀ o ∈ n.outputs.toList, ∀ d ∈ o.2.shape.toList, d > 0) hwf.nodeOutputsPositive hOutPos,
    fun v hv => hDefEq ▸ List.mem_append_left _ (hwf.outputsValid v hv)⟩

/-- Appending a single-output node with fresh ID `vid ≥ g.nextValueId` preserves `WellFormed`. -/
theorem pushSingleFreshNode_preservesWF {Op : Type} (g : SSAGraph Op)
    (name : String) (op : Op) (inputs : Array ValueId) (vid : ValueId) (ty : TensorType)
    (hwf : WellFormed g)
    (hFresh : g.nextValueId ≤ vid)
    (hInDef : ∀ v ∈ inputs.toList, v ∈ g.allDefinedIds)
    (hPos : ∀ d ∈ ty.shape.toList, d > 0) :
    WellFormed { g with nodes := g.nodes.push { name := name, op := op, inputs := inputs, outputs := #[(vid, ty)] } } :=
  pushNode_preservesWF g _ hwf (List.pairwise_singleton _ vid)
    (fun _ hv => (List.mem_singleton.mp hv) ▸ fresh_id_not_mem_allDefinedIds g vid hFresh)
    hInDef (fun _ hx => List.mem_singleton.mp hx ▸ hPos)

/-- Exact `nextValueId` recurrence when appending a single-output node:
    `(g.pushSingleNode vid).nextValueId = max g.nextValueId (vid + 1)`. -/
theorem pushSingleNode_nextValueId {Op : Type} (g : SSAGraph Op)
    (name : String) (op : Op) (inputs : Array ValueId) (vid : ValueId) (ty : TensorType) :
    ({ g with nodes := g.nodes.push { name := name, op := op, inputs := inputs, outputs := #[(vid, ty)] } } : SSAGraph Op).nextValueId =
    max g.nextValueId (vid + 1) := by
  unfold SSAGraph.nextValueId; dsimp only
  rw [← Array.foldl_toList, Array.toList_push, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Array.foldl_toList]
  rfl

/-- Appending a single-output node makes its output ID available in `allDefinedIds` and
    preserves all previously defined IDs. -/
theorem pushSingleNode_mem_defined {Op : Type} (g : SSAGraph Op)
    (name : String) (op : Op) (inputs : Array ValueId) (vid : ValueId) (ty : TensorType) :
    vid ∈ ({ g with nodes := g.nodes.push { name := name, op := op, inputs := inputs, outputs := #[(vid, ty)] } } : SSAGraph Op).allDefinedIds ∧
    (∀ v ∈ g.allDefinedIds, v ∈ ({ g with nodes := g.nodes.push { name := name, op := op, inputs := inputs, outputs := #[(vid, ty)] } } : SSAGraph Op).allDefinedIds) := by
  have hDefEq : ({ g with nodes := g.nodes.push { name := name, op := op, inputs := inputs, outputs := #[(vid, ty)] } } : SSAGraph Op).allDefinedIds =
      g.allDefinedIds ++ [vid] := by
    unfold SSAGraph.allDefinedIds SSAGraph.inputIds
    rw [Array.toList_push, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc]; rfl
  rw [hDefEq]
  exact ⟨List.mem_append_right _ List.mem_cons_self, fun v hv => List.mem_append_left _ hv⟩

/-- Updating `g.outputs` to any list of already-defined `ValueId`s preserves `WellFormed`
    (models alias redirection at the end of `decomposeGraph`). -/
theorem redirectOutputs_preservesWF {Op : Type} (g : SSAGraph Op) (newOuts : Array ValueId)
    (hwf : WellFormed g) (hValid : ∀ v ∈ newOuts.toList, v ∈ g.allDefinedIds) :
    WellFormed { g with outputs := newOuts } :=
  ⟨hwf.inputsDense, hwf.inputsPositive, hwf.uniqueIds, hwf.defBeforeUse, hwf.nodeOutputsPositive, hValid⟩

/-- If every alias pair `(oldId, newId)` maps into a closed set `S` of defined IDs, then
    `lookupAliasAux aliases fuel v` stays inside `S` for any `v ∈ S`. -/
theorem lookupAliasAux_closed (aliases : Array (ValueId × ValueId)) (S : ValueId → Prop)
    (hAlias : ∀ p ∈ aliases.toList, S p.2) :
    ∀ fuel v, S v → S (lookupAliasAux aliases fuel v) := by
  intro fuel
  induction fuel with
  | zero => exact fun _ hv => hv
  | succ _ ih =>
    intro v hv; unfold lookupAliasAux
    cases hfind : aliases.find? (fun p => p.1 == v) with
    | none => exact hv
    | some p =>
      dsimp only
      cases hEq : (p.2 == v)
      · exact ih p.2 (hAlias p (Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some hfind)))
      · exact hv

/-- `lookupAlias` maps any defined `ValueId` into the closed set `S` whenever all recorded
    alias targets lie in `S` (preventing dangling SSA references after identity elision). -/
theorem lookupAlias_closed (aliases : Array (ValueId × ValueId)) (S : ValueId → Prop)
    (hAlias : ∀ p ∈ aliases.toList, S p.2) (v : ValueId) (hv : S v) :
    S (lookupAlias aliases v) :=
  lookupAliasAux_closed aliases S hAlias 256 v hv

/-- `decomposeGraph` always preserves `target`, `inputs`, and output arity (`outputs.size`). -/
theorem decomposeGraph_preserves_signature (g : SSAGraph HighOp) (allowViewOps : Bool)
    (g' : SSAGraph CoreOp) (elided : Nat)
    (hok : decomposeGraph g allowViewOps = .ok (g', elided)) :
    g'.target = g.target ∧ g'.inputs = g.inputs ∧ g'.outputs.size = g.outputs.size := by
  unfold decomposeGraph at hok
  obtain ⟨_, _, hok⟩ := except_bind_ok hok
  rcases Prod.mk.inj (except_pure_ok hok) with ⟨rfl, _⟩
  exact ⟨rfl, rfl, Array.size_map⟩


end Vane.Proofs.BackendPass
