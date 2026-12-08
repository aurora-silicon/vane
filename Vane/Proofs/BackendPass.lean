module

public import Vane.IR.Validate
public import Vane.IR.Semantics
public import Vane.IR.Passes.Decompose
public import Vane.Backend.ChannelSplit
public import Vane.Backend.Cascade
import all Vane.View
import all Vane.Backend.ChannelSplit
import all Vane.Backend.Cascade
import Vane.Proofs.ProofHelpers
import Vane.Proofs.StripHelpers

public section

namespace Vane.Proofs.BackendPass

open Vane.Binary
open Vane.TaskStream
open Vane.Tiling
open Vane.View
open Vane.IR
open Vane.Ane
open Vane.Backend.ChannelSplit
open Vane.Backend.Cascade
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- Local Private Arithmetic, Collection & Monadic Peeling Helpers
-- ============================================================================

private theorem eq_of_le_of_sub_eq_zero {a b : Nat} (hle : a ≤ b) (h : 0 = b - a) : a = b :=
  Nat.le_antisymm hle (Nat.le_of_sub_eq_zero h.symm)
private theorem ge_of_not_lt_bool {a b : Nat} (h : decide (a < b) = false) : b ≤ a :=
  Nat.le_of_not_lt (decide_eq_false_iff_not.mp h)
private theorem ite_bool_eq_true {α : Type} {a b r : α} (h : (if true = true then a else b) = r) : a = r := h
private theorem ite_bool_eq_false {α : Type} {a b r : α} (h : (if false = true then a else b) = r) : b = r := h
private theorem have_elim {α β : Type} {a : α} {f : α → β} {r : β} (h : (have x := a; f x) = r) : f a = r := h

private theorem getType_ok {inputs : Array (ValueId × String × TensorType)}
    {nodes : Array (IRNode CoreOp)} {v : ValueId} {ctx : String} {ty : TensorType}
    (h : (match lookupTypeInCore inputs nodes v with
          | some ty => (pure ty : Except String TensorType)
          | _ => throw s!"{ctx}: unknown SSA value %{v}") = .ok ty) :
    lookupTypeInCore inputs nodes v = some ty := by
  cases hL : lookupTypeInCore inputs nodes v <;> rw [hL] at h
  · cases h
  · rw [except_pure_ok h]

private theorem forall_mem_array_set! {α : Type} [Inhabited α] {P : α → Prop}
    (arr : Array α) (idx : Nat) (val : α) (hArr : ∀ x ∈ arr.toList, P x) (hVal : P val) :
    ∀ x ∈ (arr.set! idx val).toList, P x := by
  intro x hx; rw [Array.set!_eq_setIfInBounds, Array.setIfInBounds] at hx; split at hx
  · rw [Array.toList_set] at hx; obtain ⟨j, _, rfl⟩ := List.mem_iff_getElem.mp hx
    by_cases hji : j = idx
    · subst hji; simpa using hVal
    · rw [List.getElem_set_ne (Ne.symm hji)]; exact hArr _ (List.getElem_mem _)
  · exact hArr x hx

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
    rw [hNodesList, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc]
  refine ⟨hwf.inputsDense, hwf.inputsPositive, ?_, ?_, ?_,
          fun v hv => hDefEq ▸ List.mem_append_left _ (hwf.outputsValid v hv)⟩
  · rw [hDefEq, List.nodup_append]
    exact ⟨hwf.uniqueIds, hOutNodup, fun a ha b hb hab => hOutFresh b hb (hab ▸ ha)⟩
  · intro i hi v hv
    by_cases hlt : i < g.nodes.size
    · rw [show g'.nodes[i] = g.nodes[i] from Array.getElem_push_lt hlt] at hv
      unfold SSAGraph.allDefinedIdsBefore
      rw [hNodesList, List.take_append_of_le_length (Array.length_toList.symm ▸ Nat.le_of_lt hlt)]
      exact hwf.defBeforeUse i hlt v hv
    · have hiEq : i = g.nodes.size := Nat.eq_of_le_of_lt_succ (Nat.le_of_not_lt hlt) (Array.size_push nd ▸ hi)
      subst hiEq
      rw [show g'.nodes[g.nodes.size] = nd from Array.getElem_push_eq] at hv
      unfold SSAGraph.allDefinedIdsBefore
      rw [hNodesList, List.take_left' Array.length_toList]
      exact hInDef v hv
  · intro i hi o ho d hd
    by_cases hlt : i < g.nodes.size
    · rw [show g'.nodes[i] = g.nodes[i] from Array.getElem_push_lt hlt] at ho
      exact hwf.nodeOutputsPositive i hlt o ho d hd
    · have hiEq : i = g.nodes.size := Nat.eq_of_le_of_lt_succ (Nat.le_of_not_lt hlt) (Array.size_push nd ▸ hi)
      subst hiEq
      rw [show g'.nodes[g.nodes.size] = nd from Array.getElem_push_eq] at ho
      exact hOutPos o ho d hd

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
    simp [Array.toList_push, List.flatMap_append, IRNode.outputIds, List.append_assoc]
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
      dsimp only; split
      · exact hv
      · exact ih p.2 (hAlias p (Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some hfind)))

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

-- ============================================================================
-- 1A-full. End-to-End `decomposeGraph` SSA `WellFormed` Preservation (All 8 HighOps)
-- ============================================================================

private abbrev decompGraph (g : SSAGraph HighOp) (nodes : Array (IRNode CoreOp)) : SSAGraph CoreOp :=
  { target := g.target, inputs := g.inputs, nodes := nodes, outputs := #[] }

private structure DecompStepInv
    (g : SSAGraph HighOp) (k : Nat) (usedOrig : List ValueId)
    (nodes : Array (IRNode CoreOp)) (aliases : Array (ValueId × ValueId)) (nextId : Nat) : Prop where
  nextGe : g.nextValueId ≤ nextId
  wf : WellFormed (decompGraph g nodes)
  defBound : ∀ v ∈ (decompGraph g nodes).allDefinedIds,
    v ∈ g.allDefinedIdsBefore k ∨ v ∈ usedOrig ∨ (g.nextValueId ≤ v ∧ v < nextId)
  aliasTargetDef : ∀ p ∈ aliases.toList, p.2 ∈ (decompGraph g nodes).allDefinedIds
  aliasKeyPrior : ∀ p ∈ aliases.toList, p.1 ∈ g.allDefinedIdsBefore k ∧ p.1 ∉ (decompGraph g nodes).allDefinedIds
  priorCovered : ∀ v ∈ g.allDefinedIdsBefore k, lookupAlias aliases v ∈ (decompGraph g nodes).allDefinedIds

private theorem array_toList_of_size_one {α : Type} {a : Array α} (h : a.size = 1) :
    a.toList = [a[0]'(h ▸ Nat.zero_lt_one)] :=
  congrArg Array.toList (array_eq_singleton_of_size_one h (Array.getElem?_eq_getElem (h ▸ Nat.zero_lt_one)))

private theorem mem_allDefinedIds_of_before {Op : Type} {g : SSAGraph Op} {k : Nat} {v : ValueId}
    (h : v ∈ g.allDefinedIdsBefore k) : v ∈ g.allDefinedIds := by
  unfold SSAGraph.allDefinedIdsBefore at h; unfold SSAGraph.allDefinedIds
  rcases List.mem_append.mp h with hIn | hNd
  · exact List.mem_append_left _ hIn
  · obtain ⟨x, hx, hv⟩ := List.mem_flatMap.mp hNd
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨x, List.mem_of_mem_take hx, hv⟩)

private theorem allDefinedIdsBefore_succ {Op : Type} {g : SSAGraph Op} {k : Nat} (hk : k < g.nodes.size) :
    g.allDefinedIdsBefore (k + 1) = g.allDefinedIdsBefore k ++ g.nodes[k].outputIds := by
  unfold SSAGraph.allDefinedIdsBefore
  have hTake : g.nodes.toList.take (k + 1) = g.nodes.toList.take k ++ [g.nodes[k]] := by
    rw [List.take_succ_eq_append_getElem (Array.length_toList.symm ▸ hk)]; rfl
  rw [hTake, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

private theorem decompGraph_allDefinedIds_push (g : SSAGraph HighOp)
    (nodes : Array (IRNode CoreOp)) (nd : IRNode CoreOp) :
    (decompGraph g (nodes.push nd)).allDefinedIds = (decompGraph g nodes).allDefinedIds ++ nd.outputIds := by
  unfold SSAGraph.allDefinedIds SSAGraph.inputIds
  simp only [Array.toList_push, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc]

private theorem lookupTypeInCore_pos (g : SSAGraph HighOp) (nodes : Array (IRNode CoreOp))
    (hwf : WellFormed (decompGraph g nodes)) (v : ValueId) (ty : TensorType)
    (hFind : lookupTypeInCore g.inputs nodes v = some ty) :
    ∀ d ∈ ty.shape.toList, d > 0 := by
  unfold lookupTypeInCore at hFind
  cases hIn : g.inputs.find? (fun e => e.1 == v) with
  | some e =>
    rw [hIn] at hFind; cases Option.some.inj hFind
    obtain ⟨idx, hIdx, hEq⟩ := List.mem_iff_getElem.mp (Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some hIn))
    have hPos := hwf.inputsPositive idx (Array.length_toList ▸ hIdx)
    simpa [decompGraph, ← Array.getElem_toList, hEq] using hPos
  | none =>
    rw [hIn] at hFind; dsimp only at hFind
    obtain ⟨_, nd, _, hEqList, hNd, _⟩ := List.findSome?_eq_some_iff.mp (Array.findSome?_toList ▸ hFind)
    obtain ⟨idx, hIdx, hNdEq⟩ := List.mem_iff_getElem.mp (show nd ∈ nodes.toList by rw [hEqList]; simp)
    cases hOut : nd.outputs.find? (fun o => o.1 == v) with
    | none => rw [hOut] at hNd; cases hNd
    | some o =>
      rw [hOut] at hNd; cases Option.some.inj hNd
      have hNdAt : (decompGraph g nodes).nodes[idx]'(Array.length_toList ▸ hIdx) = nd := hNdEq
      exact hwf.nodeOutputsPositive idx (Array.length_toList ▸ hIdx) o (hNdAt ▸ Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some hOut))

private theorem softmaxRedShape_pos (sh redAxes : Array Nat) (hPos : ∀ d ∈ sh.toList, d > 0) :
    ∀ d ∈ (softmaxRedShape sh redAxes).toList, d > 0 := by
  unfold softmaxRedShape; rw [← Array.foldl_toList]
  suffices ∀ (axs : List Nat) (cur : Array Nat), (∀ d ∈ cur.toList, d > 0) →
      ∀ d ∈ (axs.foldl (fun s a => if a < s.size then s.set! a 1 else s) cur).toList, d > 0 from
    this redAxes.toList sh hPos
  intro axs; induction axs with
  | nil => exact fun _ h => h
  | cons a _ ih =>
    intro cur hCur; simp only [List.foldl_cons]; apply ih
    split
    · exact forall_mem_array_set! cur a 1 hCur Nat.zero_lt_one
    · exact hCur

private theorem array_getElem!_pos_of_all_pos (arr : Array Nat) (idx : Nat)
    (hArr : ∀ d ∈ arr.toList, d > 0) (hlt : idx < arr.size) : arr[idx]! > 0 :=
  getElem!_pos arr idx hlt ▸ hArr arr[idx] (Array.getElem_mem_toList hlt)

private theorem resolveLayerNormConfig_pos (shape : Array Nat) (axis : Int) (ctx : String)
    (hPos : ∀ d ∈ shape.toList, d > 0) {redAxes redShape : Array Nat} {normAxis normDim : Nat}
    (hCfg : resolveLayerNormConfig shape axis ctx = .ok (redAxes, redShape, normAxis, normDim)) :
    (∀ d ∈ redShape.toList, d > 0) ∧ normDim > 0 := by
  have hUnpack : ∀ {a1 a2 : Array Nat} {n1 n2 : Nat},
      (pure (a1, a2, n1, n2) : Except String _) = .ok (redAxes, redShape, normAxis, normDim) →
      redShape = a2 ∧ normDim = n2 := fun h =>
    have h2 := Prod.mk.inj (Prod.mk.inj (except_pure_ok h)).2
    ⟨h2.1.symm, (Prod.mk.inj h2.2).2.symm⟩
  have hAt := array_getElem!_pos_of_all_pos shape (hArr := hPos)
  unfold resolveLayerNormConfig at hCfg; dsimp only at hCfg
  generalize (if axis < 0 then axis + ↑shape.size else axis) = ax at hCfg
  split at hCfg
  · rename_i h3; have hSz : shape.size = 3 := beq_iff_eq.mp h3
    split at hCfg
    · obtain ⟨rfl, rfl⟩ := hUnpack hCfg
      exact ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
                exact ⟨hAt 0 (hSz ▸ Nat.zero_lt_succ 2), hAt 1 (hSz ▸ Nat.succ_lt_succ (Nat.zero_lt_succ 1)), Nat.zero_lt_one⟩,
             hAt 2 (hSz ▸ Nat.lt_succ_self 2)⟩
    · cases hCfg
  · split at hCfg
    · rename_i h2; split at hCfg
      · obtain ⟨rfl, rfl⟩ := hUnpack hCfg
        exact ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
                  exact ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩,
               hAt 1 ((beq_iff_eq.mp h2) ▸ Nat.lt_succ_self 1)⟩
      · cases hCfg
    · split at hCfg
      · rename_i h4; have hSz : shape.size = 4 := beq_iff_eq.mp h4
        have h1 : 1 < shape.size := hSz ▸ Nat.succ_lt_succ (Nat.zero_lt_succ 2)
        split at hCfg
        · obtain ⟨rfl, rfl⟩ := hUnpack (except_ite_throw_ok hCfg).2
          exact ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
                    exact ⟨Nat.zero_lt_one, Nat.zero_lt_one, Nat.zero_lt_one, Nat.zero_lt_one⟩, hAt 1 h1⟩
        · obtain ⟨rfl, rfl⟩ := hUnpack hCfg
          exact ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
                    exact ⟨Nat.zero_lt_one, hAt 1 h1,
                      hAt 2 (hSz ▸ Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))), Nat.zero_lt_one⟩,
                 hAt 3 (hSz ▸ Nat.lt_succ_self 3)⟩
        · cases hCfg
      · cases hCfg

private theorem resolveRmsNormAxis_lt (rank : Nat) (axis : Int) (ctx : String) {axNat : Nat}
    (hAx : resolveRmsNormAxis rank axis ctx = .ok axNat) : axNat < rank := by
  unfold resolveRmsNormAxis at hAx
  generalize (if axis < 0 then axis + ↑rank else axis) = ax at hAx
  obtain ⟨hOk, hPure⟩ := except_ite_throw_ok hAx
  obtain ⟨hNeg, hGe⟩ := Bool.or_eq_false_iff.mp hOk
  rw [← except_pure_ok hPure]
  exact (Int.toNat_lt (Int.not_lt.mp (decide_eq_false_iff_not.mp hNeg))).mpr
    (Int.not_le.mp (decide_eq_false_iff_not.mp hGe))

private theorem stepInv_pushNode
    {g : SSAGraph HighOp} {k : Nat} {usedOrig usedOrig' : List ValueId}
    {nodes : Array (IRNode CoreOp)} {aliases : Array (ValueId × ValueId)} {nextId nextId' : Nat}
    (hInv : DecompStepInv g k usedOrig nodes aliases nextId)
    (hNextLe : nextId ≤ nextId') (hUsedSub : ∀ v ∈ usedOrig, v ∈ usedOrig')
    (nd' : IRNode CoreOp) (hOutNodup : nd'.outputIds.Nodup)
    (hOutFresh : ∀ v ∈ nd'.outputIds, v ∉ (decompGraph g nodes).allDefinedIds)
    (hInDef : ∀ v ∈ nd'.inputs.toList, v ∈ (decompGraph g nodes).allDefinedIds)
    (hOutPos : ∀ o ∈ nd'.outputs.toList, ∀ d ∈ o.2.shape.toList, d > 0)
    (hNewBound : ∀ v ∈ nd'.outputIds, v ∈ g.allDefinedIdsBefore k ∨ v ∈ usedOrig' ∨ (g.nextValueId ≤ v ∧ v < nextId'))
    (hNewNotPrior : ∀ v ∈ nd'.outputIds, v ∉ g.allDefinedIdsBefore k) :
    DecompStepInv g k usedOrig' (nodes.push nd') aliases nextId' ∧
    (∀ o ∈ nd'.outputs.toList, o.1 ∈ (decompGraph g (nodes.push nd')).allDefinedIds) ∧
    (∀ v ∈ (decompGraph g nodes).allDefinedIds, v ∈ (decompGraph g (nodes.push nd')).allDefinedIds) := by
  have hWf' := pushNode_preservesWF (decompGraph g nodes) nd' hInv.wf hOutNodup hOutFresh hInDef hOutPos
  have hDefEq := decompGraph_allDefinedIds_push g nodes nd'
  have hMono : ∀ v ∈ (decompGraph g nodes).allDefinedIds, v ∈ (decompGraph g (nodes.push nd')).allDefinedIds :=
    fun v hv => hDefEq ▸ List.mem_append_left _ hv
  refine ⟨⟨Nat.le_trans hInv.nextGe hNextLe, hWf', ?_, fun p hp => hMono _ (hInv.aliasTargetDef p hp), ?_,
           fun v hv => hMono _ (hInv.priorCovered v hv)⟩,
          fun o ho => hDefEq ▸ List.mem_append_right _ (List.mem_map.mpr ⟨o, ho, rfl⟩), hMono⟩
  · intro v hv
    rcases List.mem_append.mp (hDefEq ▸ hv) with hOld | hNew
    · rcases hInv.defBound v hOld with h1 | h2 | ⟨h3, h4⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl (hUsedSub v h2))
      · exact Or.inr (Or.inr ⟨h3, Nat.lt_of_lt_of_le h4 hNextLe⟩)
    · exact hNewBound v hNew
  · intro p hp
    obtain ⟨hPr, hNot⟩ := hInv.aliasKeyPrior p hp
    exact ⟨hPr, fun hMem => (List.mem_append.mp (hDefEq ▸ hMem)).elim hNot (fun hNew => hNewNotPrior p.1 hNew hPr)⟩

private theorem stepInv_pushFresh
    {g : SSAGraph HighOp} {k : Nat} {usedOrig : List ValueId}
    {nodes : Array (IRNode CoreOp)} {aliases : Array (ValueId × ValueId)} {nextId : Nat}
    (hInv : DecompStepInv g k usedOrig nodes aliases nextId)
    (hUsedOrig : ∀ v ∈ usedOrig, v < g.nextValueId)
    (name : String) (op : CoreOp) (inputs : Array ValueId) (ty : TensorType)
    (hInDef : ∀ v ∈ inputs.toList, v ∈ (decompGraph g nodes).allDefinedIds)
    (hPos : ∀ d ∈ ty.shape.toList, d > 0) :
    let nd' : IRNode CoreOp := { name := name, op := op, inputs := inputs, outputs := #[(nextId, ty)] }
    DecompStepInv g k usedOrig (nodes.push nd') aliases (nextId + 1) ∧
    nextId ∈ (decompGraph g (nodes.push nd')).allDefinedIds ∧
    (∀ v ∈ (decompGraph g nodes).allDefinedIds, v ∈ (decompGraph g (nodes.push nd')).allDefinedIds) := by
  intro nd'
  have hNotPrior : nextId ∉ g.allDefinedIdsBefore k := fun h =>
    Nat.not_lt_of_ge hInv.nextGe (nextValueId_gt_allDefinedIds g nextId (mem_allDefinedIds_of_before h))
  have hFresh : nextId ∉ (decompGraph g nodes).allDefinedIds := fun hmem =>
    match hInv.defBound nextId hmem with
    | .inl h1 => hNotPrior h1
    | .inr (.inl h2) => Nat.not_lt_of_ge hInv.nextGe (hUsedOrig nextId h2)
    | .inr (.inr ⟨_, h3⟩) => Nat.lt_irrefl nextId h3
  have hP := stepInv_pushNode hInv (Nat.le_succ _) (fun _ h => h) nd' (List.pairwise_singleton _ nextId)
    (fun _ hv => (List.mem_singleton.mp hv) ▸ hFresh) hInDef (fun _ hx => List.mem_singleton.mp hx ▸ hPos)
    (fun _ hv => (List.mem_singleton.mp hv) ▸ Or.inr (Or.inr ⟨hInv.nextGe, Nat.lt_succ_self _⟩))
    (fun _ hv => (List.mem_singleton.mp hv) ▸ hNotPrior)
  exact ⟨hP.1, hP.2.1 (nextId, ty) List.mem_cons_self, hP.2.2⟩

private theorem stepInv_pushOrig
    {g : SSAGraph HighOp} {k : Nat} {usedOrig : List ValueId}
    {nodes : Array (IRNode CoreOp)} {aliases : Array (ValueId × ValueId)} {nextId : Nat}
    (hInv : DecompStepInv g k usedOrig nodes aliases nextId)
    (name : String) (op : CoreOp) (inputs : Array ValueId) (outs : Array (ValueId × TensorType))
    (hInDef : ∀ v ∈ inputs.toList, v ∈ (decompGraph g nodes).allDefinedIds)
    (hOutNodup : (outs.toList.map Prod.fst).Nodup)
    (hOutLt : ∀ o ∈ outs.toList, o.1 < g.nextValueId)
    (hOutNotPrior : ∀ o ∈ outs.toList, o.1 ∉ g.allDefinedIdsBefore k)
    (hOutNotUsed : ∀ o ∈ outs.toList, o.1 ∉ usedOrig)
    (hOutPos : ∀ o ∈ outs.toList, ∀ d ∈ o.2.shape.toList, d > 0) :
    let nd' : IRNode CoreOp := { name := name, op := op, inputs := inputs, outputs := outs }
    DecompStepInv g k (usedOrig ++ outs.toList.map Prod.fst) (nodes.push nd') aliases nextId ∧
    (∀ o ∈ outs.toList, o.1 ∈ (decompGraph g (nodes.push nd')).allDefinedIds) ∧
    (∀ v ∈ (decompGraph g nodes).allDefinedIds, v ∈ (decompGraph g (nodes.push nd')).allDefinedIds) := by
  intro nd'
  refine stepInv_pushNode hInv (Nat.le_refl _) (fun _ h => List.mem_append_left _ h) nd' hOutNodup
    (fun v hv hmem => by
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hv
      rcases hInv.defBound o.1 hmem with h1 | h2 | ⟨h3, _⟩
      · exact hOutNotPrior o ho h1
      · exact hOutNotUsed o ho h2
      · exact Nat.not_lt_of_ge h3 (hOutLt o ho))
    hInDef hOutPos (fun _ hv => Or.inr (Or.inl (List.mem_append_right _ hv)))
    (fun v hv => let ⟨o, ho, hEq⟩ := List.mem_map.mp hv; hEq ▸ hOutNotPrior o ho)

private theorem stepInv_pushSingleOrig
    {g : SSAGraph HighOp} {k : Nat} {usedOrig : List ValueId}
    {nodes0 nodes : Array (IRNode CoreOp)} {aliases : Array (ValueId × ValueId)} {nextId : Nat}
    (hInv : DecompStepInv g k usedOrig nodes aliases nextId)
    (hLift : ∀ v ∈ (decompGraph g nodes0).allDefinedIds, v ∈ (decompGraph g nodes).allDefinedIds)
    (name : String) (op : CoreOp) (inputs : Array ValueId) (yOut : ValueId × TensorType)
    (hInDef : ∀ v ∈ inputs.toList, v ∈ (decompGraph g nodes).allDefinedIds)
    (hyLt : yOut.1 < g.nextValueId) (hyNotPrior : yOut.1 ∉ g.allDefinedIdsBefore k)
    (hyNotUsed : yOut.1 ∉ usedOrig) (hyPos : ∀ d ∈ yOut.2.shape.toList, d > 0) :
    let nd' : IRNode CoreOp := { name := name, op := op, inputs := inputs, outputs := #[yOut] }
    DecompStepInv g k (usedOrig ++ [yOut.1]) (nodes.push nd') aliases nextId ∧
    yOut.1 ∈ (decompGraph g (nodes.push nd')).allDefinedIds ∧
    (∀ v ∈ (decompGraph g nodes0).allDefinedIds, v ∈ (decompGraph g (nodes.push nd')).allDefinedIds) := by
  have hP := stepInv_pushOrig hInv name op inputs #[yOut] hInDef (List.pairwise_singleton _ yOut.1)
    (fun _ hx => List.mem_singleton.mp hx ▸ hyLt) (fun _ hx => List.mem_singleton.mp hx ▸ hyNotPrior)
    (fun _ hx => List.mem_singleton.mp hx ▸ hyNotUsed) (fun _ hx => List.mem_singleton.mp hx ▸ hyPos)
  exact ⟨hP.1, hP.2.1 yOut List.mem_cons_self, fun v hv => hP.2.2 v (hLift v hv)⟩

private theorem lookupAlias_of_not_key (aliases : Array (ValueId × ValueId)) (v : ValueId)
    (hNotKey : ∀ p ∈ aliases.toList, p.1 ≠ v) : lookupAlias aliases v = v := by
  unfold lookupAlias lookupAliasAux
  rw [Array.find?_eq_none.mpr fun p hp => by simp [hNotKey p (Array.mem_toList_iff.mpr hp)]]

private theorem lookupAlias_push_fresh
    (aliases : Array (ValueId × ValueId)) (outId xId : ValueId)
    (hOutNotKey : ∀ p ∈ aliases.toList, p.1 ≠ outId)
    (hXNotKey : ∀ p ∈ aliases.toList, p.1 ≠ xId) (hNe : outId ≠ xId) :
    lookupAlias (aliases.push (outId, xId)) outId = xId ∧
    ∀ v, v ≠ outId → (∀ p ∈ aliases.toList, p.2 ≠ outId) →
      lookupAlias (aliases.push (outId, xId)) v = lookupAlias aliases v := by
  have hFindOut : (aliases.push (outId, xId)).find? (fun p => p.1 == outId) = some (outId, xId) := by
    rw [← Array.find?_toList, Array.toList_push, List.find?_append,
        List.find?_eq_none.mpr fun p hp => by simp [hOutNotKey p hp]]; simp
  have hFindX : (aliases.push (outId, xId)).find? (fun p => p.1 == xId) = none :=
    Array.find?_eq_none.mpr fun p hp =>
      (List.mem_append.mp (Array.toList_push ▸ Array.mem_toList_iff.mpr hp)).elim
        (fun h => by simp [hXNotKey p h])
        (fun h => by simp [List.mem_singleton.mp h, hNe])
  refine ⟨by unfold lookupAlias lookupAliasAux; rw [hFindOut]
             simp only [beq_eq_false_iff_ne.mpr (Ne.symm hNe), Bool.false_eq_true, ↓reduceIte]
             unfold lookupAliasAux; rw [hFindX],
          fun v hVne hTgtNe => ?_⟩
  suffices ∀ fuel u, u ≠ outId →
      lookupAliasAux (aliases.push (outId, xId)) fuel u = lookupAliasAux aliases fuel u from this 256 v hVne
  intro fuel; induction fuel with
  | zero => exact fun _ _ => rfl
  | succ _ ih =>
    intro u hUne; unfold lookupAliasAux
    have hFindEq : (aliases.push (outId, xId)).find? (fun p => p.1 == u) = aliases.find? (fun p => p.1 == u) := by
      rw [← Array.find?_toList, ← Array.find?_toList, Array.toList_push, List.find?_append]
      cases aliases.toList.find? (fun p => p.1 == u) <;> simp [Ne.symm hUne]
    rw [hFindEq]
    cases hF : aliases.find? (fun p => p.1 == u) with
    | none => rfl
    | some p =>
      dsimp only; split
      · rfl
      · exact ih p.2 (hTgtNe p (Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some hF)))

private theorem stepInv_finish
    {g : SSAGraph HighOp} {k : Nat} (hk : k < g.nodes.size)
    {usedOrig : List ValueId} {nodes : Array (IRNode CoreOp)}
    {aliases : Array (ValueId × ValueId)} {nextId : Nat}
    (hInv : DecompStepInv g k usedOrig nodes aliases nextId)
    (hUsedSub : ∀ v ∈ usedOrig, v ∈ g.nodes[k].outputIds)
    (hNewCov : ∀ v ∈ g.nodes[k].outputIds, lookupAlias aliases v ∈ (decompGraph g nodes).allDefinedIds) :
    DecompStepInv g (k + 1) [] nodes aliases nextId := by
  have hBefSucc := allDefinedIdsBefore_succ hk
  refine ⟨hInv.nextGe, hInv.wf, ?_, hInv.aliasTargetDef, ?_, ?_⟩
  · intro v hv
    rcases hInv.defBound v hv with h1 | h2 | h3
    · exact Or.inl (hBefSucc ▸ List.mem_append_left _ h1)
    · exact Or.inl (hBefSucc ▸ List.mem_append_right _ (hUsedSub v h2))
    · exact Or.inr (Or.inr h3)
  · exact fun p hp => ⟨hBefSucc ▸ List.mem_append_left _ (hInv.aliasKeyPrior p hp).1, (hInv.aliasKeyPrior p hp).2⟩
  · exact fun v hv => (List.mem_append.mp (hBefSucc ▸ hv)).elim (hInv.priorCovered v) (hNewCov v)

private theorem wellFormed_node_outputs_fresh
    {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g) {k : Nat} (hk : k < g.nodes.size) :
    g.nodes[k].outputIds.Nodup ∧
    (∀ o ∈ g.nodes[k].outputs.toList, o.1 < g.nextValueId) ∧
    (∀ o ∈ g.nodes[k].outputs.toList, o.1 ∉ g.allDefinedIdsBefore k) := by
  have hSplit : g.nodes.toList = g.nodes.toList.take k ++ [g.nodes[k]] ++ g.nodes.toList.drop (k + 1) :=
    list_split_at (Array.length_toList.symm ▸ hk)
  have hDefSplit : g.allDefinedIds =
      g.allDefinedIdsBefore k ++ (g.nodes[k].outputIds ++ (g.nodes.toList.drop (k + 1)).flatMap IRNode.outputIds) := by
    unfold SSAGraph.allDefinedIds SSAGraph.allDefinedIdsBefore
    conv => lhs; rw [hSplit]
    rw [List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc, List.append_assoc]
  have hNd := hwf.uniqueIds; rw [hDefSplit, List.nodup_append] at hNd
  exact ⟨(List.nodup_append.mp hNd.2.1).1,
    fun o ho => nextValueId_gt_allDefinedIds g o.1 <|
      hDefSplit ▸ List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨o, ho, rfl⟩)),
    fun o ho hmem => hNd.2.2 o.1 hmem o.1 (List.mem_append_left _ (List.mem_map.mpr ⟨o, ho, rfl⟩)) rfl⟩

private theorem wellFormed_node_output_ne
    {Op : Type} {nd : IRNode Op} {i j : Nat}
    (hNd : nd.outputIds.Nodup) (hi : i < nd.outputs.size)
    (hj : j < nd.outputs.size) (hne : i ≠ j) :
    nd.outputs[i].1 ≠ nd.outputs[j].1 := fun hEq =>
  hne (list_nodup_getElem_inj hNd
    (by rw [IRNode.outputIds, List.length_map, Array.length_toList]; exact hi)
    (by rw [IRNode.outputIds, List.length_map, Array.length_toList]; exact hj)
    (by simpa [IRNode.outputIds] using hEq))

private theorem stepInv_finish_by_idx
    {g : SSAGraph HighOp} {k : Nat} (hk : k < g.nodes.size) (hwf : WellFormed g)
    {usedOrig : List ValueId} {nodes : Array (IRNode CoreOp)}
    {aliases : Array (ValueId × ValueId)} {nextId : Nat}
    (hInv : DecompStepInv g k usedOrig nodes aliases nextId)
    (hUsedSub : ∀ v ∈ usedOrig, v ∈ g.nodes[k].outputIds)
    (hCovIdx : ∀ idx (h : idx < g.nodes[k].outputs.size),
      g.nodes[k].outputs[idx].1 ∈ (decompGraph g nodes).allDefinedIds) :
    DecompStepInv g (k + 1) [] nodes aliases nextId := by
  obtain ⟨_, _, hOutNotPrior⟩ := wellFormed_node_outputs_fresh hwf hk
  refine stepInv_finish hk hInv hUsedSub fun v hv => ?_
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hv
  rw [lookupAlias_of_not_key aliases o.1 fun p hp hEq => hOutNotPrior o ho (hEq ▸ (hInv.aliasKeyPrior p hp).1)]
  obtain ⟨idx, hIdx, hEqO⟩ := List.mem_iff_getElem.mp ho
  exact hEqO ▸ hCovIdx idx (Array.length_toList ▸ hIdx)

private theorem stepInv_pushOrigAll_finish
    {g : SSAGraph HighOp} {k : Nat} (hk : k < g.nodes.size) (hwf : WellFormed g)
    {nodes : Array (IRNode CoreOp)} {aliases : Array (ValueId × ValueId)} {nextId : Nat}
    (hInv : DecompStepInv g k [] nodes aliases nextId)
    (op : CoreOp) (inputs : Array ValueId)
    (hInDef : ∀ v ∈ inputs.toList, v ∈ (decompGraph g nodes).allDefinedIds) :
    DecompStepInv g (k + 1) []
      (nodes.push { name := g.nodes[k].name, op := op, inputs := inputs, outputs := g.nodes[k].outputs })
      aliases nextId := by
  obtain ⟨hOutNd, hOutLt, hOutNotPrior⟩ := wellFormed_node_outputs_fresh hwf hk
  have hP := stepInv_pushOrig hInv g.nodes[k].name op inputs g.nodes[k].outputs
    hInDef hOutNd hOutLt hOutNotPrior (fun _ _ h => nomatch h) (hwf.nodeOutputsPositive k hk)
  exact stepInv_finish_by_idx hk hwf hP.1 (fun _ hv => hv)
    fun idx hIdx => hP.2.1 _ (Array.getElem_mem_toList hIdx)

private theorem stepInv_pushSingleOut_finish
    {g : SSAGraph HighOp} {k : Nat} (hk : k < g.nodes.size) (hwf : WellFormed g)
    {nodes : Array (IRNode CoreOp)} {aliases : Array (ValueId × ValueId)} {nextId : Nat}
    (hInv : DecompStepInv g k [] nodes aliases nextId)
    (hOut1 : g.nodes[k].outputs.size = 1) (op : CoreOp) (inputs : Array ValueId)
    (hInDef : ∀ v ∈ inputs.toList, v ∈ (decompGraph g nodes).allDefinedIds) :
    DecompStepInv g (k + 1) []
      (nodes.push { name := g.nodes[k].name, op := op, inputs := inputs, outputs := #[g.nodes[k].outputs[0]!] })
      aliases nextId := by
  have hEq : #[g.nodes[k].outputs[0]!] = g.nodes[k].outputs :=
    Array.ext' (by rw [getElem!_pos g.nodes[k].outputs 0 (hOut1 ▸ Nat.zero_lt_one), array_toList_of_size_one hOut1])
  rw [hEq]
  exact stepInv_pushOrigAll_finish hk hwf hInv op inputs hInDef

private theorem stepInv_finish_alias
    {g : SSAGraph HighOp} {k : Nat} (hk : k < g.nodes.size) (hwf : WellFormed g)
    {nodes : Array (IRNode CoreOp)} {aliases : Array (ValueId × ValueId)} {nextId : Nat}
    (hInv : DecompStepInv g k [] nodes aliases nextId)
    (hOut1 : g.nodes[k].outputs.size = 1) {xId : ValueId}
    (hxDef : xId ∈ (decompGraph g nodes).allDefinedIds) :
    DecompStepInv g (k + 1) [] nodes (aliases.push (g.nodes[k].outputs[0]!.1, xId)) nextId := by
  obtain ⟨_, hOutLt, hOutNotPrior⟩ := wellFormed_node_outputs_fresh hwf hk
  have h0 : 0 < g.nodes[k].outputs.size := hOut1 ▸ Nat.zero_lt_one
  rw [getElem!_pos g.nodes[k].outputs 0 h0]
  have hO0Mem := Array.getElem_mem_toList h0
  let outId := g.nodes[k].outputs[0].1
  have hOutNotDef : outId ∉ (decompGraph g nodes).allDefinedIds := fun hmem =>
    match hInv.defBound outId hmem with
    | .inl h1 => hOutNotPrior _ hO0Mem h1
    | .inr (.inl h2) => nomatch h2
    | .inr (.inr ⟨h3, _⟩) => Nat.not_lt_of_ge h3 (hOutLt _ hO0Mem)
  have hAliasRes := lookupAlias_push_fresh aliases outId xId
    (fun p hp hEq => hOutNotPrior _ hO0Mem (by change outId ∈ _; rw [← hEq]; exact (hInv.aliasKeyPrior p hp).1))
    (fun p hp hEq => (hInv.aliasKeyPrior p hp).2 (hEq ▸ hxDef))
    (fun hEq => hOutNotDef (hEq ▸ hxDef))
  have hBefSucc := allDefinedIdsBefore_succ hk
  have hOutList := array_toList_of_size_one hOut1
  refine ⟨hInv.nextGe, hInv.wf,
    fun v hv => (hInv.defBound v hv).elim (fun h1 => Or.inl (hBefSucc ▸ List.mem_append_left _ h1))
      (fun h23 => h23.elim (fun h2 => nomatch h2) (fun h3 => Or.inr (Or.inr h3))),
    fun p hp => (List.mem_append.mp (Array.toList_push ▸ hp)).elim (hInv.aliasTargetDef p) (fun h => (List.mem_singleton.mp h) ▸ hxDef),
    fun p hp => (List.mem_append.mp (Array.toList_push ▸ hp)).elim
      (fun hOld => ⟨hBefSucc ▸ List.mem_append_left _ (hInv.aliasKeyPrior p hOld).1, (hInv.aliasKeyPrior p hOld).2⟩)
      (fun hEq => (List.mem_singleton.mp hEq) ▸ ⟨hBefSucc ▸ List.mem_append_right _ (by simp [IRNode.outputIds, hOutList]), hOutNotDef⟩),
    fun v hv => (List.mem_append.mp (hBefSucc ▸ hv)).elim
      (fun hOld => by
        rw [hAliasRes.2 v (fun hEq => hOutNotPrior _ hO0Mem (by change outId ∈ _; rw [← hEq]; exact hOld))
              (fun p hp hEq => hOutNotDef (hEq ▸ hInv.aliasTargetDef p hp))]
        exact hInv.priorCovered v hOld)
      (fun hCur => by
        simp only [IRNode.outputIds, hOutList, List.map_cons, List.map_nil, List.mem_singleton] at hCur
        rw [hCur, hAliasRes.1]; exact hxDef)⟩

private theorem stepInv_pushOptOrig
    {g : SSAGraph HighOp} {k : Nat} (hk : k < g.nodes.size) (hwf : WellFormed g)
    {usedOrig : List ValueId} {nodes : Array (IRNode CoreOp)}
    {aliases : Array (ValueId × ValueId)} {nextId : Nat}
    (hInv : DecompStepInv g k usedOrig nodes aliases nextId)
    (hUsedLt : ∀ v ∈ usedOrig, v < g.nextValueId)
    (hUsedSub : ∀ v ∈ usedOrig, v ∈ g.nodes[k].outputIds)
    (idx : Nat) (hIdxPos : idx > 0)
    (hNotUsed : ∀ (h : idx < g.nodes[k].outputs.size), g.nodes[k].outputs[idx].1 ∉ usedOrig)
    (h0NotUsed : ∀ (h0 : 0 < g.nodes[k].outputs.size), g.nodes[k].outputs[0].1 ∉ usedOrig)
    (name : String) (op : CoreOp) (inputs : Array ValueId) (ty : TensorType)
    (hInDef : ∀ v ∈ inputs.toList, v ∈ (decompGraph g nodes).allDefinedIds)
    (hPos : ∀ d ∈ ty.shape.toList, d > 0) :
    let nd := g.nodes[k]
    let outId := if nd.outputs.size ≥ idx + 1 then nd.outputs[idx]!.1 else nextId
    let next' := if nd.outputs.size < idx + 1 then nextId + 1 else nextId
    let used' := usedOrig ++ (if nd.outputs.size ≥ idx + 1 then [nd.outputs[idx]!.1] else [])
    let nd' : IRNode CoreOp := { name := name, op := op, inputs := inputs, outputs := #[(outId, ty)] }
    DecompStepInv g k used' (nodes.push nd') aliases next' ∧
    outId ∈ (decompGraph g (nodes.push nd')).allDefinedIds ∧
    (∀ v ∈ (decompGraph g nodes).allDefinedIds, v ∈ (decompGraph g (nodes.push nd')).allDefinedIds) ∧
    (∀ v ∈ used', v < g.nextValueId) ∧ (∀ v ∈ used', v ∈ nd.outputIds) ∧
    (∀ (h0 : 0 < nd.outputs.size), nd.outputs[0].1 ∉ used') := by
  obtain ⟨hOutNd, hOutLt, hOutNotPrior⟩ := wellFormed_node_outputs_fresh hwf hk
  by_cases hge : g.nodes[k].outputs.size ≥ idx + 1
  · have hNotLt : ¬ g.nodes[k].outputs.size < idx + 1 := Nat.not_lt_of_ge hge
    have hiLt : idx < g.nodes[k].outputs.size := hge
    have hMem := Array.getElem_mem_toList hiLt
    dsimp only; simp only [hge, hNotLt, ↓reduceIte, getElem!_pos g.nodes[k].outputs idx hiLt]
    have hP := stepInv_pushSingleOrig hInv (fun _ h => h) name op inputs (g.nodes[k].outputs[idx].1, ty)
      hInDef (hOutLt g.nodes[k].outputs[idx] hMem) (hOutNotPrior g.nodes[k].outputs[idx] hMem) (hNotUsed hiLt) hPos
    refine ⟨hP.1, hP.2.1, hP.2.2,
      fun v hv => (List.mem_append.mp hv).elim (hUsedLt v) (fun h => (List.mem_singleton.mp h) ▸ hOutLt _ hMem),
      fun v hv => (List.mem_append.mp hv).elim (hUsedSub v) (fun h => (List.mem_singleton.mp h) ▸ List.mem_map.mpr ⟨_, hMem, rfl⟩),
      fun h0 hmem => (List.mem_append.mp hmem).elim (h0NotUsed h0)
        (fun h => wellFormed_node_output_ne hOutNd h0 hiLt (Nat.ne_of_lt hIdxPos) (List.mem_singleton.mp h))⟩
  · have hLt : g.nodes[k].outputs.size < idx + 1 := Nat.lt_of_not_ge hge
    dsimp only; simp only [hge, hLt, ↓reduceIte, List.append_nil]
    have hP := stepInv_pushFresh hInv hUsedLt name op inputs ty hInDef hPos
    exact ⟨hP.1, hP.2.1, hP.2.2, hUsedLt, hUsedSub, h0NotUsed⟩

private theorem decomposeSplitSlicesAux_preserves
    (g : SSAGraph HighOp) (k : Nat) (hk : k < g.nodes.size) (hwf : WellFormed g)
    (nodeName : String) (xId : ValueId) (xShape : Array Nat) (axis : Nat)
    (sizes : Array Nat) (hSzEq : sizes.size = g.nodes[k].outputs.size) :
    ∀ rem i curStart nodes aliases nextId,
      rem = sizes.size - i → i ≤ sizes.size →
      DecompStepInv g k ((g.nodes[k].outputs.toList.take i).map Prod.fst) nodes aliases nextId →
      xId ∈ (decompGraph g nodes).allDefinedIds →
      let outN := decomposeSplitSlicesAux nodeName xId xShape axis sizes g.nodes[k].outputs i curStart nodes
      DecompStepInv g k ((g.nodes[k].outputs.toList.take sizes.size).map Prod.fst) outN aliases nextId ∧
      (∀ o ∈ g.nodes[k].outputs.toList.drop i, o.1 ∈ (decompGraph g outN).allDefinedIds) ∧
      (∀ v ∈ (decompGraph g nodes).allDefinedIds, v ∈ (decompGraph g outN).allDefinedIds) := by
  intro rem; induction rem with
  | zero =>
    intro i _ nodes _ _ hrem hi hInv _
    have hiEq := eq_of_le_of_sub_eq_zero hi hrem; subst hiEq
    unfold decomposeSplitSlicesAux; simp only [Nat.lt_irrefl, ↓reduceDIte]
    exact ⟨hInv, (fun _ ho => by rw [List.drop_eq_nil_of_le (by rw [Array.length_toList, ← hSzEq]; exact Nat.le_refl _)] at ho; cases ho), fun _ h => h⟩
  | succ r ih =>
    intro i curStart nodes aliases nextId hrem _ hInv hxDef
    have hiLt : i < sizes.size := Nat.lt_of_sub_pos (hrem ▸ Nat.zero_lt_succ r)
    have hiOut : i < g.nodes[k].outputs.size := hSzEq ▸ hiLt
    unfold decomposeSplitSlicesAux; simp only [hiLt, ↓reduceDIte]
    rw [getElem!_pos g.nodes[k].outputs i hiOut]
    obtain ⟨hOutNd, hOutLt, hOutNotPrior⟩ := wellFormed_node_outputs_fresh hwf hk
    have hOMem := Array.getElem_mem_toList hiOut
    have hNotUsed : g.nodes[k].outputs[i].1 ∉ (g.nodes[k].outputs.toList.take i).map Prod.fst := fun hmem => by
      obtain ⟨o', ho', hEqId⟩ := List.mem_map.mp hmem
      obtain ⟨j, hj, hEqO⟩ := List.mem_iff_getElem.mp ho'
      have hjLtI : j < i := Nat.lt_of_lt_of_le (List.length_take ▸ hj) (Nat.min_le_left _ _)
      have hGet : g.nodes[k].outputs[j]'(Nat.lt_trans hjLtI hiOut) = o' := by simpa [List.getElem_take, Array.getElem_toList] using hEqO
      exact wellFormed_node_output_ne hOutNd (Nat.lt_trans hjLtI hiOut) hiOut (Nat.ne_of_lt hjLtI) (hGet ▸ hEqId)
    have hPush := stepInv_pushSingleOrig hInv (fun _ h => h) s!"{nodeName}_p{i}"
      (.slice ((Array.replicate xShape.size 0).set! axis curStart)
              (xShape.set! axis (curStart + sizes[i])) (Array.replicate xShape.size 1))
      #[xId] g.nodes[k].outputs[i] (fun _ hx => List.mem_singleton.mp hx ▸ hxDef)
      (hOutLt _ hOMem) (hOutNotPrior _ hOMem) hNotUsed (hwf.nodeOutputsPositive k hk _ hOMem)
    have hTakeSucc : (g.nodes[k].outputs.toList.take (i + 1)).map Prod.fst =
        (g.nodes[k].outputs.toList.take i).map Prod.fst ++ [g.nodes[k].outputs[i].1] := by
      rw [List.take_succ_eq_append_getElem (Array.length_toList.symm ▸ hiOut), List.map_append]; rfl
    have hRec := ih (i + 1) (curStart + sizes[i]) _ aliases nextId
      (by rw [Nat.sub_add_eq, ← hrem, Nat.add_sub_cancel]) hiLt (hTakeSucc ▸ hPush.1) (hPush.2.2 _ hxDef)
    have hDropCons : g.nodes[k].outputs.toList.drop i = g.nodes[k].outputs[i] :: g.nodes[k].outputs.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (Array.length_toList.symm ▸ hiOut)]; rfl
    exact ⟨hRec.1, fun o ho => (List.mem_cons.mp (hDropCons ▸ ho)).elim (fun h => by rw [h]; exact hRec.2.2 _ hPush.2.1) (hRec.2.1 o),
      fun v hv => hRec.2.2 v (hPush.2.2 v hv)⟩

/-- Standard ONNX output-arity precondition on `HighOp.batchNorm` (1 output) and
    `HighOp.layerNorm` (`≤ 3` outputs: `[Y, Mean?, InvStdDev?]`). -/
def ValidHighOpOutputArity (g : SSAGraph HighOp) : Prop :=
  ∀ nd ∈ g.nodes.toList, match nd.op with
    | .batchNorm _ => nd.outputs.size = 1
    | .layerNorm .. => nd.outputs.size ≤ 3
    | _ => True

private theorem decomposeLayerNormNonUniformConst_preserves_inv
    {g : SSAGraph HighOp} {k : Nat} {usedOrig : List ValueId}
    {nodes : Array (IRNode CoreOp)} {aliases : Array (ValueId × ValueId)} {nextId : Nat}
    (hInv : DecompStepInv g k usedOrig nodes aliases nextId)
    (hUsedLt : ∀ v ∈ usedOrig, v < g.nextValueId)
    (allowViewOps : Bool) (ndName ctx : String) (xTy : TensorType)
    (hxPos : ∀ d ∈ xTy.shape.toList, d > 0)
    (normAxis normDim : Nat) (hNormPos : normDim > 0) (yOut : ValueId × TensorType)
    (hyLt : yOut.1 < g.nextValueId) (hyNotPrior : yOut.1 ∉ g.allDefinedIdsBefore k)
    (hyNotUsed : yOut.1 ∉ usedOrig) (hyPos : ∀ d ∈ yOut.2.shape.toList, d > 0)
    (diffId invStdId : ValueId)
    (hDiffDef : diffId ∈ (decompGraph g nodes).allDefinedIds)
    (hInvDef : invStdId ∈ (decompGraph g nodes).allDefinedIds)
    (scVals : Array Float) (biasVals? : Option (Array Float))
    (outNodes' : Array (IRNode CoreOp)) (nextId' : ValueId)
    (hOk : decomposeLayerNormNonUniformConst allowViewOps ndName ctx xTy normAxis normDim
      yOut diffId invStdId scVals biasVals? nodes nextId = .ok (outNodes', nextId')) :
    DecompStepInv g k (usedOrig ++ [yOut.1]) outNodes' aliases nextId' ∧
    yOut.1 ∈ (decompGraph g outNodes').allDefinedIds ∧
    (∀ v ∈ (decompGraph g nodes).allDefinedIds, v ∈ (decompGraph g outNodes').allDefinedIds) := by
  unfold decomposeLayerNormNonUniformConst at hOk
  let fullSc := if scVals.size == 1 then Array.replicate normDim scVals[0]! else scVals
  have hPNorm := stepInv_pushFresh hInv hUsedLt s!"{ndName}_norm" (.elemBinary .mul) #[diffId, invStdId] xTy
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨hDiffDef, hInvDef⟩) hxPos
  have hPW := stepInv_pushFresh hPNorm.1 hUsedLt s!"{ndName}_w"
    (.const (.f32 (buildDiagWeights normDim fullSc))) #[] { shape := #[normDim, normDim, 1, 1], dtype := .f32 }
    (fun _ h => nomatch h)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨hNormPos, hNormPos, Nat.zero_lt_one, Nat.zero_lt_one⟩)
  have hTail : ∀ {ns : Array (IRNode CoreOp)} {nid : Nat} {convInps : Array ValueId} {hasB : Bool} {e1 e2 : String},
      DecompStepInv g k usedOrig ns aliases nid →
      (∀ v ∈ (decompGraph g nodes).allDefinedIds, v ∈ (decompGraph g ns).allDefinedIds) →
      nextId ∈ (decompGraph g ns).allDefinedIds →
      (∀ v ∈ convInps.toList, v ∈ (decompGraph g ns).allDefinedIds) →
      (if (normAxis == 1) = true then
        pure (ns.push { name := ndName, op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 hasB .none, inputs := convInps, outputs := #[yOut] }, nid)
       else do
        if !allowViewOps then throw e1
        if xTy.shape.size != 4 || xTy.shape[2]! != 1 || xTy.shape[1]! != xTy.shape[3]! || normDim > 128 then throw e2
        let ns1 := ns.push { name := s!"{ndName}_tr1", op := .transpose #[0, 3, 2, 1], inputs := #[nextId], outputs := #[(nid, xTy)] }
        let ns2 := ns1.push { name := s!"{ndName}_aff", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 hasB .none, inputs := convInps.set! 0 nid, outputs := #[(nid + 1, xTy)] }
        pure (ns2.push { name := ndName, op := .transpose #[0, 3, 2, 1], inputs := #[nid + 1], outputs := #[yOut] }, nid + 2)) = Except.ok (outNodes', nextId') →
      DecompStepInv g k (usedOrig ++ [yOut.1]) outNodes' aliases nextId' ∧
      yOut.1 ∈ (decompGraph g outNodes').allDefinedIds ∧
      (∀ v ∈ (decompGraph g nodes).allDefinedIds, v ∈ (decompGraph g outNodes').allDefinedIds) := by
    intro ns nid convInps hasB e1 e2 hI hL hNormIn hConvIn hRest
    generalize (normAxis == 1) = bAx at hRest
    cases bAx with
    | false =>
      rcases Prod.mk.inj (except_pure_ok (except_ite_throw_2 hRest).2.2) with ⟨rfl, rfl⟩
      have hPTr1 := stepInv_pushFresh hI hUsedLt s!"{ndName}_tr1" (.transpose #[0, 3, 2, 1]) #[nextId] xTy
        (fun _ hx => List.mem_singleton.mp hx ▸ hNormIn) hxPos
      have hPAff := stepInv_pushFresh hPTr1.1 hUsedLt s!"{ndName}_aff"
        (.conv 1 1 1 1 #[0, 0, 0, 0] 1 hasB .none) (convInps.set! 0 nid) xTy
        (forall_mem_array_set! convInps 0 nid (fun v hv => hPTr1.2.2 _ (hConvIn v hv)) hPTr1.2.1) hxPos
      exact stepInv_pushSingleOrig hPAff.1 (fun v hv => hPAff.2.2 _ (hPTr1.2.2 _ (hL v hv)))
        ndName (.transpose #[0, 3, 2, 1]) #[nid + 1] yOut (fun _ hx => List.mem_singleton.mp hx ▸ hPAff.2.1)
        hyLt hyNotPrior hyNotUsed hyPos
    | true =>
      rcases Prod.mk.inj (except_pure_ok hRest) with ⟨rfl, rfl⟩
      exact stepInv_pushSingleOrig hI hL ndName _ convInps yOut hConvIn hyLt hyNotPrior hyNotUsed hyPos
  generalize biasVals?.map (fun bv => if bv.size == 1 then Array.replicate normDim bv[0]! else bv) = fb? at hOk
  cases fb? with
  | some fb =>
    have hPB := stepInv_pushFresh hPW.1 hUsedLt s!"{ndName}_b" (.const (.f32 fb)) #[]
      { shape := #[normDim], dtype := .f32 } (fun _ h => nomatch h) (fun _ hx => List.mem_singleton.mp hx ▸ hNormPos)
    exact hTail hPB.1 (fun v hv => hPB.2.2 _ (hPW.2.2 _ (hPNorm.2.2 _ hv))) (hPB.2.2 _ (hPW.2.2 _ hPNorm.2.1))
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨hPB.2.2 _ (hPW.2.2 _ hPNorm.2.1), hPB.2.2 _ hPW.2.1, hPB.2.1⟩) hOk
  | none =>
    exact hTail hPW.1 (fun v hv => hPW.2.2 _ (hPNorm.2.2 _ hv))
      (hPW.2.2 _ hPNorm.2.1)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨hPW.2.2 _ hPNorm.2.1, hPW.2.1⟩) hOk

private theorem decomposeRmsNormNonUniformConst_preserves_inv
    {g : SSAGraph HighOp} {k : Nat} {usedOrig : List ValueId}
    {nodes : Array (IRNode CoreOp)} {aliases : Array (ValueId × ValueId)} {nextId : Nat}
    (hInv : DecompStepInv g k usedOrig nodes aliases nextId)
    (hUsedLt : ∀ v ∈ usedOrig, v < g.nextValueId)
    (allowViewOps : Bool) (ndName : String) (xTy : TensorType)
    (hxPos : ∀ d ∈ xTy.shape.toList, d > 0) (axNat normDim : Nat) (hNormPos : normDim > 0)
    (yOut : ValueId × TensorType) (hyLt : yOut.1 < g.nextValueId)
    (hyNotPrior : yOut.1 ∉ g.allDefinedIdsBefore k) (hyNotUsed : yOut.1 ∉ usedOrig)
    (hyPos : ∀ d ∈ yOut.2.shape.toList, d > 0) (xId invRmsId scaleId : ValueId)
    (hxDef : xId ∈ (decompGraph g nodes).allDefinedIds)
    (hInvDef : invRmsId ∈ (decompGraph g nodes).allDefinedIds)
    (hScDef : scaleId ∈ (decompGraph g nodes).allDefinedIds)
    (scVals : Array Float) (outNodes' : Array (IRNode CoreOp)) (nextId' : ValueId)
    (hOk : decomposeRmsNormNonUniformConst allowViewOps ndName xTy axNat normDim
      yOut xId invRmsId scaleId scVals nodes nextId = .ok (outNodes', nextId')) :
    DecompStepInv g k (usedOrig ++ [yOut.1]) outNodes' aliases nextId' ∧
    yOut.1 ∈ (decompGraph g outNodes').allDefinedIds ∧
    (∀ v ∈ (decompGraph g nodes).allDefinedIds, v ∈ (decompGraph g outNodes').allDefinedIds) := by
  unfold decomposeRmsNormNonUniformConst at hOk
  generalize (if scVals.size == 1 then Array.replicate normDim scVals[0]! else scVals) = fullSc at hOk
  have hPNorm := stepInv_pushFresh hInv hUsedLt s!"{ndName}_norm" (.elemBinary .mul) #[xId, invRmsId] xTy
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨hxDef, hInvDef⟩) hxPos
  have hPW := stepInv_pushFresh hPNorm.1 hUsedLt s!"{ndName}_w"
    (.const (.f32 (buildDiagWeights normDim fullSc))) #[] { shape := #[normDim, normDim, 1, 1], dtype := .f32 }
    (fun _ h => nomatch h)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨hNormPos, hNormPos, Nat.zero_lt_one, Nat.zero_lt_one⟩)
  dsimp only at hOk
  split at hOk
  · rcases Prod.mk.inj (except_pure_ok hOk) with ⟨rfl, rfl⟩
    exact stepInv_pushSingleOrig hPW.1 (fun v hv => hPW.2.2 _ (hPNorm.2.2 _ hv)) ndName
      (.conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none) #[nextId, nextId + 1] yOut
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨hPW.2.2 _ hPNorm.2.1, hPW.2.1⟩)
      hyLt hyNotPrior hyNotUsed hyPos
  · split at hOk
    · rcases Prod.mk.inj (except_pure_ok hOk) with ⟨rfl, rfl⟩
      have hPTr1 := stepInv_pushFresh hPW.1 hUsedLt s!"{ndName}_tr1" (.transpose #[0, 3, 2, 1]) #[nextId] xTy
        (fun _ hx => List.mem_singleton.mp hx ▸ hPW.2.2 _ hPNorm.2.1) hxPos
      have hPAff := stepInv_pushFresh hPTr1.1 hUsedLt s!"{ndName}_aff"
        (.conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none) #[nextId + 2, nextId + 1] xTy
        (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨hPTr1.2.1, hPTr1.2.2 _ hPW.2.1⟩) hxPos
      exact stepInv_pushSingleOrig hPAff.1 (fun v hv => hPAff.2.2 _ (hPTr1.2.2 _ (hPW.2.2 _ (hPNorm.2.2 _ hv))))
        ndName (.transpose #[0, 3, 2, 1]) #[nextId + 3] yOut (fun _ hx => List.mem_singleton.mp hx ▸ hPAff.2.1) hyLt hyNotPrior hyNotUsed hyPos
    · rcases Prod.mk.inj (except_pure_ok hOk) with ⟨rfl, rfl⟩
      exact stepInv_pushSingleOrig hPNorm.1 hPNorm.2.2 ndName (.elemBinary .mul) #[nextId, scaleId] yOut
        (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨hPNorm.2.1, hPNorm.2.2 _ hScDef⟩)
        hyLt hyNotPrior hyNotUsed hyPos

private theorem decomposeLayerNormTail_preserves_inv
    {g : SSAGraph HighOp} {k : Nat} {usedOrig : List ValueId}
    {nodes : Array (IRNode CoreOp)} {aliases : Array (ValueId × ValueId)} {nextId : Nat}
    (hInv : DecompStepInv g k usedOrig nodes aliases nextId)
    (hUsedLt : ∀ v ∈ usedOrig, v < g.nextValueId)
    (allowViewOps : Bool) (ndName ctx : String) (xTy : TensorType)
    (hxPos : ∀ d ∈ xTy.shape.toList, d > 0) (ax : Int) (normAxis normDim : Nat) (hNormPos : normDim > 0)
    (hasScale hasBias : Bool) (inps : Array ValueId)
    (hInpAt : ∀ idx, idx < inps.size → inps[idx]! ∈ (decompGraph g nodes).allDefinedIds)
    (yOut : ValueId × TensorType) (hyLt : yOut.1 < g.nextValueId)
    (hyNotPrior : yOut.1 ∉ g.allDefinedIdsBefore k) (hyNotUsed : yOut.1 ∉ usedOrig)
    (hyPos : ∀ d ∈ yOut.2.shape.toList, d > 0) (diffId invStdId : ValueId)
    (hDiffDef : diffId ∈ (decompGraph g nodes).allDefinedIds)
    (hInvDef : invStdId ∈ (decompGraph g nodes).allDefinedIds)
    (outNodes' : Array (IRNode CoreOp)) (nextId' : ValueId)
    (hOk : decomposeLayerNormTail g.inputs allowViewOps ndName ctx xTy ax normAxis normDim
      hasScale hasBias inps yOut diffId invStdId nodes nextId = .ok (outNodes', nextId')) :
    DecompStepInv g k (usedOrig ++ [yOut.1]) outNodes' aliases nextId' ∧
    yOut.1 ∈ (decompGraph g outNodes').allDefinedIds ∧
    (∀ v ∈ (decompGraph g nodes).allDefinedIds, v ∈ (decompGraph g outNodes').allDefinedIds) := by
  unfold decomposeLayerNormTail at hOk
  have hPNorm := stepInv_pushFresh hInv hUsedLt s!"{ndName}_norm" (.elemBinary .mul) #[diffId, invStdId] xTy
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨hDiffDef, hInvDef⟩) hxPos
  cases hasScale with
  | false =>
    rcases Prod.mk.inj (except_pure_ok (ite_bool_eq_true hOk)) with ⟨rfl, rfl⟩
    exact stepInv_pushSingleOrig hInv (fun _ h => h) ndName (.elemBinary .mul) #[diffId, invStdId] yOut
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨hDiffDef, hInvDef⟩)
      hyLt hyNotPrior hyNotUsed hyPos
  | true =>
    obtain ⟨hInGe2, hOk⟩ := except_ite_prop_throw_ok (ite_bool_eq_false hOk)
    have hScaleDef := hInpAt 1 (Nat.le_of_not_lt hInGe2)
    dsimp -zeta only at hOk
    generalize hB : (if hasBias && decide (inps.size ≥ 3) then some inps[2]! else none) = biasId? at hOk
    have hOk := have_elim (have_elim hOk)
    generalize lookupConstInCore nodes inps[1]! = sc? at hOk
    cases sc? with
    | some sc =>
      dsimp -zeta only at hOk
      have hOk := (except_ite_throw_ok hOk).2; dsimp -zeta only at hOk
      generalize sc.2.toFloat64? = scVals? at hOk
      cases scVals? with
      | none => cases hOk
      | some scVals =>
        dsimp -zeta only at hOk
        have hOk := (except_ite_throw_ok hOk).2; dsimp -zeta only at hOk
        have hNU := fun biasVals? => decomposeLayerNormNonUniformConst_preserves_inv hInv hUsedLt allowViewOps
          ndName ctx xTy hxPos normAxis normDim hNormPos yOut hyLt hyNotPrior hyNotUsed hyPos
          diffId invStdId hDiffDef hInvDef scVals biasVals? outNodes' nextId'
        have hAff : ∀ (biasVals? : Option (Array Float)),
            (have scUnif? := arrayUniformFloat scVals
             have bUnif? := match biasVals? with | none => some 0.0 | some bv => arrayUniformFloat bv
             match scUnif?, bUnif? with
             | some sVal, some bVal =>
               if (sVal == 1.0 && bVal == 0.0) = true then
                 pure (nodes.push { name := ndName, op := .elemBinary .mul, inputs := #[diffId, invStdId], outputs := #[yOut] }, nextId)
               else have normId := nextId; do
                 let sBits ← validateFiniteFp16ScalarIR sVal ctx
                 let bBits ← validateFiniteFp16ScalarIR bVal ctx
                 have uop := if (bVal == 0.0) = true then ElemUnaryOp.scalarMul sBits
                   else if (sVal == 1.0) = true then ElemUnaryOp.scalarAdd bBits else ElemUnaryOp.linearAct sBits bBits
                 have outNodes1 := nodes.push { name := s!"{ndName}_norm", op := .elemBinary .mul, inputs := #[diffId, invStdId], outputs := #[(normId, xTy)] }
                 pure (outNodes1.push { name := ndName, op := .elemUnary uop, inputs := #[normId], outputs := #[yOut] }, nextId + 1)
             | _, _ => decomposeLayerNormNonUniformConst allowViewOps ndName ctx xTy normAxis normDim
                 yOut diffId invStdId scVals biasVals? nodes nextId) = .ok (outNodes', nextId') →
            DecompStepInv g k (usedOrig ++ [yOut.1]) outNodes' aliases nextId' ∧
            yOut.1 ∈ (decompGraph g outNodes').allDefinedIds ∧
            (∀ v ∈ (decompGraph g nodes).allDefinedIds, v ∈ (decompGraph g outNodes').allDefinedIds) := by
          intro biasVals? hA; have hA := have_elim (have_elim hA)
          generalize arrayUniformFloat scVals = scU? at hA
          rcases scU? with _ | sVal
          · exact hNU biasVals? hA
          · generalize (match biasVals? with | none => some 0.0 | some bv => arrayUniformFloat bv) = bU? at hA
            rcases bU? with _ | bVal
            · exact hNU biasVals? hA
            · dsimp -zeta only at hA; generalize (sVal == 1.0 && bVal == 0.0) = b10 at hA
              cases b10 with
              | false =>
                obtain ⟨_, _, _, _, hA⟩ := except_bind_2 (have_elim (ite_bool_eq_false hA))
                rcases Prod.mk.inj (except_pure_ok (have_elim (have_elim hA))) with ⟨rfl, rfl⟩
                exact stepInv_pushSingleOrig hPNorm.1 hPNorm.2.2 ndName _ #[nextId] yOut
                  (fun _ hx => List.mem_singleton.mp hx ▸ hPNorm.2.1) hyLt hyNotPrior hyNotUsed hyPos
              | true =>
                rcases Prod.mk.inj (except_pure_ok (ite_bool_eq_true hA)) with ⟨rfl, rfl⟩
                exact stepInv_pushSingleOrig hInv (fun _ h => h) ndName (.elemBinary .mul) #[diffId, invStdId] yOut
                  (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨hDiffDef, hInvDef⟩)
                  hyLt hyNotPrior hyNotUsed hyPos
        cases biasId? with
        | none => exact hAff none (except_bind_pure_ok (have_elim hOk))
        | some bId =>
          have hOk := have_elim hOk; dsimp -zeta only at hOk
          generalize lookupConstInCore nodes bId = bPair? at hOk
          rcases bPair? with _ | bPair
          · cases hOk
          · dsimp -zeta only at hOk; have hOk := (except_ite_throw_ok hOk).2; dsimp -zeta only at hOk
            generalize bPair.2.toFloat64? = bv? at hOk
            rcases bv? with _ | bv
            · cases hOk
            · dsimp -zeta only at hOk
              exact hAff (some bv) (except_bind_pure_ok (except_ite_throw_ok hOk).2)
    | none =>
      dsimp -zeta only at hOk
      obtain ⟨_, _, hOk⟩ := except_bind_ok hOk
      have hOk := (except_ite_throw_ok hOk).2; dsimp -zeta only at hOk
      have hOk := have_elim (have_elim hOk)
      cases biasId? with
      | none =>
        rcases Prod.mk.inj (except_pure_ok hOk) with ⟨rfl, rfl⟩
        exact stepInv_pushSingleOrig hPNorm.1 hPNorm.2.2 ndName (.elemBinary .mul) #[nextId, inps[1]!] yOut
          (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨hPNorm.2.1, hPNorm.2.2 _ hScaleDef⟩)
          hyLt hyNotPrior hyNotUsed hyPos
      | some bId =>
        dsimp -zeta only at hOk
        obtain ⟨hCond, hBIdEq⟩ := option_ite_some_none hB
        have hBDef : bId ∈ (decompGraph g nodes).allDefinedIds :=
          (Option.some.inj hBIdEq) ▸ hInpAt 2 (of_decide_eq_true (Bool.and_eq_true_iff.mp hCond).2)
        obtain ⟨_, _, hOk⟩ := except_bind_ok hOk
        have hOk := (except_ite_throw_ok hOk).2; dsimp -zeta only at hOk
        rcases Prod.mk.inj (except_pure_ok (have_elim (have_elim hOk))) with ⟨rfl, rfl⟩
        have hPScaled := stepInv_pushFresh hPNorm.1 hUsedLt s!"{ndName}_scaled" (.elemBinary .mul) #[nextId, inps[1]!] xTy
          (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨hPNorm.2.1, hPNorm.2.2 _ hScaleDef⟩) hxPos
        exact stepInv_pushSingleOrig hPScaled.1 (fun v hv => hPScaled.2.2 _ (hPNorm.2.2 _ hv))
          ndName (.elemBinary .add) #[nextId + 1, bId] yOut
          (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨hPScaled.2.1, hPScaled.2.2 _ (hPNorm.2.2 _ hBDef)⟩)
          hyLt hyNotPrior hyNotUsed hyPos

private theorem decomposeNode_preserves_inv
    (g : SSAGraph HighOp) (allowViewOps : Bool)
    (hwf : WellFormed g) (hArity : ValidHighOpOutputArity g)
    (k : Nat) (hk : k < g.nodes.size) (st st' : DecomposeState)
    (hInv : DecompStepInv g k [] st.outNodes st.aliases st.nextId)
    (hStep : decomposeNode g.inputs allowViewOps st g.nodes[k] = .ok st') :
    DecompStepInv g (k + 1) [] st'.outNodes st'.aliases st'.nextId := by
  let nd := g.nodes[k]
  let inps := nd.inputs.map (lookupAlias st.aliases)
  have hAr := hArity nd (Array.getElem_mem_toList hk)
  obtain ⟨hOutNd, hOutLt, hOutNotPrior⟩ := wellFormed_node_outputs_fresh hwf hk
  have hInpsDef : ∀ v ∈ inps.toList, v ∈ (decompGraph g st.outNodes).allDefinedIds := fun v hv => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (Array.toList_map ▸ hv)
    exact hInv.priorCovered u (hwf.defBeforeUse k hk u hu)
  have hInpAt : ∀ idx (hIdx : idx < inps.size), inps[idx]! ∈ (decompGraph g st.outNodes).allDefinedIds :=
    fun idx hIdx => getElem!_pos inps idx hIdx ▸ hInpsDef _ (Array.getElem_mem_toList hIdx)
  change decomposeNode g.inputs allowViewOps st nd = .ok st' at hStep
  unfold decomposeNode at hStep
  generalize nd.op = op at hStep hAr
  cases op with
  | core c =>
    cases except_pure_ok hStep
    exact stepInv_pushOrigAll_finish hk hwf hInv c _ hInpsDef
  | gelu mode =>
    cases mode
    cases except_pure_ok (except_ite_throw_ok hStep).2
    exact stepInv_pushOrigAll_finish hk hwf hInv (.lut (.lut .gelu)) _ hInpsDef
  | pow kind =>
    obtain ⟨hInOut, hStep⟩ := except_ite_throw_ok hStep
    obtain ⟨hIn1B, hOut1B⟩ := Bool.or_eq_false_iff.mp hInOut
    have hxDef := hInpAt 0 ((bne_eq_false_iff_eq.mp hIn1B) ▸ Nat.zero_lt_one)
    cases kind with
    | identity => cases except_pure_ok hStep; exact stepInv_finish_alias hk hwf hInv (bne_eq_false_iff_eq.mp hOut1B) hxDef
    | square => cases except_pure_ok hStep; exact stepInv_pushOrigAll_finish hk hwf hInv (.elemBinary .mul) _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨hxDef, hxDef⟩)
    | sqrt => cases except_pure_ok hStep; exact stepInv_pushOrigAll_finish hk hwf hInv (.lut (.lut .sqrt)) _ (fun _ hx => List.mem_singleton.mp hx ▸ hxDef)
    | rsqrt => cases except_pure_ok hStep; exact stepInv_pushOrigAll_finish hk hwf hInv (.lut (.lut (.rsqrt 0.0))) _ (fun _ hx => List.mem_singleton.mp hx ▸ hxDef)
    | reciprocal => cases except_pure_ok hStep; exact stepInv_pushOrigAll_finish hk hwf hInv (.lut (.lut .inverse)) _ (fun _ hx => List.mem_singleton.mp hx ▸ hxDef)
  | batchNorm eps =>
    dsimp only at hAr
    obtain ⟨hInOut, hStep⟩ := except_ite_throw_ok hStep
    have hIn5 : 5 ≤ inps.size := ge_of_not_lt_bool (Bool.or_eq_false_iff.mp hInOut).1
    obtain ⟨xTy, hGetTy, hStep⟩ := except_bind_elim_with hStep fun _ => getType_ok
    obtain ⟨hRank, hStep⟩ := except_ite_throw_ok hStep
    have hRankLt : 1 < xTy.shape.size := (Bool.and_eq_false_iff.mp hRank).elim
      (fun h4 => (bne_eq_false_iff_eq.mp h4) ▸ Nat.succ_lt_succ (Nat.zero_lt_succ 2))
      (fun h2 => (bne_eq_false_iff_eq.mp h2) ▸ Nat.lt_succ_self 1)
    have hcPos := array_getElem!_pos_of_all_pos xTy.shape 1 (lookupTypeInCore_pos g st.outNodes hInv.wf _ xTy hGetTy) hRankLt
    obtain ⟨_, _, _, _, ⟨factor, biasF64⟩, _, _, _, _, _, hStep⟩ := except_bind_5 hStep
    cases except_pure_ok hStep
    have hP1 := stepInv_pushFresh hInv (fun _ h => nomatch h) s!"{nd.name}_w"
      (.const (.f32 (buildDiagWeights xTy.shape[1]! factor))) #[]
      { shape := #[xTy.shape[1]!, xTy.shape[1]!, 1, 1], dtype := .f32 }
      (fun _ h => nomatch h)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨hcPos, hcPos, Nat.zero_lt_one, Nat.zero_lt_one⟩)
    have hP2 := stepInv_pushFresh hP1.1 (fun _ h => nomatch h) s!"{nd.name}_b"
      (.const (.f32 biasF64)) #[] { shape := #[xTy.shape[1]!], dtype := .f32 }
      (fun _ h => nomatch h) (fun _ hx => List.mem_singleton.mp hx ▸ hcPos)
    exact stepInv_pushSingleOut_finish hk hwf hP2.1 hAr (.conv 1 1 1 1 #[0, 0, 0, 0] 1 true .none) _
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨hP2.2.2 _ (hP1.2.2 _ (hInpAt 0 (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 4) hIn5))), hP2.2.2 _ hP1.2.1, hP2.2.1⟩)
  | softmax axis legacyOpset =>
    obtain ⟨hInOut, hStep⟩ := except_ite_throw_ok hStep
    obtain ⟨hIn1B, hOut1B⟩ := Bool.or_eq_false_iff.mp hInOut
    have hOut1 : nd.outputs.size = 1 := bne_eq_false_iff_eq.mp hOut1B
    obtain ⟨xTy, redAxes, hGetTy, _, hStep⟩ := except_bind_2 hStep
    have hxDef := hInpAt 0 ((bne_eq_false_iff_eq.mp hIn1B) ▸ Nat.zero_lt_one)
    have hxPos := lookupTypeInCore_pos g st.outNodes hInv.wf _ xTy (getType_ok hGetTy)
    have hRedPos := softmaxRedShape_pos xTy.shape redAxes hxPos
    have hP1 := stepInv_pushFresh hInv (fun _ h => nomatch h) s!"{nd.name}_max" (.reduce .max redAxes true 0) #[inps[0]!]
      { shape := softmaxRedShape xTy.shape redAxes, dtype := xTy.dtype } (fun _ hx => List.mem_singleton.mp hx ▸ hxDef) hRedPos
    have hP2 := stepInv_pushFresh hP1.1 (fun _ h => nomatch h) s!"{nd.name}_sub" (.elemBinary .sub) #[inps[0]!, st.nextId] xTy
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨hP1.2.2 _ hxDef, hP1.2.1⟩) hxPos
    have hP3 := stepInv_pushFresh hP2.1 (fun _ h => nomatch h) s!"{nd.name}_exp" (.lut (.lut .exp)) #[st.nextId + 1] xTy
      (fun _ hx => List.mem_singleton.mp hx ▸ hP2.2.1) hxPos
    dsimp only at hStep; split at hStep
    · cases except_pure_ok hStep
      have hP4 := stepInv_pushFresh hP3.1 (fun _ h => nomatch h) s!"{nd.name}_sum" (.reduce .sum redAxes true 0) #[st.nextId + 2]
        { shape := softmaxRedShape xTy.shape redAxes, dtype := xTy.dtype } (fun _ hx => List.mem_singleton.mp hx ▸ hP3.2.1) hRedPos
      have hP5 := stepInv_pushFresh hP4.1 (fun _ h => nomatch h) s!"{nd.name}_invsum" (.lut (.lut .inverse)) #[st.nextId + 3]
        { shape := softmaxRedShape xTy.shape redAxes, dtype := xTy.dtype } (fun _ hx => List.mem_singleton.mp hx ▸ hP4.2.1) hRedPos
      exact stepInv_pushSingleOut_finish hk hwf hP5.1 hOut1 (.elemBinary .mul) #[st.nextId + 2, st.nextId + 4]
        (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨hP5.2.2 _ (hP4.2.2 _ hP3.2.1), hP5.2.1⟩)
    · cases except_pure_ok hStep
      have hP4 := stepInv_pushFresh hP3.1 (fun _ h => nomatch h) s!"{nd.name}_invsum" (.reduce .invSum redAxes true 0) #[st.nextId + 2]
        { shape := softmaxRedShape xTy.shape redAxes, dtype := xTy.dtype } (fun _ hx => List.mem_singleton.mp hx ▸ hP3.2.1) hRedPos
      exact stepInv_pushSingleOut_finish hk hwf hP4.1 hOut1 (.elemBinary .mul) #[st.nextId + 2, st.nextId + 3]
        (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨hP4.2.2 _ hP3.2.1, hP4.2.1⟩)
  | layerNorm axis eps hasScale hasBias =>
    dsimp only at hAr
    obtain ⟨hInOut, hStep⟩ := except_ite_throw_ok hStep
    obtain ⟨hIn1B, hOut1B⟩ := Bool.or_eq_false_iff.mp hInOut
    have h0 : 0 < nd.outputs.size := ge_of_not_lt_bool hOut1B
    obtain ⟨xTy, ⟨redAxes, redShape, normAxis, normDim⟩, hGetTy, hLnCfg, hStep⟩ := except_bind_2 hStep
    obtain ⟨epsBits, ⟨outNodes', nextId'⟩, _, hTail, hStep⟩ := except_bind_2 (except_ite_throw_ok hStep).2
    cases except_pure_ok hStep
    have hxDef := hInpAt 0 (ge_of_not_lt_bool hIn1B)
    have hxPos := lookupTypeInCore_pos g st.outNodes hInv.wf _ xTy (getType_ok hGetTy)
    obtain ⟨hRedPos, hNormPos⟩ := resolveLayerNormConfig_pos xTy.shape axis _ hxPos hLnCfg
    have hOut0Mem := Array.getElem_mem_toList h0
    let meanId := if nd.outputs.size ≥ 2 then nd.outputs[1]!.1 else st.nextId
    let nextAfterMean := if nd.outputs.size < 2 then st.nextId + 1 else st.nextId
    let invStdId := if nd.outputs.size ≥ 3 then nd.outputs[2]!.1 else nextAfterMean + 4
    have hPMean := stepInv_pushOptOrig hk hwf hInv (fun _ h => nomatch h) (fun _ h => nomatch h) 1 Nat.zero_lt_one
      (fun _ h => nomatch h) (fun _ h => nomatch h) s!"{nd.name}_mean" (.reduce .mean redAxes true 0) #[inps[0]!]
      { shape := redShape, dtype := xTy.dtype } (fun _ hx => List.mem_singleton.mp hx ▸ hxDef) hRedPos
    have hPDiff := stepInv_pushFresh hPMean.1 hPMean.2.2.2.1 s!"{nd.name}_diff" (.elemBinary .sub) #[inps[0]!, meanId] xTy
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨hPMean.2.2.1 _ hxDef, hPMean.2.1⟩) hxPos
    have hPSq := stepInv_pushFresh hPDiff.1 hPMean.2.2.2.1 s!"{nd.name}_sq" (.elemBinary .mul) #[nextAfterMean, nextAfterMean] xTy
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨hPDiff.2.1, hPDiff.2.1⟩) hxPos
    have hPVar := stepInv_pushFresh hPSq.1 hPMean.2.2.2.1 s!"{nd.name}_var" (.reduce .mean redAxes true 0) #[nextAfterMean + 1]
      { shape := redShape, dtype := xTy.dtype } (fun _ hx => List.mem_singleton.mp hx ▸ hPSq.2.1) hRedPos
    have hPVarEps := stepInv_pushFresh hPVar.1 hPMean.2.2.2.1 s!"{nd.name}_vareps" (.elemUnary (.scalarAdd epsBits)) #[nextAfterMean + 2]
      { shape := redShape, dtype := xTy.dtype } (fun _ hx => List.mem_singleton.mp hx ▸ hPVar.2.1) hRedPos
    have hPInvStd := stepInv_pushOptOrig hk hwf hPVarEps.1 hPMean.2.2.2.1 hPMean.2.2.2.2.1 2 (Nat.zero_lt_succ 1)
      (fun h2 hmem => by
        have h1 : 1 < nd.outputs.size := Nat.lt_trans (Nat.lt_succ_self 1) h2
        simp only [List.nil_append, Nat.le_of_lt h2, ↓reduceIte, getElem!_pos g.nodes[k].outputs 1 h1, List.mem_singleton] at hmem
        exact wellFormed_node_output_ne hOutNd h2 h1 (by intro h; cases h) hmem)
      hPMean.2.2.2.2.2 s!"{nd.name}_invstd" (.lut (.lut (.rsqrt 0.0)))
      #[nextAfterMean + 3] { shape := redShape, dtype := xTy.dtype } (fun _ hx => List.mem_singleton.mp hx ▸ hPVarEps.2.1) hRedPos
    have hDiffDef := hPInvStd.2.2.1 _ (hPVarEps.2.2 _ (hPVar.2.2 _ (hPSq.2.2 _ hPDiff.2.1)))
    rw [getElem!_pos _ 0 h0] at hTail
    have hT := decomposeLayerNormTail_preserves_inv hPInvStd.1 hPInvStd.2.2.2.1 allowViewOps nd.name _
      xTy hxPos _ normAxis normDim hNormPos hasScale hasBias inps
      (fun idx hidx => hPInvStd.2.2.1 _ (hPVarEps.2.2 _ (hPVar.2.2 _ (hPSq.2.2 _ (hPDiff.2.2 _ (hPMean.2.2.1 _ (hInpAt idx hidx)))))))
      nd.outputs[0] (hOutLt _ hOut0Mem) (hOutNotPrior _ hOut0Mem) (hPInvStd.2.2.2.2.2 h0) (hwf.nodeOutputsPositive k hk _ hOut0Mem)
      nextAfterMean invStdId hDiffDef hPInvStd.2.1 outNodes' nextId' hTail
    refine stepInv_finish_by_idx hk hwf hT.1
      (fun v hv => (List.mem_append.mp hv).elim (hPInvStd.2.2.2.2.1 v)
        (fun h => (List.mem_singleton.mp h) ▸ List.mem_map.mpr ⟨nd.outputs[0], hOut0Mem, rfl⟩))
      (fun idx hIdxSz => match idx with
        | 0 => hT.2.1
        | 1 => by
          have hEqM : meanId = nd.outputs[1].1 := by
            dsimp only [meanId]; simp only [show nd.outputs.size ≥ 2 from hIdxSz, ↓reduceIte, getElem!_pos nd.outputs 1 hIdxSz]
          exact hEqM ▸ hT.2.2 _ (hPInvStd.2.2.1 _ (hPVarEps.2.2 _ (hPVar.2.2 _ (hPSq.2.2 _ (hPDiff.2.2 _ hPMean.2.1)))))
        | 2 => by
          have hEqI : invStdId = nd.outputs[2].1 := by
            dsimp only [invStdId]; simp only [show nd.outputs.size ≥ 3 from hIdxSz, ↓reduceIte, getElem!_pos nd.outputs 2 hIdxSz]
          exact hEqI ▸ hT.2.2 _ hPInvStd.2.1
        | n + 3 => absurd (Nat.lt_of_lt_of_le hIdxSz hAr) (Nat.not_lt_of_ge (Nat.le_add_left 3 n)))
  | rmsNorm axis eps hasScale =>
    obtain ⟨hInOut, hStep⟩ := except_ite_throw_ok hStep
    obtain ⟨hInOut1, hOutLe2B⟩ := Bool.or_eq_false_iff.mp hInOut
    obtain ⟨hIn1B, hOut1B⟩ := Bool.or_eq_false_iff.mp hInOut1
    have h0 : 0 < nd.outputs.size := ge_of_not_lt_bool hOut1B
    have hOutLe2 : nd.outputs.size ≤ 2 := Nat.le_of_not_lt (decide_eq_false_iff_not.mp hOutLe2B)
    obtain ⟨xTy, axNat, hGetTy, hAx, hStep⟩ := except_bind_2 hStep
    obtain ⟨epsBits, _, hStep⟩ := except_bind_ok (except_ite_throw_ok hStep).2
    have hxDef := hInpAt 0 (ge_of_not_lt_bool hIn1B)
    have hxPos := lookupTypeInCore_pos g st.outNodes hInv.wf _ xTy (getType_ok hGetTy)
    have hNormPos := array_getElem!_pos_of_all_pos xTy.shape axNat hxPos (resolveRmsNormAxis_lt xTy.shape.size axis _ hAx)
    let invRmsId := if nd.outputs.size ≥ 2 then nd.outputs[1]!.1 else st.nextId
    let nextAfterInv := if nd.outputs.size < 2 then st.nextId + 1 else st.nextId
    have hOut0Mem := Array.getElem_mem_toList h0
    have hP1 := stepInv_pushOptOrig hk hwf hInv (fun _ h => nomatch h) (fun _ h => nomatch h) 1 Nat.zero_lt_one
      (fun _ h => nomatch h) (fun _ h => nomatch h) s!"{nd.name}_invrms" (.reduce .rsqrtMeanSquare #[axNat] true epsBits)
      #[inps[0]!] { shape := xTy.shape.set! axNat 1, dtype := xTy.dtype } (fun _ hx => List.mem_singleton.mp hx ▸ hxDef)
      (forall_mem_array_set! xTy.shape axNat 1 hxPos Nat.zero_lt_one)
    let nodes1 := st.outNodes.push {
      name := s!"{nd.name}_invrms", op := .reduce .rsqrtMeanSquare #[axNat] true epsBits,
      inputs := #[inps[0]!], outputs := #[(invRmsId, { shape := xTy.shape.set! axNat 1, dtype := xTy.dtype })] }
    have hFinishInv := fun {nodesF : Array (IRNode CoreOp)} {nextF : Nat}
        (hInvF : DecompStepInv g k (([] ++ if nd.outputs.size ≥ 2 then [nd.outputs[1]!.1] else []) ++ [nd.outputs[0].1]) nodesF st.aliases nextF)
        (hYDef : nd.outputs[0].1 ∈ (decompGraph g nodesF).allDefinedIds)
        (hLift1 : ∀ v ∈ (decompGraph g nodes1).allDefinedIds, v ∈ (decompGraph g nodesF).allDefinedIds) =>
      stepInv_finish_by_idx hk hwf hInvF
        (fun v hv => (List.mem_append.mp hv).elim (hP1.2.2.2.2.1 v)
          (fun h => (List.mem_singleton.mp h) ▸ List.mem_map.mpr ⟨nd.outputs[0], hOut0Mem, rfl⟩))
        (fun idx hIdxSz => match idx with
          | 0 => hYDef
          | 1 => by
            have hEqI : invRmsId = nd.outputs[1].1 := by
              dsimp only [invRmsId]; simp only [show nd.outputs.size ≥ 2 from hIdxSz, ↓reduceIte, getElem!_pos nd.outputs 1 hIdxSz]
            exact hEqI ▸ hLift1 _ hP1.2.1
          | n + 2 => absurd (Nat.lt_of_lt_of_le hIdxSz hOutLe2) (Nat.not_lt_of_ge (Nat.le_add_left 2 n)))
    have hFinishRMS := fun {nodesF : Array (IRNode CoreOp)} {nextF : Nat}
        (hInvF : DecompStepInv g k ([] ++ if nd.outputs.size ≥ 2 then [nd.outputs[1]!.1] else []) nodesF st.aliases nextF)
        (hLiftF : ∀ v ∈ (decompGraph g nodes1).allDefinedIds, v ∈ (decompGraph g nodesF).allDefinedIds)
        (opF : CoreOp) (inpsF : Array ValueId) (hInF : ∀ v ∈ inpsF.toList, v ∈ (decompGraph g nodesF).allDefinedIds) =>
      let hPF := stepInv_pushSingleOrig hInvF hLiftF nd.name opF inpsF nd.outputs[0] hInF
        (hOutLt _ hOut0Mem) (hOutNotPrior _ hOut0Mem) (hP1.2.2.2.2.2 h0) (hwf.nodeOutputsPositive k hk _ hOut0Mem)
      hFinishInv hPF.1 hPF.2.1 hPF.2.2
    have hPNorm := stepInv_pushFresh hP1.1 hP1.2.2.2.1 s!"{nd.name}_norm" (.elemBinary .mul)
      #[inps[0]!, invRmsId] xTy (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨hP1.2.2.1 _ hxDef, hP1.2.1⟩) hxPos
    generalize hHasSc : (!hasScale || decide (inps.size < 2)) = bNoSc at hStep
    cases bNoSc with
    | true =>
      dsimp -zeta only at hStep; cases except_pure_ok (ite_bool_eq_true hStep); rw [getElem!_pos nd.outputs 0 h0]
      exact hFinishRMS hP1.1 (fun _ hv => hv) (.elemBinary .mul) _
        (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨hP1.2.2.1 _ hxDef, hP1.2.1⟩)
    | false =>
      dsimp -zeta only at hStep; have hStep := ite_bool_eq_false hStep
      have hScDef := hP1.2.2.1 _ (hInpAt 1 (ge_of_not_lt_bool (Bool.or_eq_false_iff.mp hHasSc).2))
      obtain ⟨_, _, hStep⟩ := except_bind_ok hStep; have hStep := (except_ite_throw_ok hStep).2
      generalize lookupConstInCore nodes1 inps[1]! = sc? at hStep
      rcases sc? with _ | scPair
      · cases except_pure_ok hStep; rw [getElem!_pos nd.outputs 0 h0]
        exact hFinishRMS hPNorm.1 hPNorm.2.2 (.elemBinary .mul) #[nextAfterInv, inps[1]!]
          (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨hPNorm.2.1, hPNorm.2.2 _ hScDef⟩)
      · dsimp -zeta only at hStep; generalize scPair.2.toFloat64? = scVals? at hStep
        rcases scVals? with _ | scVals
        · cases hStep
        · dsimp -zeta only at hStep; have hStep := (except_ite_throw_ok hStep).2
          generalize arrayUniformFloat scVals = scU? at hStep
          rcases scU? with _ | sVal
          · obtain ⟨⟨outNodes', nextId'⟩, hNU, hStep⟩ := except_bind_ok hStep
            cases except_pure_ok hStep; rw [getElem!_pos nd.outputs 0 h0] at hNU
            have hT := decomposeRmsNormNonUniformConst_preserves_inv hP1.1 hP1.2.2.2.1 allowViewOps nd.name
              xTy hxPos axNat xTy.shape[axNat]! hNormPos nd.outputs[0]
              (hOutLt _ hOut0Mem) (hOutNotPrior _ hOut0Mem) (hP1.2.2.2.2.2 h0) (hwf.nodeOutputsPositive k hk _ hOut0Mem)
              _ invRmsId _ (hP1.2.2.1 _ hxDef) hP1.2.1 hScDef scVals outNodes' nextId' hNU
            exact hFinishInv hT.1 hT.2.1 hT.2.2
          · dsimp -zeta only at hStep; generalize (sVal == 1.0) = bS1 at hStep
            cases bS1 with
            | false =>
              obtain ⟨sBits, _, hStep⟩ := except_bind_ok (ite_bool_eq_false hStep)
              cases except_pure_ok hStep; rw [getElem!_pos nd.outputs 0 h0]
              exact hFinishRMS hPNorm.1 hPNorm.2.2 (.elemUnary (.scalarMul sBits)) #[nextAfterInv]
                (fun _ hx => List.mem_singleton.mp hx ▸ hPNorm.2.1)
            | true =>
              cases except_pure_ok (ite_bool_eq_true hStep); rw [getElem!_pos nd.outputs 0 h0]
              exact hFinishRMS hP1.1 (fun _ hv => hv) (.elemBinary .mul) _
                (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨hP1.2.2.1 _ hxDef, hP1.2.1⟩)
  | split axis sizes =>
    obtain ⟨hIn1B, hSzNeB, hStep⟩ := except_ite_throw_2 hStep
    have hSzEq : sizes.size = nd.outputs.size := bne_eq_false_iff_eq.mp hSzNeB
    obtain ⟨xTy, _, hStep⟩ := except_bind_ok hStep
    have hStep := (except_ite_throw_ok (except_ite_prop_throw_ok hStep).2).2
    have hxDef := hInpAt 0 ((bne_eq_false_iff_eq.mp hIn1B) ▸ Nat.zero_lt_one)
    generalize hSz1 : (sizes.size == 1) = bSz1 at hStep
    cases bSz1 with
    | false =>
      dsimp -zeta only at hStep
      cases except_pure_ok (except_ite_throw_ok (ite_bool_eq_false hStep)).2
      have hSpl := decomposeSplitSlicesAux_preserves g k hk hwf nd.name
        inps[0]! xTy.shape axis sizes hSzEq
        sizes.size 0 0 st.outNodes st.aliases st.nextId rfl (Nat.zero_le _) hInv hxDef
      exact stepInv_finish_by_idx hk hwf hSpl.1
        (fun _ hv => by rwa [List.take_of_length_le (by rw [Array.length_toList, ← hSzEq]; exact Nat.le_refl _)] at hv)
        (fun idx hIdx => hSpl.2.1 _ (Array.getElem_mem_toList hIdx))
    | true =>
      dsimp -zeta only at hStep
      cases except_pure_ok (ite_bool_eq_true hStep)
      exact stepInv_finish_alias hk hwf hInv (hSzEq.symm.trans (beq_iff_eq.mp hSz1)) hxDef

/-- End-to-end `HighOp → CoreOp` `decomposeGraph` SSA `WellFormed`ness preservation theorem!
    Directly proves that for ANY `WellFormed` `HighOp` graph `g` with standard BN/LN output arity,
    if `decomposeGraph g allowViewOps = .ok (g', elided)`, then `g'` is `WellFormed` —
    with ZERO `validateGraph` assumption! -/
theorem decomposeGraph_preserves_wellFormed
    (g : SSAGraph HighOp) (allowViewOps : Bool) (g' : SSAGraph CoreOp) (elided : Nat)
    (hwf : WellFormed g)
    (hArity : ValidHighOpOutputArity g)
    (hok : decomposeGraph g allowViewOps = .ok (g', elided)) :
    WellFormed g' := by
  unfold decomposeGraph at hok
  obtain ⟨finalSt, hF, hok⟩ := except_bind_ok hok
  rcases Prod.mk.inj (except_pure_ok hok) with ⟨rfl, _⟩
  let initSt : DecomposeState :=
    { outNodes := Array.mkEmpty g.nodes.size, aliases := #[], nextId := g.nextValueId, elidedCount := 0 }
  have hInitWf : WellFormed (decompGraph g initSt.outNodes) :=
    ⟨hwf.inputsDense, hwf.inputsPositive,
      by have hNd := hwf.uniqueIds; unfold SSAGraph.allDefinedIds at hNd ⊢
         change (g.inputIds ++ [].flatMap IRNode.outputIds).Nodup
         rw [List.flatMap_nil, List.append_nil]; exact (List.nodup_append.mp hNd).1,
      fun _ hi => by simp [initSt] at hi, fun _ hi => by simp [initSt] at hi, fun _ hv => by simp at hv⟩
  have hInitInv : DecompStepInv g 0 [] initSt.outNodes initSt.aliases initSt.nextId :=
    ⟨Nat.le_refl _, hInitWf,
      fun _ hv => Or.inl (by unfold SSAGraph.allDefinedIdsBefore; simpa [SSAGraph.allDefinedIds, SSAGraph.inputIds, decompGraph, initSt] using hv),
      fun _ h => by simp [initSt] at h, fun _ h => by simp [initSt] at h,
      fun v hv => by
        rw [lookupAlias_of_not_key initSt.aliases v (fun _ h => by simp [initSt] at h)]
        unfold SSAGraph.allDefinedIdsBefore at hv
        simpa [SSAGraph.allDefinedIds, SSAGraph.inputIds, decompGraph, initSt] using hv⟩
  have hFoldInv : ∀ rem k, k ≤ g.nodes.size → rem = g.nodes.size - k →
      ∀ st finalSt : DecomposeState, DecompStepInv g k [] st.outNodes st.aliases st.nextId →
        (g.nodes.toList.drop k).foldlM (decomposeNode g.inputs allowViewOps) st = .ok finalSt →
        DecompStepInv g g.nodes.size [] finalSt.outNodes finalSt.aliases finalSt.nextId := by
    intro rem; induction rem with
    | zero =>
      intro k hk hrem _ _ hI hF
      have hkEq := eq_of_le_of_sub_eq_zero hk hrem; subst hkEq
      rw [List.drop_eq_nil_of_le (Nat.le_of_eq Array.length_toList)] at hF
      exact (except_pure_ok hF) ▸ hI
    | succ r ih =>
      intro k _ hrem st finalSt hI hF
      have hkLt : k < g.nodes.size := Nat.lt_of_sub_pos (hrem ▸ Nat.zero_lt_succ r)
      have hDrop : g.nodes.toList.drop k = g.nodes[k] :: g.nodes.toList.drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (Array.length_toList.symm ▸ hkLt)]; rfl
      rw [hDrop, List.foldlM_cons] at hF
      obtain ⟨stMid, hStep, hF⟩ := except_bind_ok hF
      exact ih (k + 1) hkLt (by rw [Nat.sub_add_eq, ← hrem, Nat.add_sub_cancel]) stMid finalSt
        (decomposeNode_preserves_inv g allowViewOps hwf hArity k hkLt st stMid hI hStep) hF
  have hEnd := hFoldInv g.nodes.size 0 (Nat.zero_le _) rfl initSt finalSt hInitInv
    (by simpa [initSt, ← Array.foldlM_toList] using hF)
  refine redirectOutputs_preservesWF (decompGraph g finalSt.outNodes)
    (g.outputs.map (lookupAlias finalSt.aliases)) hEnd.wf fun v hv => ?_
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp (Array.toList_map ▸ hv)
  exact hEnd.priorCovered o (by
    unfold SSAGraph.allDefinedIdsBefore
    rw [List.take_of_length_le (Nat.le_of_eq Array.length_toList)]
    exact hwf.outputsValid o ho)

-- ============================================================================
-- 1B. Backend/ChannelSplit (SOK) Soundness & Semantic Equivalence
-- ============================================================================

private theorem sumSizes_append (xs ys : List Nat) :
    sumSizes (xs ++ ys) = sumSizes xs + sumSizes ys := by
  induction xs with
  | nil => simp [sumSizes]
  | cons _ _ ih => simp only [List.cons_append, sumSizes, ih, Nat.add_assoc]

private theorem sumSizes_balanced_aux (base rem : Nat) :
    ∀ n, sumSizes ((List.range n).map fun i => base + if i < rem then 1 else 0) =
      n * base + min n rem := by
  intro n; induction n with
  | zero => simp [sumSizes]
  | succ k ih =>
    rw [List.range_succ, List.map_append, sumSizes_append, ih]
    simp only [List.map_cons, List.map_nil, sumSizes, Nat.add_zero]
    rw [Nat.succ_mul, Nat.add_assoc (k * base), Nat.add_left_comm (min k rem) base, ← Nat.add_assoc]
    congr 1
    by_cases h : k < rem
    · simp only [h, ↓reduceIte, Nat.min_eq_left (Nat.le_of_lt h), Nat.min_eq_left h]
    · simp only [h, ↓reduceIte, Nat.add_zero, Nat.min_eq_right (Nat.le_of_not_lt h),
          Nat.min_eq_right (Nat.le_trans (Nat.le_of_not_lt h) (Nat.le_succ k))]

/-- `balancedSlices cout numSlices` has exact length `numSlices`. -/
theorem balancedSlices_length (cout numSlices : Nat) :
    (balancedSlices cout numSlices).length = numSlices := by
  simp [balancedSlices]

/-- Channel conservation: for any `numSlices > 0`, the widths produced by `balancedSlices`
    sum to `cout` identically. -/
theorem balancedSlices_sum (cout numSlices : Nat) (hPos : numSlices > 0) :
    sumSizes (balancedSlices cout numSlices) = cout := by
  unfold balancedSlices
  rw [sumSizes_balanced_aux, Nat.min_eq_right (Nat.le_of_lt (Nat.mod_lt cout hPos)),
      Nat.mul_comm, Nat.div_add_mod']

/-- Every slice width in `balancedSlices cout numSlices` is strictly positive whenever
    `0 < numSlices ≤ cout`. -/
theorem balancedSlices_pos (cout numSlices : Nat) (hPos : numSlices > 0) (hle : numSlices ≤ cout) :
    ∀ dc ∈ balancedSlices cout numSlices, dc > 0 := by
  intro dc hdc
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp (by unfold balancedSlices at hdc; exact hdc)
  exact Nat.lt_of_lt_of_le (Nat.div_pos hle hPos) (Nat.le_add_right _ _)

/-- Every slice width in `balancedSlices cout (ceilDiv cout bestDc)` is at most `bestDc`
    (guaranteeing every SOK channel slice satisfies the 64 KiB kernel chunk cap!). -/
theorem balancedSlices_le_cap (cout bestDc : Nat) (hCap : bestDc > 0) (hCout : cout > 0) :
    ∀ dc ∈ balancedSlices cout (ceilDiv cout bestDc), dc ≤ bestDc := by
  intro dc hdc
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp (by unfold balancedSlices at hdc; exact hdc)
  have hkPos : ceilDiv cout bestDc > 0 := by
    rw [StripHelpers.ceilDiv_eq_of_pos cout bestDc hCap]
    exact Nat.div_pos (Nat.sub_add_comm hCout ▸ Nat.le_add_left bestDc (cout - 1)) hCap
  have hProd := StripHelpers.ceilDiv_mul_ge (a := cout) hCap
  generalize ceilDiv cout bestDc = k at hkPos hProd ⊢
  by_cases hlt : cout < k * bestDc
  · have hDiv := Nat.div_lt_of_lt_mul hlt
    split
    · exact hDiv
    · exact Nat.le_of_lt hDiv
  · have hEq : cout = k * bestDc := Nat.le_antisymm hProd (Nat.le_of_not_lt hlt)
    rw [hEq, Nat.mul_div_cancel_left bestDc hkPos, Nat.mul_mod_right]; simp

/-- `prefixStartsAux` gives the exact start offset of every slice `i < sizes.length`
    as `acc + sumSizes (sizes.take i)`. -/
theorem prefixStartsAux_get (acc : Nat) (sizes : List Nat) :
    ∀ i (hi : i < sizes.length),
      (prefixStartsAux acc sizes)[i]'(by
        have hl : ∀ a l, (prefixStartsAux a l).length = l.length := by
          intro a l; induction l generalizing a with | nil => rfl | cons _ _ ih => simp [prefixStartsAux, ih]
        rw [hl]; exact hi) = acc + sumSizes (sizes.take i) := by
  induction sizes generalizing acc with
  | nil => intro _ hi; cases hi
  | cons sz _ ih =>
    intro i hi; cases i with
    | zero => simp [prefixStartsAux, sumSizes]
    | succ j =>
      simp only [prefixStartsAux, List.getElem_cons_succ, List.take_succ_cons, sumSizes]
      rw [ih (acc + sz) j (Nat.lt_of_succ_lt_succ hi), Nat.add_assoc]

/-- Exact unique channel owner theorem for SOK channel partitioning:
    for ANY channel `c < sumSizes sizes`, there exists a UNIQUE slice index `si < sizes.length`
    such that `c0 ≤ c < c0 + sizes[si]` where `c0 = sumSizes (sizes.take si)`. -/
theorem sok_channel_unique_owner (sizes : List Nat) (c : Nat) (hc : c < sumSizes sizes) :
    ∃ si : Nat, ∃ hsi : si < sizes.length,
      let c0 := sumSizes (sizes.take si)
      c0 ≤ c ∧ c < c0 + sizes[si] ∧
      ∀ sj (hsj : sj < sizes.length),
        sumSizes (sizes.take sj) ≤ c → c < sumSizes (sizes.take sj) + sizes[sj] → sj = si := by
  have hTakeMono : ∀ (l : List Nat) (a b : Nat) (hab : a < b) (hb : b ≤ l.length),
      sumSizes (l.take a) + l[a]'(Nat.lt_of_lt_of_le hab hb) ≤ sumSizes (l.take b) := by
    intro l; induction l with
    | nil => intro _ _ hab hb; exact absurd (Nat.lt_of_lt_of_le hab hb) (Nat.not_lt_zero _)
    | cons _ _ ihl =>
      intro a b hab hb; cases b with
      | zero => cases hab
      | succ b' => cases a with
        | zero => simp [sumSizes]
        | succ a' =>
          simp only [List.take_succ_cons, sumSizes, List.getElem_cons_succ, Nat.add_assoc]
          exact Nat.add_le_add_left (ihl a' b' (Nat.lt_of_succ_lt_succ hab) (Nat.le_of_succ_le_succ hb)) _
  suffices ∃ si : Nat, ∃ hsi : si < sizes.length,
      sumSizes (sizes.take si) ≤ c ∧ c < sumSizes (sizes.take si) + sizes[si] by
    obtain ⟨si, hsi, hlo, hhi⟩ := this
    refine ⟨si, hsi, hlo, hhi, fun sj hsj hloJ hhiJ => ?_⟩
    rcases Nat.lt_trichotomy sj si with hlt | rfl | hgt
    · exact absurd hhiJ (Nat.not_lt.mpr (Nat.le_trans (hTakeMono sizes sj si hlt (Nat.le_of_lt hsi)) hlo))
    · rfl
    · exact absurd hhi (Nat.not_lt.mpr (Nat.le_trans (hTakeMono sizes si sj hgt (Nat.le_of_lt hsj)) hloJ))
  induction sizes generalizing c with
  | nil => simp [sumSizes] at hc
  | cons sz _ ih =>
    by_cases h0 : c < sz
    · exact ⟨0, Nat.zero_lt_succ _, by simp [sumSizes], by simpa [sumSizes] using h0⟩
    · have hge := Nat.le_of_not_lt h0
      obtain ⟨si', hsi', hlo', hhi'⟩ := ih (c - sz) (Nat.sub_lt_left_of_lt_add hge hc)
      exact ⟨si' + 1, Nat.succ_lt_succ hsi',
        by simp only [List.take_succ_cons, sumSizes]; exact Nat.add_le_of_le_sub' hge hlo',
        by simp only [List.take_succ_cons, sumSizes, List.getElem_cons_succ, Nat.add_assoc]; exact (Nat.sub_lt_iff_lt_add' hge).mp hhi'⟩

/-- SOK fp16 weight slice bounds: extracting `[2 * c0 * cin * k2, 2 * (c0 + dc) * cin * k2)`
    from a weight tensor of size `2 * cout * cin * k2` stays strictly in-bounds and has
    exact byte size `2 * dc * cin * k2` whenever `c0 + dc ≤ cout`. -/
theorem sok_weight_slice_bounds (c0 dc cout cin k2 : Nat) (hBound : c0 + dc ≤ cout) :
    2 * c0 * cin * k2 ≤ 2 * (c0 + dc) * cin * k2 ∧
    2 * (c0 + dc) * cin * k2 ≤ 2 * cout * cin * k2 ∧
    2 * (c0 + dc) * cin * k2 - 2 * c0 * cin * k2 = 2 * dc * cin * k2 := by
  have h1 : 2 * (c0 + dc) * cin * k2 = 2 * c0 * cin * k2 + 2 * dc * cin * k2 := by
    rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
  exact ⟨h1 ▸ Nat.le_add_right _ _,
    Nat.mul_le_mul_right k2 (Nat.mul_le_mul_right cin (Nat.mul_le_mul_left 2 hBound)),
    h1 ▸ Nat.add_sub_cancel_left _ _⟩

/-- SOK bias slice bounds: extracting `[2 * c0, 2 * (c0 + dc))` from a bias vector of
    size `2 * cout` stays strictly in-bounds and has exact byte size `2 * dc`. -/
theorem sok_bias_slice_bounds (c0 dc cout : Nat) (hBound : c0 + dc ≤ cout) :
    2 * c0 ≤ 2 * (c0 + dc) ∧ 2 * (c0 + dc) ≤ 2 * cout ∧ 2 * (c0 + dc) - 2 * c0 = 2 * dc := by
  have h1 : 2 * (c0 + dc) = 2 * c0 + 2 * dc := Nat.mul_add 2 c0 dc
  exact ⟨h1 ▸ Nat.le_add_right _ _, Nat.mul_le_mul_left 2 hBound, h1 ▸ Nat.add_sub_cancel_left _ _⟩

/-- Every existing node in `g` has `opWeightGroupId ≤ maxExistingWeightGroupId g`. -/
theorem opWeightGroupId_le_maxExisting (g : SSAGraph AneOp) :
    ∀ nd ∈ g.nodes.toList, opWeightGroupId nd.op ≤ maxExistingWeightGroupId g := by
  intro nd hnd; unfold maxExistingWeightGroupId; rw [← Array.foldl_toList]
  exact list_foldl_max_ge_mem (fun n => opWeightGroupId n.op) g.nodes.toList 0 hnd

/-- Fresh SOK `weightGroupId` allocation (`maxExistingWeightGroupId g + 1 + si`) is strictly
    greater than every pre-existing `weightGroupId` in `g`, strictly non-zero, and injective
    across all slices `si ≠ sj` (preventing `__KERN_0` cache collisions!). -/
theorem sok_fresh_weightGroupId_distinct (g : SSAGraph AneOp) (si sj : Nat) :
    let base := maxExistingWeightGroupId g + 1
    (base + si > 0) ∧
    (∀ nd ∈ g.nodes.toList, opWeightGroupId nd.op < base + si) ∧
    (base + si = base + sj → si = sj) :=
  ⟨Nat.add_pos_left (Nat.succ_pos _) si,
   fun nd hnd => Nat.lt_of_le_of_lt (opWeightGroupId_le_maxExisting g nd hnd)
     (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)),
   Nat.add_left_cancel⟩

/-- `concatLookup` along axis 1 on channel-sliced 4D tensors `[1, dc_i, H, W]` recovers the
    exact slice tensor and local channel index `c - sum(dc_0 .. dc_{si-1})`! -/
theorem concatLookup_channel_slices {α : Type} (h w : Nat) :
    ∀ (ts : List (TensorVal α)) (c : Nat),
      (∀ t ∈ ts, ∃ dc, t.shape = [1, dc, h, w]) →
      c < ts.foldl (fun acc t => acc + t.shape.getD 1 0) 0 →
      ∃ si : Nat, ∃ hsi : si < ts.length,
        let c0 := (ts.take si).foldl (fun acc t => acc + t.shape.getD 1 0) 0
        c0 ≤ c ∧ c < c0 + ts[si].shape.getD 1 0 ∧
        concatLookup 1 ts c = some (ts[si], c - c0) := by
  have hFoldAdd : ∀ (l : List (TensorVal α)) (init : Nat),
      l.foldl (fun acc t => acc + t.shape.getD 1 0) init =
      init + l.foldl (fun acc t => acc + t.shape.getD 1 0) 0 := by
    intro l; induction l with
    | nil => exact fun _ => (Nat.add_zero _).symm
    | cons x _ ih =>
      intro init; simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + x.shape.getD 1 0), ih (x.shape.getD 1 0), Nat.add_assoc]
  intro ts; induction ts with
  | nil => intro _ _ hc; simp at hc
  | cons t rest ih =>
    intro c hSh hc
    simp only [List.foldl_cons, Nat.zero_add] at hc
    rw [hFoldAdd rest (t.shape.getD 1 0)] at hc
    by_cases hlt : c < t.shape.getD 1 0
    · exact ⟨0, Nat.zero_lt_succ _, Nat.zero_le _, by simpa using hlt,
             by unfold concatLookup; simp only [hlt, ↓reduceIte]; rfl⟩
    · have hge := Nat.le_of_not_lt hlt
      obtain ⟨si', hsi', hlo', hhi', hlook'⟩ :=
        ih (c - t.shape.getD 1 0) (fun x hx => hSh x (List.mem_cons_of_mem _ hx)) (Nat.sub_lt_left_of_lt_add hge hc)
      have hTakeC0 : ((t :: rest).take (si' + 1)).foldl (fun acc x => acc + x.shape.getD 1 0) 0 =
          t.shape.getD 1 0 + (rest.take si').foldl (fun acc x => acc + x.shape.getD 1 0) 0 := by
        simp only [List.take_succ_cons, List.foldl_cons, Nat.zero_add]
        exact hFoldAdd (rest.take si') (t.shape.getD 1 0)
      refine ⟨si' + 1, Nat.succ_lt_succ hsi', hTakeC0 ▸ Nat.add_le_of_le_sub' hge hlo',
        by rw [hTakeC0, List.getElem_cons_succ, Nat.add_assoc]; exact (Nat.sub_lt_iff_lt_add' hge).mp hhi', ?_⟩
      rw [hTakeC0, List.getElem_cons_succ]; unfold concatLookup; simp only [hlt, ↓reduceIte, hlook']
      exact congrArg some (Prod.ext rfl (Nat.sub_sub c _ _))

private theorem unflatten_4d_eq (C H W c y x : Nat) (hc : c < C) (hy : y < H) (hx : x < W) :
    unflatten [1, C, H, W] (c * (H * W) + y * W + x) = [0, c, y, x] := by
  have hYW : y * W + x < H * W := mul_add_lt_mul hy hx
  have hAll : c * (H * W) + (y * W + x) < C * (H * W) := mul_add_lt_mul hc hYW
  simp only [unflatten, shapeProd, Nat.mul_one, Nat.add_assoc,
    Nat.div_eq_of_lt hAll, Nat.mod_eq_of_lt hAll,
    mul_add_div hYW, mul_add_mod hYW, mul_add_div hx, mul_add_mod hx, Nat.div_one]

/-- End-to-end SOK semantic equivalence on polymorphic `TensorVal α`:
    concatenating channel slices `ts` of shapes `[1, dc_i, H, W]` with `dc_i > 0` and
    `sum(dc_i) = cout` via `evalConcat 1 ts` succeeds, yields exact output shape `[1, cout, H, W]`,
    AND for EVERY valid coordinate `(c, y, x)` (`c < cout, y < h, x < w`),
    `out.data` at `[0, c, y, x]` equals `ts[si].data` at `[0, c - c0, y, x]` for the unique
    channel-slice owner `si`! -/
theorem sok_evalConcat_shape_and_elements {α : Type} (h w cout : Nat)
    (hh : h > 0) (hw : w > 0)
    (ts : List (TensorVal α)) (hne : ts ≠ [])
    (hShapes : ∀ t ∈ ts, ∃ dc > 0, t.shape = [1, dc, h, w])
    (hSum : ts.foldl (fun acc t => acc + t.shape.getD 1 0) 0 = cout) :
    ∃ out, evalConcat 1 ts = some out ∧ out.shape = [1, cout, h, w] ∧
      ∀ (c y x : Nat) (hc : c < cout) (hy : y < h) (hx : x < w)
        (hOutLt : c * (h * w) + y * w + x < shapeProd out.shape),
        ∃ si : Nat, ∃ hsi : si < ts.length,
          let c0 := (ts.take si).foldl (fun acc t => acc + t.shape.getD 1 0) 0
          c0 ≤ c ∧ c < c0 + ts[si].shape.getD 1 0 ∧
          ∃ hInLt : (c - c0) * (h * w) + y * w + x < shapeProd ts[si].shape,
            out.data ⟨c * (h * w) + y * w + x, hOutLt⟩ =
            ts[si].data ⟨(c - c0) * (h * w) + y * w + x, hInLt⟩ := by
  cases ts with
  | nil => exact absurd rfl hne
  | cons t0 rest =>
    obtain ⟨dc0, hdc0, ht0⟩ := hShapes t0 List.mem_cons_self
    have hr : t0.shape.length = 4 := by rw [ht0]; rfl
    have hRange4 : List.range 4 = [0, 1, 2, 3] := rfl
    have ht0Pos : t0.shape.all (· > 0) = true := by rw [ht0]; simp [hh, hw, hdc0]
    have hCompat : (t0 :: rest).all (fun t =>
        t.shape.length == t0.shape.length && t.shape.all (· > 0) &&
        (List.range t0.shape.length).all (fun i => i == 1 || t.shape.getD i 0 == t0.shape.getD i 0)) = true :=
      List.all_eq_true.mpr fun t ht => by
        obtain ⟨dc, hdc, hts⟩ := hShapes t ht; rw [hr, hRange4, hts, ht0]; simp [hh, hw, hdc]
    have hN0 : 0 < shapeProd t0.shape := by
      rw [ht0]; simp only [shapeProd, Nat.mul_one, Nat.one_mul]; exact Nat.mul_pos hdc0 (Nat.mul_pos hh hw)
    have hOutShape : (List.range t0.shape.length).map (fun i =>
        if i == 1 then (t0 :: rest).foldl (fun acc t => acc + t.shape.getD 1 0) 0
        else t0.shape.getD i 0) = [1, cout, h, w] := by rw [hSum, hr, hRange4, ht0]; simp
    unfold evalConcat; dsimp only
    rw [show (decide (1 ≥ t0.shape.length)) = false by rw [hr]; rfl, ht0Pos]
    simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hCompat, hN0, ↓reduceDIte]
    refine ⟨_, rfl, hOutShape, fun c y x hc hy hx hOutLt => ?_⟩
    obtain ⟨si, hsi, hlo, hhi, hLook⟩ :=
      concatLookup_channel_slices h w (t0 :: rest) c (fun t ht => let ⟨dc, _, hs⟩ := hShapes t ht; ⟨dc, hs⟩) (hSum.symm ▸ hc)
    obtain ⟨dcsi, _, hTsi⟩ := hShapes (t0 :: rest)[si] (List.getElem_mem hsi)
    let c0 := ((t0 :: rest).take si).foldl (fun acc t => acc + t.shape.getD 1 0) 0
    have hLoc : c - c0 < dcsi := Nat.sub_lt_left_of_lt_add hlo ((by rw [hTsi]; rfl : (t0 :: rest)[si].shape.getD 1 0 = dcsi) ▸ hhi)
    have hInLt : (c - c0) * (h * w) + y * w + x < shapeProd (t0 :: rest)[si].shape := by
      rw [hTsi]; simp only [shapeProd, Nat.mul_one, Nat.one_mul, Nat.add_assoc]; exact mul_add_lt_mul hLoc (mul_add_lt_mul hy hx)
    refine ⟨si, hsi, hlo, hhi, hInLt, ?_⟩
    dsimp only
    rw [show unflatten _ (c * (h * w) + y * w + x) = [0, c, y, x] by rw [hOutShape]; exact unflatten_4d_eq cout h w c y x hc hy hx,
        show [0, c, y, x].getD 1 0 = c from rfl, hLook]
    dsimp only
    rw [show (List.range t0.shape.length).map (fun i => if i == 1 then c - c0 else [0, c, y, x].getD i 0) = [0, c - c0, y, x] by rw [hr, hRange4]; rfl]
    simp only [show flatIndex (t0 :: rest)[si].shape [0, c - c0, y, x] = (c - c0) * (h * w) + y * w + x by rw [hTsi]; simp [flatIndex, shapeProd, Nat.add_assoc], hInLt, ↓reduceDIte]; rfl

-- ============================================================================
-- 1C. Backend/Cascade Rolling Strip-Unrolling Index Soundness
-- ============================================================================

/-- Every H-strip (or W-strip) window `stripOutBand full step s` for `s < ceilDiv full step`
    is non-empty and strictly within `[0, full]`. -/
theorem stripOutBand_valid (full step s : Nat) (hFull : full > 0) (hStep : step > 0)
    (hs : s < ceilDiv full step) :
    let (lo, hi) := stripOutBand full step s
    lo < hi ∧ hi ≤ full ∧ hi - lo ≤ step := by
  have _ := hFull
  have hlt := StripHelpers.stripOutBand_lt_full hStep hs
  simp only [stripOutBand]
  exact ⟨Nat.lt_min.mpr ⟨hlt, Nat.lt_add_of_pos_right hStep⟩, Nat.min_le_left _ _,
    Nat.le_trans (Nat.sub_le_sub_right (Nat.min_le_right _ _) _) (Nat.le_of_eq (Nat.add_sub_cancel_left _ _))⟩

/-- Adjacent strips are strictly contiguous: strip `s` ends at the exact row where strip `s + 1` begins. -/
theorem stripOutBand_contiguous (full step s : Nat) (hStep : step > 0)
    (hs : s + 1 < ceilDiv full step) :
    (stripOutBand full step s).2 = (stripOutBand full step (s + 1)).1 := by
  have hNextLt := StripHelpers.stripOutBand_lt_full hStep hs
  rw [Nat.succ_mul] at hNextLt
  simp only [stripOutBand, Nat.succ_mul]
  exact Nat.min_eq_right (Nat.le_of_lt hNextLt)

/-- Distinct strips `s1 < s2` are strictly pairwise disjoint (`hi(s1) ≤ lo(s2)`). -/
theorem stripOutBand_pairwise_disjoint (full step s1 s2 : Nat) (hlt : s1 < s2) :
    (stripOutBand full step s1).2 ≤ (stripOutBand full step s2).1 :=
  Nat.le_trans (Nat.min_le_right _ _) (Nat.succ_mul s1 step ▸ Nat.mul_le_mul_right step hlt)

/-- Exact unique row/column coverage: every output index `r ∈ [0, full)` belongs to
    a UNIQUE strip `s = r / step < ceilDiv full step` with `lo(s) ≤ r < hi(s)`. -/
theorem stripOutBand_unique_coverage (full step r : Nat) (hStep : step > 0) (hr : r < full) :
    let s := r / step
    s < ceilDiv full step ∧
    (stripOutBand full step s).1 ≤ r ∧ r < (stripOutBand full step s).2 ∧
    ∀ s', (stripOutBand full step s').1 ≤ r → r < (stripOutBand full step s').2 → s' = s := by
  intro s
  have hDivMod : s * step + r % step = r := Nat.div_add_mod' r step
  have hModLt : r % step < step := Nat.mod_lt r hStep
  have hsLt : s < ceilDiv full step := by
    rw [StripHelpers.ceilDiv_eq_of_pos full step hStep]
    have h1 : r + 1 + (step - 1) ≤ full + (step - 1) := Nat.add_le_add_right hr (step - 1)
    rw [Nat.add_assoc, Nat.add_sub_of_le hStep, ← Nat.add_sub_assoc hStep] at h1
    have hDiv := Nat.div_le_div_right (c := step) h1
    rwa [Nat.add_div_right r hStep] at hDiv
  refine ⟨hsLt, hDivMod ▸ Nat.le_add_right _ _,
    Nat.lt_min.mpr ⟨hr, hDivMod ▸ Nat.add_lt_add_left hModLt _⟩, fun s' hlo hhi => ?_⟩
  rcases Nat.lt_trichotomy s' s with hlt | rfl | hgt
  · exact absurd hhi (Nat.not_lt.mpr (Nat.le_trans (stripOutBand_pairwise_disjoint full step s' s hlt) (hDivMod ▸ Nat.le_add_right _ _)))
  · rfl
  · exact absurd (Nat.lt_min.mpr ⟨hr, hDivMod ▸ Nat.add_lt_add_left hModLt _⟩)
      (Nat.not_lt.mpr (Nat.le_trans (stripOutBand_pairwise_disjoint full step s s' hgt) hlo))

/-- The sum of strip heights `(hi - lo)` across all `s ∈ [0, ceilDiv full step)` equals `full`. -/
theorem stripOutBand_total_sum (full step : Nat) (hStep : step > 0) :
    ((List.range (ceilDiv full step)).map fun s =>
      (stripOutBand full step s).2 - (stripOutBand full step s).1).sum = full := by
  have hPrefix : ∀ k, ((List.range k).map fun s =>
      (stripOutBand full step s).2 - (stripOutBand full step s).1).sum = min full (k * step) := by
    intro k; induction k with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, stripOutBand, Nat.succ_mul]
      by_cases h : m * step ≤ full
      · rw [Nat.min_eq_right h, Nat.add_sub_of_le (Nat.le_min.mpr ⟨h, Nat.le_add_right _ _⟩)]
      · have hgt := Nat.le_of_not_le h
        rw [Nat.min_eq_left hgt, Nat.min_eq_left (Nat.le_trans hgt (Nat.le_add_right _ _)),
            Nat.sub_eq_zero_of_le hgt, Nat.add_zero]
  rw [hPrefix]; exact Nat.min_eq_left (StripHelpers.ceilDiv_mul_ge hStep)

private theorem haloInBand_fst (hFull rad lo hi : Nat) :
    (haloInBand hFull rad lo hi).1 = lo - rad := by
  unfold haloInBand; dsimp only; split
  · rfl
  · exact (Nat.sub_eq_zero_of_le (Nat.le_of_not_le ‹_›)).symm

/-- Every halo input interval `haloInBand hFull rad lo hi` is non-empty, stays strictly within
    `[0, hFull]`, and encloses `[lo, hi)`. -/
theorem haloInBand_in_bounds (hFull rad lo hi : Nat) (hNonEmpty : lo < hi) (hHi : hi ≤ hFull) :
    let (inLo, inHi) := haloInBand hFull rad lo hi
    inLo ≤ lo ∧ hi ≤ inHi ∧ inLo < inHi ∧ inHi ≤ hFull := by
  have hLo : (haloInBand hFull rad lo hi).1 ≤ lo := haloInBand_fst hFull rad lo hi ▸ Nat.sub_le lo rad
  have hHiLe : hi ≤ (haloInBand hFull rad lo hi).2 := Nat.le_min.mpr ⟨hHi, Nat.le_add_right hi rad⟩
  exact ⟨hLo, hHiLe, Nat.lt_of_le_of_lt hLo (Nat.lt_of_lt_of_le hNonEmpty hHiLe), Nat.min_le_left _ _⟩

/-- Exact 3x3 strip output-height preservation: for `rad = 1`, `lo < hi ≤ hFull`,
    `inH = inHi - inLo` with top padding `pt = stripPadTop lo` and bottom padding
    `pb = stripPadBot hi hFull` satisfies `inH + pt + pb = (hi - lo) + 2` identically! -/
theorem conv3x3_strip_pad_exact_height (hFull lo hi : Nat) (hNonEmpty : lo < hi) (hHi : hi ≤ hFull) :
    let (inLo, inHi) := haloInBand hFull 1 lo hi
    let pt := stripPadTop lo
    let pb := stripPadBot hi hFull
    (inHi - inLo) + pt + pb = (hi - lo) + 2 := by
  have hFst := haloInBand_fst hFull 1 lo hi
  have hInLoLe : (haloInBand hFull 1 lo hi).1 ≤ (haloInBand hFull 1 lo hi).2 :=
    Nat.le_of_lt (haloInBand_in_bounds hFull 1 lo hi hNonEmpty hHi).2.2.1
  have hTop : lo + stripPadTop lo = (lo - 1) + 1 := by cases lo with | zero => rfl | succ _ => simp [stripPadTop]
  have hBot : min hFull (hi + 1) + stripPadBot hi hFull = hi + 1 := by
    by_cases hEq : hi = hFull
    · subst hEq; simp [stripPadBot, Nat.min_eq_left (Nat.le_succ _)]
    · simp [stripPadBot, hEq, Nat.min_eq_right (Nat.lt_of_le_of_ne hHi hEq)]
  apply Nat.add_right_cancel (m := (haloInBand hFull 1 lo hi).1)
  have hL : (haloInBand hFull 1 lo hi).2 - (haloInBand hFull 1 lo hi).1 + stripPadTop lo + stripPadBot hi hFull +
      (haloInBand hFull 1 lo hi).1 = hi + 1 + stripPadTop lo := by
    rw [Nat.add_right_comm _ (stripPadBot hi hFull), Nat.add_right_comm _ (stripPadTop lo),
        Nat.sub_add_cancel hInLoLe, Nat.add_right_comm _ (stripPadTop lo)]; exact congrArg (· + stripPadTop lo) hBot
  have hR : (hi - lo) + 2 + (haloInBand hFull 1 lo hi).1 = hi + 1 + stripPadTop lo := by
    rw [hFst, show (hi - lo) + 2 + (lo - 1) = (hi - lo) + ((lo - 1) + 1) + 1 by
          rw [Nat.add_assoc, Nat.add_right_comm 1 1 (lo - 1), Nat.add_comm 1 (lo - 1), ← Nat.add_assoc],
        ← hTop, ← Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt hNonEmpty), Nat.add_right_comm]
  exact hL.trans hR.symm

/-- Exact 3x3 strip boundary tap soundness: for every output row `r ∈ [lo, hi)` and vertical
    kernel tap `dr ∈ {0, 1, 2}`:
    - top-boundary zero padding occurs iff `r = 0 ∧ dr = 0` (matching `stripPadTop lo = 1`),
    - bottom-boundary zero padding occurs iff `r = hFull - 1 ∧ dr = 2` (matching `stripPadBot hi hFull = 1`),
    - every non-padded tap row `r + dr - 1` lies strictly inside `[inLo, inHi) ⊆ [0, hFull)`! -/
theorem conv3x3_strip_tap_in_bounds (hFull lo hi r dr : Nat)
    (hHi : hi ≤ hFull) (hLoR : lo ≤ r) (hRHi : r < hi) (hDr : dr ≤ 2) :
    let (inLo, inHi) := haloInBand hFull 1 lo hi
    (r = 0 ∧ dr = 0 ∧ stripPadTop lo = 1) ∨
    (r + 1 = hFull ∧ dr = 2 ∧ stripPadBot hi hFull = 1) ∨
    (1 ≤ r + dr ∧ inLo ≤ r + dr - 1 ∧ r + dr - 1 < inHi ∧ r + dr - 1 < hFull) := by
  have hInLo : (if lo ≥ 1 then lo - 1 else 0) = lo - 1 := haloInBand_fst hFull 1 lo hi
  have hRF : r < hFull := Nat.lt_of_lt_of_le hRHi hHi
  match dr with
  | 0 => cases r with
    | zero => exact Or.inl ⟨rfl, rfl, by rw [Nat.le_zero.mp hLoR]; rfl⟩
    | succ r' =>
      exact Or.inr (Or.inr ⟨Nat.succ_pos _, by rw [hInLo, Nat.add_zero, Nat.add_sub_cancel]; exact Nat.sub_le_sub_right hLoR 1,
        by rw [Nat.add_zero, Nat.add_sub_cancel]; exact Nat.lt_min.mpr ⟨Nat.lt_trans (Nat.lt_succ_self r') hRF, Nat.lt_trans (Nat.lt_succ_self r') (Nat.lt_succ_of_lt hRHi)⟩,
        Nat.lt_trans (Nat.lt_succ_self r') hRF⟩)
  | 1 =>
    exact Or.inr (Or.inr ⟨Nat.le_add_left 1 r, by rw [hInLo, Nat.add_sub_cancel]; exact Nat.le_trans (Nat.sub_le lo 1) hLoR,
      by rw [Nat.add_sub_cancel]; exact Nat.lt_min.mpr ⟨hRF, Nat.lt_succ_of_lt hRHi⟩, hRF⟩)
  | 2 =>
    by_cases hEnd : r + 1 = hFull
    · exact Or.inr (Or.inl ⟨hEnd, rfl, by simp [stripPadBot, Nat.le_antisymm hHi (hEnd ▸ hRHi)]⟩)
    · have hR1Lt : r + 1 < hFull := Nat.lt_of_le_of_ne hRF hEnd
      exact Or.inr (Or.inr ⟨Nat.le_add_left 1 (r + 1), by rw [hInLo, show r + 2 - 1 = r + 1 from rfl]; exact Nat.le_trans (Nat.sub_le lo 1) (Nat.le_trans hLoR (Nat.le_succ r)),
        by rw [show r + 2 - 1 = r + 1 from rfl]; exact Nat.lt_min.mpr ⟨hR1Lt, Nat.succ_lt_succ hRHi⟩, hR1Lt⟩)
  | n + 3 => exact absurd hDr (Nat.not_le.mpr (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos n))))

/-- Rolling halo-stitch height exactness: in `unrollRollingHaloCascade` (`hOut ≥ 2`, `sCount > 1`),
    for every strip `s < sCount`, the stitched tensor height
    `(if s > 0 then 1 else 0) + (y1 - y0) + (if s + 1 < sCount then 1 else 0)` equals the exact
    3x3 halo input height `inHi - inLo` of `haloInBand hFull 1 y0 y1`, and both neighbor halo
    slices (bottom row of strip `s - 1`, top row of strip `s + 1`) are strictly in-bounds! -/
theorem rollingHalo_stitch_bounds (hFull hOut s : Nat) (hFullPos : hFull > 0)
    (hOutGe2 : hOut ≥ 2) (hs : s < ceilDiv hFull hOut) :
    let sCount := ceilDiv hFull hOut
    let (y0, y1) := stripOutBand hFull hOut s
    let (inLo, inHi) := haloInBand hFull 1 y0 y1
    let stitchH := (if s > 0 then 1 else 0) + (y1 - y0) + (if s + 1 < sCount then 1 else 0)
    stitchH = inHi - inLo ∧
    (s > 0 → (stripOutBand hFull hOut (s - 1)).2 - (stripOutBand hFull hOut (s - 1)).1 ≥ 1) ∧
    (s + 1 < sCount → (stripOutBand hFull hOut (s + 1)).2 - (stripOutBand hFull hOut (s + 1)).1 ≥ 1) := by
  have hStepPos : hOut > 0 := Nat.lt_trans Nat.zero_lt_one hOutGe2
  have hCur := stripOutBand_valid hFull hOut s hFullPos hStepPos hs
  refine ⟨?_,
    fun _ => Nat.sub_pos_of_lt (stripOutBand_valid hFull hOut (s - 1) hFullPos hStepPos (Nat.lt_of_le_of_lt (Nat.sub_le s 1) hs)).1,
    fun hn => Nat.sub_pos_of_lt (stripOutBand_valid hFull hOut (s + 1) hFullPos hStepPos hn).1⟩
  have hTopEq : (if s > 0 then 1 else 0) = (stripOutBand hFull hOut s).1 - (haloInBand hFull 1 (stripOutBand hFull hOut s).1 (stripOutBand hFull hOut s).2).1 := by
    rw [haloInBand_fst]
    cases s with
    | zero => simp [stripOutBand]
    | succ s' => simp only [Nat.succ_pos, ↓reduceIte, stripOutBand]; exact (Nat.sub_sub_self (Nat.mul_pos (Nat.succ_pos s') hStepPos)).symm
  have hBotIff : (s + 1 < ceilDiv hFull hOut) ↔ (stripOutBand hFull hOut s).2 < hFull := by
    constructor
    · intro hnext; rw [stripOutBand_contiguous hFull hOut s hStepPos hnext]
      have hV := stripOutBand_valid hFull hOut (s + 1) hFullPos hStepPos hnext
      exact Nat.lt_of_lt_of_le hV.1 hV.2.1
    · intro hlt; simp only [stripOutBand] at hlt
      have hNextLt : (s + 1) * hOut < hFull := by
        rw [Nat.succ_mul]
        by_cases hle : hFull ≤ s * hOut + hOut
        · rw [Nat.min_eq_left hle] at hlt; exact absurd hlt (Nat.lt_irrefl _)
        · exact Nat.lt_of_not_le hle
      have hCov := (stripOutBand_unique_coverage hFull hOut ((s + 1) * hOut) hStepPos hNextLt).1
      rwa [Nat.mul_div_cancel (s + 1) hStepPos] at hCov
  have hBotEq : (if s + 1 < ceilDiv hFull hOut then 1 else 0) =
      (haloInBand hFull 1 (stripOutBand hFull hOut s).1 (stripOutBand hFull hOut s).2).2 - (stripOutBand hFull hOut s).2 := by
    by_cases hn : s + 1 < ceilDiv hFull hOut
    · have hLt : (stripOutBand hFull hOut s).2 + 1 ≤ hFull := hBotIff.mp hn
      simp only [hn, ↓reduceIte, haloInBand, Nat.min_eq_right hLt, Nat.add_sub_cancel_left]
    · have hEq : (stripOutBand hFull hOut s).2 = hFull :=
        Nat.le_antisymm hCur.2.1 (Nat.le_of_not_lt fun h => hn (hBotIff.mpr h))
      simp only [hn, ↓reduceIte, haloInBand, hEq, Nat.min_eq_left (Nat.le_succ _), Nat.sub_self]
  have hHalo := haloInBand_in_bounds hFull 1 (stripOutBand hFull hOut s).1 (stripOutBand hFull hOut s).2 hCur.1 hCur.2.1
  rw [hTopEq, hBotEq, show min hFull (s * hOut + hOut) - s * hOut =
        (stripOutBand hFull hOut s).2 - (stripOutBand hFull hOut s).1 from rfl]
  exact (congrArg (· + _) (Nat.add_comm _ _ ▸ Nat.sub_add_sub_cancel (Nat.le_of_lt hCur.1) hHalo.1)).trans
    (Nat.add_comm _ _ ▸ Nat.sub_add_sub_cancel hHalo.2.1 (Nat.le_trans hHalo.1 (Nat.le_of_lt hCur.1)))

private theorem rollingHaloLayerLagsAux_spec (radii : Array Nat) :
    ∀ rem l accLag (acc : Array Nat),
      rem = radii.size - l → l ≤ radii.size → acc.size = l →
      (l > 0 → acc[l - 1]! = accLag) →
      (∀ j, j < acc.size → j > 0 →
        acc[j]! = acc[j - 1]! + (if radii[j]! > 0 then 1 else 0)) →
      let res := rollingHaloLayerLagsAux radii l accLag acc
      res.size = radii.size ∧
      ∀ j, j < res.size → j > 0 →
        res[j]! = res[j - 1]! + (if radii[j]! > 0 then 1 else 0) := by
  intro rem; induction rem with
  | zero =>
    intro l _ _ hrem hl hsz _ hRec
    have hlEq := eq_of_le_of_sub_eq_zero hl hrem; subst hlEq
    unfold rollingHaloLayerLagsAux; simp only [Nat.lt_irrefl, ↓reduceDIte]; exact ⟨hsz, hRec⟩
  | succ r ih =>
    intro l accLag acc hrem _ hsz hLast hRec
    have hlLt : l < radii.size := Nat.lt_of_sub_pos (hrem ▸ Nat.zero_lt_succ r)
    unfold rollingHaloLayerLagsAux; simp only [hlLt, ↓reduceDIte]
    let nextLag := if l > 0 && radii[l] > 0 then accLag + 1 else accLag
    apply ih (l + 1) nextLag (acc.push nextLag)
      (by rw [Nat.sub_add_eq, ← hrem, Nat.add_sub_cancel]) hlLt (by rw [Array.size_push, hsz])
    · intro _; simp only [Nat.add_sub_cancel]
      rw [getElem!_pos _ l (by rw [Array.size_push, hsz]; exact Nat.lt_succ_self l)]
      simpa [hsz] using (Array.getElem_push_eq (xs := acc) (x := nextLag))
    · intro j hj hjPos; rw [Array.size_push] at hj
      by_cases hjl : j < acc.size
      · have hjPrev : j - 1 < acc.size := Nat.lt_trans (Nat.sub_lt hjPos Nat.zero_lt_one) hjl
        rw [getElem!_pos _ j (Array.size_push nextLag ▸ Nat.lt_succ_of_lt hjl),
            getElem!_pos _ (j - 1) (Array.size_push nextLag ▸ Nat.lt_succ_of_lt hjPrev),
            Array.getElem_push_lt hjl, Array.getElem_push_lt hjPrev]
        simpa [getElem!_pos acc j hjl, getElem!_pos acc (j - 1) hjPrev] using hRec j hjl hjPos
      · have hjEq := Nat.eq_of_le_of_lt_succ (Nat.le_of_not_lt hjl) hj; subst hjEq
        have hlPos : l > 0 := hsz ▸ hjPos
        have hPrev : acc.size - 1 < acc.size := Nat.sub_lt hjPos Nat.zero_lt_one
        rw [getElem!_pos _ acc.size (Array.size_push nextLag ▸ Nat.lt_succ_self _),
            getElem!_pos _ (acc.size - 1) (Array.size_push nextLag ▸ Nat.lt_succ_of_lt hPrev),
            Array.getElem_push_eq, Array.getElem_push_lt hPrev,
            show acc[acc.size - 1] = accLag by rw [← getElem!_pos acc (acc.size - 1) hPrev, hsz]; exact hLast hlPos,
            hsz, getElem!_pos radii l hlLt]
        by_cases hRad : radii[l] > 0 <;> simp [nextLag, hlPos, hRad]

/-- Exact size and recurrence of `Vane.Backend.Cascade.rollingHaloLayerLags` (called directly by
    `unrollRollingHaloCascade`). -/
theorem rollingHaloLayerLags_spec (radii : Array Nat) :
    (rollingHaloLayerLags radii).size = radii.size ∧
    ∀ l, l < radii.size → l > 0 →
      (rollingHaloLayerLags radii)[l]! =
        (rollingHaloLayerLags radii)[l - 1]! + (if radii[l]! > 0 then 1 else 0) := by
  unfold rollingHaloLayerLags
  have h := rollingHaloLayerLagsAux_spec radii radii.size 0 0 (Array.mkEmpty radii.size)
    rfl (Nat.zero_le _) (by simp) (fun h0 => nomatch h0) (fun _ h => by simp at h)
  exact ⟨h.1, fun l hl hlPos => h.2 l (h.1 ▸ hl) hlPos⟩

/-- Wavefront def-before-use soundness directly on `rollingHaloLayerLags` & `rollingHaloWave`
    (called by `unrollRollingHaloCascade`):
    for any layer `l > 0` (`l < radii.size`) executing strip `s` at `(wave = rollingHaloWave lags l s, layer = l)`:
    - when `radii[l] = 0`, strip `s` of layer `l - 1` ran at the same wave with strictly earlier layer `l - 1 < l`;
    - when `radii[l] > 0`, strips `s - 1` (if `s > 0`), `s`, and `s + 1` of layer `l - 1` ALL ran
      strictly earlier in lexicographic `(wave, layer)` order! -/
theorem rollingHalo_wavefront_def_before_use (radii : Array Nat) (l s : Nat)
    (hlPos : l > 0) (hlLt : l < radii.size) :
    let lags := rollingHaloLayerLags radii
    let curWave := rollingHaloWave lags l s
    (radii[l]! = 0 → rollingHaloWave lags (l - 1) s = curWave ∧ l - 1 < l) ∧
    (radii[l]! > 0 →
      (s > 0 → rollingHaloWave lags (l - 1) (s - 1) < curWave) ∧
      (rollingHaloWave lags (l - 1) s < curWave) ∧
      (rollingHaloWave lags (l - 1) (s + 1) = curWave ∧ l - 1 < l)) := by
  have hRec := (rollingHaloLayerLags_spec radii).2 l hlLt hlPos
  have hlPrev : l - 1 < l := Nat.sub_lt hlPos Nat.zero_lt_one
  dsimp only [rollingHaloWave]
  refine ⟨fun h0 => ?_, fun hpos => ?_⟩
  · rw [hRec]; simp only [h0, Nat.lt_irrefl, ↓reduceIte, Nat.add_zero]; exact ⟨trivial, hlPrev⟩
  · rw [hRec]; simp only [hpos, ↓reduceIte]
    exact ⟨fun hs => Nat.lt_trans (Nat.add_lt_add_right (Nat.sub_lt hs Nat.zero_lt_one) _) (Nat.lt_succ_self _),
      Nat.lt_succ_self _, (Nat.add_right_comm s 1 _).trans (Nat.add_assoc s _ 1), hlPrev⟩

/-- W/sequence strip 64B DMA alignment soundness: whenever `stripW % 32 = 0`, every W-strip
    destination byte offset `2 * (stripOutBand wFull stripW s).1` is 64-byte aligned. -/
theorem wStrip_byteOffset_aligned_64 (wFull stripW s : Nat) (hAlign : stripW % 32 = 0) :
    (2 * (stripOutBand wFull stripW s).1) % 64 = 0 := by
  simp only [stripOutBand]; rw [Nat.mul_left_comm]
  exact mul_mod_zero_of_right (by rw [show (64 : Nat) = 2 * 32 from rfl, Nat.mul_mod_mul_left, hAlign])

end Vane.Proofs.BackendPass
