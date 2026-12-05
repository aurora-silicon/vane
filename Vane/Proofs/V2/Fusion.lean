module

public import Vane.Spec.FrozenFusion
import all Vane.IR.Passes.CoreFuse
import all Vane.IR.Passes.HighFuse
import Vane.Proofs.CoreIR
import Vane.Proofs.ViewSimplify
import Vane.Proofs.V2.CoreFuse
import Vane.Proofs.V2.BackendStripDag

public section

namespace Vane.Proofs.V2

open Vane.Float16
open Vane.Conv
open Vane.Lut
open Vane.IR
open Vane.Ane
open Vane.Verify
open Vane.Backend.LayoutSelect
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Proofs

-- ============================================================================
-- 1. Shared Generic Graph-Insertion, Fresh-ID & Producer Helpers
-- ============================================================================

private theorem allDefinedIdsBefore_mono_f {Op : Type} {g : SSAGraph Op} {j k : Nat}
    (hjk : j ≤ k) {v : ValueId} (hv : v ∈ g.allDefinedIdsBefore j) :
    v ∈ g.allDefinedIdsBefore k := by
  unfold SSAGraph.allDefinedIdsBefore at hv ⊢
  rcases List.mem_append.mp hv with h1 | h2
  · exact List.mem_append_left _ h1
  · refine List.mem_append_right _ ?_
    have hsubT : (g.nodes.toList.take j).Sublist (g.nodes.toList.take k) := by
      have : g.nodes.toList.take j = (g.nodes.toList.take k).take j := by
        rw [List.take_take, Nat.min_eq_left hjk]
      rw [this]; exact List.take_sublist _ _
    exact (sublist_flatMap IRNode.outputIds hsubT).subset h2

private theorem allDefinedIdsBefore_sub_all {Op : Type} {g : SSAGraph Op} {k : Nat}
    {v : ValueId} (hv : v ∈ g.allDefinedIdsBefore k) : v ∈ g.allDefinedIds := by
  rw [allDefinedIds_split g k]
  exact List.mem_append_left _ hv

private theorem dtype_eq_of_beq_f {a b : DType} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h | exact congrArg DType.pal (beq_iff_eq.mp h)

private theorem tensorType_eq_of_beq_f {a b : TensorType} (h : (a == b) = true) : a = b := by
  cases a with
  | mk sa da =>
    cases b with
    | mk sb db =>
      change ((sa == sb) && (da == db)) = true at h
      rw [Bool.and_eq_true] at h
      rw [beq_iff_eq.mp h.1, dtype_eq_of_beq_f h.2]

private theorem list_foldl_max_ge_init {α : Type} (f : α → Nat) (xs : List α) (init : Nat) :
    init ≤ xs.foldl (fun a x => max a (f x)) init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl _
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

private theorem list_foldl_max_ge_mem {α : Type} (f : α → Nat) (xs : List α) (init : Nat)
    {x : α} (hx : x ∈ xs) :
    f x ≤ xs.foldl (fun a y => max a (f y)) init := by
  induction xs generalizing init with
  | nil => cases hx
  | cons a rest ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Nat.le_trans (Nat.le_max_right _ _) (list_foldl_max_ge_init f rest _)
    · exact ih _ hmem

private theorem list_foldl_nested_ge_init {α β : Type} (g : α → List β) (f : β → Nat)
    (xs : List α) (init : Nat) :
    init ≤ xs.foldl (fun acc x => (g x).foldl (fun a y => max a (f y)) acc) init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl _
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (list_foldl_max_ge_init f (g x) init) (ih _)

private theorem list_foldl_nested_ge_mem {α β : Type} (g : α → List β) (f : β → Nat)
    (xs : List α) (init : Nat) {x : α} {y : β} (hx : x ∈ xs) (hy : y ∈ g x) :
    f y ≤ xs.foldl (fun acc z => (g z).foldl (fun a w => max a (f w)) acc) init := by
  induction xs generalizing init with
  | nil => cases hx
  | cons a rest ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Nat.le_trans (list_foldl_max_ge_mem f (g x) init hy) (list_foldl_nested_ge_init g f rest _)
    · exact ih _ hmem

theorem nextValueId_gt_allDefinedIds {Op : Type} (g : SSAGraph Op)
    {v : ValueId} (hv : v ∈ g.allDefinedIds) : v < g.nextValueId := by
  unfold SSAGraph.nextValueId
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  have hconv : ∀ (xs : List (IRNode Op)) (init : Nat),
      xs.foldl (fun acc nd => nd.outputs.foldl (fun a o => max a (o.1 + 1)) acc) init =
      xs.foldl (fun acc nd => nd.outputs.toList.foldl (fun a o => max a (o.1 + 1)) acc) init := by
    intro xs init
    induction xs generalizing init with
    | nil => rfl
    | cons nd rest ih =>
      rw [List.foldl_cons, List.foldl_cons, ← Array.foldl_toList]
      exact ih _
  rw [hconv]
  unfold SSAGraph.allDefinedIds SSAGraph.inputIds at hv
  rcases List.mem_append.mp hv with hvIn | hvNd
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hvIn
    have h1 := list_foldl_max_ge_mem (fun e : ValueId × String × TensorType => e.1 + 1)
      g.inputs.toList 0 he
    have h2 := list_foldl_nested_ge_init (fun nd : IRNode Op => nd.outputs.toList)
      (fun o : ValueId × TensorType => o.1 + 1) g.nodes.toList
      (g.inputs.toList.foldl (fun acc (e : ValueId × String × TensorType) => max acc (e.1 + 1)) 0)
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self e.1) (Nat.le_trans h1 h2)
  · obtain ⟨nd, hnd, hvOut⟩ := List.mem_flatMap.mp hvNd
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hvOut
    have h1 := list_foldl_nested_ge_mem (fun nd : IRNode Op => nd.outputs.toList)
      (fun o : ValueId × TensorType => o.1 + 1) g.nodes.toList
      (g.inputs.toList.foldl (fun acc (e : ValueId × String × TensorType) => max acc (e.1 + 1)) 0) hnd ho
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self o.1) h1

private theorem not_mem_allDefinedIds_of_ge_nextValueId {Op : Type} (g : SSAGraph Op)
    {v : ValueId} (hge : g.nextValueId ≤ v) : v ∉ g.allDefinedIds :=
  fun hv => Nat.not_lt_of_ge hge (nextValueId_gt_allDefinedIds g hv)

private theorem except_bind_ok_f {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with | error _ => cases h | ok a => exact ⟨a, rfl, h⟩

private theorem findFirstNodeMatchExcept_some {Op β : Type}
    {f : Nat → IRNode Op → Except String (Option β)}
    {base : Nat} {xs : List (IRNode Op)} {y : β}
    (h : findFirstNodeMatchExcept f base xs = .ok (some y)) :
    ∃ k, ∃ (hk : k < xs.length), f (base + k) xs[k] = .ok (some y) := by
  induction xs generalizing base with
  | nil => cases h
  | cons nd rest ih =>
    unfold findFirstNodeMatchExcept at h
    obtain ⟨opt, hf, hrest⟩ := except_bind_ok_f h
    cases opt with
    | some z =>
      cases hrest
      exact ⟨0, by simp, by simpa using hf⟩
    | none =>
      obtain ⟨k, hk, hfk⟩ := ih hrest
      exact ⟨k + 1, by simp; omega, by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hfk⟩

private theorem findFirstNodeMatchExceptHigh_some {β : Type}
    {f : Nat → IRNode HighOp → Except String (Option β)}
    {base : Nat} {xs : List (IRNode HighOp)} {y : β}
    (h : findFirstNodeMatchExceptHigh f base xs = .ok (some y)) :
    ∃ k, ∃ (hk : k < xs.length), f (base + k) xs[k] = .ok (some y) := by
  induction xs generalizing base with
  | nil => cases h
  | cons nd rest ih =>
    unfold findFirstNodeMatchExceptHigh at h
    obtain ⟨opt, hf, hrest⟩ := except_bind_ok_f h
    cases opt with
    | some z =>
      cases hrest
      exact ⟨0, by simp, by simpa using hf⟩
    | none =>
      obtain ⟨k, hk, hfk⟩ := ih hrest
      exact ⟨k + 1, by simp; omega, by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hfk⟩

private theorem valueType_eq_of_soleProducer {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g)
    {j : Nat} (hj : j < g.nodes.size) {v : ValueId} {ty1 ty2 : TensorType}
    (hOut : g.nodes[j].outputs.toList = [(v, ty1)])
    (hVT : g.valueType? v = some ty2) : ty1 = ty2 := by
  unfold SSAGraph.valueType? at hVT
  have hvInNodes : v ∈ g.nodes.toList.flatMap IRNode.outputIds := by
    refine List.mem_flatMap.mpr ⟨g.nodes[j], ?_, ?_⟩
    · exact Array.mem_def.mp (Array.getElem_mem hj)
    · unfold IRNode.outputIds; rw [hOut]; exact List.mem_cons_self ..
  cases hIn : g.inputs.find? (fun e => e.1 == v) with
  | some e =>
    have heMem := Array.mem_def.mp (Array.mem_of_find?_eq_some hIn)
    have heId : e.1 = v := beq_iff_eq.mp (Array.find?_some (p := fun x : ValueId × String × TensorType => x.1 == v) hIn)
    have hvIn : v ∈ g.inputIds := List.mem_map.mpr ⟨e, heMem, heId⟩
    exact absurd hvInNodes (nodup_append_disjoint hwf.uniqueIds v hvIn)
  | none =>
    simp only [hIn] at hVT
    rw [← Array.findSome?_toList] at hVT
    obtain ⟨nd', hnd'Mem, hmap⟩ := List.exists_of_findSome?_eq_some hVT
    simp only [Option.map_eq_some_iff] at hmap
    obtain ⟨o', ho'Find, rfl⟩ := hmap
    have ho'Mem := Array.mem_def.mp (Array.mem_of_find?_eq_some ho'Find)
    have ho'Id : o'.1 = v := beq_iff_eq.mp (Array.find?_some (p := fun x : ValueId × TensorType => x.1 == v) ho'Find)
    obtain ⟨j', hj', hj'Eq⟩ := List.mem_iff_getElem.mp hnd'Mem
    have hjEqJ' : j = j' := by
      have hndAllNodes : (g.nodes.toList.flatMap IRNode.outputIds).Nodup :=
        (List.nodup_append.mp hwf.uniqueIds).2.1
      rcases Nat.lt_trichotomy j j' with hlt | heq | hgt
      · exfalso
        have hsplit := (List.take_append_drop j' g.nodes.toList).symm
        rw [hsplit, List.flatMap_append] at hndAllNodes
        have hInL : v ∈ (g.nodes.toList.take j').flatMap IRNode.outputIds :=
          List.mem_flatMap.mpr ⟨g.nodes[j], by
            have : (g.nodes.toList.take j')[j]'(by simp [Array.length_toList]; omega) = g.nodes[j] := by
              simp [List.getElem_take]
            rw [← this]; exact List.getElem_mem _, by unfold IRNode.outputIds; rw [hOut]; exact List.mem_cons_self ..⟩
        have hInR : v ∈ (g.nodes.toList.drop j').flatMap IRNode.outputIds :=
          List.mem_flatMap.mpr ⟨nd', by
            have : (g.nodes.toList.drop j')[0]'(by simp only [List.length_drop]; omega) = nd' := by
              simpa [List.getElem_drop] using hj'Eq
            rw [← this]; exact List.getElem_mem _, List.mem_map.mpr ⟨o', ho'Mem, ho'Id⟩⟩
        exact nodup_append_disjoint hndAllNodes v hInL hInR
      · exact heq
      · exfalso
        have hsplit := (List.take_append_drop j g.nodes.toList).symm
        rw [hsplit, List.flatMap_append] at hndAllNodes
        have hInL : v ∈ (g.nodes.toList.take j).flatMap IRNode.outputIds :=
          List.mem_flatMap.mpr ⟨nd', by
            have : (g.nodes.toList.take j)[j']'(by simp only [List.length_take]; omega) = nd' := by
              simpa [List.getElem_take] using hj'Eq
            rw [← this]; exact List.getElem_mem _, List.mem_map.mpr ⟨o', ho'Mem, ho'Id⟩⟩
        have hInR : v ∈ (g.nodes.toList.drop j).flatMap IRNode.outputIds :=
          List.mem_flatMap.mpr ⟨g.nodes[j], by
            have : (g.nodes.toList.drop j)[0]'(by simp only [List.length_drop, Array.length_toList]; omega) = g.nodes[j] := by
              simp [List.getElem_drop]
            rw [← this]; exact List.getElem_mem _, by unfold IRNode.outputIds; rw [hOut]; exact List.mem_cons_self ..⟩
        exact nodup_append_disjoint hndAllNodes v hInL hInR
    subst hjEqJ'
    have hndEq : nd' = g.nodes[j] := by simpa using hj'Eq.symm
    subst hndEq
    rw [hOut] at ho'Mem
    simp only [List.mem_singleton] at ho'Mem
    rw [ho'Mem]

private theorem evalNodes_agree_on {Op α : Type} (sem : OpSemantics Op α)
    (S : List ValueId) (nodes : List (IRNode Op)) (env1 env2 final1 : Env α)
    (hagree : ∀ v ∈ S, env2 v = env1 v)
    (hInS : ∀ nd ∈ nodes, ∀ v ∈ nd.inputs.toList, v ∈ S)
    (hev : evalNodes sem env1 nodes = some final1) :
    ∃ final2, evalNodes sem env2 nodes = some final2 ∧ ∀ v ∈ S, final2 v = final1 v := by
  induction nodes generalizing env1 env2 with
  | nil =>
    simp only [evalNodes, Option.some.injEq] at hev ⊢
    subst hev
    exact ⟨env2, rfl, hagree⟩
  | cons nd rest ih =>
    simp only [evalNodes] at hev ⊢
    cases hnd1 : evalNode sem env1 nd with
    | none => simp [hnd1] at hev
    | some env1' =>
      simp only [hnd1] at hev
      unfold evalNode at hnd1
      cases hlu : lookupAll env1 nd.inputs.toList with
      | none => simp [hlu] at hnd1
      | some inVals =>
        simp only [hlu] at hnd1
        cases hop : sem.evalOp nd.op inVals (nd.outputs.toList.map Prod.snd) with
        | none => simp [hop] at hnd1
        | some outVals =>
          simp only [hop] at hnd1
          split at hnd1
          · rename_i hsm
            simp only [Option.some.injEq] at hnd1
            subst hnd1
            have hnd2 : evalNode sem env2 nd = some (bindOutputs env2 nd.outputs.toList outVals) := by
              unfold evalNode
              rw [lookupAll_congr (fun v hv => hagree v (hInS nd (List.mem_cons_self ..) v hv)), hlu]
              dsimp only
              rw [hop]
              dsimp only
              rw [hsm]
              rfl
            rw [hnd2]
            exact ih (bindOutputs env1 nd.outputs.toList outVals)
              (bindOutputs env2 nd.outputs.toList outVals)
              (fun v hv => bindOutputs_agree env1 env2 nd.outputs.toList outVals v (hagree v hv))
              (fun m hm => hInS m (List.mem_cons_of_mem _ hm))
              hev
          · cases hnd1

private theorem list_split_at_idx {α : Type} (xs : List α) {idx : Nat} (hidx : idx < xs.length) :
    xs = xs.take idx ++ [xs[idx]] ++ xs.drop (idx + 1) := by
  have hdrop : xs.drop idx = xs[idx] :: xs.drop (idx + 1) := by
    rw [List.drop_eq_getElem_cons hidx]
  calc xs
      = xs.take idx ++ xs.drop idx := (List.take_append_drop idx xs).symm
    _ = xs.take idx ++ (xs[idx] :: xs.drop (idx + 1)) := by rw [hdrop]
    _ = xs.take idx ++ [xs[idx]] ++ xs.drop (idx + 1) := by simp

private theorem nodup_insert_middle {α : Type} {l1 l2 m : List α}
    (h12 : (l1 ++ l2).Nodup) (hm : m.Nodup)
    (hdisj : ∀ x ∈ m, x ∉ l1 ++ l2) :
    (l1 ++ m ++ l2).Nodup := by
  rw [List.append_assoc, List.nodup_append]
  have h12' := List.nodup_append.mp h12
  refine ⟨h12'.1, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hm, h12'.2.1, ?_⟩
    intro x hx y hy heq
    subst heq
    exact hdisj x hx (List.mem_append_right _ hy)
  · intro x hx y hy heq
    subst heq
    rcases List.mem_append.mp hy with hxm | hx2
    · exact hdisj x hxm (List.mem_append_left _ hx)
    · exact h12'.2.2 x hx x hx2 rfl

private theorem insertBeforeAndRewrite_preservesWF {Op : Type}
    {g : SSAGraph Op} (hwf : WellFormed g) {idx : Nat} (hidx : idx < g.nodes.size)
    (prefixNodes : List (IRNode Op)) (newNd : IRNode Op)
    (hOutSame : newNd.outputs = g.nodes[idx].outputs)
    (hPreNoIn : ∀ p ∈ prefixNodes, p.inputs.toList = [])
    (hPreNodup : (prefixNodes.flatMap IRNode.outputIds).Nodup)
    (hPreFresh : ∀ v ∈ prefixNodes.flatMap IRNode.outputIds, v ∉ g.allDefinedIds)
    (hPrePos : ∀ p ∈ prefixNodes, ∀ o ∈ p.outputs.toList, ∀ d ∈ o.2.shape.toList, d > 0)
    (hNewIn : ∀ v ∈ newNd.inputs.toList, v ∈ g.allDefinedIdsBefore idx ++ prefixNodes.flatMap IRNode.outputIds) :
    WellFormed { g with
      nodes := (g.nodes.toList.take idx ++ prefixNodes ++ [newNd] ++ g.nodes.toList.drop (idx + 1)).toArray } := by
  let nodes' := g.nodes.toList.take idx ++ prefixNodes ++ [newNd] ++ g.nodes.toList.drop (idx + 1)
  let g' : SSAGraph Op := { g with nodes := nodes'.toArray }
  have hlenTake : (g.nodes.toList.take idx).length = idx := by simp; omega
  have hnewOutIds : newNd.outputIds = g.nodes[idx].outputIds := by
    unfold IRNode.outputIds; rw [hOutSame]
  have hsplitG : g.nodes.toList = g.nodes.toList.take idx ++ [g.nodes[idx]] ++ g.nodes.toList.drop (idx + 1) :=
    list_split_at_idx g.nodes.toList (by simpa using hidx)
  have hallG : g.allDefinedIds =
      g.allDefinedIdsBefore idx ++ ([g.nodes[idx]].flatMap IRNode.outputIds ++ (g.nodes.toList.drop (idx + 1)).flatMap IRNode.outputIds) := by
    have hfm : g.nodes.toList.flatMap IRNode.outputIds =
        (g.nodes.toList.take idx).flatMap IRNode.outputIds ++
        ([g.nodes[idx]].flatMap IRNode.outputIds ++ (g.nodes.toList.drop (idx + 1)).flatMap IRNode.outputIds) := by
      calc g.nodes.toList.flatMap IRNode.outputIds
          = (g.nodes.toList.take idx ++ [g.nodes[idx]] ++ g.nodes.toList.drop (idx + 1)).flatMap IRNode.outputIds :=
            congrArg (List.flatMap IRNode.outputIds) hsplitG
        _ = (g.nodes.toList.take idx).flatMap IRNode.outputIds ++
            ([g.nodes[idx]].flatMap IRNode.outputIds ++ (g.nodes.toList.drop (idx + 1)).flatMap IRNode.outputIds) := by
            rw [List.flatMap_append, List.flatMap_append, List.append_assoc]
    unfold SSAGraph.allDefinedIds SSAGraph.allDefinedIdsBefore
    rw [hfm, List.append_assoc]
  have hallG' : g'.allDefinedIds =
      g.allDefinedIdsBefore idx ++ prefixNodes.flatMap IRNode.outputIds ++
      ([g.nodes[idx]].flatMap IRNode.outputIds ++ (g.nodes.toList.drop (idx + 1)).flatMap IRNode.outputIds) := by
    unfold SSAGraph.allDefinedIds SSAGraph.allDefinedIdsBefore g' nodes'
    simp [SSAGraph.inputIds, List.flatMap_append, List.append_assoc, hnewOutIds]
  refine ⟨hwf.inputsDense, hwf.inputsPositive, ?_, ?_, ?_, ?_⟩
  · -- uniqueIds
    rw [hallG']
    apply nodup_insert_middle _ hPreNodup
    · intro x hx hmem; exact hPreFresh x hx (hallG.symm ▸ hmem)
    · rw [← hallG]; exact hwf.uniqueIds
  · -- defBeforeUse
    intro k hk v hv
    have hk' : k < nodes'.length := by simpa only [List.size_toArray] using hk
    have hv' : v ∈ nodes'[k].inputs.toList := by simpa only [List.getElem_toArray] using hv
    change v ∈ g'.inputIds ++ (nodes'.take k).flatMap IRNode.outputIds
    have hInEq : g'.inputIds = g.inputIds := rfl
    rw [hInEq]
    by_cases hlt : k < idx
    · have hndEq : nodes'[k] = g.nodes[k] := by
        simp only [nodes', List.append_assoc]
        rw [List.getElem_append_left (by omega), List.getElem_take]; rfl
      have htakeEq : nodes'.take k = g.nodes.toList.take k := by
        simp only [nodes', List.append_assoc]
        rw [List.take_append_of_le_length (by omega), List.take_take, Nat.min_eq_left (Nat.le_of_lt hlt)]
      rw [hndEq] at hv'
      rw [htakeEq]
      exact hwf.defBeforeUse k (by omega) v hv'
    · by_cases hpre : k < idx + prefixNodes.length
      · have hndEq : nodes'[k] = prefixNodes[k - idx]'(by omega) := by
          simp only [nodes', List.append_assoc]
          rw [List.getElem_append_right (by omega)]
          rw [List.getElem_append_left (by omega)]
          simp [hlenTake]
        rw [hndEq] at hv'
        rw [hPreNoIn _ (List.getElem_mem _)] at hv'
        cases hv'
      · by_cases heq : k = idx + prefixNodes.length
        · subst heq
          have hndEq : nodes'[idx + prefixNodes.length] = newNd := by
            simp only [nodes', List.append_assoc]
            rw [List.getElem_append_right (by omega), List.getElem_append_right (by simp [hlenTake])]
            rw [List.getElem_append_left (by simp [hlenTake])]
            simp [hlenTake]
          have htakeEq : nodes'.take (idx + prefixNodes.length) = g.nodes.toList.take idx ++ prefixNodes := by
            simp only [nodes', List.append_assoc]
            rw [List.take_append, hlenTake]
            have hsub : idx + prefixNodes.length - idx = prefixNodes.length := by omega
            rw [List.take_of_length_le (by omega), hsub, List.take_append_of_le_length (Nat.le_refl _),
                List.take_of_length_le (Nat.le_refl _)]
          rw [hndEq] at hv'
          rw [htakeEq, List.flatMap_append, ← List.append_assoc]
          exact hNewIn v hv'
        · have hgt : idx + prefixNodes.length < k := by omega
          let k0 := k - prefixNodes.length
          have hk0Gt : idx < k0 := by omega
          have hk0Lt : k0 < g.nodes.size := by
            have hlenN : nodes'.length = g.nodes.size + prefixNodes.length := by
              simp [nodes', hlenTake]; omega
            omega
          have hndEq : nodes'[k] = g.nodes[k0] := by
            simp only [nodes', List.append_assoc]
            rw [List.getElem_append_right (by omega), List.getElem_append_right (by simp [hlenTake]; omega)]
            rw [List.getElem_append_right (by simp [hlenTake]; omega)]
            simp only [hlenTake, List.length_singleton, List.getElem_drop]
            have hadd : idx + 1 + (k - idx - prefixNodes.length - 1) = k0 := by omega
            simp only [hadd]; rfl
          rw [hndEq] at hv'
          have hdef0 := hwf.defBeforeUse k0 hk0Lt v hv'
          have htakeIdxK0 : (g.nodes.toList.take idx).take k0 = g.nodes.toList.take idx :=
            List.take_of_length_le (by omega)
          have htakeOneK0 : [g.nodes[idx]].take (k0 - idx) = [g.nodes[idx]] :=
            List.take_of_length_le (by simp; omega)
          have hsubTake : g.nodes.toList.take k0 =
              g.nodes.toList.take idx ++ [g.nodes[idx]] ++ (g.nodes.toList.drop (idx + 1)).take (k0 - idx - 1) := by
            calc g.nodes.toList.take k0
                = (g.nodes.toList.take idx ++ ([g.nodes[idx]] ++ g.nodes.toList.drop (idx + 1))).take k0 := by
                  rw [← List.append_assoc, ← hsplitG]
              _ = (g.nodes.toList.take idx).take k0 ++ ([g.nodes[idx]] ++ g.nodes.toList.drop (idx + 1)).take (k0 - idx) := by
                  rw [List.take_append, hlenTake]
              _ = g.nodes.toList.take idx ++ ([g.nodes[idx]].take (k0 - idx) ++ (g.nodes.toList.drop (idx + 1)).take (k0 - idx - 1)) := by
                  rw [htakeIdxK0, List.take_append, List.length_singleton]
              _ = g.nodes.toList.take idx ++ [g.nodes[idx]] ++ (g.nodes.toList.drop (idx + 1)).take (k0 - idx - 1) := by
                  rw [htakeOneK0, List.append_assoc]
          have htakeIdxK : (g.nodes.toList.take idx).take k = g.nodes.toList.take idx :=
            List.take_of_length_le (by omega)
          have htakePreK : prefixNodes.take (k - idx) = prefixNodes :=
            List.take_of_length_le (by omega)
          have htakeNewK : [newNd].take (k - idx - prefixNodes.length) = [newNd] :=
            List.take_of_length_le (by simp; omega)
          have htakeG' : nodes'.take k =
              g.nodes.toList.take idx ++ prefixNodes ++ [newNd] ++
              (g.nodes.toList.drop (idx + 1)).take (k0 - idx - 1) := by
            have hrem : k - idx - prefixNodes.length - 1 = k0 - idx - 1 := by omega
            calc nodes'.take k
                = (g.nodes.toList.take idx ++ (prefixNodes ++ ([newNd] ++ g.nodes.toList.drop (idx + 1)))).take k := by
                  simp [nodes', List.append_assoc]
              _ = (g.nodes.toList.take idx).take k ++ (prefixNodes ++ ([newNd] ++ g.nodes.toList.drop (idx + 1))).take (k - idx) := by
                  rw [List.take_append, hlenTake]
              _ = g.nodes.toList.take idx ++ (prefixNodes.take (k - idx) ++ ([newNd] ++ g.nodes.toList.drop (idx + 1)).take (k - idx - prefixNodes.length)) := by
                  rw [htakeIdxK, List.take_append]
              _ = g.nodes.toList.take idx ++ (prefixNodes ++ ([newNd].take (k - idx - prefixNodes.length) ++ (g.nodes.toList.drop (idx + 1)).take (k - idx - prefixNodes.length - 1))) := by
                  rw [htakePreK, List.take_append, List.length_singleton]
              _ = g.nodes.toList.take idx ++ prefixNodes ++ [newNd] ++ (g.nodes.toList.drop (idx + 1)).take (k0 - idx - 1) := by
                  rw [htakeNewK, hrem, List.append_assoc, List.append_assoc]
          rw [htakeG']
          unfold SSAGraph.allDefinedIdsBefore at hdef0
          rw [hsubTake] at hdef0
          simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.mem_append, hnewOutIds] at hdef0 ⊢
          rcases hdef0 with h0 | ((h1 | h2) | h3)
          · exact Or.inl h0
          · exact Or.inr (Or.inl (Or.inl (Or.inl h1)))
          · exact Or.inr (Or.inl (Or.inr h2))
          · exact Or.inr (Or.inr h3)
  · -- nodeOutputsPositive
    intro k hk o ho d hd
    have hk' : k < nodes'.length := by simpa only [List.size_toArray] using hk
    have hndEq : g'.nodes[k] = nodes'[k]'hk' := List.getElem_toArray hk
    have hmem : nodes'[k]'hk' ∈ nodes' := List.getElem_mem hk'
    have ho' : o ∈ (nodes'[k]'hk').outputs.toList := by rwa [← hndEq]
    simp only [nodes', List.mem_append, List.mem_singleton] at hmem
    rcases hmem with ((hTake | hPre) | hNew) | hDrop
    · obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_take hTake)
      have hjSz : j < g.nodes.size := by simpa using hj
      have hjNd : g.nodes[j]'hjSz = nodes'[k]'hk' := hjEq
      exact hwf.nodeOutputsPositive j hjSz o (by rw [hjNd]; exact ho') d hd
    · exact hPrePos _ hPre o ho' d hd
    · exact hwf.nodeOutputsPositive idx hidx o (by rw [← hOutSame, ← hNew]; exact ho') d hd
    · obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_drop hDrop)
      have hjSz : j < g.nodes.size := by simpa using hj
      have hjNd : g.nodes[j]'hjSz = nodes'[k]'hk' := hjEq
      exact hwf.nodeOutputsPositive j hjSz o (by rw [hjNd]; exact ho') d hd
  · -- outputsValid
    intro v hv
    have hvG := hwf.outputsValid v hv
    rw [hallG] at hvG
    rw [hallG']
    simp only [List.mem_append] at hvG ⊢
    rcases hvG with h1 | h2
    · exact Or.inl (Or.inl h1)
    · exact Or.inr h2

private theorem insertBeforeAndRewrite_preservesSem {Op α : Type} (sem : OpSemantics Op α)
    {g : SSAGraph Op} (hwf : WellFormed g) {idx : Nat} (hidx : idx < g.nodes.size)
    (prefixNodes : List (IRNode Op)) (newNd : IRNode Op)
    (hstep : ∀ (env envIdx envAfter : Env α),
      inputShapesMatch env g.inputs.toList = true →
      evalNodes sem env (g.nodes.toList.take idx) = some envIdx →
      evalNode sem envIdx g.nodes[idx] = some envAfter →
      ∃ envPre' envAfter',
        evalNodes sem envIdx prefixNodes = some envPre' ∧
        evalNode sem envPre' newNd = some envAfter' ∧
        (∀ v ∈ g.allDefinedIds, envAfter' v = envAfter v)) :
    SemRefines sem g { g with
      nodes := (g.nodes.toList.take idx ++ prefixNodes ++ [newNd] ++ g.nodes.toList.drop (idx + 1)).toArray } := by
  intro env outs hout
  unfold evalGraphOutputs evalGraph at hout ⊢
  cases hInMatch : inputShapesMatch env g.inputs.toList with
  | false => simp [hInMatch] at hout
  | true =>
    simp only [hInMatch, ↓reduceIte] at hout ⊢
    cases hev : evalNodes sem env g.nodes.toList with
    | none => simp [hev] at hout
    | some final1 =>
      simp only [hev] at hout
      have hsplitG : g.nodes.toList = g.nodes.toList.take idx ++ [g.nodes[idx]] ++ g.nodes.toList.drop (idx + 1) :=
        list_split_at_idx g.nodes.toList (by simpa using hidx)
      rw [hsplitG, evalNodes_append, evalNodes_append] at hev
      simp only [evalNodes_append]
      cases hevPre : evalNodes sem env (g.nodes.toList.take idx) with
      | none => simp [hevPre] at hev
      | some envIdx =>
        simp only [hevPre] at hev
        cases hevI : evalNode sem envIdx g.nodes[idx] with
        | none => simp [evalNodes, hevI] at hev
        | some envAfter =>
          simp only [evalNodes, hevI] at hev
          obtain ⟨envPre', envAfter', hPreEv, hNewEv, hAgree⟩ := hstep env envIdx envAfter hInMatch hevPre hevI
          simp only [hPreEv, evalNodes, hNewEv]
          have hDropIn : ∀ nd ∈ g.nodes.toList.drop (idx + 1), ∀ v ∈ nd.inputs.toList, v ∈ g.allDefinedIds := by
            intro nd hnd v hv
            obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_drop hnd)
            have hjSz : j < g.nodes.size := by simpa using hj
            have hndEq : g.nodes[j]'hjSz = nd := hjEq
            exact allDefinedIdsBefore_sub_all (hwf.defBeforeUse j hjSz v (by rw [hndEq]; exact hv))
          obtain ⟨final2, hev2, hFinalAgree⟩ :=
            evalNodes_agree_on sem g.allDefinedIds (g.nodes.toList.drop (idx + 1)) envAfter envAfter' final1
              hAgree hDropIn hev
          simp only [hev2]
          rw [lookupAll_congr (fun v hv => hFinalAgree v (hwf.outputsValid v hv))]
          exact hout

private theorem isChannelBiasShapeCore_cout_pos {bSh cSh : Array Nat}
    (h : isChannelBiasShapeCore bSh cSh = true) : cSh[1]! > 0 := by
  unfold isChannelBiasShapeCore at h
  split at h
  · dsimp only at h
    split at h
    · cases h
    · rename_i hne; simp at hne; omega
  · split at h
    · dsimp only at h
      split at h
      · cases h
      · rename_i hne; simp at hne; omega
    · cases h

private theorem isChannelBiasShapeCore_shapeProd {bSh cSh : Array Nat}
    (h : isChannelBiasShapeCore bSh cSh = true) :
    shapeProd bSh.toList = cSh[1]! ∧ (cSh.size = 2 ∨ cSh.size = 4) := by
  unfold isChannelBiasShapeCore at h
  split at h
  · rename_i hsz2
    have h2 : cSh.size = 2 := beq_iff_eq.mp hsz2
    dsimp only at h
    split at h
    · cases h
    · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at h
      refine ⟨?_, Or.inl h2⟩
      rcases h with (hEq | hEq) | ⟨hc1, hEmp⟩
      · rw [hEq]; simp [shapeProd]
      · rw [hEq]; simp [shapeProd]
      · rw [hEmp, hc1]; simp [shapeProd]
  · split at h
    · rename_i hsz4
      have h4 : cSh.size = 4 := beq_iff_eq.mp hsz4
      dsimp only at h
      split at h
      · cases h
      · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at h
        refine ⟨?_, Or.inr h4⟩
        rcases h with (hEq | hEq) | ⟨hc1, (hEmp | hEq1) | hEq2⟩
        · rw [hEq]; simp [shapeProd]
        · rw [hEq]; simp [shapeProd]
        · rw [hEmp, hc1]; simp [shapeProd]
        · rw [hEq1, hc1]; simp [shapeProd]
        · rw [hEq2, hc1]; simp [shapeProd]
    · cases h

private theorem inputShapesMatch_typed {α : Type} {env : Env α}
    {ins : List (ValueId × String × TensorType)}
    (h : inputShapesMatch env ins = true)
    {v : ValueId} {nm : String} {ty : TensorType} (hmem : (v, nm, ty) ∈ ins) :
    ∃ t, env v = some t ∧ t.shape = ty.shape.toList := by
  induction ins with
  | nil => cases hmem
  | cons e rest ih =>
    rcases e with ⟨vid, enm, ety⟩
    unfold inputShapesMatch at h
    cases he : env vid with
    | none => simp [he] at h
    | some t =>
      simp only [he, Bool.and_eq_true, beq_iff_eq] at h
      rcases List.mem_cons.mp hmem with hEq | hRest
      · cases hEq; exact ⟨t, he, h.1⟩
      · exact ih h.2 hRest

private theorem bindOutputs_typed_of_shapesMatch {α : Type} (env : Env α)
    (os : List (ValueId × TensorType)) (ts : List (TensorVal α))
    (hnd : (os.map Prod.fst).Nodup)
    (hsm : shapesMatch os ts = true)
    {v : ValueId} {ty : TensorType} (hmem : (v, ty) ∈ os) :
    ∃ t, bindOutputs env os ts v = some t ∧ t.shape = ty.shape.toList := by
  induction os generalizing env ts with
  | nil => cases hmem
  | cons o rest ih =>
    cases ts with
    | nil => simp [shapesMatch] at hsm
    | cons t ts' =>
      rcases o with ⟨oid, oty⟩
      simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [shapesMatch, Bool.and_eq_true, beq_iff_eq] at hsm
      simp only [bindOutputs]
      rcases List.mem_cons.mp hmem with hEq | hRest
      · cases hEq
        have hnot : ∀ o' ∈ rest, o'.1 ≠ v := by
          intro o' ho' heq
          exact hnd.1 (List.mem_map.mpr ⟨o', ho', heq⟩)
        rw [bindOutputs_not_mem (Env.set env v t) rest ts' v hnot]
        exact ⟨t, by simp [Env.set], hsm.1⟩
      · exact ih (Env.set env oid t) ts' hnd.2 hsm.2 hRest

private theorem valueType?_of_mem_inputs {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g)
    {v : ValueId} {nm : String} {ty1 ty2 : TensorType}
    (hmem : (v, nm, ty1) ∈ g.inputs.toList)
    (hVT : g.valueType? v = some ty2) : ty1 = ty2 := by
  unfold SSAGraph.valueType? at hVT
  cases hFind : g.inputs.find? (fun e => e.1 == v) with
  | none =>
    exfalso
    have hnone := Array.find?_eq_none.mp hFind (v, nm, ty1) (Array.mem_def.mpr hmem)
    simp at hnone
  | some e =>
    rw [hFind] at hVT
    simp only [Option.some.injEq] at hVT
    have heMem := Array.mem_def.mp (Array.mem_of_find?_eq_some hFind)
    have heId : e.1 = v := beq_iff_eq.mp (Array.find?_some (p := fun x : ValueId × String × TensorType => x.1 == v) hFind)
    obtain ⟨i1, hi1, hi1Eq⟩ := List.mem_iff_getElem.mp hmem
    obtain ⟨i2, hi2, hi2Eq⟩ := List.mem_iff_getElem.mp heMem
    have hInNd : (g.inputs.toList.map Prod.fst).Nodup := (List.nodup_append.mp hwf.uniqueIds).1
    have hIdEq : (g.inputs.toList.map Prod.fst)[i1]'(by simp; exact hi1) =
        (g.inputs.toList.map Prod.fst)[i2]'(by simp; exact hi2) := by
      simp [hi1Eq, hi2Eq, heId]
    have hiEq : i1 = i2 := list_nodup_getElem_inj hInNd (by simp; exact hi1) (by simp; exact hi2) hIdEq
    subst hiEq
    have heEq : (v, nm, ty1) = e := hi1Eq.symm.trans hi2Eq
    rw [← heEq] at hVT
    exact hVT

private theorem valueType?_of_mem_node_outputs {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g)
    {j : Nat} (hj : j < g.nodes.size) {v : ValueId} {ty1 ty2 : TensorType}
    (hmem : (v, ty1) ∈ g.nodes[j].outputs.toList)
    (hVT : g.valueType? v = some ty2) : ty1 = ty2 := by
  unfold SSAGraph.valueType? at hVT
  have hvInNodes : v ∈ g.nodes.toList.flatMap IRNode.outputIds :=
    List.mem_flatMap.mpr ⟨g.nodes[j], Array.mem_def.mp (Array.getElem_mem hj),
      List.mem_map.mpr ⟨(v, ty1), hmem, rfl⟩⟩
  cases hIn : g.inputs.find? (fun e => e.1 == v) with
  | some e =>
    have heMem := Array.mem_def.mp (Array.mem_of_find?_eq_some hIn)
    have heId : e.1 = v := beq_iff_eq.mp (Array.find?_some (p := fun x : ValueId × String × TensorType => x.1 == v) hIn)
    have hvIn : v ∈ g.inputIds := List.mem_map.mpr ⟨e, heMem, heId⟩
    exact absurd hvInNodes (nodup_append_disjoint hwf.uniqueIds v hvIn)
  | none =>
    simp only [hIn] at hVT
    rw [← Array.findSome?_toList] at hVT
    obtain ⟨nd', hnd'Mem, hmap⟩ := List.exists_of_findSome?_eq_some hVT
    simp only [Option.map_eq_some_iff] at hmap
    obtain ⟨o', ho'Find, rfl⟩ := hmap
    have ho'Mem := Array.mem_def.mp (Array.mem_of_find?_eq_some ho'Find)
    have ho'Id : o'.1 = v := beq_iff_eq.mp (Array.find?_some (p := fun x : ValueId × TensorType => x.1 == v) ho'Find)
    obtain ⟨j', hj', hj'Eq⟩ := List.mem_iff_getElem.mp hnd'Mem
    have hndAllNodes : (g.nodes.toList.flatMap IRNode.outputIds).Nodup :=
      (List.nodup_append.mp hwf.uniqueIds).2.1
    have hjEqJ' : j = j' := by
      rcases Nat.lt_trichotomy j j' with hlt | heq | hgt
      · exfalso
        have hsplit := (List.take_append_drop j' g.nodes.toList).symm
        rw [hsplit, List.flatMap_append] at hndAllNodes
        have hInL : v ∈ (g.nodes.toList.take j').flatMap IRNode.outputIds :=
          List.mem_flatMap.mpr ⟨g.nodes[j], by
            have : (g.nodes.toList.take j')[j]'(by simp [Array.length_toList]; omega) = g.nodes[j] := by
              simp [List.getElem_take]
            rw [← this]; exact List.getElem_mem _, List.mem_map.mpr ⟨(v, ty1), hmem, rfl⟩⟩
        have hInR : v ∈ (g.nodes.toList.drop j').flatMap IRNode.outputIds :=
          List.mem_flatMap.mpr ⟨nd', by
            have : (g.nodes.toList.drop j')[0]'(by simp only [List.length_drop]; omega) = nd' := by
              simpa [List.getElem_drop] using hj'Eq
            rw [← this]; exact List.getElem_mem _, List.mem_map.mpr ⟨o', ho'Mem, ho'Id⟩⟩
        exact nodup_append_disjoint hndAllNodes v hInL hInR
      · exact heq
      · exfalso
        have hsplit := (List.take_append_drop j g.nodes.toList).symm
        rw [hsplit, List.flatMap_append] at hndAllNodes
        have hInL : v ∈ (g.nodes.toList.take j).flatMap IRNode.outputIds :=
          List.mem_flatMap.mpr ⟨nd', by
            have : (g.nodes.toList.take j)[j']'(by simp only [List.length_take]; omega) = nd' := by
              simpa [List.getElem_take] using hj'Eq
            rw [← this]; exact List.getElem_mem _, List.mem_map.mpr ⟨o', ho'Mem, ho'Id⟩⟩
        have hInR : v ∈ (g.nodes.toList.drop j).flatMap IRNode.outputIds :=
          List.mem_flatMap.mpr ⟨g.nodes[j], by
            have : (g.nodes.toList.drop j)[0]'(by simp only [List.length_drop, Array.length_toList]; omega) = g.nodes[j] := by
              simp [List.getElem_drop]
            rw [← this]; exact List.getElem_mem _, List.mem_map.mpr ⟨(v, ty1), hmem, rfl⟩⟩
        exact nodup_append_disjoint hndAllNodes v hInL hInR
    subst hjEqJ'
    have hndEq : nd' = g.nodes[j] := by simpa using hj'Eq.symm
    subst hndEq
    have hNodeOutNd : g.nodes[j].outputIds.Nodup := by
      have hsplit := list_split_at_idx g.nodes.toList (by simpa using hj)
      rw [hsplit, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil] at hndAllNodes
      exact (List.nodup_append.mp (List.nodup_append.mp hndAllNodes).1).2.1
    obtain ⟨k1, hk1, hk1Eq⟩ := List.mem_iff_getElem.mp hmem
    obtain ⟨k2, hk2, hk2Eq⟩ := List.mem_iff_getElem.mp ho'Mem
    have hIdEq : g.nodes[j].outputIds[k1]'(by simp [IRNode.outputIds]; exact hk1) =
        g.nodes[j].outputIds[k2]'(by simp [IRNode.outputIds]; exact hk2) := by
      simp [IRNode.outputIds, hk1Eq, hk2Eq, ho'Id]
    have hkEq : k1 = k2 := list_nodup_getElem_inj hNodeOutNd (by simp [IRNode.outputIds]; exact hk1)
      (by simp [IRNode.outputIds]; exact hk2) hIdEq
    subst hkEq
    have hoEq : (v, ty1) = o' := hk1Eq.symm.trans hk2Eq
    exact congrArg Prod.snd hoEq

private theorem evalNodes_take_typed {Op α : Type} (sem : OpSemantics Op α)
    {g : SSAGraph Op} (hwf : WellFormed g) {env envIdx : Env α} {idx : Nat}
    (hidx : idx ≤ g.nodes.size)
    (hIn : inputShapesMatch env g.inputs.toList = true)
    (hevPre : evalNodes sem env (g.nodes.toList.take idx) = some envIdx)
    {v : ValueId} {ty : TensorType} {t : TensorVal α}
    (hDef : v ∈ g.allDefinedIdsBefore idx)
    (hVT : g.valueType? v = some ty)
    (hEnv : envIdx v = some t) :
    t.shape = ty.shape.toList := by
  unfold SSAGraph.allDefinedIdsBefore at hDef
  rcases List.mem_append.mp hDef with hvIn | hvNd
  · obtain ⟨⟨vid, nm, ty1⟩, hmem, hvid⟩ := List.mem_map.mp hvIn
    dsimp only at hvid; subst vid
    have hTyEq : ty1 = ty := valueType?_of_mem_inputs hwf hmem hVT
    subst hTyEq
    have hnotTake : v ∉ (g.nodes.toList.take idx).flatMap IRNode.outputIds := by
      intro hmemTake
      have hsub := sublist_flatMap IRNode.outputIds (List.take_sublist idx g.nodes.toList)
      exact nodup_append_disjoint hwf.uniqueIds v hvIn (hsub.subset hmemTake)
    rw [evalNodes_not_mem_preserved sem _ _ _ v hnotTake hevPre] at hEnv
    obtain ⟨t0, ht0, hsh0⟩ := inputShapesMatch_typed hIn hmem
    rw [ht0] at hEnv; cases hEnv; exact hsh0
  · obtain ⟨nd, hndTake, hvOut⟩ := List.mem_flatMap.mp hvNd
    obtain ⟨j, hjTake, hjEq⟩ := List.mem_iff_getElem.mp hndTake
    have hjLt : j < idx := by simp at hjTake; omega
    have hjSz : j < g.nodes.size := by omega
    have hndEq : g.nodes[j] = nd := by simpa [List.getElem_take] using hjEq
    subst hndEq
    obtain ⟨⟨vid, ty1⟩, hoMem, hvid⟩ := List.mem_map.mp hvOut
    dsimp only at hvid; subst vid
    have hTyEq : ty1 = ty := valueType?_of_mem_node_outputs hwf hjSz hoMem hVT
    subst hTyEq
    have hsplitPre : g.nodes.toList.take idx =
        g.nodes.toList.take j ++ [g.nodes[j]] ++ (g.nodes.toList.take idx).drop (j + 1) := by
      have hdrop : (g.nodes.toList.take idx).drop j = g.nodes[j] :: (g.nodes.toList.take idx).drop (j + 1) := by
        rw [List.drop_eq_getElem_cons hjTake]; simp [List.getElem_take]
      calc g.nodes.toList.take idx
          = (g.nodes.toList.take idx).take j ++ (g.nodes.toList.take idx).drop j := (List.take_append_drop j _).symm
        _ = g.nodes.toList.take j ++ (g.nodes[j] :: (g.nodes.toList.take idx).drop (j + 1)) := by
            rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hjLt), hdrop]
        _ = g.nodes.toList.take j ++ [g.nodes[j]] ++ (g.nodes.toList.take idx).drop (j + 1) := by
            simp [List.append_assoc]
    rw [hsplitPre, evalNodes_append, evalNodes_append] at hevPre
    cases hevJPre : evalNodes sem env (g.nodes.toList.take j) with
    | none => simp [hevJPre] at hevPre
    | some envJ =>
      simp only [hevJPre] at hevPre
      cases hevJNd : evalNode sem envJ g.nodes[j] with
      | none => simp [evalNodes, hevJNd] at hevPre
      | some envAfterJ =>
        simp only [evalNodes, hevJNd] at hevPre
        have hnodupJ : (g.allDefinedIdsBefore (j + 1) ++
            (g.nodes.toList.drop (j + 1)).flatMap IRNode.outputIds).Nodup := by
          rw [← allDefinedIds_split g (j + 1)]; exact hwf.uniqueIds
        have hsubMid : ((g.nodes.toList.take idx).drop (j + 1)).Sublist (g.nodes.toList.drop (j + 1)) := by
          rw [List.drop_take]; exact List.take_sublist _ _
        have hnotDrop : v ∉ ((g.nodes.toList.take idx).drop (j + 1)).flatMap IRNode.outputIds := by
          intro hmemD
          apply nodup_append_disjoint hnodupJ v _ ((sublist_flatMap IRNode.outputIds hsubMid).subset hmemD)
          unfold SSAGraph.allDefinedIdsBefore
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨g.nodes[j], ?_, hvOut⟩)
          have : (g.nodes.toList.take (j + 1))[j]'(by simp; omega) = g.nodes[j] := by simp [List.getElem_take]
          rw [← this]; exact List.getElem_mem _
        rw [evalNodes_not_mem_preserved sem _ _ _ v hnotDrop hevPre] at hEnv
        unfold evalNode at hevJNd
        cases hlu : lookupAll envJ g.nodes[j].inputs.toList with
        | none => simp [hlu] at hevJNd
        | some inVals =>
          simp only [hlu] at hevJNd
          cases hop : sem.evalOp g.nodes[j].op inVals (g.nodes[j].outputs.toList.map Prod.snd) with
          | none => simp [hop] at hevJNd
          | some outVals =>
            simp only [hop] at hevJNd
            split at hevJNd
            · rename_i hsm
              simp only [Option.some.injEq] at hevJNd; subst hevJNd
              have hOutNd : (g.nodes[j].outputs.toList.map Prod.fst).Nodup := by
                have hndAllNodes : (g.nodes.toList.flatMap IRNode.outputIds).Nodup :=
                  (List.nodup_append.mp hwf.uniqueIds).2.1
                have hsplit := list_split_at_idx g.nodes.toList (by simpa using hjSz)
                rw [hsplit, List.flatMap_append, List.flatMap_append, List.flatMap_cons,
                  List.flatMap_nil, List.append_nil] at hndAllNodes
                exact (List.nodup_append.mp (List.nodup_append.mp hndAllNodes).1).2.1
              obtain ⟨t0, ht0, hsh0⟩ := bindOutputs_typed_of_shapesMatch envJ _ outVals hOutNd hsm hoMem
              rw [ht0] at hEnv; cases hEnv; exact hsh0
            · cases hevJNd

private theorem valueType?_isSome_of_mem_allDefinedIds {Op : Type} {g : SSAGraph Op}
    {v : ValueId} (hv : v ∈ g.allDefinedIds) : (g.valueType? v).isSome = true := by
  unfold SSAGraph.valueType?
  cases hIn : g.inputs.find? (fun e => e.1 == v) with
  | some _ => rfl
  | none =>
    unfold SSAGraph.allDefinedIds SSAGraph.inputIds at hv
    rcases List.mem_append.mp hv with hvIn | hvNd
    · exfalso
      obtain ⟨e, heMem, heId⟩ := List.mem_map.mp hvIn
      have hnone := Array.find?_eq_none.mp hIn e (Array.mem_def.mpr heMem)
      simp [heId] at hnone
    · obtain ⟨nd, hndMem, hvOut⟩ := List.mem_flatMap.mp hvNd
      obtain ⟨o, hoMem, hoId⟩ := List.mem_map.mp hvOut
      rw [← Array.findSome?_toList]
      cases hfs : g.nodes.toList.findSome? (fun nd => (nd.outputs.find? fun o => o.1 == v).map Prod.snd) with
      | some _ => rfl
      | none =>
        exfalso
        have hnone := List.findSome?_eq_none_iff.mp hfs nd hndMem
        cases hof : nd.outputs.find? (fun o => o.1 == v) with
        | some _ => simp [hof] at hnone
        | none =>
          have hno := Array.find?_eq_none.mp hof o (Array.mem_def.mpr hoMem)
          simp [hoId] at hno

private theorem findSoleProducerBefore_of_unique {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g)
    {j limit : Nat} (hjLt : j < limit) (hjSz : j < g.nodes.size)
    {v : ValueId} {ty : TensorType} (hOut : g.nodes[j].outputs.toList = [(v, ty)]) :
    findSoleProducerBefore g.nodes.toList limit v = some g.nodes[j] := by
  unfold findSoleProducerBefore
  have hjTake : j < (g.nodes.toList.take limit).length := by simp; omega
  have hget : (g.nodes.toList.take limit)[j]'hjTake = g.nodes[j] := by simp [List.getElem_take]
  cases hf : (g.nodes.toList.take limit).find? (fun nd =>
      match nd.outputs.toList with | [(vid, _)] => vid == v | _ => false) with
  | none =>
    exfalso
    have hnone := List.find?_eq_none.mp hf g.nodes[j] (hget ▸ List.getElem_mem hjTake)
    simp [hOut] at hnone
  | some nd' =>
    have hmem' := List.mem_of_find?_eq_some hf
    have hpred' := List.find?_some hf
    obtain ⟨j', hj'Take, hj'Eq⟩ := List.mem_iff_getElem.mp hmem'
    have hj'Lt : j' < limit := by simp at hj'Take; omega
    have hj'Sz : j' < g.nodes.size := by simp at hj'Take; omega
    have hnd'Eq : g.nodes[j'] = nd' := by simpa [List.getElem_take] using hj'Eq
    have hvOut' : v ∈ nd'.outputIds := by
      cases ho : nd'.outputs.toList with
      | nil => simp [ho] at hpred'
      | cons o rest =>
        cases rest with
        | cons _ _ => simp [ho] at hpred'
        | nil =>
          rcases o with ⟨vid, oty⟩
          simp only [ho, beq_iff_eq] at hpred'
          unfold IRNode.outputIds; rw [ho, hpred']; exact List.mem_cons_self ..
    have hjEqJ' : j = j' := by
      have hndAllNodes : (g.nodes.toList.flatMap IRNode.outputIds).Nodup :=
        (List.nodup_append.mp hwf.uniqueIds).2.1
      rcases Nat.lt_trichotomy j j' with hlt | heq | hgt
      · exfalso
        have hsplit := (List.take_append_drop j' g.nodes.toList).symm
        rw [hsplit, List.flatMap_append] at hndAllNodes
        have hInL : v ∈ (g.nodes.toList.take j').flatMap IRNode.outputIds :=
          List.mem_flatMap.mpr ⟨g.nodes[j], by
            have : (g.nodes.toList.take j')[j]'(by simp; omega) = g.nodes[j] := by simp [List.getElem_take]
            rw [← this]; exact List.getElem_mem _, by unfold IRNode.outputIds; rw [hOut]; exact List.mem_cons_self ..⟩
        have hInR : v ∈ (g.nodes.toList.drop j').flatMap IRNode.outputIds :=
          List.mem_flatMap.mpr ⟨nd', by
            have : (g.nodes.toList.drop j')[0]'(by simp; omega) = nd' := by simpa [List.getElem_drop] using hnd'Eq
            rw [← this]; exact List.getElem_mem _, hvOut'⟩
        exact nodup_append_disjoint hndAllNodes v hInL hInR
      · exact heq
      · exfalso
        have hsplit := (List.take_append_drop j g.nodes.toList).symm
        rw [hsplit, List.flatMap_append] at hndAllNodes
        have hInL : v ∈ (g.nodes.toList.take j).flatMap IRNode.outputIds :=
          List.mem_flatMap.mpr ⟨nd', by
            have : (g.nodes.toList.take j)[j']'(by simp; omega) = nd' := by simpa [List.getElem_take] using hnd'Eq
            rw [← this]; exact List.getElem_mem _, hvOut'⟩
        have hInR : v ∈ (g.nodes.toList.drop j).flatMap IRNode.outputIds :=
          List.mem_flatMap.mpr ⟨g.nodes[j], by
            have : (g.nodes.toList.drop j)[0]'(by simp; omega) = g.nodes[j] := by simp [List.getElem_drop]
            rw [← this]; exact List.getElem_mem _, by unfold IRNode.outputIds; rw [hOut]; exact List.mem_cons_self ..⟩
        exact nodup_append_disjoint hndAllNodes v hInL hInR
    subst hjEqJ'; exact hf.trans (congrArg some hnd'Eq.symm)

private theorem dceNodes_sublist_f {Op : Type} (nodes : List (IRNode Op)) (needed : List ValueId) :
    (dceNodes nodes needed).1.Sublist nodes := by
  induction nodes with
  | nil => simp [dceNodes]
  | cons nd rest ih =>
    unfold dceNodes; dsimp only
    split
    · exact List.Sublist.cons_cons nd ih
    · exact List.Sublist.cons nd ih

private theorem sublist_lift_pair {α : Type} {xs ys : List α} (hsub : xs.Sublist ys) :
    ∀ {j k : Nat} (hj : j < k) (hk : k < xs.length),
      ∃ j' k', ∃ (_ : j' < k') (hk' : k' < ys.length),
        ys[j']'(by omega) = xs[j]'(by omega) ∧ ys[k']'hk' = xs[k]'hk := by
  induction hsub with
  | slnil => intro j k _ hk; simp at hk
  | @cons a l1 l2 _ ih =>
    intro j k hj hk
    obtain ⟨j', k', hjk', hk', heqJ, heqK⟩ := ih hj hk
    exact ⟨j' + 1, k' + 1, by omega, by simp; omega, by simpa using heqJ, by simpa using heqK⟩
  | @cons_cons l1 l2 a hsub' ih =>
    intro j k hj hk
    cases k with
    | zero => omega
    | succ k1 =>
      cases j with
      | zero =>
        have hk1 : k1 < l1.length := by simpa using hk
        have hmem : l1[k1]'hk1 ∈ l2 := hsub'.subset (List.getElem_mem hk1)
        obtain ⟨k', hk', heqK⟩ := List.mem_iff_getElem.mp hmem
        exact ⟨0, k' + 1, by omega, by simp; omega, rfl, by simpa using heqK⟩
      | succ j1 =>
        obtain ⟨j', k', hjk', hk', heqJ, heqK⟩ := ih (by omega : j1 < k1) (by simpa using hk)
        exact ⟨j' + 1, k' + 1, by omega, by simp; omega, by simpa using heqJ, by simpa using heqK⟩

private theorem valueType?_dce_eq {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g)
    {v : ValueId} {ty : TensorType} (h : (dce g).valueType? v = some ty) :
    g.valueType? v = some ty := by
  unfold dce at h
  unfold SSAGraph.valueType? at h ⊢
  dsimp only at h ⊢
  cases hIn : g.inputs.find? (fun e => e.1 == v) with
  | some e => rw [hIn] at h; exact h
  | none =>
    rw [hIn] at h
    rw [← Array.findSome?_toList] at h
    obtain ⟨nd, hndMem, hmap⟩ := List.exists_of_findSome?_eq_some h
    simp only [Option.map_eq_some_iff] at hmap
    obtain ⟨o, hoFind, rfl⟩ := hmap
    have hoMem := Array.mem_def.mp (Array.mem_of_find?_eq_some hoFind)
    have hoId : o.1 = v := beq_iff_eq.mp (Array.find?_some (p := fun x : ValueId × TensorType => x.1 == v) hoFind)
    have hndMemG : nd ∈ g.nodes.toList := (dceNodes_sublist_f _ _).subset (by simpa using hndMem)
    obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hndMemG
    have hjSz : j < g.nodes.size := by simpa using hj
    have hvDef : v ∈ g.allDefinedIds := by
      unfold SSAGraph.allDefinedIds
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨nd, hndMemG, List.mem_map.mpr ⟨o, hoMem, hoId⟩⟩)
    have hSome := valueType?_isSome_of_mem_allDefinedIds hvDef
    cases hG : g.valueType? v with
    | none => simp [hG] at hSome
    | some tyG =>
      have hoMemJ : (v, o.2) ∈ g.nodes[j].outputs.toList := by
        have : (v, o.2) = o := by cases o; simp at hoId; subst hoId; rfl
        rw [this]
        change o ∈ g.nodes.toList[j].outputs.toList
        rw [hjEq]; exact hoMem
      have hTyEq : o.2 = tyG := valueType?_of_mem_node_outputs hwf hjSz hoMemJ hG
      unfold SSAGraph.valueType? at hG
      rw [hIn] at hG; rw [hTyEq]; exact hG

private theorem evalTranspose_021_data {α : Type} {h r c : Nat} (hh : 0 < h) (hr : 0 < r) (hc : 0 < c)
    {orig tT : TensorVal α} (hSh : orig.shape = [h, r, c])
    (hTr : evalTranspose #[0, 2, 1] orig = some tT) :
    ∃ hTSh : tT.shape = [h, c, r],
      ∀ (bi : Fin h) (ci : Fin c) (ri : Fin r),
        tT.data ⟨bi.val * (c * r) + ci.val * r + ri.val, by
          rw [hTSh]; simp only [shapeProd, Nat.mul_one]
          have h1 : (ci.val + 1) * r ≤ c * r := Nat.mul_le_mul_right r ci.isLt
          have h2 : (bi.val + 1) * (c * r) ≤ h * (c * r) := Nat.mul_le_mul_right (c * r) bi.isLt
          rw [Nat.add_mul, Nat.one_mul] at h1 h2; omega⟩ =
        orig.data ⟨bi.val * (r * c) + ri.val * c + ci.val, by
          rw [hSh]; simp only [shapeProd, Nat.mul_one]
          have h1 : (ri.val + 1) * c ≤ r * c := Nat.mul_le_mul_right c ri.isLt
          have h2 : (bi.val + 1) * (r * c) ≤ h * (r * c) := Nat.mul_le_mul_right (r * c) bi.isLt
          rw [Nat.add_mul, Nat.one_mul] at h1 h2; omega⟩ := by
  cases orig with | mk oSh oData =>
  dsimp only at hSh; subst hSh
  unfold evalTranspose at hTr
  have hPermValid : isValidPerm #[0, 2, 1] = true := by
    unfold isValidPerm; rw [← Array.all_toList]; decide
  have hInv : invPerm #[0, 2, 1] = #[0, 2, 1] := by decide
  have hAllPos : ([h, r, c].all (· > 0)) = true := by simp [hh, hr, hc]
  have hLen3 : (#[0, 2, 1].size == [h, r, c].length) = true := rfl
  have hnPos : 0 < shapeProd [h, r, c] := by simp [shapeProd]; exact Nat.mul_pos hh (Nat.mul_pos hr hc)
  simp only [hPermValid, hLen3, hAllPos, Bool.and_self, ↓reduceIte, hnPos, ↓reduceDIte,
    Option.some.injEq] at hTr
  subst hTr
  refine ⟨rfl, ?_⟩
  intro bi ci ri
  dsimp only
  rw [hInv]
  have hcrPos : 0 < c * r := Nat.mul_pos hc hr
  have hcrLt : ci.val * r + ri.val < c * r := by
    have h1 : (ci.val + 1) * r ≤ c * r := Nat.mul_le_mul_right r ci.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hUnf : unflatten (transposeShape [h, r, c] #[0, 2, 1])
      (bi.val * (c * r) + ci.val * r + ri.val) = [bi.val, ci.val, ri.val] := by
    change unflatten [h, c, r] (bi.val * (c * r) + ci.val * r + ri.val) = [bi.val, ci.val, ri.val]
    have hAssoc : bi.val * (c * r) + ci.val * r + ri.val = bi.val * (c * r) + (ci.val * r + ri.val) :=
      Nat.add_assoc ..
    have hDiv1 : (bi.val * (c * r) + ci.val * r + ri.val) / (c * r) = bi.val := by
      rw [hAssoc, Nat.mul_comm bi.val (c * r), Nat.mul_add_div hcrPos, Nat.div_eq_of_lt hcrLt, Nat.add_zero]
    have hMod1 : (bi.val * (c * r) + ci.val * r + ri.val) % (c * r) = ci.val * r + ri.val := by
      rw [hAssoc, Nat.mul_comm bi.val (c * r), Nat.mul_add_mod, Nat.mod_eq_of_lt hcrLt]
    have hDiv2 : (ci.val * r + ri.val) / r = ci.val := by
      rw [Nat.mul_comm ci.val r, Nat.mul_add_div hr, Nat.div_eq_of_lt ri.isLt, Nat.add_zero]
    have hMod2 : (ci.val * r + ri.val) % r = ri.val := by
      rw [Nat.mul_comm ci.val r, Nat.mul_add_mod, Nat.mod_eq_of_lt ri.isLt]
    simp only [unflatten, shapeProd, Nat.mul_one, hDiv1, hMod1, hDiv2, hMod2, Nat.div_one]
  rw [hUnf]
  have hInCoords : (List.range [h, r, c].length).map (fun a => [bi.val, ci.val, ri.val].getD (#[0, 2, 1].getD a 0) 0) =
      [bi.val, ri.val, ci.val] := rfl
  rw [hInCoords]
  have hFlat : flatIndex [h, r, c] [bi.val, ri.val, ci.val] = bi.val * (r * c) + ri.val * c + ci.val := by
    simp [flatIndex, shapeProd, Nat.mul_one, Nat.add_assoc]
  rw [hFlat]
  have hlt : bi.val * (r * c) + ri.val * c + ci.val < shapeProd [h, r, c] := by
    simp only [shapeProd, Nat.mul_one]
    have h1 : (ri.val + 1) * c ≤ r * c := Nat.mul_le_mul_right c ri.isLt
    have h2 : (bi.val + 1) * (r * c) ≤ h * (r * c) := Nat.mul_le_mul_right (r * c) bi.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1 h2; omega
  simp only [hlt, ↓reduceDIte]

private theorem evalTranspose_0132_data_poly {α : Type} {h r c : Nat} (hh : 0 < h) (hr : 0 < r) (hc : 0 < c)
    {orig tT : TensorVal α} (hSh : orig.shape = [1, h, r, c])
    (hTr : evalTranspose #[0, 1, 3, 2] orig = some tT) :
    ∃ hTSh : tT.shape = [1, h, c, r],
      ∀ (bi : Fin h) (ci : Fin c) (ri : Fin r),
        tT.data ⟨flatIdx4D { c := h, h := c, w := r } bi.val ci.val ri.val,
          hTSh ▸ flatIdx4D_lt { c := h, h := c, w := r } bi ci ri⟩ =
        orig.data ⟨flatIdx4D { c := h, h := r, w := c } bi.val ri.val ci.val,
          hSh ▸ flatIdx4D_lt { c := h, h := r, w := c } bi ri ci⟩ := by
  cases orig with | mk oSh oData =>
  dsimp only at hSh; subst hSh
  unfold evalTranspose at hTr
  have hPermValid : isValidPerm #[0, 1, 3, 2] = true := by
    unfold isValidPerm; rw [← Array.all_toList]; decide
  have hInv : invPerm #[0, 1, 3, 2] = #[0, 1, 3, 2] := by decide
  have hAllPos : ([1, h, r, c].all (· > 0)) = true := by simp [hh, hr, hc]
  have hLen4 : (#[0, 1, 3, 2].size == [1, h, r, c].length) = true := rfl
  have hnPos : 0 < shapeProd [1, h, r, c] := by
    rw [shapeProd_dimsToShape4D { c := h, h := r, w := c }]
    exact Nat.mul_pos hh (Nat.mul_pos hr hc)
  simp only [hPermValid, hLen4, hAllPos, Bool.and_self, ↓reduceIte, hnPos, ↓reduceDIte,
    Option.some.injEq] at hTr
  subst hTr
  refine ⟨rfl, ?_⟩
  intro bi ci ri
  dsimp only
  rw [hInv]
  have hcrPos : 0 < c * r := Nat.mul_pos hc hr
  have hcrLt : ci.val * r + ri.val < c * r := by
    have h1 : (ci.val + 1) * r ≤ c * r := Nat.mul_le_mul_right r ci.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hidxLt : flatIdx4D { c := h, h := c, w := r } bi.val ci.val ri.val < h * (c * r) := by
    have := flatIdx4D_lt { c := h, h := c, w := r } bi ci ri
    rwa [shapeProd_dimsToShape4D] at this
  have hUnf : unflatten (transposeShape [1, h, r, c] #[0, 1, 3, 2])
      (flatIdx4D { c := h, h := c, w := r } bi.val ci.val ri.val) = [0, bi.val, ci.val, ri.val] := by
    change unflatten [1, h, c, r] (bi.val * (c * r) + ci.val * r + ri.val) = [0, bi.val, ci.val, ri.val]
    have hAssoc : bi.val * (c * r) + ci.val * r + ri.val = bi.val * (c * r) + (ci.val * r + ri.val) :=
      Nat.add_assoc ..
    have hDiv0 : (bi.val * (c * r) + ci.val * r + ri.val) / (h * (c * r)) = 0 :=
      Nat.div_eq_of_lt hidxLt
    have hMod0 : (bi.val * (c * r) + ci.val * r + ri.val) % (h * (c * r)) =
        bi.val * (c * r) + ci.val * r + ri.val := Nat.mod_eq_of_lt hidxLt
    have hDiv1 : (bi.val * (c * r) + ci.val * r + ri.val) / (c * r) = bi.val := by
      rw [hAssoc, Nat.mul_comm bi.val (c * r), Nat.mul_add_div hcrPos, Nat.div_eq_of_lt hcrLt, Nat.add_zero]
    have hMod1 : (bi.val * (c * r) + ci.val * r + ri.val) % (c * r) = ci.val * r + ri.val := by
      rw [hAssoc, Nat.mul_comm bi.val (c * r), Nat.mul_add_mod, Nat.mod_eq_of_lt hcrLt]
    have hDiv2 : (ci.val * r + ri.val) / r = ci.val := by
      rw [Nat.mul_comm ci.val r, Nat.mul_add_div hr, Nat.div_eq_of_lt ri.isLt, Nat.add_zero]
    have hMod2 : (ci.val * r + ri.val) % r = ri.val := by
      rw [Nat.mul_comm ci.val r, Nat.mul_add_mod, Nat.mod_eq_of_lt ri.isLt]
    simp only [unflatten, shapeProd, Nat.mul_one, hDiv0, hMod0, hDiv1, hMod1, hDiv2, hMod2, Nat.div_one]
  rw [hUnf]
  have hFlat : flatIndex [1, h, r, c] [0, bi.val, ri.val, ci.val] =
      flatIdx4D { c := h, h := r, w := c } bi.val ri.val ci.val := by
    simp [flatIndex, flatIdx4D, shapeProd, Nat.mul_one, Nat.zero_add, Nat.add_assoc]
  have hInCoords : (List.range [1, h, r, c].length).map (fun a => [0, bi.val, ci.val, ri.val].getD (#[0, 1, 3, 2].getD a 0) 0) =
      [0, bi.val, ri.val, ci.val] := rfl
  rw [hInCoords, hFlat]
  have hlt : flatIdx4D { c := h, h := r, w := c } bi.val ri.val ci.val < shapeProd [1, h, r, c] :=
    flatIdx4D_lt { c := h, h := r, w := c } bi ri ci
  simp only [hlt, ↓reduceDIte]

private theorem evalTranspose_0321_data {α : Type} {r c : Nat} (hr : 0 < r) (hc : 0 < c)
    {orig tT : TensorVal α} (hSh : orig.shape = [1, r, 1, c])
    (hTr : evalTranspose #[0, 3, 2, 1] orig = some tT) :
    ∃ hTSh : tT.shape = [1, c, 1, r],
      ∀ (ci : Fin c) (ri : Fin r),
        tT.data ⟨ci.val * r + ri.val, by
          rw [hTSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
          have h1 : (ci.val + 1) * r ≤ c * r := Nat.mul_le_mul_right r ci.isLt
          rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩ =
        orig.data ⟨ri.val * c + ci.val, by
          rw [hSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
          have h1 : (ri.val + 1) * c ≤ r * c := Nat.mul_le_mul_right c ri.isLt
          rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩ := by
  cases orig with | mk oSh oData =>
  dsimp only at hSh; subst hSh
  unfold evalTranspose at hTr
  have hPermValid : isValidPerm #[0, 3, 2, 1] = true := by
    unfold isValidPerm; rw [← Array.all_toList]; decide
  have hInv : invPerm #[0, 3, 2, 1] = #[0, 3, 2, 1] := by decide
  have hAllPos : ([1, r, 1, c].all (· > 0)) = true := by simp [hr, hc]
  have hLen4 : (#[0, 3, 2, 1].size == [1, r, 1, c].length) = true := rfl
  have hnPos : 0 < shapeProd [1, r, 1, c] := by simp [shapeProd]; exact Nat.mul_pos hr hc
  simp only [hPermValid, hLen4, hAllPos, Bool.and_self, ↓reduceIte, hnPos, ↓reduceDIte,
    Option.some.injEq] at hTr
  subst hTr
  refine ⟨rfl, ?_⟩
  intro ci ri
  dsimp only
  rw [hInv]
  have hcrLt : ci.val * r + ri.val < c * r := by
    have h1 : (ci.val + 1) * r ≤ c * r := Nat.mul_le_mul_right r ci.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hUnf : unflatten (transposeShape [1, r, 1, c] #[0, 3, 2, 1]) (ci.val * r + ri.val) =
      [0, ci.val, 0, ri.val] := by
    change unflatten [1, c, 1, r] (ci.val * r + ri.val) = [0, ci.val, 0, ri.val]
    have hDiv0 : (ci.val * r + ri.val) / (c * r) = 0 := Nat.div_eq_of_lt hcrLt
    have hMod0 : (ci.val * r + ri.val) % (c * r) = ci.val * r + ri.val := Nat.mod_eq_of_lt hcrLt
    have hDiv1 : (ci.val * r + ri.val) / r = ci.val := by
      rw [Nat.mul_comm ci.val r, Nat.mul_add_div hr, Nat.div_eq_of_lt ri.isLt, Nat.add_zero]
    have hMod1 : (ci.val * r + ri.val) % r = ri.val := by
      rw [Nat.mul_comm ci.val r, Nat.mul_add_mod, Nat.mod_eq_of_lt ri.isLt]
    have hDiv2 : ri.val / r = 0 := Nat.div_eq_of_lt ri.isLt
    have hMod2 : ri.val % r = ri.val := Nat.mod_eq_of_lt ri.isLt
    simp only [unflatten, shapeProd, Nat.one_mul, Nat.mul_one, hDiv0, hMod0, hDiv1, hMod1, hDiv2, hMod2, Nat.div_one]
  rw [hUnf]
  have hInCoords : (List.range [1, r, 1, c].length).map (fun a => [0, ci.val, 0, ri.val].getD (#[0, 3, 2, 1].getD a 0) 0) =
      [0, ri.val, 0, ci.val] := rfl
  rw [hInCoords]
  have hFlat : flatIndex [1, r, 1, c] [0, ri.val, 0, ci.val] = ri.val * c + ci.val := by
    simp [flatIndex, shapeProd, Nat.one_mul, Nat.mul_one, Nat.zero_add]
  rw [hFlat]
  have hlt : ri.val * c + ci.val < shapeProd [1, r, 1, c] := by
    simp only [shapeProd, Nat.one_mul, Nat.mul_one]
    have h1 : (ri.val + 1) * c ≤ r * c := Nat.mul_le_mul_right c ri.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  simp only [hlt, ↓reduceDIte]

-- ============================================================================
-- 2. Genuine Non-Degenerate Rational Evaluators & Witnesses
--    (`coreFusionAllLawsInhabited`, `highFusionLawsInhabited`)
-- ============================================================================

private def ratMapTensorF (f : Rat → Rat) (t : TensorVal Rat) : TensorVal Rat where
  shape := t.shape
  data := fun i => f (t.data i)

private def ratConstTensorF (sh : List Nat) (q : Rat) : TensorVal Rat where
  shape := sh
  data := fun _ => q

private def ratSigF (q : Rat) : Rat := 1 / (1 + q * q)

private def ratActFnF : ConvActivation → Rat → Rat
  | .none => id
  | .relu => fun q => if q < 0 then 0 else q
  | .lut .sigmoid => ratSigF
  | .lut .silu => fun q => q * ratSigF q
  | .lut .gelu => fun q => q * q
  | .lut _ => id

private def ratNeActFnF : NeActSpec → Rat → Rat
  | .relu => ratActFnF .relu
  | .copy => id
  | .lut s => ratActFnF (.lut s)

private def ratSum (n : Nat) (f : Fin n → Rat) : Rat :=
  (List.finRange n).foldl (fun acc i => acc + f i) 0

private theorem ratSum_mul_right (n : Nat) (f : Fin n → Rat) (c : Rat) :
    ratSum n (fun i => f i * c) = ratSum n f * c := by
  have haux : ∀ (xs : List (Fin n)) (init : Rat),
      xs.foldl (fun acc i => acc + f i * c) (init * c) =
      xs.foldl (fun acc i => acc + f i) init * c := by
    intro xs
    induction xs with
    | nil => intro init; rfl
    | cons x rest ih =>
      intro init
      simp only [List.foldl_cons, ← Rat.add_mul]
      exact ih (init + f x)
  unfold ratSum
  have h0 := haux (List.finRange n) 0
  rwa [Rat.zero_mul] at h0

private theorem ratSum_congr {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i = g i) :
    ratSum n f = ratSum n g := by
  unfold ratSum; congr 1; funext acc i; rw [h i]

private theorem nat_sqrt_mul_self (a : Nat) : Nat.sqrt (a * a) = a := by
  have h1 : Nat.sqrt (a * a) * Nat.sqrt (a * a) ≤ a * a := Nat.sqrt_le (a * a)
  have h2 : a * a < (Nat.sqrt (a * a) + 1) * (Nat.sqrt (a * a) + 1) := Nat.lt_succ_sqrt (a * a)
  by_cases hlt : Nat.sqrt (a * a) < a
  · have hsucc : Nat.sqrt (a * a) + 1 ≤ a := Nat.succ_le_of_lt hlt
    have := Nat.mul_le_mul hsucc hsucc; omega
  · by_cases hgt : a < Nat.sqrt (a * a)
    · have := Nat.mul_lt_mul_of_lt_of_lt hgt hgt; omega
    · omega

private theorem rat_sq_num_den (r : Rat) :
    (r * r).num = r.num * r.num ∧ (r * r).den = r.den * r.den := by
  rw [Rat.mul_def]
  unfold Rat.normalize
  have hcop : (r.num * r.num).natAbs.Coprime (r.den * r.den) := by
    rw [Int.natAbs_mul]
    exact (r.reduced.mul_left r.reduced).mul_right (r.reduced.mul_left r.reduced)
  have hgcd : (r.num * r.num).natAbs.gcd (r.den * r.den) = 1 := hcop
  simp [hgcd]

private theorem ratSqrt?_sq_of_pos (r : Rat) (hr : 0 < r) :
    ratSqrt? (r * r) = some r := by
  have hrNumPos : 0 < r.num := by
    have hlt := (Rat.lt_iff 0 r).mp hr
    change (0 : Int) * ↑r.den < r.num * ↑(1 : Nat) at hlt
    omega
  have ⟨hNum, hDen⟩ := rat_sq_num_den r
  have hNumNonNeg : ¬((r * r).num < 0) := by
    rw [hNum]
    have h1 : 0 ≤ r.num * r.num := Int.mul_nonneg (Int.le_of_lt hrNumPos) (Int.le_of_lt hrNumPos)
    omega
  have hToNat : (r * r).num.toNat = r.num.toNat * r.num.toNat := by
    rw [hNum]
    have heq : (r.num.toNat : Int) = r.num := Int.toNat_of_nonneg (Int.le_of_lt hrNumPos)
    have hmul : ((r.num.toNat * r.num.toNat : Nat) : Int) = r.num * r.num := by
      rw [Int.natCast_mul, heq]
    rw [← hmul]; rfl
  unfold ratSqrt?
  simp only [hNumNonNeg, ↓reduceIte, hToNat, hDen, nat_sqrt_mul_self, beq_self_eq_true, Bool.and_self]
  congr 1
  have heq : (r.num.toNat : Int) = r.num := Int.toNat_of_nonneg (Int.le_of_lt hrNumPos)
  rw [heq, Rat.mkRat_self]

private theorem f64ListToRat?_len {fs : List Float} {qs : List Rat}
    (h : f64ListToRat? fs = some qs) : qs.length = fs.length := by
  induction fs generalizing qs with
  | nil => cases h; rfl
  | cons f rest ih =>
    unfold f64ListToRat? at h
    cases hf : f64ToRat? f with
    | none => simp [hf] at h
    | some q =>
      cases hr : f64ListToRat? rest with
      | none => simp [hf, hr] at h
      | some qs' =>
        simp only [hf, hr, Option.some.injEq] at h; subst h
        simp [ih hr]

private theorem f64ListToRat?_getElem {fs : List Float} {qs : List Rat}
    (h : f64ListToRat? fs = some qs) :
    ∀ i (hi : i < fs.length), f64ToRat? fs[i] = some (qs[i]'(f64ListToRat?_len h ▸ hi)) := by
  induction fs generalizing qs with
  | nil => intro i hi; simp at hi
  | cons f rest ih =>
    unfold f64ListToRat? at h
    cases hf : f64ToRat? f with
    | none => simp [hf] at h
    | some q =>
      cases hr : f64ListToRat? rest with
      | none => simp [hf, hr] at h
      | some qs' =>
        simp only [hf, hr, Option.some.injEq] at h; subst h
        intro i hi
        cases i with
        | zero => exact hf
        | succ i' => exact ih hr i' (by simpa using hi)

private theorem f64ArrayToRat?_size {fs : Array Float} {qs : Array Rat}
    (h : f64ArrayToRat? fs = some qs) : qs.size = fs.size := by
  unfold f64ArrayToRat? at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨ql, hql, rfl⟩ := h
  simpa using f64ListToRat?_len hql

private theorem f64ArrayToRat?_getD {fs : Array Float} {qs : Array Rat}
    (h : f64ArrayToRat? fs = some qs) {i : Nat} (hi : i < fs.size) :
    f64ToRat? fs[i] = some (qs.getD i 0) := by
  unfold f64ArrayToRat? at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨ql, hql, rfl⟩ := h
  have hget := f64ListToRat?_getElem hql i (by simpa using hi)
  have hiQ : i < ql.toArray.size := by rw [List.size_toArray, f64ListToRat?_len hql]; exact hi
  simp only [Array.getD, hiQ, ↓reduceDIte]
  exact hget

private theorem f64ArrayToRat?_replicate_zero (n : Nat) :
    f64ArrayToRat? (Array.replicate n 0.0) = some (Array.replicate n (0 : Rat)) := by
  have hList : f64ListToRat? (List.replicate n (0.0 : Float)) = some (List.replicate n (0 : Rat)) := by
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [List.replicate_succ, f64ListToRat?, ih]
      have h0 : f64ToRat? (0.0 : Float) = some (0 : Rat) := rfl
      rw [h0]
  unfold f64ArrayToRat?
  simp [Array.toList_replicate, hList]

private theorem shapeProd_pos_of_hasPositiveDims {ty : TensorType}
    (h : ty.hasPositiveDims = true) : 0 < shapeProd ty.shape.toList := by
  have haux : ∀ (l : List Nat), (∀ d ∈ l, d > 0) → 0 < shapeProd l := by
    intro l
    induction l with
    | nil => intro _; simp [shapeProd]
    | cons d ds ih =>
      intro hall
      simp only [shapeProd]
      exact Nat.mul_pos (hall d (List.mem_cons_self ..)) (ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)))
  apply haux
  intro d hd
  have h1 := Array.all_eq_true_iff_forall_mem.mp h d (Array.mem_def.mpr hd)
  simpa using h1

private theorem tensorVal_eq_of_data {α : Type} {a b : TensorVal α}
    (hsh : a.shape = b.shape)
    (hdata : ∀ (i : Fin (shapeProd a.shape)), a.data i = b.data ⟨i.val, hsh ▸ i.isLt⟩) :
    a = b := by
  cases a; cases b; dsimp only at hsh; subst hsh
  congr; funext i; exact hdata i

private def ratChannelIdx (sh : List Nat) (flatIdx : Nat) : Nat :=
  match sh with
  | [_, c] => flatIdx % c
  | [_, c, h, w] => (flatIdx / (h * w)) % c
  | _ => 0

private theorem ratChannelIdx_lt {sh : List Nat} (hlen : sh.length = 2 ∨ sh.length = 4)
    (hcPos : 0 < sh[1]!) (flatIdx : Nat) :
    ratChannelIdx sh flatIdx < sh[1]! := by
  rcases hlen with h2 | h4
  · match sh, h2 with
    | [_, c], _ => exact Nat.mod_lt _ hcPos
  · match sh, h4 with
    | [_, c, _, _], _ => exact Nat.mod_lt _ hcPos

private def ratEvalConst (p : ConstPayload) (outTy : TensorType) : Option (List (TensorVal Rat)) :=
  if !outTy.hasPositiveDims then none
  else match p.toFloat64? with
    | none => none
    | some fs =>
      match f64ArrayToRat? fs with
      | none => none
      | some qs =>
        if qs.size == shapeProd outTy.shape.toList then
          some [{ shape := outTy.shape.toList, data := fun i => qs.getD i.val 0 }]
        else none

private def ratBiasOk (b? : Option (TensorVal Rat)) (cout : Nat) : Bool :=
  match b? with
  | none => true
  | some b => shapeProd b.shape == cout

private def ratEvalConv (act : ConvActivation)
    (x w : TensorVal Rat) (b? : Option (TensorVal Rat)) (outTy : TensorType) :
    Option (List (TensorVal Rat)) :=
  if !(outTy.hasPositiveDims && (outTy.shape.size == 2 || outTy.shape.size == 4)) then none
  else
    let cout := outTy.shape[1]!
    if hx : 0 < shapeProd x.shape then
      match w.shape with
      | [cW, d1, d2, d3] =>
        let perOut := d1 * (d2 * d3)
        if cW == cout && cout > 0 && perOut > 0 then
          if ratBiasOk b? cout then
            some [{
              shape := outTy.shape.toList
              data := fun i =>
                let oc := ratChannelIdx outTy.shape.toList i.val
                let lin : Rat := ratSum perOut fun k =>
                  let xi := x.data ⟨(i.val + k.val) % shapeProd x.shape, Nat.mod_lt _ hx⟩
                  let wIdx := oc * perOut + k.val
                  let wi := if hw : wIdx < shapeProd w.shape then w.data ⟨wIdx, hw⟩ else 0
                  xi * wi
                let bi : Rat := match b? with
                  | none => 0
                  | some b => if hb : oc < shapeProd b.shape then b.data ⟨oc, hb⟩ else 0
                ratActFnF act (lin + bi)
            }]
          else none
        else none
      | _ => none
    else none

private def ratMatmul3D (trA trB : Bool) (qSc : Rat) (h m k n : Nat)
    (a b : TensorVal Rat) : TensorVal Rat where
  shape := [h, m, n]
  data := fun outIdx =>
    let mn := m * n
    let bi := outIdx.val / mn
    let rem := outIdx.val % mn
    let mi := rem / n
    let ni := rem % n
    qSc * ratSum k fun ki =>
      let idxA :=
        if trA then bi * (k * m) + ki.val * m + mi
        else bi * (m * k) + mi * k + ki.val
      let idxB :=
        if trB then bi * (n * k) + ni * k + ki.val
        else bi * (k * n) + ki.val * n + ni
      let va := if hlt : idxA < shapeProd a.shape then a.data ⟨idxA, hlt⟩ else 0
      let vb := if hlt : idxB < shapeProd b.shape then b.data ⟨idxB, hlt⟩ else 0
      va * vb

private def ratMatmul4D (trA trB : Bool) (qSc : Rat) (h m k n : Nat)
    (a b : TensorVal Rat) : TensorVal Rat where
  shape := [1, h, m, n]
  data := fun outIdx =>
    let mn := m * n
    let bi := outIdx.val / mn
    let rem := outIdx.val % mn
    let mi := rem / n
    let ni := rem % n
    qSc * ratSum k fun ki =>
      let idxA :=
        if trA then bi * (k * m) + ki.val * m + mi
        else bi * (m * k) + mi * k + ki.val
      let idxB :=
        if trB then bi * (n * k) + ni * k + ki.val
        else bi * (k * n) + ki.val * n + ni
      let va := if hlt : idxA < shapeProd a.shape then a.data ⟨idxA, hlt⟩ else 0
      let vb := if hlt : idxB < shapeProd b.shape then b.data ⟨idxB, hlt⟩ else 0
      va * vb

private def ratMatmulStacked (trA trB : Bool) (qSc : Rat) (h m k n : Nat)
    (a b : TensorVal Rat) : TensorVal Rat where
  shape := [1, h * m, 1, n]
  data := fun outIdx =>
    let row := outIdx.val / n
    let ni := outIdx.val % n
    let bi := row / m
    let mi := row % m
    let rA := if trA then k else m
    let rB := if trB then n else k
    qSc * ratSum k fun ki =>
      let idxA :=
        (bi * rA + (if trA then ki.val else mi)) * (if trA then m else k) + (if trA then mi else ki.val)
      let idxB :=
        (bi * rB + (if trB then ni else ki.val)) * (if trB then k else n) + (if trB then ki.val else ni)
      let va := if hlt : idxA < shapeProd a.shape then a.data ⟨idxA, hlt⟩ else 0
      let vb := if hlt : idxB < shapeProd b.shape then b.data ⟨idxB, hlt⟩ else 0
      va * vb

private def ratEvalMatmul (trA trB : Bool) (scaleBits : UInt16)
    (a b : TensorVal Rat) (outTy : TensorType) : Option (List (TensorVal Rat)) :=
  match f16ToRat? scaleBits with
  | none => none
  | some qSc =>
    match a.shape, b.shape, outTy.shape.toList with
    | [hA, rA, cA], [hB, rB, cB], [hO, mO, nO] =>
      let (m, kA) := if trA then (cA, rA) else (rA, cA)
      let (kB, n) := if trB then (cB, rB) else (rB, cB)
      if hA > 0 && m > 0 && kA > 0 && n > 0 &&
         hA == hB && kA == kB && hO == hA && mO == m && nO == n then
        some [ratMatmul3D trA trB qSc hA m kA n a b]
      else none
    | [1, cA, hA, wA], [1, cB, hB, wB], [1, cO, hO, wO] =>
      if hA > 1 || hB > 1 then
        let (m, kA) := if trA then (wA, hA) else (hA, wA)
        let (kB, n) := if trB then (wB, hB) else (hB, wB)
        if cA > 0 && m > 0 && kA > 1 && n > 0 && (m > 1 || n > 1 || cA == 1) &&
           cA == cB && kA == kB && cO == cA && hO == m && wO == n then
          some [ratMatmul4D trA trB qSc cA m kA n a b]
        else none
      else if hA == 1 && hB == 1 && hO == 1 then
        let stacked? : Option (Nat × Nat × Nat × Nat) :=
          if !trA && !trB then
            if wA > 0 && cB > 0 && cB % wA == 0 then
              let h := cB / wA
              if h > 0 && cA > 0 && cA % h == 0 then some (h, cA / h, wA, wB) else none
            else none
          else if trA && !trB then
            if cA == cB then some (1, wA, cA, wB) else none
          else if !trA && trB then
            if wA == wB then some (1, cA, wA, cB) else none
          else
            if cA == wB then some (1, wA, cA, cB) else none
        match stacked? with
        | some (h, m, k, n) =>
          if h > 0 && m > 0 && k > 0 && n > 0 && cO == h * m && wO == n then
            some [ratMatmulStacked trA trB qSc h m k n a b]
          else none
        | none => none
      else none
    | _, _, _ => none

private def ratCoreAllEvalOp : CoreOp → List (TensorVal Rat) → List TensorType → Option (List (TensorVal Rat))
  | .const p, [], [outTy] => ratEvalConst p outTy
  | .lut neAct, [t], [outTy] =>
    if t.shape == outTy.shape.toList then some [ratMapTensorF (ratNeActFnF neAct) t] else none
  | .elemUnary (.scalarMul bits), [m], [outTy] =>
    if m.shape == outTy.shape.toList then
      match f16ToRat? bits with
      | some qSc => some [ratMapTensorF (· * qSc) m]
      | none => none
    else none
  | .elemUnary (.scalarDiv bits), [m], [outTy] =>
    if m.shape == outTy.shape.toList then
      match f16ToRat? bits with
      | some qSc => if qSc == 0 then none else some [ratMapTensorF (· / qSc) m]
      | none => none
    else none
  | .elemBinary .mul, [a, b], [outTy] =>
    if h : a.shape = b.shape then
      if a.shape == outTy.shape.toList then
        some [{ shape := a.shape, data := fun i => a.data i * b.data ⟨i.val, h ▸ i.isLt⟩ }]
      else none
    else if a.shape == outTy.shape.toList && shapeProd b.shape == 1 then
      if hb : 0 < shapeProd b.shape then
        some [ratMapTensorF (· * b.data ⟨0, hb⟩) a]
      else none
    else if b.shape == outTy.shape.toList && shapeProd a.shape == 1 then
      if ha : 0 < shapeProd a.shape then
        some [ratMapTensorF (a.data ⟨0, ha⟩ * ·) b]
      else none
    else none
  | .elemBinary .div, [a, b], [outTy] =>
    if a.shape == outTy.shape.toList && shapeProd b.shape == 1 then
      if hb : 0 < shapeProd b.shape then
        let d := b.data ⟨0, hb⟩
        if d == 0 then none else some [ratMapTensorF (· / d) a]
      else none
    else none
  | .elemBinary .add, [a, b], [outTy] =>
    if a.shape == outTy.shape.toList && isChannelBiasShapeCore b.shape.toArray outTy.shape then
      some [{
        shape := a.shape
        data := fun i =>
          let oc := ratChannelIdx a.shape i.val
          let bv := if hb : oc < shapeProd b.shape then b.data ⟨oc, hb⟩ else 0
          a.data i + bv
      }]
    else if b.shape == outTy.shape.toList && isChannelBiasShapeCore a.shape.toArray outTy.shape then
      some [{
        shape := b.shape
        data := fun i =>
          let oc := ratChannelIdx b.shape i.val
          let av := if ha : oc < shapeProd a.shape then a.data ⟨oc, ha⟩ else 0
          av + b.data i
      }]
    else if h : a.shape = b.shape then
      if a.shape == outTy.shape.toList then
        some [{ shape := a.shape, data := fun i => a.data i + b.data ⟨i.val, h ▸ i.isLt⟩ }]
      else none
    else none
  | .conv _ _ _ _ _ _ false act, [x, w], [outTy] => ratEvalConv act x w none outTy
  | .conv _ _ _ _ _ _ true act, [x, w, b], [outTy] => ratEvalConv act x w (some b) outTy
  | .transpose perm, [x], [_] => (evalTranspose perm x).map (fun r => [r])
  | .matmul trA trB scaleBits, [a, b], [outTy] => ratEvalMatmul trA trB scaleBits a b outTy
  | _, _, _ => none

private theorem ratEvalConst_len (p : ConstPayload) (outTy : TensorType) (outs : List (TensorVal Rat))
    (h : ratEvalConst p outTy = some outs) : outs.length = 1 := by
  unfold ratEvalConst at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h; rfl
        · cases h

private theorem array_toList_getElem!_one (a : Array Nat) (h : a.size = 2 ∨ a.size = 4) :
    a.toList[1]! = a[1]! := by
  match hL : a.toList, (show a.toList.length = 2 ∨ a.toList.length = 4 by simpa using h) with
  | [d0, d1], _ =>
    have ha : a = #[d0, d1] := by rw [← Array.toArray_toList (xs := a), hL]
    rw [ha]; rfl
  | [d0, d1, d2, d3], _ =>
    have ha : a = #[d0, d1, d2, d3] := by rw [← Array.toArray_toList (xs := a), hL]
    rw [ha]; rfl

private theorem ratChannelIdx_eq_of_selfBias {sh : Array Nat}
    (hRank : sh.size = 2 ∨ sh.size = 4)
    (hSelf : isChannelBiasShapeCore sh sh = true)
    {i : Nat} (hi : i < sh[1]!) :
    ratChannelIdx sh.toList i = i := by
  have hne0 : (sh[1]! == 0) = false := by
    apply beq_eq_false_iff_ne.mpr; omega
  unfold isChannelBiasShapeCore at hSelf
  rcases hRank with h2 | h4
  · match hs : sh.toList, (show sh.toList.length = 2 by simpa using h2) with
    | [n, c], _ =>
      have hArr : sh = #[n, c] := by rw [← Array.toArray_toList (xs := sh), hs]
      have h1Eq : sh[1]! = c := by rw [hArr]; rfl
      rw [h1Eq] at hi
      simp [ratChannelIdx, Nat.mod_eq_of_lt hi]
  · simp only [h4, show (4 == 2) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
      hne0] at hSelf
    match hs : sh.toList, (show sh.toList.length = 4 by simpa using h4) with
    | [n, c, h, w], _ =>
      have hArr : sh = #[n, c, h, w] := by rw [← Array.toArray_toList (xs := sh), hs]
      rw [hArr] at hSelf
      have h1Eq : (#[n, c, h, w] : Array Nat)[1]! = c := rfl
      rw [h1Eq] at hSelf
      have hhw1 : h = 1 ∧ w = 1 := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at hSelf
        rcases hSelf with (hEq | hEq) | ⟨_, (hE | hE) | hE⟩
        · have hsz := congrArg Array.toList hEq; simp at hsz; exact ⟨hsz.2.1, hsz.2.2⟩
        · have hsz := congrArg Array.size hEq; simp at hsz
        · have hsz := congrArg Array.size hE; simp at hsz
        · have hsz := congrArg Array.size hE; simp at hsz
        · have hsz := congrArg Array.size hE; simp at hsz
      have h1Eq' : sh[1]! = c := by rw [hArr]; rfl
      rw [h1Eq'] at hi
      simp [ratChannelIdx, hhw1.1, hhw1.2, Nat.mod_eq_of_lt hi]

private def ratBiasVal (b? : Option (TensorVal Rat)) (oc : Nat) : Rat :=
  match b? with
  | none => 0
  | some b => if hb : oc < shapeProd b.shape then b.data ⟨oc, hb⟩ else 0

private theorem ratEvalConv_elim {act : ConvActivation} {x w : TensorVal Rat}
    {b? : Option (TensorVal Rat)} {outTy : TensorType} {outs : List (TensorVal Rat)}
    (h : ratEvalConv act x w b? outTy = some outs) :
    ∃ (_hOutOk : (outTy.hasPositiveDims && (outTy.shape.size == 2 || outTy.shape.size == 4)) = true)
      (hx : 0 < shapeProd x.shape) (cW d1 d2 d3 : Nat) (_hW : w.shape = [cW, d1, d2, d3])
      (_hWOk : (cW == outTy.shape[1]! && decide (outTy.shape[1]! > 0) && decide (d1 * (d2 * d3) > 0)) = true)
      (_hBias : ratBiasOk b? outTy.shape[1]! = true),
      outs = [{
        shape := outTy.shape.toList
        data := fun i =>
          let oc := ratChannelIdx outTy.shape.toList i.val
          let lin : Rat := ratSum (d1 * (d2 * d3)) fun k =>
            let xi := x.data ⟨(i.val + k.val) % shapeProd x.shape, Nat.mod_lt _ hx⟩
            let wIdx := oc * (d1 * (d2 * d3)) + k.val
            let wi := if hw : wIdx < shapeProd w.shape then w.data ⟨wIdx, hw⟩ else 0
            xi * wi
          ratActFnF act (lin + ratBiasVal b? oc)
      }] := by
  cases w with | mk wSh wData =>
  unfold ratEvalConv at h
  cases hOut : (outTy.hasPositiveDims && (outTy.shape.size == 2 || outTy.shape.size == 4)) with
  | false => simp [hOut] at h
  | true =>
    simp only [hOut, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hx : 0 < shapeProd x.shape
    · simp only [hx, ↓reduceDIte] at h
      match wSh, wData, h with
      | [cW, d1, d2, d3], wData, h =>
        dsimp only at h
        cases hWOk : (cW == outTy.shape[1]! && decide (outTy.shape[1]! > 0) && decide (d1 * (d2 * d3) > 0)) with
        | false => simp [hWOk] at h
        | true =>
          simp only [hWOk, ↓reduceIte] at h
          by_cases hBias : ratBiasOk b? outTy.shape[1]! = true
          · simp only [hBias, ↓reduceIte, Option.some.injEq] at h
            exact ⟨rfl, hx, cW, d1, d2, d3, rfl, hWOk, hBias, h.symm⟩
          · have hBF : ratBiasOk b? outTy.shape[1]! = false := Bool.eq_false_iff.mpr hBias
            simp [hBF] at h
      | [], _, h | [_], _, h | [_, _], _, h | [_, _, _], _, h | _ :: _ :: _ :: _ :: _ :: _, _, h =>
        cases h
    · simp [hx] at h

private theorem ratEvalConv_len (act : ConvActivation) (x w : TensorVal Rat)
    (b? : Option (TensorVal Rat)) (outTy : TensorType) (outs : List (TensorVal Rat))
    (h : ratEvalConv act x w b? outTy = some outs) : outs.length = 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hEq⟩ := ratEvalConv_elim h
  rw [hEq]; rfl

private theorem ratEvalMatmul_len (trA trB : Bool) (scaleBits : UInt16) (a b : TensorVal Rat)
    (outTy : TensorType) (outs : List (TensorVal Rat))
    (h : ratEvalMatmul trA trB scaleBits a b outTy = some outs) : outs.length = 1 := by
  unfold ratEvalMatmul at h
  cases hSc : f16ToRat? scaleBits with
  | none => rw [hSc] at h; cases h
  | some qSc =>
    rw [hSc] at h; dsimp only at h
    split at h
    · cases trA <;> cases trB <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;>
        (split at h <;> cases h; rfl)
    · split at h
      · cases trA <;> cases trB <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;>
          (split at h <;> cases h; rfl)
      · split at h
        · split at h
          · split at h <;> cases h; rfl
          · cases h
        · cases h
    · cases h

private theorem ratEvalMatmul_shape (trA trB : Bool) (scaleBits : UInt16) (a b m : TensorVal Rat)
    (outTy : TensorType) (h : ratEvalMatmul trA trB scaleBits a b outTy = some [m]) :
    m.shape = outTy.shape.toList := by
  unfold ratEvalMatmul at h
  cases hSc : f16ToRat? scaleBits with
  | none => rw [hSc] at h; cases h
  | some qSc =>
    rw [hSc] at h; dsimp only at h
    split at h
    · rename_i hA rA cA hB rB cB hO mO nO _ _ hOEq
      rw [hOEq]
      cases trA <;> cases trB <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;>
        (split at h
         · rename_i hc; simp only [Option.some.injEq, List.cons.injEq, and_true] at h; subst h
           simp only [Bool.and_eq_true, beq_iff_eq] at hc
           simp [ratMatmul3D, hc.1.1.2, hc.1.2, hc.2]
         · cases h)
    · rename_i cA hA wA cB hB wB cO hO wO _ _ hOEq
      rw [hOEq]
      split at h
      · cases trA <;> cases trB <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;>
          (split at h
           · rename_i hc; simp only [Option.some.injEq, List.cons.injEq, and_true] at h; subst h
             simp only [Bool.and_eq_true, beq_iff_eq] at hc
             simp [ratMatmul4D, hc.1.1.2, hc.1.2, hc.2]
           · cases h)
      · split at h
        · rename_i hAll1
          simp only [Bool.and_eq_true, beq_iff_eq] at hAll1
          split at h
          · split at h
            · rename_i hc; simp only [Option.some.injEq, List.cons.injEq, and_true] at h; subst h
              simp only [Bool.and_eq_true, beq_iff_eq] at hc
              simp [ratMatmulStacked, hc.1.2, hc.2, hAll1.2]
            · cases h
          · cases h
        · cases h
    · cases h

private def ratCoreAllSemantics : OpSemantics CoreOp Rat where
  evalOp := ratCoreAllEvalOp
  evalOp_len op ins outTys outs h := by
    unfold ratCoreAllEvalOp at h
    split at h
    · exact ratEvalConst_len _ _ _ h
    · split at h <;> (cases h; try rfl)
    · split at h
      · split at h <;> (cases h; try rfl)
      · cases h
    · split at h
      · split at h
        · split at h <;> (cases h; try rfl)
        · cases h
      · cases h
    · split at h
      · split at h <;> (cases h; try rfl)
      · split at h
        · split at h <;> (cases h; try rfl)
        · split at h
          · split at h <;> (cases h; try rfl)
          · cases h
    · split at h
      · split at h
        · dsimp only at h; split at h <;> (cases h; try rfl)
        · cases h
      · cases h
    · split at h
      · cases h; rfl
      · split at h
        · cases h; rfl
        · split at h
          · split at h <;> (cases h; try rfl)
          · cases h
    · exact ratEvalConv_len _ _ _ _ _ _ h
    · exact ratEvalConv_len _ _ _ _ _ _ h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨_, _, rfl⟩ := h; rfl
    · exact ratEvalMatmul_len _ _ _ _ _ _ _ h
    · cases h

private theorem ratEvalMatmul_scale_eq (trA trB : Bool) (oldBits newBits : UInt16)
    (qOld qNew : Rat) (a b m : TensorVal Rat) (outTy : TensorType)
    (hOld : f16ToRat? oldBits = some qOld)
    (hNew : f16ToRat? newBits = some qNew)
    (hMm : ratEvalMatmul trA trB oldBits a b outTy = some [m])
    (f : Rat → Rat) (hf : ∀ d : Rat, f (qOld * d) = qNew * d) :
    ratEvalMatmul trA trB newBits a b outTy = some [ratMapTensorF f m] := by
  unfold ratEvalMatmul at hMm ⊢
  rw [hOld] at hMm; rw [hNew]
  dsimp only at hMm ⊢
  split at hMm
  · cases trA <;> cases trB <;> simp only [Bool.false_eq_true, ↓reduceIte] at hMm ⊢ <;>
      (split at hMm
       · rename_i hc
         simp only [Option.some.injEq, List.cons.injEq, and_true] at hMm; subst hMm
         simp only [hc, ↓reduceIte, Option.some.injEq, List.cons.injEq, and_true]
         refine tensorVal_eq_of_data rfl ?_; intro i
         exact (hf _).symm
       · cases hMm)
  · split at hMm
    · rename_i hGt
      simp only [hGt, ↓reduceIte]
      cases trA <;> cases trB <;> simp only [Bool.false_eq_true, ↓reduceIte] at hMm ⊢ <;>
        (split at hMm
         · rename_i hc
           simp only [Option.some.injEq, List.cons.injEq, and_true] at hMm; subst hMm
           simp only [hc, ↓reduceIte, Option.some.injEq, List.cons.injEq, and_true]
           refine tensorVal_eq_of_data rfl ?_; intro i
           exact (hf _).symm
         · cases hMm)
    · rename_i hNotGt
      simp only [hNotGt, Bool.false_eq_true, ↓reduceIte]
      split at hMm
      · rename_i hAll1
        simp only [hAll1, ↓reduceIte]
        split at hMm
        · rename_i hSt
          split at hMm
          · rename_i hc
            simp only [Option.some.injEq, List.cons.injEq, and_true] at hMm; subst hMm
            simp only [hc, ↓reduceIte, Option.some.injEq, List.cons.injEq, and_true]
            refine tensorVal_eq_of_data rfl ?_; intro i
            exact (hf _).symm
          · cases hMm
        · cases hMm
      · cases hMm
  · cases hMm

private theorem ratMatmul3D_trA_eq (trB : Bool) (qSc : Rat) (h m k n : Nat)
    (hh : 0 < h) (hm : 0 < m) (hk : 0 < k) (hn : 0 < n)
    (origA aT b : TensorVal Rat)
    (hOrigSh : origA.shape = [h, k, m])
    (hTr : evalTranspose #[0, 2, 1] origA = some aT) :
    ratMatmul3D false trB qSc h m k n aT b = ratMatmul3D true trB qSc h m k n origA b := by
  obtain ⟨haTSh, haTData⟩ := evalTranspose_021_data hh hk hm hOrigSh hTr
  refine tensorVal_eq_of_data rfl ?_
  intro outIdx
  dsimp only [ratMatmul3D]
  congr 1
  apply ratSum_congr
  intro ki
  have hmnPos : 0 < m * n := Nat.mul_pos hm hn
  have hOutLt : outIdx.val < h * (m * n) := by simpa [ratMatmul3D, shapeProd, Nat.mul_one] using outIdx.isLt
  have hbiLt : outIdx.val / (m * n) < h := (Nat.div_lt_iff_lt_mul hmnPos).mpr hOutLt
  have hremLt : outIdx.val % (m * n) < m * n := Nat.mod_lt _ hmnPos
  have hmiLt : outIdx.val % (m * n) / n < m := (Nat.div_lt_iff_lt_mul hn).mpr hremLt
  have hltA1 : outIdx.val / (m * n) * (m * k) + outIdx.val % (m * n) / n * k + ki.val < shapeProd aT.shape := by
    rw [haTSh]; simp only [shapeProd, Nat.mul_one]
    have h1 : (outIdx.val % (m * n) / n + 1) * k ≤ m * k := Nat.mul_le_mul_right k hmiLt
    have h2 : (outIdx.val / (m * n) + 1) * (m * k) ≤ h * (m * k) := Nat.mul_le_mul_right (m * k) hbiLt
    rw [Nat.add_mul, Nat.one_mul] at h1 h2; omega
  have hltA2 : outIdx.val / (m * n) * (k * m) + ki.val * m + outIdx.val % (m * n) / n < shapeProd origA.shape := by
    rw [hOrigSh]; simp only [shapeProd, Nat.mul_one]
    have h1 : (ki.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m ki.isLt
    have h2 : (outIdx.val / (m * n) + 1) * (k * m) ≤ h * (k * m) := Nat.mul_le_mul_right (k * m) hbiLt
    rw [Nat.add_mul, Nat.one_mul] at h1 h2; omega
  simp only [Bool.false_eq_true, ↓reduceIte, hltA1, hltA2, ↓reduceDIte]
  rw [haTData ⟨outIdx.val / (m * n), hbiLt⟩ ⟨outIdx.val % (m * n) / n, hmiLt⟩ ki]

private theorem ratMatmul3D_trB_eq (trA : Bool) (qSc : Rat) (h m k n : Nat)
    (hh : 0 < h) (hm : 0 < m) (hk : 0 < k) (hn : 0 < n)
    (a origB bT : TensorVal Rat)
    (hOrigSh : origB.shape = [h, n, k])
    (hTr : evalTranspose #[0, 2, 1] origB = some bT) :
    ratMatmul3D trA false qSc h m k n a bT = ratMatmul3D trA true qSc h m k n a origB := by
  obtain ⟨hbTSh, hbTData⟩ := evalTranspose_021_data hh hn hk hOrigSh hTr
  refine tensorVal_eq_of_data rfl ?_
  intro outIdx
  dsimp only [ratMatmul3D]
  congr 1
  apply ratSum_congr
  intro ki
  have hmnPos : 0 < m * n := Nat.mul_pos hm hn
  have hOutLt : outIdx.val < h * (m * n) := by simpa [ratMatmul3D, shapeProd, Nat.mul_one] using outIdx.isLt
  have hbiLt : outIdx.val / (m * n) < h := (Nat.div_lt_iff_lt_mul hmnPos).mpr hOutLt
  have hniLt : outIdx.val % (m * n) % n < n := Nat.mod_lt _ hn
  have hltB1 : outIdx.val / (m * n) * (k * n) + ki.val * n + outIdx.val % (m * n) % n < shapeProd bT.shape := by
    rw [hbTSh]; simp only [shapeProd, Nat.mul_one]
    have h1 : (ki.val + 1) * n ≤ k * n := Nat.mul_le_mul_right n ki.isLt
    have h2 : (outIdx.val / (m * n) + 1) * (k * n) ≤ h * (k * n) := Nat.mul_le_mul_right (k * n) hbiLt
    rw [Nat.add_mul, Nat.one_mul] at h1 h2; omega
  have hltB2 : outIdx.val / (m * n) * (n * k) + outIdx.val % (m * n) % n * k + ki.val < shapeProd origB.shape := by
    rw [hOrigSh]; simp only [shapeProd, Nat.mul_one]
    have h1 : (outIdx.val % (m * n) % n + 1) * k ≤ n * k := Nat.mul_le_mul_right k hniLt
    have h2 : (outIdx.val / (m * n) + 1) * (n * k) ≤ h * (n * k) := Nat.mul_le_mul_right (n * k) hbiLt
    rw [Nat.add_mul, Nat.one_mul] at h1 h2; omega
  simp only [Bool.false_eq_true, ↓reduceIte, hltB1, hltB2, ↓reduceDIte]
  rw [hbTData ⟨outIdx.val / (m * n), hbiLt⟩ ki ⟨outIdx.val % (m * n) % n, hniLt⟩]

private theorem ratMatmul4D_trA_eq (trB : Bool) (qSc : Rat) (h m k n : Nat)
    (hh : 0 < h) (hm : 0 < m) (hk : 0 < k) (hn : 0 < n)
    (origA aT b : TensorVal Rat)
    (hOrigSh : origA.shape = [1, h, k, m])
    (hTr : evalTranspose #[0, 1, 3, 2] origA = some aT) :
    ratMatmul4D false trB qSc h m k n aT b = ratMatmul4D true trB qSc h m k n origA b := by
  obtain ⟨haTSh, haTData⟩ := evalTranspose_0132_data_poly hh hk hm hOrigSh hTr
  refine tensorVal_eq_of_data rfl ?_
  intro outIdx
  dsimp only [ratMatmul4D]
  congr 1
  apply ratSum_congr
  intro ki
  have hmnPos : 0 < m * n := Nat.mul_pos hm hn
  have hOutLt : outIdx.val < h * (m * n) := by simpa [ratMatmul4D, shapeProd, Nat.one_mul, Nat.mul_one] using outIdx.isLt
  have hbiLt : outIdx.val / (m * n) < h := (Nat.div_lt_iff_lt_mul hmnPos).mpr hOutLt
  have hremLt : outIdx.val % (m * n) < m * n := Nat.mod_lt _ hmnPos
  have hmiLt : outIdx.val % (m * n) / n < m := (Nat.div_lt_iff_lt_mul hn).mpr hremLt
  have hltA1 : outIdx.val / (m * n) * (m * k) + outIdx.val % (m * n) / n * k + ki.val < shapeProd aT.shape := by
    rw [haTSh]; exact flatIdx4D_lt { c := h, h := m, w := k } ⟨_, hbiLt⟩ ⟨_, hmiLt⟩ ki
  have hltA2 : outIdx.val / (m * n) * (k * m) + ki.val * m + outIdx.val % (m * n) / n < shapeProd origA.shape := by
    rw [hOrigSh]; exact flatIdx4D_lt { c := h, h := k, w := m } ⟨_, hbiLt⟩ ki ⟨_, hmiLt⟩
  simp only [Bool.false_eq_true, ↓reduceIte, hltA1, hltA2, ↓reduceDIte]
  have hdat := haTData ⟨outIdx.val / (m * n), hbiLt⟩ ⟨outIdx.val % (m * n) / n, hmiLt⟩ ki
  dsimp only [flatIdx4D] at hdat
  rw [hdat]

private theorem ratMatmul4D_trB_eq (trA : Bool) (qSc : Rat) (h m k n : Nat)
    (hh : 0 < h) (hm : 0 < m) (hk : 0 < k) (hn : 0 < n)
    (a origB bT : TensorVal Rat)
    (hOrigSh : origB.shape = [1, h, n, k])
    (hTr : evalTranspose #[0, 1, 3, 2] origB = some bT) :
    ratMatmul4D trA false qSc h m k n a bT = ratMatmul4D trA true qSc h m k n a origB := by
  obtain ⟨hbTSh, hbTData⟩ := evalTranspose_0132_data_poly hh hn hk hOrigSh hTr
  refine tensorVal_eq_of_data rfl ?_
  intro outIdx
  dsimp only [ratMatmul4D]
  congr 1
  apply ratSum_congr
  intro ki
  have hmnPos : 0 < m * n := Nat.mul_pos hm hn
  have hOutLt : outIdx.val < h * (m * n) := by simpa [ratMatmul4D, shapeProd, Nat.one_mul, Nat.mul_one] using outIdx.isLt
  have hbiLt : outIdx.val / (m * n) < h := (Nat.div_lt_iff_lt_mul hmnPos).mpr hOutLt
  have hniLt : outIdx.val % (m * n) % n < n := Nat.mod_lt _ hn
  have hltB1 : outIdx.val / (m * n) * (k * n) + ki.val * n + outIdx.val % (m * n) % n < shapeProd bT.shape := by
    rw [hbTSh]; exact flatIdx4D_lt { c := h, h := k, w := n } ⟨_, hbiLt⟩ ki ⟨_, hniLt⟩
  have hltB2 : outIdx.val / (m * n) * (n * k) + outIdx.val % (m * n) % n * k + ki.val < shapeProd origB.shape := by
    rw [hOrigSh]; exact flatIdx4D_lt { c := h, h := n, w := k } ⟨_, hbiLt⟩ ⟨_, hniLt⟩ ki
  simp only [Bool.false_eq_true, ↓reduceIte, hltB1, hltB2, ↓reduceDIte]
  have hdat := hbTData ⟨outIdx.val / (m * n), hbiLt⟩ ki ⟨outIdx.val % (m * n) % n, hniLt⟩
  dsimp only [flatIdx4D] at hdat
  rw [hdat]

private theorem ratMatmulStacked_trA_eq (trB : Bool) (qSc : Rat) (m k n : Nat)
    (hm : 0 < m) (hk : 0 < k) (hn : 0 < n)
    (origA aT b : TensorVal Rat)
    (hOrigSh : origA.shape = [1, k, 1, m])
    (hTr : evalTranspose #[0, 3, 2, 1] origA = some aT) :
    ratMatmulStacked false trB qSc 1 m k n aT b = ratMatmulStacked true trB qSc 1 m k n origA b := by
  obtain ⟨haTSh, haTData⟩ := evalTranspose_0321_data hk hm hOrigSh hTr
  refine tensorVal_eq_of_data rfl ?_
  intro outIdx
  dsimp only [ratMatmulStacked]
  congr 1
  apply ratSum_congr
  intro ki
  have hOutLt : outIdx.val < m * n := by simpa [ratMatmulStacked, shapeProd, Nat.one_mul, Nat.mul_one] using outIdx.isLt
  have hrowLt : outIdx.val / n < m := (Nat.div_lt_iff_lt_mul hn).mpr hOutLt
  have hbi0 : outIdx.val / n / m = 0 := Nat.div_eq_of_lt hrowLt
  have hmiEq : outIdx.val / n % m = outIdx.val / n := Nat.mod_eq_of_lt hrowLt
  simp only [Bool.false_eq_true, ↓reduceIte, hbi0, hmiEq, Nat.zero_mul, Nat.zero_add]
  have hltA1 : outIdx.val / n * k + ki.val < shapeProd aT.shape := by
    rw [haTSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
    have h1 : (outIdx.val / n + 1) * k ≤ m * k := Nat.mul_le_mul_right k hrowLt
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hltA2 : ki.val * m + outIdx.val / n < shapeProd origA.shape := by
    rw [hOrigSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
    have h1 : (ki.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m ki.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  simp only [hltA1, hltA2, ↓reduceDIte]
  rw [haTData ⟨outIdx.val / n, hrowLt⟩ ki]

private theorem ratMatmulStacked_trB_eq (trA : Bool) (qSc : Rat) (m k n : Nat)
    (_hm : 0 < m) (hk : 0 < k) (hn : 0 < n)
    (a origB bT : TensorVal Rat)
    (hOrigSh : origB.shape = [1, n, 1, k])
    (hTr : evalTranspose #[0, 3, 2, 1] origB = some bT) :
    ratMatmulStacked trA false qSc 1 m k n a bT = ratMatmulStacked trA true qSc 1 m k n a origB := by
  obtain ⟨hbTSh, hbTData⟩ := evalTranspose_0321_data hn hk hOrigSh hTr
  refine tensorVal_eq_of_data rfl ?_
  intro outIdx
  dsimp only [ratMatmulStacked]
  congr 1
  apply ratSum_congr
  intro ki
  have hOutLt : outIdx.val < m * n := by simpa [ratMatmulStacked, shapeProd, Nat.one_mul, Nat.mul_one] using outIdx.isLt
  have hrowLt : outIdx.val / n < m := (Nat.div_lt_iff_lt_mul hn).mpr hOutLt
  have hbi0 : outIdx.val / n / m = 0 := Nat.div_eq_of_lt hrowLt
  have hniLt : outIdx.val % n < n := Nat.mod_lt _ hn
  simp only [Bool.false_eq_true, ↓reduceIte, hbi0, Nat.zero_mul, Nat.zero_add]
  have hltB1 : ki.val * n + outIdx.val % n < shapeProd bT.shape := by
    rw [hbTSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
    have h1 : (ki.val + 1) * n ≤ k * n := Nat.mul_le_mul_right n ki.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hltB2 : outIdx.val % n * k + ki.val < shapeProd origB.shape := by
    rw [hOrigSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
    have h1 : (outIdx.val % n + 1) * k ≤ n * k := Nat.mul_le_mul_right k hniLt
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  simp only [hltB1, hltB2, ↓reduceDIte]
  rw [hbTData ki ⟨outIdx.val % n, hniLt⟩]

private theorem evalTranspose_021_orig_shape {α : Type} {orig tT : TensorVal α} {h r c : Nat}
    (hTr : evalTranspose #[0, 2, 1] orig = some tT) (hTSh : tT.shape = [h, r, c]) :
    orig.shape = [h, c, r] := by
  unfold evalTranspose at hTr
  split at hTr
  · rename_i hcond
    dsimp only at hTr
    split at hTr
    · simp only [Option.some.injEq] at hTr; subst hTr
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      have hlen : orig.shape.length = 3 := hcond.1.2.symm
      match hs : orig.shape, hlen with
      | [d0, d1, d2], _ =>
        simp [transposeShape, hs] at hTSh
        rcases hTSh with ⟨rfl, rfl, rfl⟩; rfl
    · cases hTr
  · cases hTr

private theorem evalTranspose_0132_orig_shape {α : Type} {orig tT : TensorVal α} {b0 h r c : Nat}
    (hTr : evalTranspose #[0, 1, 3, 2] orig = some tT) (hTSh : tT.shape = [b0, h, r, c]) :
    orig.shape = [b0, h, c, r] := by
  unfold evalTranspose at hTr
  split at hTr
  · rename_i hcond
    dsimp only at hTr
    split at hTr
    · simp only [Option.some.injEq] at hTr; subst hTr
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      have hlen : orig.shape.length = 4 := hcond.1.2.symm
      match hs : orig.shape, hlen with
      | [d0, d1, d2, d3], _ =>
        simp [transposeShape, hs] at hTSh
        rcases hTSh with ⟨rfl, rfl, rfl, rfl⟩; rfl
    · cases hTr
  · cases hTr

private theorem evalTranspose_0321_orig_shape {α : Type} {orig tT : TensorVal α} {b0 r mid c : Nat}
    (hTr : evalTranspose #[0, 3, 2, 1] orig = some tT) (hTSh : tT.shape = [b0, r, mid, c]) :
    orig.shape = [b0, c, mid, r] := by
  unfold evalTranspose at hTr
  split at hTr
  · rename_i hcond
    dsimp only at hTr
    split at hTr
    · simp only [Option.some.injEq] at hTr; subst hTr
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      have hlen : orig.shape.length = 4 := hcond.1.2.symm
      match hs : orig.shape, hlen with
      | [d0, d1, d2, d3], _ =>
        simp [transposeShape, hs] at hTSh
        rcases hTSh with ⟨rfl, rfl, rfl, rfl⟩; rfl
    · cases hTr
  · cases hTr

private theorem ratMatmul4D_eq_stacked_11k1 (qSc : Rat) (k : Nat) (a origB : TensorVal Rat) :
    ratMatmul4D false true qSc 1 1 k 1 a origB = ratMatmulStacked false true qSc 1 1 k 1 a origB := by
  refine tensorVal_eq_of_data rfl ?_
  intro outIdx
  have h0 : outIdx.val = 0 := by
    have hlt := outIdx.isLt; simp [ratMatmul4D, shapeProd] at hlt; omega
  simp [ratMatmul4D, ratMatmulStacked, h0]

theorem coreFusionAllLawsInhabited : CoreFusionAllLawsInhabited := by
  let ty1 : TensorType := { shape := #[1, 1, 1, 1], dtype := .fp16 }
  let ty1f32 : TensorType := { shape := #[1], dtype := .f32 }
  let ty4 : TensorType := { shape := #[1, 1, 2, 2], dtype := .fp16 }
  let x1 := ratConstTensorF [1, 1, 1, 1] 1
  let x2 := ratConstTensorF [1, 1, 1, 1] 2
  let w1 := ratConstTensorF [1, 1, 1, 1] 1
  let w3 := ratConstTensorF [1, 1, 1, 1] 3
  let b0 := ratConstTensorF [1] 0
  let b5 := ratConstTensorF [1] 5
  refine ⟨ratCoreAllSemantics, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. SiluFusionLaw
    intro x s y sigTy outTy _ hsig hmul
    dsimp only [ratCoreAllSemantics, ratCoreAllEvalOp] at hsig
    split at hsig
    · simp only [Option.some.injEq, List.cons.injEq, and_true] at hsig; subst hsig
      have hsh : (ratMapTensorF (ratNeActFnF (.lut .sigmoid)) x).shape = x.shape := rfl
      rcases hmul with hmul | hmul <;>
        (dsimp only [ratCoreAllSemantics, ratCoreAllEvalOp] at hmul; simp only [hsh, ↓reduceDIte] at hmul)
      · split at hmul
        · rename_i hEqTy; simp only [Option.some.injEq, List.cons.injEq, and_true] at hmul; subst hmul
          simp only [ratCoreAllSemantics, ratCoreAllEvalOp, hEqTy, ↓reduceIte]; rfl
        · cases hmul
      · split at hmul
        · rename_i hEqTy; simp only [Option.some.injEq, List.cons.injEq, and_true] at hmul; subst hmul
          simp only [ratCoreAllSemantics, ratCoreAllEvalOp, hEqTy, ↓reduceIte,
            Option.some.injEq, List.cons.injEq, and_true, ratMapTensorF, ratNeActFnF, ratActFnF]
          congr 1; funext i; exact Rat.mul_comm (x.data i) (ratSigF (x.data i))
        · cases hmul
    · cases hsig
  · -- 2. ConvActFusionLaw
    intro kh kw sh sw pads groups hasBias neAct convAct convIns c y convTy outTy hAct hTyEq hConv hLut
    subst hTyEq
    have hfn : ratNeActFnF neAct = ratActFnF convAct := by
      cases neAct <;> simp [neActToConvAct] at hAct <;> subst hAct <;> rfl
    have hConvStep : ∀ (x w : TensorVal Rat) (b? : Option (TensorVal Rat)),
        ratEvalConv .none x w b? convTy = some [c] →
        ratEvalConv convAct x w b? convTy = some [y] := by
      intro x w b? hC
      obtain ⟨hOutOk, hx, cW, d1, d2, d3, hW, hWOk, hBias, hcEq⟩ := ratEvalConv_elim hC
      cases w with | mk wSh wData =>
      dsimp only at hW; subst hW
      simp only [List.cons.injEq, and_true] at hcEq
      rw [hcEq] at hLut
      dsimp only [ratCoreAllSemantics, ratCoreAllEvalOp] at hLut
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, List.cons.injEq, and_true] at hLut
      rw [← hLut]
      unfold ratEvalConv
      simp only [hOutOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hx, ↓reduceDIte, hWOk,
        hBias, Option.some.injEq, List.cons.injEq, and_true, hfn]
      rfl
    cases hasBias with
    | false =>
      match convIns, hConv with
      | [x, w], hC => exact hConvStep x w none hC
      | [], hC | [_], hC | _ :: _ :: _ :: _, hC => cases hC
    | true =>
      match convIns, hConv with
      | [x, w, b], hC => exact hConvStep x w (some b) hC
      | [], hC | [_], hC | [_, _], hC | _ :: _ :: _ :: _ :: _, hC => cases hC
  · -- 3. ConvAddBiasFusionLaw
    intro kh kw sh sw pads groups bPay bTy convOutTy x w bOrig c y hShapeOk hF64 hConst hConv hAdd
    have ⟨hbProd, hOutRank⟩ := isChannelBiasShapeCore_shapeProd hShapeOk
    have hCoutPos : convOutTy.shape[1]! > 0 := isChannelBiasShapeCore_cout_pos hShapeOk
    dsimp only [ratCoreAllSemantics, ratCoreAllEvalOp] at hConst hConv
    unfold ratEvalConst at hConst
    split at hConst
    · cases hConst
    · cases hF64Val : bPay.toFloat64? with
      | none => rw [hF64Val] at hConst; cases hConst
      | some fs =>
        rw [hF64Val] at hConst; dsimp only at hConst
        cases hQVal : f64ArrayToRat? fs with
        | none => rw [hQVal] at hConst; cases hConst
        | some qs =>
          rw [hQVal] at hConst; dsimp only at hConst
          split at hConst
          · rename_i hQSz
            simp only [Option.some.injEq, List.cons.injEq, and_true] at hConst; subst hConst
            have hQSzEq : qs.size = convOutTy.shape[1]! := (beq_iff_eq.mp hQSz).trans hbProd
            obtain ⟨hOutOk, hxPos, cW, d1, d2, d3, hWSh, hWOk, _, hcEq⟩ := ratEvalConv_elim hConv
            simp only [List.cons.injEq, and_true] at hcEq; subst hcEq
            have hbShEq : bTy.shape.toList.toArray = bTy.shape := Array.toArray_toList
            have hYEq : y = {
                shape := convOutTy.shape.toList
                data := fun i =>
                  let oc := ratChannelIdx convOutTy.shape.toList i.val
                  let lin : Rat := ratSum (d1 * (d2 * d3)) fun k =>
                    let xi := x.data ⟨(i.val + k.val) % shapeProd x.shape, Nat.mod_lt _ hxPos⟩
                    let wIdx := oc * (d1 * (d2 * d3)) + k.val
                    let wi := if hw : wIdx < shapeProd w.shape then w.data ⟨wIdx, hw⟩ else 0
                    xi * wi
                  lin + qs.getD oc 0
              } := by
              have hocLt : ∀ i : Fin (shapeProd convOutTy.shape.toList),
                  ratChannelIdx convOutTy.shape.toList i.val < shapeProd bTy.shape.toList := by
                intro i; rw [hbProd]
                have hlen : convOutTy.shape.toList.length = 2 ∨ convOutTy.shape.toList.length = 4 := by
                  simpa using hOutRank
                have h1Eq : convOutTy.shape.toList[1]! = convOutTy.shape[1]! :=
                  array_toList_getElem!_one convOutTy.shape hOutRank
                have hlt := ratChannelIdx_lt hlen (h1Eq ▸ hCoutPos) i.val
                rwa [h1Eq] at hlt
              rcases hAdd with hAdd | hAdd
              · dsimp only [ratCoreAllSemantics, ratCoreAllEvalOp] at hAdd
                simp only [beq_self_eq_true, hbShEq, hShapeOk, Bool.and_self, ↓reduceIte,
                  Option.some.injEq, List.cons.injEq, and_true] at hAdd
                subst hAdd
                refine tensorVal_eq_of_data rfl ?_; intro i
                simp only [ratActFnF, id, ratBiasVal, Rat.add_zero, hocLt i, ↓reduceDIte]
              · dsimp only [ratCoreAllSemantics, ratCoreAllEvalOp] at hAdd
                by_cases hSame : bTy.shape.toList = convOutTy.shape.toList
                · have hSameArr : bTy.shape = convOutTy.shape := by
                    rw [← Array.toArray_toList (xs := bTy.shape), ← Array.toArray_toList (xs := convOutTy.shape), hSame]
                  have hSelfOk : isChannelBiasShapeCore convOutTy.shape convOutTy.shape = true :=
                    hSameArr ▸ hShapeOk
                  simp only [hSame, beq_self_eq_true, Array.toArray_toList, hSelfOk, Bool.and_self,
                    ↓reduceIte, Option.some.injEq, List.cons.injEq, and_true] at hAdd
                  subst hAdd
                  refine tensorVal_eq_of_data hSame ?_; intro i
                  have hiLt : i.val < convOutTy.shape[1]! := Nat.lt_of_lt_of_eq i.isLt hbProd
                  have hiSame : ratChannelIdx convOutTy.shape.toList i.val = i.val :=
                    ratChannelIdx_eq_of_selfBias hOutRank hSelfOk hiLt
                  have hltI : i.val < shapeProd convOutTy.shape.toList :=
                    Nat.lt_of_lt_of_eq i.isLt (congrArg shapeProd hSame)
                  dsimp only
                  simp only [ratActFnF, id, ratBiasVal, Rat.add_zero, hiSame, hltI, ↓reduceDIte]
                  exact Rat.add_comm _ _
                · have hBNe : (bTy.shape.toList == convOutTy.shape.toList) = false :=
                    beq_eq_false_iff_ne.mpr hSame
                  simp only [hBNe, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                    beq_self_eq_true, hbShEq, hShapeOk, Bool.and_self,
                    Option.some.injEq, List.cons.injEq, and_true] at hAdd
                  subst hAdd
                  refine tensorVal_eq_of_data rfl ?_; intro i
                  simp only [ratActFnF, id, ratBiasVal, Rat.add_zero, hocLt i, ↓reduceDIte]
                  exact Rat.add_comm _ _
            subst hYEq
            split
            · dsimp only [ratCoreAllSemantics, ratCoreAllEvalOp]
              unfold ratEvalConv ratBiasOk
              simp only [hOutOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hxPos, ↓reduceDIte, hWSh, hWOk,
                hbProd, beq_self_eq_true, Option.some.injEq, List.cons.injEq, and_true]
              refine tensorVal_eq_of_data rfl ?_; intro i
              have hocLt : ratChannelIdx convOutTy.shape.toList i.val < convOutTy.shape[1]! := by
                have hlen : convOutTy.shape.toList.length = 2 ∨ convOutTy.shape.toList.length = 4 := by
                  simpa using hOutRank
                have h1Eq : convOutTy.shape.toList[1]! = convOutTy.shape[1]! :=
                  array_toList_getElem!_one convOutTy.shape hOutRank
                have hlt := ratChannelIdx_lt hlen (h1Eq ▸ hCoutPos) i.val
                rwa [h1Eq] at hlt
              simp only [hocLt, ↓reduceDIte, ratActFnF, id]
            · have hPos1D : ({ shape := #[convOutTy.shape[1]!], dtype := bTy.dtype } : TensorType).hasPositiveDims = true := by
                simp [TensorType.hasPositiveDims, hCoutPos]
              have hProd1D : shapeProd [convOutTy.shape[1]!] = convOutTy.shape[1]! := by simp [shapeProd]
              refine ⟨{ shape := [convOutTy.shape[1]!], data := fun i => qs.getD i.val 0 }, rfl, ?_, ?_⟩
              · dsimp only [ratCoreAllSemantics, ratCoreAllEvalOp]
                unfold ratEvalConst
                simp only [hPos1D, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hF64Val, hQVal,
                  hProd1D, hQSzEq, beq_self_eq_true]
              · dsimp only [ratCoreAllSemantics, ratCoreAllEvalOp]
                unfold ratEvalConv ratBiasOk
                simp only [hOutOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hxPos, ↓reduceDIte, hWSh, hWOk,
                  hProd1D, beq_self_eq_true, Option.some.injEq, List.cons.injEq, and_true]
                refine tensorVal_eq_of_data rfl ?_; intro i
                have hocLt : ratChannelIdx convOutTy.shape.toList i.val < convOutTy.shape[1]! := by
                  have hlen : convOutTy.shape.toList.length = 2 ∨ convOutTy.shape.toList.length = 4 := by
                    simpa using hOutRank
                  have h1Eq : convOutTy.shape.toList[1]! = convOutTy.shape[1]! :=
                    array_toList_getElem!_one convOutTy.shape hOutRank
                  have hlt := ratChannelIdx_lt hlen (h1Eq ▸ hCoutPos) i.val
                  rwa [h1Eq] at hlt
                simp only [hocLt, ↓reduceDIte, ratActFnF, id]
          · cases hConst
  · -- 4. MatmulTransposeFusionLaw
    constructor
    · -- LHS fold (`trA = false -> true`)
      intro trB scaleBits perm aTy bTy outTy origA aT b y haTSh hbSh hValid hTr hMm
      dsimp only [ratCoreAllSemantics, ratCoreAllEvalOp] at hTr hMm ⊢
      simp only [Option.map_eq_some_iff, List.cons.injEq, and_true] at hTr
      obtain ⟨aT', hTr', rfl⟩ := hTr
      unfold ratEvalMatmul at hMm ⊢
      cases hSc : f16ToRat? scaleBits with
      | none => rw [hSc] at hMm; cases hMm
      | some qSc =>
        rw [hSc] at hMm; dsimp only at hMm ⊢
        unfold isValidMatmulTrPerm at hValid
        split at hMm
        · -- 3D matmul: `aT'.shape = [hA, m, kA]`
          rename_i hA m kA hB rB cB hO mO nO hsA hsB hsO
          have h3a : aTy.shape.size = 3 := by
            have := congrArg List.length (haTSh.symm.trans hsA); simpa using this
          have h3b : bTy.shape.size = 3 := by
            have := congrArg List.length (hbSh.symm.trans hsB); simpa using this
          simp only [h3a, h3b, beq_self_eq_true, Bool.and_self, ↓reduceIte, beq_iff_eq] at hValid
          subst hValid
          have hOrigSh : origA.shape = [hA, kA, m] := evalTranspose_021_orig_shape hTr' hsA
          rw [hOrigSh, hsB, hsO]; dsimp only
          cases trB <;> simp only [Bool.false_eq_true, ↓reduceIte] at hMm ⊢ <;>
            (split at hMm
             · rename_i hcond
               simp only [Option.some.injEq, List.cons.injEq, and_true] at hMm; subst hMm
               simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
               obtain ⟨⟨⟨⟨⟨⟨⟨⟨hhPos, hmPos⟩, hkPos⟩, hnPos⟩, hHEq⟩, hKEq⟩, hHOEq⟩, hMOEq⟩, hNOEq⟩ := hcond
               subst hHEq hKEq hHOEq hMOEq hNOEq
               simp only [hhPos, hmPos, hkPos, hnPos, decide_true, beq_self_eq_true, Bool.and_self,
                 ↓reduceIte, Option.some.injEq, List.cons.injEq, and_true]
               exact (ratMatmul3D_trA_eq _ qSc _ _ _ _ hhPos hmPos hkPos hnPos origA aT' b hOrigSh hTr').symm
             · cases hMm)
        · -- 4D matmul: `[1, cA, hA, wA]`
          rename_i cA hA wA cB hB wB cO hO wO hsA hsB hsO
          have h4a : aTy.shape.size = 4 := by
            have := congrArg List.length (haTSh.symm.trans hsA); simpa using this
          have h4b : bTy.shape.size = 4 := by
            have := congrArg List.length (hbSh.symm.trans hsB); simpa using this
          have hA2 : aTy.shape[2]! = hA := by
            have : aTy.shape = #[1, cA, hA, wA] := by
              rw [← Array.toArray_toList (xs := aTy.shape), ← haTSh, hsA]
            rw [this]; rfl
          have hB2 : bTy.shape[2]! = hB := by
            have : bTy.shape = #[1, cB, hB, wB] := by
              rw [← Array.toArray_toList (xs := bTy.shape), ← hbSh, hsB]
            rw [this]; rfl
          simp only [h4a, h4b, show (4 == 3 && 4 == 3) = false from rfl, Bool.false_eq_true, ↓reduceIte,
            beq_self_eq_true, Bool.true_and, hA2, hB2] at hValid
          split at hMm
          · -- True 4D
            rename_i hGt
            simp only [hGt, ↓reduceIte, beq_iff_eq] at hValid; subst hValid
            have hOrigSh : origA.shape = [1, cA, wA, hA] := evalTranspose_0132_orig_shape hTr' hsA
            rw [hOrigSh, hsB, hsO]
            cases trB <;> simp only [Bool.false_eq_true, ↓reduceIte] at hMm ⊢ <;>
              (split at hMm
               · rename_i hcond
                 simp only [Option.some.injEq, List.cons.injEq, and_true] at hMm; subst hMm
                 simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
                 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hcPos, hmPos⟩, hkGt1⟩, hnPos⟩, hNonAmb⟩, hCEq⟩, hKEq⟩, hCOEq⟩, hHOEq⟩, hWOEq⟩ := hcond
                 subst hCEq hKEq hCOEq hHOEq hWOEq
                 have hkPos : 0 < wA := by omega
                 simp only [hkGt1, decide_true, Bool.true_or, ↓reduceIte, hcPos, hmPos, hnPos, hNonAmb,
                   beq_self_eq_true, Bool.and_self, Option.some.injEq, List.cons.injEq, and_true]
                 exact (ratMatmul4D_trA_eq _ qSc _ _ _ _ hcPos hmPos hkPos hnPos origA aT' b hOrigSh hTr').symm
               · cases hMm)
          · -- Stacked 4D
            rename_i hNotGt
            have hNotGtB : (decide (hA > 1) || decide (hB > 1)) = false := by
              cases hb : (decide (hA > 1) || decide (hB > 1))
              · rfl
              · exact absurd hb hNotGt
            simp only [hNotGtB, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hValid
            rcases hValid with ⟨hNotMhs, rfl⟩
            split at hMm
            · rename_i hAll1
              simp only [Bool.and_eq_true, beq_iff_eq] at hAll1
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hAll1
              have hOrigSh : origA.shape = [1, wA, 1, cA] := evalTranspose_0321_orig_shape hTr' hsA
              cases trB with
              | false =>
                simp only [Bool.not_false, Bool.and_self, ↓reduceIte] at hMm
                by_cases hDiv : wA > 0 ∧ cB > 0 ∧ cB % wA = 0
                · obtain ⟨hwApos, hcBpos, hMod0⟩ := hDiv
                  simp only [hwApos, hcBpos, hMod0, decide_true, beq_self_eq_true, Bool.and_self,
                    ↓reduceIte] at hMm
                  have hMhsOff : ¬(cB > wA) := by
                    have hA3 : aTy.shape[3]! = wA := by
                      have : aTy.shape = #[1, cA, 1, wA] := by
                        rw [← Array.toArray_toList (xs := aTy.shape), ← haTSh, hsA]
                      rw [this]; rfl
                    have hB1 : bTy.shape[1]! = cB := by
                      have : bTy.shape = #[1, cB, 1, wB] := by
                        rw [← Array.toArray_toList (xs := bTy.shape), ← hbSh, hsB]
                      rw [this]; rfl
                    intro hgt
                    simp [hA3, hB1, hwApos, hgt, hMod0] at hNotMhs
                  have hEqCB : cB = wA := by
                    have hGe : wA ≤ cB := Nat.le_of_dvd hcBpos (Nat.dvd_of_mod_eq_zero hMod0)
                    omega
                  have hH1 : cB / wA = 1 := by rw [hEqCB, Nat.div_self hwApos]
                  simp only [hH1, show (1 : Nat) > 0 by omega, decide_true, Nat.div_one, Nat.mod_one,
                    beq_self_eq_true, Bool.true_and, Bool.and_true] at hMm
                  by_cases hcApos : cA > 0
                  · simp only [hcApos, decide_true, ↓reduceIte] at hMm
                    split at hMm
                    · rename_i hcond
                      simp only [Option.some.injEq, List.cons.injEq, and_true] at hMm; subst hMm
                      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
                      rw [hOrigSh, hsB, hsO]
                      have h1Gt : (decide (1 > 1) || decide (1 > 1)) = false := rfl
                      have h1Pos : (1 : Nat) > 0 := by omega
                      simp only [h1Gt, Bool.false_eq_true, Bool.not_true, Bool.not_false, Bool.false_and,
                        hEqCB, beq_self_eq_true, ↓reduceIte, Bool.and_self,
                        h1Pos, hcApos, hwApos, hcond.1.1.2, hcond.1.2, hcond.2,
                        decide_true, Nat.one_mul, Option.some.injEq, List.cons.injEq, and_true]
                      exact (ratMatmulStacked_trA_eq false qSc cA wA wB hcApos hwApos hcond.1.1.2 origA aT' b hOrigSh hTr').symm
                    · cases hMm
                  · simp [hcApos] at hMm
                · have hDivF : (decide (wA > 0) && decide (cB > 0) && cB % wA == 0) = false := by
                    cases h1 : decide (wA > 0) <;> cases h2 : decide (cB > 0) <;> cases h3 : (cB % wA == 0) <;> simp_all
                  simp [hDivF] at hMm
              | true =>
                simp only [Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_eq_true,
                  Bool.true_and, ↓reduceIte] at hMm
                by_cases hWAEq : wA = wB
                · simp only [hWAEq, beq_self_eq_true, ↓reduceIte] at hMm
                  split at hMm
                  · rename_i hcond
                    simp only [Option.some.injEq, List.cons.injEq, and_true] at hMm; subst hMm
                    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.one_mul] at hcond
                    rw [hOrigSh, hsB, hsO]
                    have h1Gt : (decide (1 > 1) || decide (1 > 1)) = false := rfl
                    have h1Pos : (1 : Nat) > 0 := by omega
                    simp only [h1Gt, Bool.false_eq_true, Bool.not_true, Bool.false_and, Bool.and_false,
                      hWAEq, beq_self_eq_true, ↓reduceIte, Bool.and_self,
                      h1Pos, hcond.1.1.1.2, hcond.1.1.2, hcond.1.2, hcond.2, hcond.1.1.1.1.2,
                      decide_true, Nat.one_mul, Option.some.injEq, List.cons.injEq, and_true]
                    subst hWAEq
                    exact (ratMatmulStacked_trA_eq true qSc cA wA cB hcond.1.1.1.1.2 hcond.1.1.1.2 hcond.1.1.2 origA aT' b hOrigSh hTr').symm
                  · cases hMm
                · simp [beq_eq_false_iff_ne.mpr hWAEq] at hMm
            · cases hMm
        · cases hMm
    · -- RHS fold (`trB = false -> true`)
      intro trA scaleBits perm aTy bTy outTy a origB bT y haSh hbTSh hValid hTr hMm
      dsimp only [ratCoreAllSemantics, ratCoreAllEvalOp] at hTr hMm ⊢
      simp only [Option.map_eq_some_iff, List.cons.injEq, and_true] at hTr
      obtain ⟨bT', hTr', rfl⟩ := hTr
      unfold ratEvalMatmul at hMm ⊢
      cases hSc : f16ToRat? scaleBits with
      | none => rw [hSc] at hMm; cases hMm
      | some qSc =>
        rw [hSc] at hMm; dsimp only at hMm ⊢
        unfold isValidMatmulTrPerm at hValid
        split at hMm
        · -- 3D matmul
          rename_i hA rA cA hB kB n hO mO nO hsA hsB hsO
          have h3a : aTy.shape.size = 3 := by
            have := congrArg List.length (haSh.symm.trans hsA); simpa using this
          have h3b : bTy.shape.size = 3 := by
            have := congrArg List.length (hbTSh.symm.trans hsB); simpa using this
          simp only [h3a, h3b, beq_self_eq_true, Bool.and_self, ↓reduceIte, beq_iff_eq] at hValid
          subst hValid
          have hOrigSh : origB.shape = [hB, n, kB] := evalTranspose_021_orig_shape hTr' hsB
          rw [hsA, hOrigSh, hsO]; dsimp only
          cases trA <;> simp only [Bool.false_eq_true, ↓reduceIte] at hMm ⊢ <;>
            (split at hMm
             · rename_i hcond
               simp only [Option.some.injEq, List.cons.injEq, and_true] at hMm; subst hMm
               simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
               obtain ⟨⟨⟨⟨⟨⟨⟨⟨hhPos, hmPos⟩, hkPos⟩, hnPos⟩, hHEq⟩, hKEq⟩, hHOEq⟩, hMOEq⟩, hNOEq⟩ := hcond
               subst hHEq hKEq hHOEq hMOEq hNOEq
               simp only [hhPos, hmPos, hkPos, hnPos, decide_true, beq_self_eq_true, Bool.and_self,
                 ↓reduceIte, Option.some.injEq, List.cons.injEq, and_true]
               exact (ratMatmul3D_trB_eq _ qSc _ _ _ _ hhPos hmPos hkPos hnPos a origB bT' hOrigSh hTr').symm
             · cases hMm)
        · -- 4D matmul
          rename_i cA hA wA cB hB wB cO hO wO hsA hsB hsO
          have h4a : aTy.shape.size = 4 := by
            have := congrArg List.length (haSh.symm.trans hsA); simpa using this
          have h4b : bTy.shape.size = 4 := by
            have := congrArg List.length (hbTSh.symm.trans hsB); simpa using this
          have hA2 : aTy.shape[2]! = hA := by
            have : aTy.shape = #[1, cA, hA, wA] := by
              rw [← Array.toArray_toList (xs := aTy.shape), ← haSh, hsA]
            rw [this]; rfl
          have hB2 : bTy.shape[2]! = hB := by
            have : bTy.shape = #[1, cB, hB, wB] := by
              rw [← Array.toArray_toList (xs := bTy.shape), ← hbTSh, hsB]
            rw [this]; rfl
          simp only [h4a, h4b, show (4 == 3 && 4 == 3) = false from rfl, Bool.false_eq_true, ↓reduceIte,
            beq_self_eq_true, Bool.true_and, hA2, hB2] at hValid
          split at hMm
          · -- True 4D
            rename_i hGt
            simp only [hGt, ↓reduceIte, beq_iff_eq] at hValid; subst hValid
            have hOrigSh : origB.shape = [1, cB, wB, hB] := evalTranspose_0132_orig_shape hTr' hsB
            rw [hsA, hOrigSh, hsO]
            cases trA with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hMm ⊢
              split at hMm
              · rename_i hcond
                simp only [Option.some.injEq, List.cons.injEq, and_true] at hMm; subst hMm
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
                obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hcPos, hmPos⟩, hkGt1⟩, hnPos⟩, hNonAmb⟩, hCEq⟩, hKEq⟩, hCOEq⟩, hHOEq⟩, hWOEq⟩ := hcond
                subst hCEq hKEq hCOEq hHOEq hWOEq
                have hkPos : 0 < wA := by omega
                by_cases hGtAfter : (decide (hO > 1) || decide (wO > 1)) = true
                · simp only [hGtAfter, ↓reduceIte, hcPos, hmPos, hkGt1, hnPos, Bool.true_or,
                    decide_true, beq_self_eq_true, Bool.and_self, Option.some.injEq, List.cons.injEq, and_true]
                  exact (ratMatmul4D_trB_eq false qSc _ _ _ _ hcPos hmPos hkPos hnPos a origB bT' hOrigSh hTr').symm
                · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hGtAfter
                  have hA1 : hO = 1 := by omega
                  have hn1 : wO = 1 := by omega
                  have hcA1 : cO = 1 := by
                    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hNonAmb
                    rcases hNonAmb with (h1 | h2) | h3
                    · omega
                    · omega
                    · exact h3
                  subst hcA1 hn1 hA1
                  have hNotGtAfter : (decide (1 > 1) || decide (1 > 1)) = false := rfl
                  have h1Pos : (1 : Nat) > 0 := by omega
                  simp only [hNotGtAfter, Bool.false_eq_true, Bool.not_false, Bool.not_true,
                    Bool.and_false, ↓reduceIte, beq_self_eq_true,
                    Bool.and_self, h1Pos, hkPos, decide_true, Nat.one_mul, Option.some.injEq, List.cons.injEq, and_true]
                  rw [← ratMatmul4D_eq_stacked_11k1 qSc wA a origB]
                  exact (ratMatmul4D_trB_eq false qSc 1 1 wA 1 (by omega) (by omega) hkPos (by omega) a origB bT' hOrigSh hTr').symm
              · cases hMm
            | true =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hMm ⊢
              split at hMm
              · rename_i hcond
                simp only [Option.some.injEq, List.cons.injEq, and_true] at hMm; subst hMm
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
                obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hcPos, hmPos⟩, hkGt1⟩, hnPos⟩, hNonAmb⟩, hCEq⟩, hKEq⟩, hCOEq⟩, hHOEq⟩, hWOEq⟩ := hcond
                subst hCEq hKEq hCOEq hHOEq hWOEq
                have hkPos : 0 < hA := by omega
                simp only [hkGt1, decide_true, Bool.true_or, ↓reduceIte, hcPos, hmPos, hnPos, hNonAmb,
                  beq_self_eq_true, Bool.and_self, Option.some.injEq, List.cons.injEq, and_true]
                exact (ratMatmul4D_trB_eq true qSc _ _ _ _ hcPos hmPos hkPos hnPos a origB bT' hOrigSh hTr').symm
              · cases hMm
          · -- Stacked 4D
            rename_i hNotGt
            have hNotGtB : (decide (hA > 1) || decide (hB > 1)) = false := by
              cases hb : (decide (hA > 1) || decide (hB > 1))
              · rfl
              · exact absurd hb hNotGt
            simp only [hNotGtB, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hValid
            rcases hValid with ⟨hNotMhs, rfl⟩
            split at hMm
            · rename_i hAll1
              simp only [Bool.and_eq_true, beq_iff_eq] at hAll1
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hAll1
              have hOrigSh : origB.shape = [1, wB, 1, cB] := evalTranspose_0321_orig_shape hTr' hsB
              cases trA with
              | false =>
                simp only [Bool.not_false, Bool.and_self, ↓reduceIte] at hMm
                by_cases hDiv : wA > 0 ∧ cB > 0 ∧ cB % wA = 0
                · obtain ⟨hwApos, hcBpos, hMod0⟩ := hDiv
                  simp only [hwApos, hcBpos, hMod0, decide_true, beq_self_eq_true, Bool.and_self,
                    ↓reduceIte] at hMm
                  have hMhsOff : ¬(cB > wA) := by
                    have hA3 : aTy.shape[3]! = wA := by
                      have : aTy.shape = #[1, cA, 1, wA] := by
                        rw [← Array.toArray_toList (xs := aTy.shape), ← haSh, hsA]
                      rw [this]; rfl
                    have hB1 : bTy.shape[1]! = cB := by
                      have : bTy.shape = #[1, cB, 1, wB] := by
                        rw [← Array.toArray_toList (xs := bTy.shape), ← hbTSh, hsB]
                      rw [this]; rfl
                    intro hgt
                    simp [hA3, hB1, hwApos, hgt, hMod0] at hNotMhs
                  have hEqCB : cB = wA := by
                    have hGe : wA ≤ cB := Nat.le_of_dvd hcBpos (Nat.dvd_of_mod_eq_zero hMod0)
                    omega
                  have hH1 : cB / wA = 1 := by rw [hEqCB, Nat.div_self hwApos]
                  simp only [hH1, show (1 : Nat) > 0 by omega, decide_true, Nat.div_one, Nat.mod_one,
                    beq_self_eq_true, Bool.true_and, Bool.and_true] at hMm
                  by_cases hcApos : cA > 0
                  · simp only [hcApos, decide_true, ↓reduceIte] at hMm
                    split at hMm
                    · rename_i hcond
                      simp only [Option.some.injEq, List.cons.injEq, and_true] at hMm; subst hMm
                      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
                      rw [hsA, hOrigSh, hsO]
                      have h1Gt : (decide (1 > 1) || decide (1 > 1)) = false := rfl
                      have h1Pos : (1 : Nat) > 0 := by omega
                      simp only [h1Gt, Bool.false_eq_true, Bool.not_false, Bool.not_true, Bool.and_false,
                        hEqCB, beq_self_eq_true, ↓reduceIte, Bool.and_self,
                        h1Pos, hcApos, hwApos, hcond.1.1.2, hcond.1.2, hcond.2,
                        decide_true, Nat.one_mul, Option.some.injEq, List.cons.injEq, and_true]
                      subst hEqCB
                      exact (ratMatmulStacked_trB_eq false qSc cA cB wB hcApos hwApos hcond.1.1.2 a origB bT' hOrigSh hTr').symm
                    · cases hMm
                  · simp [hcApos] at hMm
                · have hDivF : (decide (wA > 0) && decide (cB > 0) && cB % wA == 0) = false := by
                    cases h1 : decide (wA > 0) <;> cases h2 : decide (cB > 0) <;> cases h3 : (cB % wA == 0) <;> simp_all
                  simp [hDivF] at hMm
              | true =>
                simp only [Bool.not_false, Bool.not_true, Bool.false_and, Bool.false_eq_true,
                  Bool.true_and, ↓reduceIte] at hMm
                by_cases hCEq : cA = cB
                · simp only [hCEq, beq_self_eq_true, ↓reduceIte] at hMm
                  split at hMm
                  · rename_i hcond
                    simp only [Option.some.injEq, List.cons.injEq, and_true] at hMm; subst hMm
                    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.one_mul] at hcond
                    rw [hsA, hOrigSh, hsO]
                    have h1Gt : (decide (1 > 1) || decide (1 > 1)) = false := rfl
                    have h1Pos : (1 : Nat) > 0 := by omega
                    simp only [h1Gt, Bool.false_eq_true, Bool.not_true, Bool.false_and, Bool.and_false,
                      hCEq, beq_self_eq_true, ↓reduceIte, Bool.and_self,
                      h1Pos, hcond.1.1.1.2, hcond.1.1.2, hcond.1.2, hcond.2, hcond.1.1.1.1.2,
                      decide_true, Nat.one_mul, Option.some.injEq, List.cons.injEq, and_true]
                    subst hCEq
                    exact (ratMatmulStacked_trB_eq true qSc wA cA wB hcond.1.1.1.1.2 hcond.1.1.1.2 hcond.1.1.2 a origB bT' hOrigSh hTr').symm
                  · cases hMm
                · simp [beq_eq_false_iff_ne.mpr hCEq] at hMm
            · cases hMm
        · cases hMm
  · -- 5. MatmulScaleFusionLaw
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- scalarMul
      intro trA trB oldBits scBits newBits qOld qSc qNew a b m y outTy hOld hSc hNew hEq hMm hUn
      dsimp only [ratCoreAllSemantics, ratCoreAllEvalOp] at hMm hUn ⊢
      split at hUn
      · rw [hSc] at hUn
        simp only [Option.some.injEq, List.cons.injEq, and_true] at hUn; subst hUn
        exact ratEvalMatmul_scale_eq trA trB oldBits newBits qOld qNew a b m outTy hOld hNew hMm
          (· * qSc) (fun d => by rw [hEq, Rat.mul_comm (qOld * d) qSc, ← Rat.mul_assoc, Rat.mul_comm qSc qOld])
      · cases hUn
    · -- scalarDiv
      intro trA trB oldBits scBits newBits qOld qSc qNew a b m y outTy hOld hSc hNew hScNe hEq hMm hUn
      dsimp only [ratCoreAllSemantics, ratCoreAllEvalOp] at hMm hUn ⊢
      split at hUn
      · rw [hSc] at hUn
        have hScNeB : (qSc == 0) = false := beq_eq_false_iff_ne.mpr hScNe
        simp only [hScNeB, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, List.cons.injEq, and_true] at hUn
        subst hUn
        exact ratEvalMatmul_scale_eq trA trB oldBits newBits qOld qNew a b m outTy hOld hNew hMm
          (· / qSc) (fun d => by
            rw [hEq, Rat.div_def, Rat.div_def, Rat.mul_comm (qOld * d) qSc⁻¹, ← Rat.mul_assoc, Rat.mul_comm qSc⁻¹ qOld])
      · cases hUn
    · -- elemBinary .div with 1-elem const
      intro trA trB oldBits newBits qOld qSc qNew cPay vs cTy outTy a b m c y
        _ hF64 hVs1 hOld hSc hNew hScNe hEq hConst hMm hDiv
      dsimp only [ratCoreAllSemantics, ratCoreAllEvalOp] at hConst hMm hDiv ⊢
      unfold ratEvalConst at hConst
      split at hConst
      · cases hConst
      · rw [hF64] at hConst; dsimp only at hConst
        cases hQ : f64ArrayToRat? vs with
        | none => rw [hQ] at hConst; cases hConst
        | some qs =>
          rw [hQ] at hConst; dsimp only at hConst
          split at hConst
          · rename_i hQSz
            simp only [Option.some.injEq, List.cons.injEq, and_true] at hConst; subst hConst
            have hQSz1 : qs.size = 1 := (f64ArrayToRat?_size hQ).trans hVs1
            have hCProd1 : shapeProd cTy.shape.toList = 1 := (beq_iff_eq.mp hQSz).symm.trans hQSz1
            have hq0 : qs.getD 0 0 = qSc := by
              have h0 := f64ArrayToRat?_getD hQ (by omega : 0 < vs.size)
              have hvs0 : vs[0]'(by omega) = vs[0]! := by
                simp [Array.getElem!_eq_getD, Array.getElem?_eq_getElem (by omega : 0 < vs.size)]
              rw [hvs0, hSc] at h0; exact (Option.some.inj h0).symm
            split at hDiv
            · split at hDiv
              · rename_i _ hcPos
                dsimp only at hDiv
                simp only [hq0] at hDiv
                have hScNeB : (qSc == 0) = false := beq_eq_false_iff_ne.mpr hScNe
                simp only [hScNeB, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, List.cons.injEq, and_true] at hDiv
                subst hDiv
                exact ratEvalMatmul_scale_eq trA trB oldBits newBits qOld qNew a b m outTy hOld hNew hMm
                  (· / qSc) (fun d => by
                    rw [hEq, Rat.div_def, Rat.div_def, Rat.mul_comm (qOld * d) qSc⁻¹, ← Rat.mul_assoc, Rat.mul_comm qSc⁻¹ qOld])
              · cases hDiv
            · cases hDiv
          · cases hConst
    · -- elemBinary .mul with 1-elem const (either side)
      intro trA trB oldBits newBits qOld qSc qNew cPay vs cTy outTy a b m c y
        _ hF64 hVs1 hOld hSc hNew hEq hConst hMm hMul
      dsimp only [ratCoreAllSemantics, ratCoreAllEvalOp] at hConst hMm ⊢
      unfold ratEvalConst at hConst
      split at hConst
      · cases hConst
      · rw [hF64] at hConst; dsimp only at hConst
        cases hQ : f64ArrayToRat? vs with
        | none => rw [hQ] at hConst; cases hConst
        | some qs =>
          rw [hQ] at hConst; dsimp only at hConst
          split at hConst
          · rename_i hQSz
            simp only [Option.some.injEq, List.cons.injEq, and_true] at hConst; subst hConst
            have hQSz1 : qs.size = 1 := (f64ArrayToRat?_size hQ).trans hVs1
            have hCProd1 : shapeProd cTy.shape.toList = 1 := (beq_iff_eq.mp hQSz).symm.trans hQSz1
            have hq0 : qs.getD 0 0 = qSc := by
              have h0 := f64ArrayToRat?_getD hQ (by omega : 0 < vs.size)
              have hvs0 : vs[0]'(by omega) = vs[0]! := by
                simp [Array.getElem!_eq_getD, Array.getElem?_eq_getElem (by omega : 0 < vs.size)]
              rw [hvs0, hSc] at h0; exact (Option.some.inj h0).symm
            have hYEq : y = ratMapTensorF (· * qSc) m := by
              rcases hMul with hMul | hMul <;> dsimp only [ratCoreAllSemantics, ratCoreAllEvalOp] at hMul
              · split at hMul
                · rename_i hEqSh
                  split at hMul
                  · simp only [Option.some.injEq, List.cons.injEq, and_true] at hMul; subst hMul
                    refine tensorVal_eq_of_data rfl ?_; intro i
                    cases i with | mk iv ilt =>
                    have hi0 : iv = 0 := by
                      have hi : iv < 1 := Nat.lt_of_lt_of_eq ilt (by rw [hEqSh, hCProd1])
                      omega
                    simp [ratMapTensorF, hi0, hq0]
                  · cases hMul
                · split at hMul
                  · split at hMul
                    · simp only [Option.some.injEq, List.cons.injEq, and_true] at hMul; subst hMul
                      refine tensorVal_eq_of_data rfl ?_; intro i
                      cases i with | mk iv ilt => simp [ratMapTensorF, hq0]
                    · cases hMul
                  · split at hMul
                    · split at hMul
                      · rename_i hne _ hcond _
                        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                        have hMmSh : m.shape = outTy.shape.toList :=
                          ratEvalMatmul_shape trA trB oldBits a b m outTy hMm
                        exact absurd (hMmSh.trans hcond.1.symm) hne
                      · cases hMul
                    · cases hMul
              · split at hMul
                · rename_i hEqSh
                  split at hMul
                  · simp only [Option.some.injEq, List.cons.injEq, and_true] at hMul; subst hMul
                    apply tensorVal_eq_of_data hEqSh; intro i
                    have hi0 : i.val = 0 := by
                      have hi : i.val < 1 := Nat.lt_of_lt_of_eq i.isLt hCProd1
                      omega
                    simp only [ratMapTensorF, hi0, hq0]
                    exact Rat.mul_comm qSc _
                  · cases hMul
                · split at hMul
                  · rename_i hne hcond
                    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                    have hMmSh : m.shape = outTy.shape.toList :=
                      ratEvalMatmul_shape trA trB oldBits a b m outTy hMm
                    exact absurd (hcond.1.trans hMmSh.symm) hne
                  · split at hMul
                    · split at hMul
                      · simp only [Option.some.injEq, List.cons.injEq, and_true] at hMul; subst hMul
                        refine tensorVal_eq_of_data rfl ?_; intro i
                        simp only [ratMapTensorF, hq0]
                        exact Rat.mul_comm qSc _
                      · cases hMul
                    · cases hMul
            subst hYEq
            exact ratEvalMatmul_scale_eq trA trB oldBits newBits qOld qNew a b m outTy hOld hNew hMm
              (· * qSc) (fun d => by rw [hEq, Rat.mul_comm (qOld * d) qSc, ← Rat.mul_assoc, Rat.mul_comm qSc qOld])
          · cases hConst
  · -- Witness 1: SiluFusionLaw fires
    let s := ratMapTensorF (ratNeActFnF (.lut .sigmoid)) x1
    exact ⟨x1, s, { shape := [1, 1, 1, 1], data := fun i => x1.data i * s.data i }, ty1, rfl, rfl⟩
  · -- Witness 2: ConvActFusionLaw fires
    let c := ratConstTensorF [1, 1, 1, 1] 1
    refine ⟨1, 1, 1, 1, #[0, 0, 0, 0], 1, false, [x1, w1], c, ratMapTensorF (ratNeActFnF .relu) c, ty1, ?_, rfl⟩
    dsimp only [ratCoreAllSemantics, ratCoreAllEvalOp, ratEvalConv, ratBiasOk]
    have h1 : (ty1.hasPositiveDims && (ty1.shape.size == 2 || ty1.shape.size == 4)) = true := by
      simp [ty1, TensorType.hasPositiveDims]
    have hx : 0 < 1 := by omega
    have hC1 : (#[1, 1, 1, 1] : Array Nat)[1]! = 1 := rfl
    simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, x1, w1, c, ty1, ratConstTensorF,
      shapeProd, Nat.mul_one, hx, ↓reduceDIte, hC1, beq_self_eq_true, decide_true, Bool.and_self,
      Option.some.injEq, List.cons.injEq, and_true]
    refine tensorVal_eq_of_data rfl ?_; intro i
    have hi0 : i.val = 0 := by have := i.isLt; simp [shapeProd] at this; omega
    simp [ratChannelIdx, ratSum, List.finRange, ratActFnF, hi0, Rat.mul_one, Rat.add_zero, Rat.zero_add]
  · -- Witness 3: ConvAddBiasFusionLaw fires
    let bPay : ConstPayload := .f32 #[1.0]
    let c := ratConstTensorF [1, 1, 1, 1] 1
    let bOrig := ratConstTensorF [1, 1, 1, 1] 1
    refine ⟨1, 1, 1, 1, #[0, 0, 0, 0], 1, bPay, ty1, ty1, x1, w1, bOrig, c, ratConstTensorF [1, 1, 1, 1] 2,
      by decide, rfl, ?_, ?_, ?_⟩
    · dsimp only [ratCoreAllSemantics, ratCoreAllEvalOp, ratEvalConst, bPay, ConstPayload.toFloat64?,
        f64ArrayToRat?, f64ListToRat?]
      have h1 : f64ToRat? (1.0 : Float) = some 1 := rfl
      rw [h1]
      have hpos : ty1.hasPositiveDims = true := by simp [ty1, TensorType.hasPositiveDims]
      have hsp : shapeProd ty1.shape.toList = 1 := by decide
      simp only [hpos, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsp, Option.map_some,
        List.size_toArray, List.length_cons, List.length_nil, beq_self_eq_true,
        Option.some.injEq, List.cons.injEq, and_true]
      refine tensorVal_eq_of_data rfl ?_; intro i
      have hi0 : i.val = 0 := by have := i.isLt; simp [ty1, shapeProd] at this; omega
      simp [bOrig, ratConstTensorF, hi0]
    · dsimp only [ratCoreAllSemantics, ratCoreAllEvalOp, ratEvalConv, ratBiasOk]
      have h1 : (ty1.hasPositiveDims && (ty1.shape.size == 2 || ty1.shape.size == 4)) = true := by
        simp [ty1, TensorType.hasPositiveDims]
      have hx : 0 < 1 := by omega
      have hC1 : (#[1, 1, 1, 1] : Array Nat)[1]! = 1 := rfl
      simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, x1, w1, c, ty1, ratConstTensorF,
        shapeProd, Nat.mul_one, hx, ↓reduceDIte, hC1, beq_self_eq_true, decide_true, Bool.and_self,
        Option.some.injEq, List.cons.injEq, and_true]
      refine tensorVal_eq_of_data rfl ?_; intro i
      have hi0 : i.val = 0 := by have := i.isLt; simp [shapeProd] at this; omega
      simp [ratChannelIdx, ratSum, List.finRange, ratActFnF, hi0, Rat.mul_one, Rat.add_zero, Rat.zero_add]
    · dsimp only [ratCoreAllSemantics, ratCoreAllEvalOp]
      have hok : isChannelBiasShapeCore #[1, 1, 1, 1] #[1, 1, 1, 1] = true := by decide
      simp only [c, bOrig, ty1, ratConstTensorF, beq_self_eq_true, hok, Bool.and_self, ↓reduceIte,
        Option.some.injEq, List.cons.injEq, and_true]
      refine tensorVal_eq_of_data rfl ?_; intro i
      have hi0 : i.val = 0 := by have := i.isLt; simp [shapeProd] at this; omega
      simp [ratChannelIdx, hi0, shapeProd, Rat.add_def, Rat.normalize]
  · -- Witness 4: MatmulTransposeFusionLaw fires
    let a4 := ratConstTensorF [1, 1, 2, 2] 1
    have hPerm0132 : isValidPerm #[0, 1, 3, 2] = true := by
      unfold isValidPerm; rw [← Array.all_toList]; decide
    have ha4IsSome : (evalTranspose #[0, 1, 3, 2] a4).isSome = true := by
      unfold evalTranspose; simp [a4, ratConstTensorF, hPerm0132, shapeProd]
    let a4T := (evalTranspose #[0, 1, 3, 2] a4).get ha4IsSome
    have hTrA4 : evalTranspose #[0, 1, 3, 2] a4 = some a4T := (Option.some_get ha4IsSome).symm
    have hShT : a4T.shape = [1, 1, 2, 2] :=
      (evalTranspose_0132_data_poly (by omega) (by omega) (by omega) rfl hTrA4).1
    refine ⟨0x3c00, #[0, 1, 3, 2], ty4, ty4, ty4, a4, a4T, a4, ratMatmul4D false false 1 1 2 2 2 a4T a4,
      hShT, rfl, by decide, ?_, ?_⟩
    · dsimp only [ratCoreAllSemantics, ratCoreAllEvalOp]
      rw [hTrA4]; rfl
    · dsimp only [ratCoreAllSemantics, ratCoreAllEvalOp, ratEvalMatmul]
      have hSc : f16ToRat? 0x3c00 = some 1 := rfl
      rw [hSc, hShT]; simp [a4, ratConstTensorF, ty4]
  · -- Witness 5: MatmulScaleFusionLaw fires
    let a4 := ratConstTensorF [1, 1, 2, 2] 1
    let m := ratMatmul4D false false 1 1 2 2 2 a4 a4
    have hSc1 : f16ToRat? 0x3c00 = some 1 := rfl
    have hScHalf : f16ToRat? 0x3800 = some (mkRat 1 2) := rfl
    refine ⟨0x3c00, 0x3800, 0x3800, 1, mkRat 1 2, mkRat 1 2, a4, a4, m, ratMapTensorF (· * mkRat 1 2) m, ty4,
      hSc1, hScHalf, hScHalf, (Rat.one_mul _).symm, ?_, ?_⟩
    · dsimp only [ratCoreAllSemantics, ratCoreAllEvalOp, ratEvalMatmul]
      rw [hSc1]; simp [a4, ratConstTensorF, ty4, m]
    · dsimp only [ratCoreAllSemantics, ratCoreAllEvalOp]
      rw [hScHalf]; simp [m, ratMatmul4D, ty4]
  · -- (a) `const` depends on payload
    let t1 := ratConstTensorF [1] 1
    let t2 := ratConstTensorF [1] 2
    refine ⟨t1, t2, ty1f32, ?_, ?_, ?_⟩
    · dsimp only [ratCoreAllSemantics, ratCoreAllEvalOp, ratEvalConst, ConstPayload.toFloat64?,
        f64ArrayToRat?, f64ListToRat?]
      have h1 : f64ToRat? (1.0 : Float) = some 1 := rfl
      rw [h1]
      have hpos : ty1f32.hasPositiveDims = true := by simp [ty1f32, TensorType.hasPositiveDims]
      have hsp : shapeProd ty1f32.shape.toList = 1 := by decide
      simp only [hpos, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsp, Option.map_some,
        List.size_toArray, List.length_cons, List.length_nil, beq_self_eq_true,
        Option.some.injEq, List.cons.injEq, and_true]
      refine tensorVal_eq_of_data rfl ?_; intro i
      have hi0 : i.val = 0 := by have := i.isLt; simp [ty1f32, shapeProd] at this; omega
      simp [t1, ratConstTensorF, hi0]
    · dsimp only [ratCoreAllSemantics, ratCoreAllEvalOp, ratEvalConst, ConstPayload.toFloat64?,
        f64ArrayToRat?, f64ListToRat?]
      have h2 : f64ToRat? (2.0 : Float) = some 2 := rfl
      rw [h2]
      have hpos : ty1f32.hasPositiveDims = true := by simp [ty1f32, TensorType.hasPositiveDims]
      have hsp : shapeProd ty1f32.shape.toList = 1 := by decide
      simp only [hpos, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsp, Option.map_some,
        List.size_toArray, List.length_cons, List.length_nil, beq_self_eq_true,
        Option.some.injEq, List.cons.injEq, and_true]
      refine tensorVal_eq_of_data rfl ?_; intro i
      have hi0 : i.val = 0 := by have := i.isLt; simp [ty1f32, shapeProd] at this; omega
      simp [t2, ratConstTensorF, hi0]
    · intro heq
      have h0 := congrArg (fun t : TensorVal Rat => if h : 0 < shapeProd t.shape then t.data ⟨0, h⟩ else 0) heq
      simp [t1, t2, ratConstTensorF, shapeProd] at h0
  · -- (b) `scalarMul 0x4000` (x2) and `scalarDiv 0x4000` (/2) change a non-zero tensor
    let y1 := ratMapTensorF (· * (2 : Rat)) x1
    let y2 := ratMapTensorF (· / (2 : Rat)) x1
    have h2 : f16ToRat? 0x4000 = some 2 := rfl
    refine ⟨x1, y1, y2, ty1, ?_, ?_, ?_, ?_⟩
    · dsimp only [ratCoreAllSemantics, ratCoreAllEvalOp]; rw [h2]; rfl
    · dsimp only [ratCoreAllSemantics, ratCoreAllEvalOp]; rw [h2]; rfl
    · intro heq
      have h0 := congrArg (fun t : TensorVal Rat => if h : 0 < shapeProd t.shape then t.data ⟨0, h⟩ else 0) heq
      simp [y1, x1, ratMapTensorF, ratConstTensorF, shapeProd] at h0
    · intro heq
      have h0 := congrArg (fun t : TensorVal Rat => if h : 0 < shapeProd t.shape then t.data ⟨0, h⟩ else 0) heq
      simp only [y2, x1, ratMapTensorF, ratConstTensorF, shapeProd, Nat.mul_one, Nat.lt_succ_self, ↓reduceDIte] at h0
      have hmul := congrArg (· * (2 : Rat)) h0
      rw [Rat.div_def, Rat.one_mul, Rat.mul_comm (2 : Rat)⁻¹, Rat.mul_inv_cancel _ (by decide), Rat.one_mul] at hmul
      have hn := congrArg Rat.num hmul; cases hn
  · -- (c) `transpose #[0, 1, 3, 2]` permutes a non-symmetric `[1, 1, 2, 2]` tensor
    let xNS : TensorVal Rat := { shape := [1, 1, 2, 2], data := fun i => (i.val : Rat) }
    have hPerm0132 : isValidPerm #[0, 1, 3, 2] = true := by
      unfold isValidPerm; rw [← Array.all_toList]; decide
    have hxNSIsSome : (evalTranspose #[0, 1, 3, 2] xNS).isSome = true := by
      unfold evalTranspose; simp [xNS, hPerm0132, shapeProd]
    let yNS := (evalTranspose #[0, 1, 3, 2] xNS).get hxNSIsSome
    have hTrNS : evalTranspose #[0, 1, 3, 2] xNS = some yNS := (Option.some_get hxNSIsSome).symm
    obtain ⟨hyNSSh, hyNSData⟩ := evalTranspose_0132_data_poly (by omega) (by omega) (by omega) rfl hTrNS
    refine ⟨xNS, yNS, rfl, ?_, ?_⟩
    · dsimp only [ratCoreAllSemantics, ratCoreAllEvalOp]
      rw [hTrNS]; rfl
    · intro heq
      have h1 := congrArg (fun t : TensorVal Rat => if h : 1 < shapeProd t.shape then t.data ⟨1, h⟩ else 0) heq
      have hltY : 1 < shapeProd yNS.shape := by rw [hyNSSh]; decide
      have hltX : 1 < shapeProd xNS.shape := by decide
      simp only [hltY, hltX, ↓reduceDIte] at h1
      have hdat := hyNSData ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩
      dsimp only [flatIdx4D] at hdat
      have hLHS : yNS.data ⟨1, hltY⟩ = (2 : Rat) := by simpa [xNS] using hdat
      have hRHS : xNS.data ⟨1, hltX⟩ = (1 : Rat) := rfl
      rw [hLHS, hRHS] at h1
      have hnum : (2 : Rat).num = (1 : Rat).num := congrArg Rat.num h1
      cases hnum
  · -- (d) `matmul` depends on `trA`, `trB`, and `scaleBits`
    let matA : TensorVal Rat := { shape := [1, 1, 2, 2], data := fun i =>
      match i.val with | 0 => 1 | 1 => 2 | 2 => 3 | _ => 4 }
    let matB : TensorVal Rat := { shape := [1, 1, 2, 2], data := fun i =>
      match i.val with | 0 => 1 | 1 => 0 | 2 => 2 | _ => 1 }
    let yFF := ratMatmul4D false false 1 1 2 2 2 matA matB
    let yTF := ratMatmul4D true false 1 1 2 2 2 matA matB
    let yFT := ratMatmul4D false true 1 1 2 2 2 matA matB
    let ySc := ratMatmul4D false false 2 1 2 2 2 matA matB
    have h1 : f16ToRat? 0x3c00 = some 1 := rfl
    have h2 : f16ToRat? 0x4000 = some 2 := rfl
    refine ⟨matA, matB, yFF, yTF, yFT, ySc, ty4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [ratCoreAllSemantics, ratCoreAllEvalOp, ratEvalMatmul]; rw [h1]; rfl
    · dsimp only [ratCoreAllSemantics, ratCoreAllEvalOp, ratEvalMatmul]; rw [h1]; rfl
    · dsimp only [ratCoreAllSemantics, ratCoreAllEvalOp, ratEvalMatmul]; rw [h1]; rfl
    · dsimp only [ratCoreAllSemantics, ratCoreAllEvalOp, ratEvalMatmul]; rw [h2]; rfl
    · intro heq
      have h0 := congrArg (fun t : TensorVal Rat => if h : 0 < shapeProd t.shape then t.data ⟨0, h⟩ else 0) heq
      simp [yFF, yTF, ratMatmul4D, ratSum, List.finRange, matA, matB, shapeProd, Rat.add_def, Rat.mul_def, Rat.normalize] at h0
    · intro heq
      have h0 := congrArg (fun t : TensorVal Rat => if h : 0 < shapeProd t.shape then t.data ⟨0, h⟩ else 0) heq
      simp [yFF, yFT, ratMatmul4D, ratSum, List.finRange, matA, matB, shapeProd, Rat.add_def, Rat.mul_def, Rat.normalize] at h0
    · intro heq
      have h0 := congrArg (fun t : TensorVal Rat => if h : 0 < shapeProd t.shape then t.data ⟨0, h⟩ else 0) heq
      simp [yTF, yFT, ratMatmul4D, ratSum, List.finRange, matA, matB, shapeProd, Rat.add_def, Rat.mul_def, Rat.normalize] at h0
    · intro heq
      have h0 := congrArg (fun t : TensorVal Rat => if h : 0 < shapeProd t.shape then t.data ⟨0, h⟩ else 0) heq
      simp [yFF, ySc, ratMatmul4D, ratSum, List.finRange, matA, matB, shapeProd, Rat.add_def, Rat.mul_def, Rat.normalize] at h0
  · -- (e) `conv` depends on `x`, `w`, AND `b`
    have hConvEval : ∀ (qx qw qb : Rat),
        ratEvalConv .none (ratConstTensorF [1, 1, 1, 1] qx) (ratConstTensorF [1, 1, 1, 1] qw)
          (some (ratConstTensorF [1] qb)) ty1 = some [ratConstTensorF [1, 1, 1, 1] (qx * qw + qb)] := by
      intro qx qw qb
      unfold ratEvalConv ratBiasOk
      have h1 : (ty1.hasPositiveDims && (ty1.shape.size == 2 || ty1.shape.size == 4)) = true := by
        simp [ty1, TensorType.hasPositiveDims]
      have hx : 0 < 1 := by omega
      have hC1 : (#[1, 1, 1, 1] : Array Nat)[1]! = 1 := rfl
      simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ratConstTensorF, shapeProd,
        Nat.mul_one, hx, ↓reduceDIte, ty1, hC1, beq_self_eq_true, decide_true, Bool.and_self,
        Option.some.injEq, List.cons.injEq, and_true]
      refine tensorVal_eq_of_data rfl ?_; intro i
      have hi0 : i.val = 0 := by have := i.isLt; simp [shapeProd] at this; omega
      simp [ratChannelIdx, ratSum, List.finRange, ratActFnF, hi0, Rat.zero_add]
    refine ⟨1, 1, 1, 1, #[0, 0, 0, 0], 1, x1, x2, w1, w3, b0, b5,
      ratConstTensorF [1, 1, 1, 1] (1 * 1 + 0), ratConstTensorF [1, 1, 1, 1] (2 * 1 + 0),
      ratConstTensorF [1, 1, 1, 1] (1 * 1 + 0), ratConstTensorF [1, 1, 1, 1] (1 * 3 + 0),
      ratConstTensorF [1, 1, 1, 1] (1 * 1 + 0), ratConstTensorF [1, 1, 1, 1] (1 * 1 + 5),
      ty1, hConvEval 1 1 0, hConvEval 2 1 0, ?_, hConvEval 1 1 0, hConvEval 1 3 0, ?_,
      hConvEval 1 1 0, hConvEval 1 1 5, ?_⟩
    · intro heq
      have h0 := congrArg (fun t : TensorVal Rat => if h : 0 < shapeProd t.shape then t.data ⟨0, h⟩ else 0) heq
      simp [ratConstTensorF, shapeProd, Rat.add_zero] at h0
    · intro heq
      have h0 := congrArg (fun t : TensorVal Rat => if h : 0 < shapeProd t.shape then t.data ⟨0, h⟩ else 0) heq
      simp [ratConstTensorF, shapeProd, Rat.add_zero] at h0
    · intro heq
      have h0 := congrArg (fun t : TensorVal Rat => if h : 0 < shapeProd t.shape then t.data ⟨0, h⟩ else 0) heq
      simp [ratConstTensorF, shapeProd, Rat.add_def, Rat.normalize] at h0

private def ratBnValidVar (cout : Nat) (qEps : Rat) (var : TensorVal Rat) : Bool :=
  (List.range cout).all fun oc =>
    let qVar := if hv : oc < shapeProd var.shape then var.data ⟨oc, hv⟩ else 0
    match ratSqrt? (qVar + qEps) with
    | some r => decide (0 < r)
    | none => false

private def ratEvalBatchNorm (eps : Float) (c sc bnB mean var : TensorVal Rat) (outTy : TensorType) :
    Option (List (TensorVal Rat)) :=
  if !(c.shape == outTy.shape.toList && (c.shape.length == 2 || c.shape.length == 4)) then none
  else
    let cout := c.shape[1]!
    if !(cout > 0 && shapeProd sc.shape == cout && shapeProd bnB.shape == cout &&
         shapeProd mean.shape == cout && shapeProd var.shape == cout) then none
    else match f64ToRat? eps with
      | none => none
      | some qEps =>
        if !ratBnValidVar cout qEps var then none
        else
          some [{
            shape := c.shape
            data := fun i =>
              let oc := ratChannelIdx c.shape i.val
              let qSc := if hs : oc < shapeProd sc.shape then sc.data ⟨oc, hs⟩ else 0
              let qB := if hb : oc < shapeProd bnB.shape then bnB.data ⟨oc, hb⟩ else 0
              let qM := if hm : oc < shapeProd mean.shape then mean.data ⟨oc, hm⟩ else 0
              let qV := if hv : oc < shapeProd var.shape then var.data ⟨oc, hv⟩ else 0
              let qInv := match ratSqrt? (qV + qEps) with | some r => 1 / r | none => 0
              (c.data i - qM) * (qSc * qInv) + qB
          }]

private def ratHighEvalOp : HighOp → List (TensorVal Rat) → List TensorType → Option (List (TensorVal Rat))
  | .core (.const p), [], [outTy] => ratEvalConst p outTy
  | .core (.conv _ _ _ _ _ _ false act), [x, w], [outTy] => ratEvalConv act x w none outTy
  | .core (.conv _ _ _ _ _ _ true act), [x, w, b], [outTy] => ratEvalConv act x w (some b) outTy
  | .gelu .exact, [c], [outTy] =>
    if c.shape == outTy.shape.toList then some [ratMapTensorF (ratActFnF (.lut .gelu)) c] else none
  | .batchNorm eps, [c, sc, bnB, mean, var], [outTy] => ratEvalBatchNorm eps c sc bnB mean var outTy
  | _, _, _ => none

private theorem ratEvalBatchNorm_len (eps : Float) (c sc bnB mean var : TensorVal Rat)
    (outTy : TensorType) (outs : List (TensorVal Rat))
    (h : ratEvalBatchNorm eps c sc bnB mean var outTy = some outs) : outs.length = 1 := by
  unfold ratEvalBatchNorm at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h; rfl

private def ratHighSemantics : OpSemantics HighOp Rat where
  evalOp := ratHighEvalOp
  evalOp_len op ins outTys outs h := by
    unfold ratHighEvalOp at h
    split at h
    · exact ratEvalConst_len _ _ _ h
    · exact ratEvalConv_len _ _ _ _ _ _ h
    · exact ratEvalConv_len _ _ _ _ _ _ h
    · split at h <;> (cases h; try rfl)
    · exact ratEvalBatchNorm_len _ _ _ _ _ _ _ _ h
    · cases h

private theorem rat_sub_mul_f (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul]

private theorem rat_bn_algebra (lin qBOrig qMean qFac qBnB : Rat) :
    (lin + qBOrig - qMean) * qFac + qBnB =
    lin * qFac + (qBOrig * qFac + (qBnB - qMean * qFac)) := by
  rw [rat_sub_mul_f, Rat.add_mul, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  rw [Rat.add_assoc, Rat.add_assoc]
  congr 1; congr 1
  exact Rat.add_comm _ _

theorem highFusionLawsInhabited : HighFusionLawsInhabited := by
  let ty1 : TensorType := { shape := #[1, 1, 1, 1], dtype := .fp16 }
  let ty1f32 : TensorType := { shape := #[1], dtype := .f32 }
  let x1 := ratConstTensorF [1, 1, 1, 1] 1
  let x2 := ratConstTensorF [1, 1, 1, 1] 2
  let w1 := ratConstTensorF [1, 1, 1, 1] 1
  let w3 := ratConstTensorF [1, 1, 1, 1] 3
  let b0 := ratConstTensorF [1] 0
  let b5 := ratConstTensorF [1] 5
  refine ⟨ratHighSemantics, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- ConvGeluFusionLaw
    intro kh kw sh sw pads groups hasBias convIns c y convTy outTy hTyEq hConv hGelu
    subst hTyEq
    have hStep : ∀ (x w : TensorVal Rat) (b? : Option (TensorVal Rat)),
        ratEvalConv .none x w b? convTy = some [c] →
        ratEvalConv (.lut .gelu) x w b? convTy = some [y] := by
      intro x w b? hC
      obtain ⟨hOutOk, hx, cW, d1, d2, d3, hW, hWOk, hBias, hcEq⟩ := ratEvalConv_elim hC
      cases w with | mk wSh wData =>
      dsimp only at hW; subst hW
      simp only [List.cons.injEq, and_true] at hcEq
      rw [hcEq] at hGelu
      dsimp only [ratHighSemantics, ratHighEvalOp] at hGelu
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, List.cons.injEq, and_true] at hGelu
      rw [← hGelu]
      unfold ratEvalConv
      simp only [hOutOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hx, ↓reduceDIte, hWOk,
        hBias, Option.some.injEq, List.cons.injEq, and_true]
      rfl
    cases hasBias with
    | false =>
      match convIns, hConv with
      | [x, w], hC => exact hStep x w none hC
      | [], hC | [_], hC | _ :: _ :: _ :: _, hC => cases hC
    | true =>
      match convIns, hConv with
      | [x, w, b], hC => exact hStep x w (some b) hC
      | [], hC | [_], hC | [_, _], hC | _ :: _ :: _ :: _ :: _, hC => cases hC
  · -- ConvBatchNormFusionLaw
    intro kh kw sh sw pads groups hasBias eps
      wPay scalePay bnBPay meanPay varPay wTy scaleTy bnBTy meanTy varTy outTy
      wF64Orig convBiasOrig scaleF64 bVecF64 meanF64 varF64 wF64New bF64New
      qEps wOrig bOrig scale bnB mean var invStd factor bnShift wNew bNew
      x wVal scaleVal bnBVal meanVal varVal c y convIns
      hWShape4 cout perOut hEps hWF64 hWOrigR hBOrigR hWConst hIns
      hScF64 hBF64 hMF64 hVF64 hScR hBR hMR hVR hWNewR hBNewR hAff
      hScConst hBConst hMConst hVConst hConv hBn
    obtain ⟨hCoutPos, hPerPos, hWOrigSz, hBOrigSz, hScSz, hBnBSz, hMeanSz, hVarSz,
      hInvSz, hFacSz, hShSz, hWNewSz, hBNewSz, hChanEqs⟩ := hAff
    have hConstElim : ∀ (p : ConstPayload) (fs : Array Float) (qs : Array Rat) (ty : TensorType) (v : TensorVal Rat),
        p.toFloat64? = some fs → f64ArrayToRat? fs = some qs →
        ratHighSemantics.evalOp (.core (.const p)) [] [ty] = some [v] →
        ty.hasPositiveDims = true ∧ qs.size = shapeProd ty.shape.toList ∧
        v = { shape := ty.shape.toList, data := fun i => qs.getD i.val 0 } := by
      intro p fs qs ty v hpf hq hc
      dsimp only [ratHighSemantics, ratHighEvalOp] at hc
      unfold ratEvalConst at hc
      split at hc
      · cases hc
      · rename_i hpos; rw [hpf] at hc; dsimp only at hc; rw [hq] at hc; dsimp only at hc
        split at hc
        · rename_i hsz; simp only [Option.some.injEq, List.cons.injEq, and_true] at hc; subst hc
          exact ⟨by cases hb : ty.hasPositiveDims <;> simp_all, beq_iff_eq.mp hsz, rfl⟩
        · cases hc
    obtain ⟨hWPos, hWProd, rfl⟩ := hConstElim wPay wF64Orig wOrig wTy wVal hWF64 hWOrigR hWConst
    obtain ⟨_, hScProd, rfl⟩ := hConstElim scalePay scaleF64 scale scaleTy scaleVal hScF64 hScR hScConst
    obtain ⟨_, hBProd, rfl⟩ := hConstElim bnBPay bVecF64 bnB bnBTy bnBVal hBF64 hBR hBConst
    obtain ⟨_, hMProd, rfl⟩ := hConstElim meanPay meanF64 mean meanTy meanVal hMF64 hMR hMConst
    obtain ⟨_, hVProd, rfl⟩ := hConstElim varPay varF64 var varTy varVal hVF64 hVR hVConst
    have hWLen4 : wTy.shape.toList.length = 4 := by simpa using hWShape4
    match hsW : wTy.shape.toList, hWLen4 with
    | [cW, d1, d2, d3], _ =>
      have hcWEq : cW = cout := by
        have hArr : wTy.shape = #[cW, d1, d2, d3] := by rw [← Array.toArray_toList (xs := wTy.shape), hsW]
        dsimp only [cout]; rw [hArr]; rfl
      subst hcWEq
      have hPerEq : d1 * (d2 * d3) = perOut := by
        have hsp : shapeProd wTy.shape.toList = cout * (d1 * (d2 * d3)) := by
          rw [hsW]; simp [shapeProd, Nat.mul_one]
        have h1 : cout * perOut = cout * (d1 * (d2 * d3)) := hWOrigSz.symm.trans (hWProd.trans hsp)
        exact (Nat.mul_left_cancel hCoutPos h1).symm
      -- Extract conv structure (works uniformly for bias / no-bias)
      have hConvUnf : ∃ (b? : Option (TensorVal Rat)),
          ratEvalConv .none x { shape := wTy.shape.toList, data := fun i => wOrig.getD i.val 0 } b? outTy = some [c] ∧
          (∀ oc, oc < cout → ratBiasVal b? oc = bOrig.getD oc 0) := by
        rcases hIns with ⟨hInsEq, hZeroB⟩ | ⟨bPay, bTy, bVal, hBF, _, hBConst', hInsEq⟩
        · subst hInsEq
          cases hasBias with
          | true => simp [ratHighSemantics, ratHighEvalOp] at hConv
          | false =>
            exact ⟨none, hConv, fun oc hoc => (hZeroB oc hoc).symm⟩
        · subst hInsEq
          cases hasBias with
          | false => simp [ratHighSemantics, ratHighEvalOp] at hConv
          | true =>
            obtain ⟨_, hBiProd, rfl⟩ := hConstElim bPay convBiasOrig bOrig bTy bVal hBF hBOrigR hBConst'
            refine ⟨some { shape := bTy.shape.toList, data := fun i => bOrig.getD i.val 0 }, hConv, ?_⟩
            intro oc hoc
            have hlt : oc < shapeProd bTy.shape.toList := by omega
            simp only [ratBiasVal, hlt, ↓reduceDIte]
      obtain ⟨b?, hConv', hBiasEq⟩ := hConvUnf
      obtain ⟨hOutOk, hxPos, cW', d1', d2', d3', hWSh', hCOk, _, hcEq⟩ := ratEvalConv_elim hConv'
      simp only [List.cons.injEq, and_true] at hcEq
      have hWListEq : [cout, d1, d2, d3] = [cW', d1', d2', d3'] := hsW.symm.trans hWSh'
      simp only [List.cons.injEq, and_true] at hWListEq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hWListEq
      rw [hcEq] at hBn
      have hOutPos : outTy.hasPositiveDims = true ∧ (outTy.shape.size = 2 ∨ outTy.shape.size = 4) := by
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hOutOk
        exact hOutOk
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCOk
      have hCoutOut : outTy.shape[1]! = cout := hCOk.1.1.symm
      dsimp only [ratHighSemantics, ratHighEvalOp] at hBn
      unfold ratEvalBatchNorm at hBn
      have hCShLen : outTy.shape.toList.length = 2 ∨ outTy.shape.toList.length = 4 := by
        simpa using hOutPos.2
      have hC1Eq : outTy.shape.toList[1]! = cout := by
        rw [← hCoutOut]
        exact array_toList_getElem!_one outTy.shape hOutPos.2
      have hBnCond1 : (outTy.shape.toList == outTy.shape.toList &&
          (outTy.shape.toList.length == 2 || outTy.shape.toList.length == 4)) = true := by
        rcases hCShLen with h2 | h4
        · simp [h2]
        · simp [h4]
      simp only [hBnCond1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hC1Eq] at hBn
      split at hBn
      · cases hBn
      · rw [hEps] at hBn; dsimp only at hBn
        split at hBn
        · cases hBn
        · simp only [Option.some.injEq, List.cons.injEq, and_true] at hBn; subst hBn
          let wNewVal : TensorVal Rat := { shape := wTy.shape.toList, data := fun i => wNew.getD i.val 0 }
          let bNewVal : TensorVal Rat := { shape := [cout], data := fun i => bNew.getD i.val 0 }
          refine ⟨wNewVal, bNewVal, hsW, rfl, ?_, ?_, ?_⟩
          · dsimp only [ratHighSemantics, ratHighEvalOp]
            unfold ratEvalConst
            have hWPosF : ({ shape := wTy.shape, dtype := .f32 } : TensorType).hasPositiveDims = true := hWPos
            have hWNewProd : wNew.size = shapeProd wTy.shape.toList := by omega
            simp only [hWPosF, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ConstPayload.toFloat64?,
              hWNewR, hWNewProd, beq_self_eq_true]
            rfl
          · dsimp only [ratHighSemantics, ratHighEvalOp]
            unfold ratEvalConst
            have hBPosF : ({ shape := #[cout], dtype := .f32 } : TensorType).hasPositiveDims = true := by
              simp [TensorType.hasPositiveDims, hCoutPos]
            have hBNewProd : bNew.size = shapeProd [cout] := by simp [shapeProd, hBNewSz]
            simp only [hBPosF, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ConstPayload.toFloat64?,
              hBNewR, hBNewProd, beq_self_eq_true]
            rfl
          · dsimp only [ratHighSemantics, ratHighEvalOp]
            unfold ratEvalConv ratBiasOk
            have hOutCondT : (outTy.hasPositiveDims && (outTy.shape.size == 2 || outTy.shape.size == 4)) = true := by
              rcases hOutPos.2 with h2 | h4
              · simp [hOutPos.1, h2]
              · simp [hOutPos.1, h4]
            simp only [hOutCondT, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hxPos, ↓reduceDIte,
              wNewVal, bNewVal, hsW, hCoutOut, beq_self_eq_true, hCoutPos, hCOk.2, decide_true,
              Bool.and_self, shapeProd, Nat.mul_one, Option.some.injEq, List.cons.injEq, and_true]
            refine tensorVal_eq_of_data rfl ?_
            intro i
            let oc := ratChannelIdx outTy.shape.toList i.val
            have hocLt : oc < cout := by
              have := ratChannelIdx_lt hCShLen (hC1Eq ▸ hCoutPos) i.val
              rwa [hC1Eq] at this
            obtain ⟨hInvPos, hInvSq, hFacEq, hShEq, hBNewEq, hWNewEq⟩ := hChanEqs oc hocLt
            have hInvNe : invStd.getD oc 0 ≠ 0 := (Rat.ne_of_gt hInvPos)
            let r := (invStd.getD oc 0)⁻¹
            have hrPos : 0 < r := Rat.inv_pos.mpr hInvPos
            have hrSq : r * r = var.getD oc 0 + qEps := by
              have h1 : (invStd.getD oc 0 * invStd.getD oc 0) * (var.getD oc 0 + qEps) = 1 := hInvSq
              have h2 : r * r * (invStd.getD oc 0 * invStd.getD oc 0) = 1 := by
                dsimp only [r]
                calc (invStd.getD oc 0)⁻¹ * (invStd.getD oc 0)⁻¹ * (invStd.getD oc 0 * invStd.getD oc 0)
                    = ((invStd.getD oc 0)⁻¹ * invStd.getD oc 0) * ((invStd.getD oc 0)⁻¹ * invStd.getD oc 0) := by
                      rw [Rat.mul_assoc, ← Rat.mul_assoc (invStd.getD oc 0)⁻¹ (invStd.getD oc 0),
                        Rat.mul_comm (invStd.getD oc 0)⁻¹ (invStd.getD oc 0),
                        Rat.mul_assoc (invStd.getD oc 0), ← Rat.mul_assoc]
                      rw [Rat.mul_comm (invStd.getD oc 0)⁻¹ (invStd.getD oc 0)]
                  _ = 1 * 1 := by rw [Rat.mul_comm (invStd.getD oc 0)⁻¹, Rat.mul_inv_cancel _ hInvNe]
                  _ = 1 := Rat.mul_one 1
              calc r * r = (r * r) * 1 := (Rat.mul_one _).symm
                _ = (r * r) * ((invStd.getD oc 0 * invStd.getD oc 0) * (var.getD oc 0 + qEps)) := by rw [h1]
                _ = (r * r * (invStd.getD oc 0 * invStd.getD oc 0)) * (var.getD oc 0 + qEps) := (Rat.mul_assoc _ _ _).symm
                _ = 1 * (var.getD oc 0 + qEps) := by rw [h2]
                _ = var.getD oc 0 + qEps := Rat.one_mul _
            have hSqrt : ratSqrt? (var.getD oc 0 + qEps) = some r := by
              rw [← hrSq]; exact ratSqrt?_sq_of_pos r hrPos
            have hOneDivR : 1 / r = invStd.getD oc 0 := by
              rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_inv _
            have hltSc : oc < shapeProd scaleTy.shape.toList :=
              Nat.lt_of_lt_of_eq hocLt (hScSz.symm.trans hScProd)
            have hltB : oc < shapeProd bnBTy.shape.toList :=
              Nat.lt_of_lt_of_eq hocLt (hBnBSz.symm.trans hBProd)
            have hltM : oc < shapeProd meanTy.shape.toList :=
              Nat.lt_of_lt_of_eq hocLt (hMeanSz.symm.trans hMProd)
            have hltV : oc < shapeProd varTy.shape.toList :=
              Nat.lt_of_lt_of_eq hocLt (hVarSz.symm.trans hVProd)
            have hltCout : oc < cout := hocLt
            have hocEq : ratChannelIdx outTy.shape.toList i.val = oc := rfl
            simp only [ratActFnF, id, hocEq, hltSc, hltB, hltM, hltV, hltCout, ↓reduceDIte, hSqrt, hOneDivR]
            rw [hBiasEq oc hocLt, ← hFacEq, hBNewEq, hShEq]
            have hSumEq :
                (ratSum (d1 * (d2 * d3)) fun k =>
                  x.data ⟨(i.val + k.val) % shapeProd x.shape, Nat.mod_lt _ hxPos⟩ *
                  if hw : oc * (d1 * (d2 * d3)) + k.val < cout * (d1 * (d2 * d3)) then
                    wNew.getD (oc * (d1 * (d2 * d3)) + k.val) 0
                  else 0) =
                (ratSum (d1 * (d2 * d3)) fun k =>
                  x.data ⟨(i.val + k.val) % shapeProd x.shape, Nat.mod_lt _ hxPos⟩ *
                  if hw : oc * (d1 * (d2 * d3)) + k.val < cout * (d1 * (d2 * d3)) then
                    wOrig.getD (oc * (d1 * (d2 * d3)) + k.val) 0
                  else 0) * factor.getD oc 0 := by
              rw [← ratSum_mul_right]
              apply ratSum_congr; intro k
              have hkLt : k.val < perOut := hPerEq ▸ k.isLt
              have hIdxLt : oc * (d1 * (d2 * d3)) + k.val < cout * (d1 * (d2 * d3)) := by
                have h1 : (oc + 1) * (d1 * (d2 * d3)) ≤ cout * (d1 * (d2 * d3)) :=
                  Nat.mul_le_mul_right _ hocLt
                rw [Nat.add_mul, Nat.one_mul] at h1; omega
              simp only [hIdxLt, ↓reduceDIte]
              have hwk := hWNewEq k.val hkLt
              rw [← hPerEq] at hwk
              rw [hwk, ← Rat.mul_assoc]
            rw [hSumEq]
            exact (rat_bn_algebra _ _ _ _ _).symm
  · -- Witness 1: ConvGelu fires
    let c := ratConstTensorF [1, 1, 1, 1] 1
    refine ⟨1, 1, 1, 1, #[0, 0, 0, 0], 1, false, [x1, w1], c, ratMapTensorF (ratActFnF (.lut .gelu)) c, ty1, ?_, rfl⟩
    dsimp only [ratHighSemantics, ratHighEvalOp, ratEvalConv, ratBiasOk]
    have h1 : (ty1.hasPositiveDims && (ty1.shape.size == 2 || ty1.shape.size == 4)) = true := by
      simp [ty1, TensorType.hasPositiveDims]
    have hx : 0 < 1 := by omega
    have hC1 : (#[1, 1, 1, 1] : Array Nat)[1]! = 1 := rfl
    simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, x1, w1, c, ty1, ratConstTensorF,
      shapeProd, Nat.mul_one, hx, ↓reduceDIte, hC1, beq_self_eq_true, decide_true, Bool.and_self,
      Option.some.injEq, List.cons.injEq, and_true]
    refine tensorVal_eq_of_data rfl ?_; intro i
    have hi0 : i.val = 0 := by have := i.isLt; simp [shapeProd] at this; omega
    simp [ratChannelIdx, ratSum, List.finRange, ratActFnF, hi0, Rat.mul_one, Rat.add_zero, Rat.zero_add]
  · -- Witness 2: ConvBatchNorm fires with ALL `ConvBatchNormFusionLaw` premises (`ExactBnAffineRat`, `f64ArrayToRat?`, consts, conv, bn)
    let wTy4 : TensorType := { shape := #[1, 1, 1, 1], dtype := .f32 }
    let scVal := ratConstTensorF [1] 2
    let bVal := ratConstTensorF [1] 3
    let mVal := ratConstTensorF [1] 1
    let vVal := ratConstTensorF [1] 4
    let c := ratConstTensorF [1, 1, 1, 1] 1
    let y := ratConstTensorF [1, 1, 1, 1] 3
    have hConst1D : ∀ (f : Float) (q : Rat), f64ToRat? f = some q →
        ratEvalConst (.f32 #[f]) ty1f32 = some [ratConstTensorF [1] q] := by
      intro f q hq
      unfold ratEvalConst
      have hpos : ty1f32.hasPositiveDims = true := by simp [ty1f32, TensorType.hasPositiveDims]
      have hsp : shapeProd ty1f32.shape.toList = 1 := by decide
      simp only [hpos, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ConstPayload.toFloat64?,
        f64ArrayToRat?, f64ListToRat?, hq, hsp, Option.map_some, List.size_toArray,
        List.length_cons, List.length_nil, beq_self_eq_true, Option.some.injEq, List.cons.injEq, and_true]
      refine tensorVal_eq_of_data rfl ?_; intro i
      have hi0 : i.val = 0 := by have := i.isLt; simp [ty1f32, shapeProd] at this; omega
      simp [ratConstTensorF, hi0]
    have hConst4D : ratEvalConst (.f32 #[1.0]) wTy4 = some [w1] := by
      unfold ratEvalConst
      have h1 : f64ToRat? (1.0 : Float) = some 1 := rfl
      have hpos : wTy4.hasPositiveDims = true := by simp [wTy4, TensorType.hasPositiveDims]
      have hsp : shapeProd wTy4.shape.toList = 1 := by decide
      simp only [hpos, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ConstPayload.toFloat64?,
        f64ArrayToRat?, f64ListToRat?, h1, hsp, Option.map_some, List.size_toArray,
        List.length_cons, List.length_nil, beq_self_eq_true, Option.some.injEq, List.cons.injEq, and_true]
      refine tensorVal_eq_of_data rfl ?_; intro i
      have hi0 : i.val = 0 := by have := i.isLt; simp [wTy4, shapeProd] at this; omega
      simp [w1, ratConstTensorF, hi0]
    refine ⟨1, 1, 1, 1, #[0, 0, 0, 0], 1,
      .f32 #[1.0], .f32 #[2.0], .f32 #[3.0], .f32 #[1.0], .f32 #[4.0],
      wTy4, ty1f32, ty1f32, ty1f32, ty1f32, ty1,
      #[1.0], #[0.0], #[2.0], #[3.0], #[1.0], #[4.0], #[1.0], #[2.0],
      0, #[1], #[0], #[2], #[3], #[1], #[4], #[mkRat 1 2], #[1], #[2], #[1], #[2],
      x1, w1, scVal, bVal, mVal, vVal, c, y,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_,
      hConst4D, hConst1D 2.0 2 rfl, hConst1D 3.0 3 rfl, hConst1D 1.0 1 rfl, hConst1D 4.0 4 rfl, ?_, ?_⟩
    · intro oc hoc
      have hoc0 : oc = 0 := by
        have : wTy4.shape[0]! = 1 := rfl
        omega
      subst hoc0; rfl
    · refine ⟨by decide, by decide, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, rfl, ?_⟩
      intro oc hoc
      have hoc0 : oc = 0 := by
        have : wTy4.shape[0]! = 1 := rfl
        omega
      subst hoc0
      have hHalf : (mkRat 1 2) = { num := 1, den := 2, den_nz := by decide, reduced := by decide } := rfl
      refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hHalf, Rat.add_zero, Rat.mul_def, Rat.normalize]
      · simp [hHalf, Rat.mul_def, Rat.normalize]
      · simp [Rat.mul_one, Rat.sub_def, Rat.normalize]
      · simp [Rat.zero_add]
      · intro k hk
        have hk0 : k = 0 := by
          have : (#[1.0] : Array Float).size / wTy4.shape[0]! = 1 := by decide
          omega
        subst hk0; simp [Rat.mul_one]
    · dsimp only [ratHighSemantics, ratHighEvalOp, ratEvalConv, ratBiasOk]
      have h1 : (ty1.hasPositiveDims && (ty1.shape.size == 2 || ty1.shape.size == 4)) = true := by
        simp [ty1, TensorType.hasPositiveDims]
      have hx : 0 < 1 := by omega
      have hC1 : (#[1, 1, 1, 1] : Array Nat)[1]! = 1 := rfl
      simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, x1, w1, c, ty1, ratConstTensorF,
        shapeProd, Nat.mul_one, hx, ↓reduceDIte, hC1, beq_self_eq_true, decide_true, Bool.and_self,
        Option.some.injEq, List.cons.injEq, and_true]
      refine tensorVal_eq_of_data rfl ?_; intro i
      have hi0 : i.val = 0 := by have := i.isLt; simp [shapeProd] at this; omega
      simp [ratChannelIdx, ratSum, List.finRange, ratActFnF, hi0, Rat.mul_one, Rat.add_zero, Rat.zero_add]
    · dsimp only [ratHighSemantics, ratHighEvalOp, ratEvalBatchNorm]
      have h0 : f64ToRat? (0.0 : Float) = some 0 := rfl
      have hSq4 : ratSqrt? (4 : Rat) = some 2 := by
        have h22 : (2 : Rat) * 2 = 4 := by simp [Rat.mul_def, Rat.normalize]
        rw [← h22]; exact ratSqrt?_sq_of_pos 2 (by simp [Rat.lt_iff])
      have hval : ratBnValidVar 1 0 vVal = true := by
        simp [ratBnValidVar, vVal, ratConstTensorF, shapeProd, Rat.add_zero, hSq4, Rat.lt_iff]
      have h1gt0 : decide ((1 : Nat) > 0) = true := rfl
      have hvSh : vVal.shape = [1] := rfl
      simp only [h0, hvSh, hval, c, scVal, bVal, mVal, y, ty1, ratConstTensorF, shapeProd, Nat.mul_one,
        beq_self_eq_true, Bool.and_self, Bool.or_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.length_cons, List.length_nil, List.getElem!_cons_succ, List.getElem!_cons_zero, h1gt0,
        Option.some.injEq, List.cons.injEq, and_true]
      refine tensorVal_eq_of_data rfl ?_; intro i
      have hi0 : i.val = 0 := by have := i.isLt; simp [shapeProd] at this; omega
      simp [vVal, ratConstTensorF, ratChannelIdx, hi0, Rat.sub_self, Rat.zero_mul, Rat.zero_add]
  · -- (a) `const` depends on payload
    let t1 := ratConstTensorF [1] 1
    let t2 := ratConstTensorF [1] 2
    refine ⟨t1, t2, ty1f32, ?_, ?_, ?_⟩
    · dsimp only [ratHighSemantics, ratHighEvalOp, ratEvalConst, ConstPayload.toFloat64?,
        f64ArrayToRat?, f64ListToRat?]
      have h1 : f64ToRat? (1.0 : Float) = some 1 := rfl
      rw [h1]
      have hpos : ty1f32.hasPositiveDims = true := by simp [ty1f32, TensorType.hasPositiveDims]
      have hsp : shapeProd ty1f32.shape.toList = 1 := by decide
      simp only [hpos, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsp, Option.map_some,
        List.size_toArray, List.length_cons, List.length_nil, beq_self_eq_true,
        Option.some.injEq, List.cons.injEq, and_true]
      refine tensorVal_eq_of_data rfl ?_; intro i
      have hi0 : i.val = 0 := by have := i.isLt; simp [ty1f32, shapeProd] at this; omega
      simp [t1, ratConstTensorF, hi0]
    · dsimp only [ratHighSemantics, ratHighEvalOp, ratEvalConst, ConstPayload.toFloat64?,
        f64ArrayToRat?, f64ListToRat?]
      have h2 : f64ToRat? (2.0 : Float) = some 2 := rfl
      rw [h2]
      have hpos : ty1f32.hasPositiveDims = true := by simp [ty1f32, TensorType.hasPositiveDims]
      have hsp : shapeProd ty1f32.shape.toList = 1 := by decide
      simp only [hpos, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsp, Option.map_some,
        List.size_toArray, List.length_cons, List.length_nil, beq_self_eq_true,
        Option.some.injEq, List.cons.injEq, and_true]
      refine tensorVal_eq_of_data rfl ?_; intro i
      have hi0 : i.val = 0 := by have := i.isLt; simp [ty1f32, shapeProd] at this; omega
      simp [t2, ratConstTensorF, hi0]
    · intro heq
      have h0 := congrArg (fun t : TensorVal Rat => if h : 0 < shapeProd t.shape then t.data ⟨0, h⟩ else 0) heq
      simp [t1, t2, ratConstTensorF, shapeProd] at h0
  · -- (b) `conv` depends on `x`, `w`, AND `b`
    have hConvEval : ∀ (qx qw qb : Rat),
        ratEvalConv .none (ratConstTensorF [1, 1, 1, 1] qx) (ratConstTensorF [1, 1, 1, 1] qw)
          (some (ratConstTensorF [1] qb)) ty1 = some [ratConstTensorF [1, 1, 1, 1] (qx * qw + qb)] := by
      intro qx qw qb
      unfold ratEvalConv ratBiasOk
      have h1 : (ty1.hasPositiveDims && (ty1.shape.size == 2 || ty1.shape.size == 4)) = true := by
        simp [ty1, TensorType.hasPositiveDims]
      have hx : 0 < 1 := by omega
      have hC1 : (#[1, 1, 1, 1] : Array Nat)[1]! = 1 := rfl
      simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ratConstTensorF, shapeProd,
        Nat.mul_one, hx, ↓reduceDIte, ty1, hC1, beq_self_eq_true, decide_true, Bool.and_self,
        Option.some.injEq, List.cons.injEq, and_true]
      refine tensorVal_eq_of_data rfl ?_; intro i
      have hi0 : i.val = 0 := by have := i.isLt; simp [shapeProd] at this; omega
      simp [ratChannelIdx, ratSum, List.finRange, ratActFnF, hi0, Rat.zero_add]
    refine ⟨1, 1, 1, 1, #[0, 0, 0, 0], 1, x1, x2, w1, w3, b0, b5,
      ratConstTensorF [1, 1, 1, 1] (1 * 1 + 0), ratConstTensorF [1, 1, 1, 1] (2 * 1 + 0),
      ratConstTensorF [1, 1, 1, 1] (1 * 1 + 0), ratConstTensorF [1, 1, 1, 1] (1 * 3 + 0),
      ratConstTensorF [1, 1, 1, 1] (1 * 1 + 0), ratConstTensorF [1, 1, 1, 1] (1 * 1 + 5),
      ty1, hConvEval 1 1 0, hConvEval 2 1 0, ?_, hConvEval 1 1 0, hConvEval 1 3 0, ?_,
      hConvEval 1 1 0, hConvEval 1 1 5, ?_⟩
    · intro heq
      have h0 := congrArg (fun t : TensorVal Rat => if h : 0 < shapeProd t.shape then t.data ⟨0, h⟩ else 0) heq
      simp [ratConstTensorF, shapeProd, Rat.add_zero] at h0
    · intro heq
      have h0 := congrArg (fun t : TensorVal Rat => if h : 0 < shapeProd t.shape then t.data ⟨0, h⟩ else 0) heq
      simp [ratConstTensorF, shapeProd, Rat.add_zero] at h0
    · intro heq
      have h0 := congrArg (fun t : TensorVal Rat => if h : 0 < shapeProd t.shape then t.data ⟨0, h⟩ else 0) heq
      simp [ratConstTensorF, shapeProd, Rat.add_def, Rat.normalize] at h0
  · -- (c) `batchNorm` is genuinely non-identity (`scale=2, bnB=3, mean=1, var=4, eps=0` on `c=[1]` -> `y=[3] != [1]`)
    have hConst1 : ∀ (f : Float) (q : Rat), f64ToRat? f = some q →
        ratEvalConst (.f32 #[f]) ty1f32 = some [ratConstTensorF [1] q] := by
      intro f q hq
      unfold ratEvalConst
      have hpos : ty1f32.hasPositiveDims = true := by simp [ty1f32, TensorType.hasPositiveDims]
      have hsp : shapeProd ty1f32.shape.toList = 1 := by decide
      simp only [hpos, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ConstPayload.toFloat64?,
        f64ArrayToRat?, f64ListToRat?, hq, hsp, Option.map_some, List.size_toArray,
        List.length_cons, List.length_nil, beq_self_eq_true, Option.some.injEq, List.cons.injEq, and_true]
      refine tensorVal_eq_of_data rfl ?_; intro i
      have hi0 : i.val = 0 := by have := i.isLt; simp [ty1f32, shapeProd] at this; omega
      simp [ratConstTensorF, hi0]
    let sc := ratConstTensorF [1] 2
    let bnB := ratConstTensorF [1] 3
    let mean := ratConstTensorF [1] 1
    let var := ratConstTensorF [1] 4
    let y := ratConstTensorF [1, 1, 1, 1] 3
    refine ⟨x1, sc, bnB, mean, var, y, rfl,
      hConst1 2.0 2 rfl, hConst1 3.0 3 rfl, hConst1 1.0 1 rfl, hConst1 4.0 4 rfl, ?_, ?_⟩
    · dsimp only [ratHighSemantics, ratHighEvalOp, ratEvalBatchNorm]
      have h0 : f64ToRat? (0.0 : Float) = some 0 := rfl
      have hSq4 : ratSqrt? (4 : Rat) = some 2 := by
        have h22 : (2 : Rat) * 2 = 4 := by simp [Rat.mul_def, Rat.normalize]
        rw [← h22]; exact ratSqrt?_sq_of_pos 2 (by simp [Rat.lt_iff])
      have hval : ratBnValidVar 1 0 var = true := by
        simp [ratBnValidVar, var, ratConstTensorF, shapeProd, Rat.add_zero, hSq4, Rat.lt_iff]
      have h1gt0 : decide ((1 : Nat) > 0) = true := rfl
      have hvarSh : var.shape = [1] := rfl
      simp only [h0, hvarSh, hval, x1, sc, bnB, mean, y, ratConstTensorF, shapeProd, Nat.mul_one,
        beq_self_eq_true, Bool.and_self, Bool.or_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.length_cons, List.length_nil, List.getElem!_cons_succ, List.getElem!_cons_zero, h1gt0,
        Option.some.injEq, List.cons.injEq, and_true]
      refine tensorVal_eq_of_data rfl ?_; intro i
      have hi0 : i.val = 0 := by have := i.isLt; simp [shapeProd] at this; omega
      simp [var, ratConstTensorF, ratChannelIdx, hi0, Rat.sub_self, Rat.zero_mul, Rat.zero_add]
    · intro heq
      have h0 := congrArg (fun t : TensorVal Rat => if h : 0 < shapeProd t.shape then t.data ⟨0, h⟩ else 0) heq
      simp [y, x1, ratConstTensorF, shapeProd] at h0

-- ============================================================================
-- 3. `fuseConvAddBiasCore` WF Preservation & Soundness
-- ============================================================================

private theorem convAddBiasCheckSide_wf {g : SSAGraph CoreOp} (hwf : WellFormed g)
    {idx : Nat} (hidx : idx < g.nodes.size)
    {convOutId biasId : ValueId} {addOutTy : TensorType} {g' : SSAGraph CoreOp}
    (h : convAddBiasCheckSide g idx addOutTy convOutId biasId = some g') :
    WellFormed g' := by
  unfold convAddBiasCheckSide at h
  split at h
  · cases hfp1 : findSoleProducerBefore g.nodes.toList idx convOutId with
    | none => simp [hfp1] at h
    | some convNd =>
      cases hfp2 : findSoleProducerBefore g.nodes.toList idx biasId with
      | none => simp [hfp1, hfp2] at h
      | some biasNd =>
        simp only [hfp1, hfp2] at h
        obtain ⟨j1, hj1Lt, hj1Len, _, hgetJ1, _⟩ := findSoleProducerBefore_some hfp1
        obtain ⟨j2, hj2Lt, hj2Len, _, hgetJ2, hJ2Out0⟩ := findSoleProducerBefore_some hfp2
        have hj1Sz : j1 < g.nodes.size := by simpa using hj1Len
        have hj2Sz : j2 < g.nodes.size := by simpa using hj2Len
        have hgetJ1' : g.nodes[j1]'hj1Sz = convNd := hgetJ1
        have hgetJ2' : g.nodes[j2]'hj2Sz = biasNd := hgetJ2
        split at h
        · rename_i kh kw sh sw pads groups xId wId convOutIdJ convOutTy bPay bOutIdJ bTy _ hJ1In _ _ _ _
          split at h
          · rename_i hcond
            simp only [Bool.and_eq_true] at hcond
            have hxDef : xId ∈ g.allDefinedIdsBefore idx :=
              allDefinedIdsBefore_mono_f (Nat.le_of_lt hj1Lt)
                (hwf.defBeforeUse j1 hj1Sz xId (by rw [hgetJ1', hJ1In]; exact List.mem_cons_self ..))
            have hwDef : wId ∈ g.allDefinedIdsBefore idx :=
              allDefinedIdsBefore_mono_f (Nat.le_of_lt hj1Lt)
                (hwf.defBeforeUse j1 hj1Sz wId (by rw [hgetJ1', hJ1In]; simp))
            have hbDef : biasId ∈ g.allDefinedIdsBefore idx := by
              unfold SSAGraph.allDefinedIdsBefore
              refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨biasNd, ?_, ?_⟩)
              · have : (g.nodes.toList.take idx)[j2]'(by simp; omega) = biasNd := by
                  simpa [List.getElem_take] using hgetJ2
                rw [← this]; exact List.getElem_mem _
              · unfold IRNode.outputIds; rw [hJ2Out0]; exact List.mem_cons_self ..
            split at h
            · simp only [Option.some.injEq] at h; subst h
              apply rewriteNodeInPlace_preservesWF hwf hidx
                (.conv kh kw sh sw pads groups true .none) #[xId, wId, biasId] (some convNd.name)
              intro v hv
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl <;> assumption
            · simp only [Option.some.injEq] at h; subst h
              unfold insertBeforeAndRewriteNode
              rw [Array.getElem?_eq_getElem hidx]
              have hCoutPos : convOutTy.shape[1]! > 0 := isChannelBiasShapeCore_cout_pos hcond.1.2
              exact insertBeforeAndRewrite_preservesWF hwf hidx _ _ rfl
                (by intro p hp; simp at hp; subst hp; rfl)
                (by simp [IRNode.outputIds])
                (by
                  intro v hv
                  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, IRNode.outputIds,
                    List.map_cons, List.map_nil, List.mem_singleton] at hv
                  subst hv
                  exact not_mem_allDefinedIds_of_ge_nextValueId g (Nat.le_refl _))
                (by
                  intro p hp o ho d hd
                  simp only [List.mem_singleton] at hp; subst hp
                  simp only [List.mem_singleton] at ho; subst ho
                  simp only [List.mem_singleton] at hd; subst hd
                  exact hCoutPos)
                (by
                  intro v hv
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl | rfl
                  · exact List.mem_append_left _ hxDef
                  · exact List.mem_append_left _ hwDef
                  · exact List.mem_append_right _ (by simp [IRNode.outputIds]))
          · cases h
        · cases h
  · cases h

private theorem convAddBiasCheckSide_sem {α : Type} (sem : OpSemantics CoreOp α)
    (hlaw : ConvAddBiasFusionLaw sem)
    {g : SSAGraph CoreOp} (hwf : WellFormed g)
    {idx : Nat} (hidx : idx < g.nodes.size)
    {convOutId biasId addOutId : ValueId} {addOutTy : TensorType} {g' : SSAGraph CoreOp}
    (hOp : g.nodes[idx].op = .elemBinary .add)
    (hIn : g.nodes[idx].inputs.toList = [convOutId, biasId] ∨ g.nodes[idx].inputs.toList = [biasId, convOutId])
    (hOut : g.nodes[idx].outputs.toList = [(addOutId, addOutTy)])
    (h : convAddBiasCheckSide g idx addOutTy convOutId biasId = some g') :
    SemRefines sem g g' := by
  unfold convAddBiasCheckSide at h
  split at h
  · cases hfp1 : findSoleProducerBefore g.nodes.toList idx convOutId with
    | none => simp [hfp1] at h
    | some convNd =>
      cases hfp2 : findSoleProducerBefore g.nodes.toList idx biasId with
      | none => simp [hfp1, hfp2] at h
      | some biasNd =>
        simp only [hfp1, hfp2] at h
        obtain ⟨j1, hj1Lt, hj1Len, midTy1, hgetJ1, hJ1Out0⟩ := findSoleProducerBefore_some hfp1
        obtain ⟨j2, hj2Lt, hj2Len, midTy2, hgetJ2, hJ2Out0⟩ := findSoleProducerBefore_some hfp2
        have hj1Sz : j1 < g.nodes.size := by simpa using hj1Len
        have hj2Sz : j2 < g.nodes.size := by simpa using hj2Len
        have hgetJ1' : g.nodes[j1]'hj1Sz = convNd := hgetJ1
        have hgetJ2' : g.nodes[j2]'hj2Sz = biasNd := hgetJ2
        split at h
        · rename_i kh kw sh sw pads groups xId wId convOutIdJ convOutTy bPay bOutIdJ bTy
            hJ1Op hJ1In hJ1Out1 hJ2Op hJ2In hJ2Out1
          split at h
          · rename_i hcond
            simp only [Bool.and_eq_true] at hcond
            have hTyEq : convOutTy = addOutTy := tensorType_eq_of_beq_f hcond.1.1
            have hMid1Eq : midTy1 = convOutTy := by
              rw [hJ1Out0] at hJ1Out1; exact congrArg Prod.snd (List.cons.inj hJ1Out1).1
            have hMid2Eq : midTy2 = bTy := by
              rw [hJ2Out0] at hJ2Out1; exact congrArg Prod.snd (List.cons.inj hJ2Out1).1
            subst hTyEq
            have hxDef : xId ∈ g.allDefinedIds :=
              allDefinedIdsBefore_sub_all (hwf.defBeforeUse j1 hj1Sz xId (by rw [hgetJ1', hJ1In]; exact List.mem_cons_self ..))
            have hwDef : wId ∈ g.allDefinedIds :=
              allDefinedIdsBefore_sub_all (hwf.defBeforeUse j1 hj1Sz wId (by rw [hgetJ1', hJ1In]; simp))
            split at h
            · rename_i hShape1D
              simp only [Option.some.injEq] at h; subst h
              apply rewriteNodeInPlace_preservesSem sem hidx
                (.conv kh kw sh sw pads groups true .none) #[xId, wId, biasId] (some convNd.name)
              intro env envIdx envAfter _ hevPre hevI
              obtain ⟨cIns, tc, hlu1, hEnvC, hop1⟩ :=
                evalNodes_take_node_at_j sem hwf hj1Lt hidx (hgetJ1'.symm ▸ hJ1Out0) hevPre
              obtain ⟨bIns, tb, hlu2, hEnvB, hop2⟩ :=
                evalNodes_take_node_at_j sem hwf hj2Lt hidx (hgetJ2'.symm ▸ hJ2Out0) hevPre
              rw [hgetJ1', hJ1In] at hlu1
              rw [hgetJ1', hJ1Op, hMid1Eq] at hop1
              rw [hgetJ2', hJ2In] at hlu2
              rw [hgetJ2', hJ2Op, hMid2Eq] at hop2
              simp only [lookupAll, Option.some.injEq] at hlu2; subst hlu2
              cases hEnvX : envIdx xId with
              | none => simp [lookupAll, hEnvX] at hlu1
              | some tx =>
                cases hEnvW : envIdx wId with
                | none => simp [lookupAll, hEnvX, hEnvW] at hlu1
                | some tw =>
                  simp only [lookupAll, hEnvX, hEnvW, Option.some.injEq] at hlu1; subst hlu1
                  unfold evalNode at hevI ⊢
                  rw [hOp, hOut] at hevI
                  rw [hOut]
                  simp only [List.map_cons, List.map_nil] at hevI ⊢
                  have haddIn : ∃ addIns, lookupAll envIdx g.nodes[idx].inputs.toList = some addIns ∧
                      (addIns = [tc, tb] ∨ addIns = [tb, tc]) := by
                    rcases hIn with hIn1 | hIn2
                    · exact ⟨[tc, tb], by simp [hIn1, lookupAll, hEnvC, hEnvB], Or.inl rfl⟩
                    · exact ⟨[tb, tc], by simp [hIn2, lookupAll, hEnvC, hEnvB], Or.inr rfl⟩
                  obtain ⟨addIns, hluI, haddIns⟩ := haddIn
                  rw [hluI] at hevI
                  cases hopI : sem.evalOp (.elemBinary .add) addIns [convOutTy] with
                  | none => simp [hopI] at hevI
                  | some outI =>
                    simp only [hopI] at hevI
                    match outI, hevI with
                    | [ty], hevI =>
                      split at hevI
                      · rename_i hsmI; simp only [Option.some.injEq] at hevI; subst hevI
                        have haddOp : sem.evalOp (.elemBinary .add) [tc, tb] [convOutTy] = some [ty] ∨
                            sem.evalOp (.elemBinary .add) [tb, tc] [convOutTy] = some [ty] := by
                          rcases haddIns with rfl | rfl <;> simp [hopI]
                        have hlawApp := hlaw kh kw sh sw pads groups bPay bTy convOutTy tx tw tb tc ty
                          hcond.1.2 hcond.2 hop2 hop1 haddOp
                        simp only [hShape1D, ↓reduceIte] at hlawApp
                        simp only [lookupAll, hEnvX, hEnvW, hEnvB, hlawApp, hsmI, ↓reduceIte]
                      · cases hevI
                    | [], hevI | _ :: _ :: _, hevI => simp [shapesMatch] at hevI
            · rename_i hShapeNot1D
              simp only [Option.some.injEq] at h; subst h
              unfold insertBeforeAndRewriteNode
              rw [Array.getElem?_eq_getElem hidx]
              apply insertBeforeAndRewrite_preservesSem sem hwf hidx
              intro env envIdx envAfter _ hevPre hevI
              obtain ⟨cIns, tc, hlu1, hEnvC, hop1⟩ :=
                evalNodes_take_node_at_j sem hwf hj1Lt hidx (hgetJ1'.symm ▸ hJ1Out0) hevPre
              obtain ⟨bIns, tb, hlu2, hEnvB, hop2⟩ :=
                evalNodes_take_node_at_j sem hwf hj2Lt hidx (hgetJ2'.symm ▸ hJ2Out0) hevPre
              rw [hgetJ1', hJ1In] at hlu1
              rw [hgetJ1', hJ1Op, hMid1Eq] at hop1
              rw [hgetJ2', hJ2In] at hlu2
              rw [hgetJ2', hJ2Op, hMid2Eq] at hop2
              simp only [lookupAll, Option.some.injEq] at hlu2; subst hlu2
              cases hEnvX : envIdx xId with
              | none => simp [lookupAll, hEnvX] at hlu1
              | some tx =>
                cases hEnvW : envIdx wId with
                | none => simp [lookupAll, hEnvX, hEnvW] at hlu1
                | some tw =>
                  simp only [lookupAll, hEnvX, hEnvW, Option.some.injEq] at hlu1; subst hlu1
                  unfold evalNode at hevI
                  rw [hOp, hOut] at hevI
                  simp only [List.map_cons, List.map_nil] at hevI
                  have haddIn : ∃ addIns, lookupAll envIdx g.nodes[idx].inputs.toList = some addIns ∧
                      (addIns = [tc, tb] ∨ addIns = [tb, tc]) := by
                    rcases hIn with hIn1 | hIn2
                    · exact ⟨[tc, tb], by simp [hIn1, lookupAll, hEnvC, hEnvB], Or.inl rfl⟩
                    · exact ⟨[tb, tc], by simp [hIn2, lookupAll, hEnvC, hEnvB], Or.inr rfl⟩
                  obtain ⟨addIns, hluI, haddIns⟩ := haddIn
                  rw [hluI] at hevI
                  cases hopI : sem.evalOp (.elemBinary .add) addIns [convOutTy] with
                  | none => simp [hopI] at hevI
                  | some outI =>
                    simp only [hopI] at hevI
                    match outI, hevI with
                    | [ty], hevI =>
                      split at hevI
                      · rename_i hsmI; simp only [Option.some.injEq] at hevI; subst hevI
                        have haddOp : sem.evalOp (.elemBinary .add) [tc, tb] [convOutTy] = some [ty] ∨
                            sem.evalOp (.elemBinary .add) [tb, tc] [convOutTy] = some [ty] := by
                          rcases haddIns with rfl | rfl <;> simp [hopI]
                        have hlawApp := hlaw kh kw sh sw pads groups bPay bTy convOutTy tx tw tb tc ty
                          hcond.1.2 hcond.2 hop2 hop1 haddOp
                        simp only [hShapeNot1D, Bool.false_eq_true, ↓reduceIte] at hlawApp
                        obtain ⟨b1D, hb1DSh, hb1DConst, hFusedConv⟩ := hlawApp
                        let envPre' := Env.set envIdx g.nextValueId b1D
                        have hPreEv : evalNodes sem envIdx [{
                            name := s!"{convNd.name}_bias_1d"
                            op := .const bPay
                            inputs := #[]
                            outputs := #[(g.nextValueId, { shape := #[convOutTy.shape[1]!], dtype := bTy.dtype })]
                          }] = some envPre' := by
                          simp only [evalNodes, evalNode, lookupAll, List.map_cons, List.map_nil,
                            hb1DConst, shapesMatch, hb1DSh, beq_self_eq_true, Bool.and_self, ↓reduceIte,
                            bindOutputs, envPre']
                        have hxNe : (xId == g.nextValueId) = false :=
                          beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (nextValueId_gt_allDefinedIds g hxDef))
                        have hwNe : (wId == g.nextValueId) = false :=
                          beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (nextValueId_gt_allDefinedIds g hwDef))
                        have hNewEv : evalNode sem envPre' { g.nodes[idx] with
                            name := convNd.name
                            op := .conv kh kw sh sw pads groups true .none
                            inputs := #[xId, wId, g.nextValueId] } =
                            some (bindOutputs envPre' [(addOutId, convOutTy)] [ty]) := by
                          unfold evalNode
                          dsimp only
                          rw [hOut]
                          simp only [lookupAll, envPre', Env.set, hxNe, hwNe, beq_self_eq_true,
                            Bool.false_eq_true, ↓reduceIte, hEnvX, hEnvW, List.map_cons, List.map_nil, hFusedConv, hsmI]
                        refine ⟨envPre', bindOutputs envPre' [(addOutId, convOutTy)] [ty], hPreEv, hNewEv, ?_⟩
                        intro v hv
                        have hvNe : (v == g.nextValueId) = false :=
                          beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (nextValueId_gt_allDefinedIds g hv))
                        exact bindOutputs_agree envIdx envPre' [(addOutId, convOutTy)] [ty] v
                          (by simp [envPre', Env.set, hvNe])
                      · cases hevI
                    | [], hevI | _ :: _ :: _, hevI => simp [shapesMatch] at hevI
          · cases h
        · cases h
  · cases h

theorem ruleFuseConvAddBias_preservesWF : ruleFuseConvAddBias.PreservesWF := by
  intro g g' hwf happ
  unfold ruleFuseConvAddBias at happ
  obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatch_some happ
  have hidx' : idx < g.nodes.size := by simpa using hidx
  simp only [Nat.zero_add] at hmatch
  rw [show g.nodes.toList[idx] = g.nodes[idx] from rfl] at hmatch
  split at hmatch
  · rename_i a b outId outTy _ _ _
    cases h1 : convAddBiasCheckSide g idx outTy a b with
    | some g1 => rw [h1] at hmatch; cases hmatch; exact convAddBiasCheckSide_wf hwf hidx' h1
    | none => rw [h1] at hmatch; exact convAddBiasCheckSide_wf hwf hidx' hmatch
  · cases hmatch

theorem ruleFuseConvAddBias_preservesSem {α : Type} (sem : OpSemantics CoreOp α)
    (hlaw : ConvAddBiasFusionLaw sem) : ruleFuseConvAddBias.PreservesSem sem := by
  intro g g' hwf happ
  unfold ruleFuseConvAddBias at happ
  obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatch_some happ
  have hidx' : idx < g.nodes.size := by simpa using hidx
  simp only [Nat.zero_add] at hmatch
  rw [show g.nodes.toList[idx] = g.nodes[idx] from rfl] at hmatch
  split at hmatch
  · rename_i a b outId outTy hOp hIn hOut
    cases h1 : convAddBiasCheckSide g idx outTy a b with
    | some g1 =>
      rw [h1] at hmatch; cases hmatch
      exact convAddBiasCheckSide_sem sem hlaw hwf hidx' hOp (Or.inl hIn) hOut h1
    | none =>
      rw [h1] at hmatch
      exact convAddBiasCheckSide_sem sem hlaw hwf hidx' hOp (Or.inr hIn) hOut hmatch
  · cases hmatch

theorem fuseConvAddBiasCore_wf : WF_fuseConvAddBiasCore := by
  intro g hwf; unfold fuseConvAddBiasCore
  obtain ⟨sem, _, _, hlaw, _⟩ := coreFusionAllLawsInhabited
  have hrules : ∀ r ∈ [ruleFuseConvAddBias], r.PreservesWF ∧ r.PreservesSem sem := by
    rintro r hr; simp only [List.mem_singleton] at hr; subst hr
    exact ⟨ruleFuseConvAddBias_preservesWF, ruleFuseConvAddBias_preservesSem sem hlaw⟩
  exact wellFormed_dce _ ((evalGraph_applyRewrites sem (g.nodes.size + 1) [ruleFuseConvAddBias] hrules).1 g hwf)

theorem fuseConvAddBiasCore_sound : S_fuseConvAddBiasCore := by
  intro α sem hlaw g hwf; unfold fuseConvAddBiasCore
  have hrules : ∀ r ∈ [ruleFuseConvAddBias], r.PreservesWF ∧ r.PreservesSem sem := by
    rintro r hr; simp only [List.mem_singleton] at hr; subst hr
    exact ⟨ruleFuseConvAddBias_preservesWF, ruleFuseConvAddBias_preservesSem sem hlaw⟩
  have hrew := evalGraph_applyRewrites sem (g.nodes.size + 1) [ruleFuseConvAddBias] hrules
  intro env outs hout; exact evalGraph_dce sem _ (hrew.1 g hwf) env outs (hrew.2 g hwf env outs hout)

-- ============================================================================
-- 4. `fuseMatmulCore` & Full `coreFuse` WF Preservation & Soundness
-- ============================================================================

private theorem matmulCheckTransposeSide_elim {g : SSAGraph CoreOp} {idx : Nat}
    {ndName : String} {trA trB isLHS : Bool} {aTy bTy : TensorType} {inpId origInId : ValueId}
    (h : matmulCheckTransposeSide g idx ndName trA trB aTy bTy isLHS inpId = .ok (some origInId)) :
    (if isLHS then trA else trB) = false ∧
    ∃ j, ∃ (_ : j < idx), ∃ (hjSz : j < g.nodes.size), ∃ (perm : Array Nat) (trOutTy : TensorType),
      (g.nodes[j]'hjSz).op = .transpose perm ∧
      (g.nodes[j]'hjSz).inputs.toList = [origInId] ∧
      (g.nodes[j]'hjSz).outputs.toList = [(inpId, trOutTy)] ∧
      isValidMatmulTrPerm aTy.shape bTy.shape perm trA trB = true := by
  unfold matmulCheckTransposeSide at h
  have hAlreadyFalse : (if isLHS then trA else trB) = false := by
    cases hA : (if isLHS then trA else trB) with
    | false => rfl
    | true => simp [hA, Pure.pure, Except.pure] at h
  have hCC : (g.consumerCount inpId != 1) = false := by
    cases hC : (g.consumerCount inpId != 1) with
    | false => rfl
    | true => simp [hAlreadyFalse, hC, Pure.pure, Except.pure] at h
  simp only [hAlreadyFalse, hCC, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at h
  cases hfp : findSoleProducerBefore g.nodes.toList idx inpId with
  | none => simp [hfp, Pure.pure, Except.pure] at h
  | some trNd =>
    simp only [hfp] at h
    obtain ⟨j, hjLt, hjLen, midTy, hgetJ, hJOut0⟩ := findSoleProducerBefore_some hfp
    have hjSz : j < g.nodes.size := by simpa using hjLen
    have hgetJ' : g.nodes[j]'hjSz = trNd := hgetJ
    cases hJOp : trNd.op with
    | transpose perm =>
      cases hJIn : trNd.inputs.toList with
      | cons origId' restIn =>
        cases restIn with
        | nil =>
          rw [hJOp, hJIn, hJOut0] at h
          dsimp only at h
          split at h
          · rename_i hValid
            simp only [Pure.pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
            subst h
            exact ⟨hAlreadyFalse, j, hjLt, hjSz, perm, midTy,
              hgetJ'.symm ▸ hJOp, hgetJ'.symm ▸ hJIn, hgetJ'.symm ▸ hJOut0, hValid⟩
          · cases h4 : (aTy.shape.size == 4 && bTy.shape.size == 4 &&
                (decide (aTy.shape[2]! > 1) || decide (bTy.shape[2]! > 1)) && perm == #[0, 3, 2, 1]) with
            | false => simp [h4, Pure.pure, Except.pure] at h
            | true =>
              simp only [h4, ↓reduceIte] at h
              cases isLHS <;> (
                simp only [↓reduceIte, Bool.false_eq_true] at h
                split at h
                · change Except.error _ = _ at h; cases h
                · simp [Pure.pure, Except.pure] at h)
        | cons _ _ => rw [hJOp, hJIn, hJOut0] at h; simp [Pure.pure, Except.pure] at h
      | nil => rw [hJOp, hJIn, hJOut0] at h; simp [Pure.pure, Except.pure] at h
    | _ => rw [hJOp] at h; simp [Pure.pure, Except.pure] at h

private theorem fuseMatmulTransposeStep_wf {g g' : SSAGraph CoreOp} (hwf : WellFormed g)
    (h : fuseMatmulTransposeStep g = .ok (some g')) : WellFormed g' := by
  unfold fuseMatmulTransposeStep at h
  obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatchExcept_some h
  have hidx' : idx < g.nodes.size := by simpa using hidx
  simp only [Nat.zero_add] at hmatch
  rw [show g.nodes.toList[idx] = g.nodes[idx] from rfl] at hmatch
  split at hmatch
  · rename_i trA trB scaleBits aId bId outId outTy hIOp hIIn hIOut
    split at hmatch
    · rename_i aTy bTy haTy hbTy
      obtain ⟨optA, hchkA, hrestA⟩ := except_bind_ok_f hmatch
      cases optA with
      | some newA =>
        cases hrestA
        obtain ⟨_, j, hjLt, hjSz, _, _, _, hJIn, _, _⟩ := matmulCheckTransposeSide_elim hchkA
        apply wellFormed_dce
        apply rewriteNodeInPlace_preservesWF hwf hidx' (.matmul true trB scaleBits) #[newA, bId]
        intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact allDefinedIdsBefore_mono_f (Nat.le_of_lt hjLt)
            (hwf.defBeforeUse j hjSz v (by rw [hJIn]; exact List.mem_cons_self ..))
        · exact hwf.defBeforeUse idx hidx' v (by rw [hIIn]; simp)
      | none =>
        obtain ⟨optB, hchkB, hrestB⟩ := except_bind_ok_f hrestA
        cases optB with
        | none => cases hrestB
        | some newB =>
          cases hrestB
          obtain ⟨_, j, hjLt, hjSz, _, _, _, hJIn, _, _⟩ := matmulCheckTransposeSide_elim hchkB
          apply wellFormed_dce
          apply rewriteNodeInPlace_preservesWF hwf hidx' (.matmul trA true scaleBits) #[aId, newB]
          intro v hv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · exact hwf.defBeforeUse idx hidx' v (by rw [hIIn]; simp)
          · exact allDefinedIdsBefore_mono_f (Nat.le_of_lt hjLt)
              (hwf.defBeforeUse j hjSz v (by rw [hJIn]; exact List.mem_cons_self ..))
    · cases hmatch
  · cases hmatch

private theorem fuseMatmulTransposeStep_sem {α : Type} (sem : OpSemantics CoreOp α)
    (hlaw : MatmulTransposeFusionLaw sem)
    {g g' : SSAGraph CoreOp} (hwf : WellFormed g)
    (h : fuseMatmulTransposeStep g = .ok (some g')) : SemRefines sem g g' := by
  unfold fuseMatmulTransposeStep at h
  obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatchExcept_some h
  have hidx' : idx < g.nodes.size := by simpa using hidx
  simp only [Nat.zero_add] at hmatch
  rw [show g.nodes.toList[idx] = g.nodes[idx] from rfl] at hmatch
  split at hmatch
  · rename_i trA trB scaleBits aId bId outId outTy hIOp hIIn hIOut
    split at hmatch
    · rename_i aTy bTy haTy hbTy
      obtain ⟨optA, hchkA, hrestA⟩ := except_bind_ok_f hmatch
      cases optA with
      | some newA =>
        cases hrestA
        obtain ⟨hTrAF, j, hjLt, hjSz, perm, trOutTy, hJOp, hJIn, hJOut, hValid⟩ :=
          matmulCheckTransposeSide_elim hchkA
        subst hTrAF
        have hTrTyEq : trOutTy = aTy := valueType_eq_of_soleProducer hwf hjSz hJOut haTy
        subst hTrTyEq
        have hwfR : WellFormed (rewriteNodeInPlace g idx (.matmul true trB scaleBits) #[newA, bId]) := by
          apply rewriteNodeInPlace_preservesWF hwf hidx' (.matmul true trB scaleBits) #[newA, bId]
          intro v hv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · exact allDefinedIdsBefore_mono_f (Nat.le_of_lt hjLt)
              (hwf.defBeforeUse j hjSz v (by rw [hJIn]; exact List.mem_cons_self ..))
          · exact hwf.defBeforeUse idx hidx' v (by rw [hIIn]; simp)
        have hsemR : SemRefines sem g (rewriteNodeInPlace g idx (.matmul true trB scaleBits) #[newA, bId]) := by
          apply rewriteNodeInPlace_preservesSem sem hidx' (.matmul true trB scaleBits) #[newA, bId]
          intro env envIdx envAfter hInMatch hevPre hevI
          obtain ⟨trIns, aT, hluJ, hEnvA, hopJ⟩ :=
            evalNodes_take_node_at_j sem hwf hjLt hidx' hJOut hevPre
          rw [hJIn] at hluJ; rw [hJOp] at hopJ
          cases hEnvOrig : envIdx newA with
          | none => simp [lookupAll, hEnvOrig] at hluJ
          | some origA =>
            simp only [lookupAll, hEnvOrig, Option.some.injEq] at hluJ; subst hluJ
            unfold evalNode at hevI ⊢
            rw [hIOp, hIIn, hIOut] at hevI
            rw [hIOut]
            simp only [lookupAll, hEnvA, List.map_cons, List.map_nil] at hevI
            cases hEnvB : envIdx bId with
            | none => simp [hEnvB] at hevI
            | some bVal =>
              simp only [hEnvB] at hevI
              cases hopI : sem.evalOp (.matmul false trB scaleBits) [aT, bVal] [outTy] with
              | none => simp [hopI] at hevI
              | some outI =>
                simp only [hopI] at hevI
                match outI, hevI with
                | [y], hevI =>
                  split at hevI
                  · rename_i hsmI; simp only [Option.some.injEq] at hevI; subst hevI
                    have haDef : aId ∈ g.allDefinedIdsBefore idx :=
                      hwf.defBeforeUse idx hidx' aId (by rw [hIIn]; simp)
                    have hbDef : bId ∈ g.allDefinedIdsBefore idx :=
                      hwf.defBeforeUse idx hidx' bId (by rw [hIIn]; simp)
                    have haTSh : aT.shape = trOutTy.shape.toList :=
                      evalNodes_take_typed sem hwf (Nat.le_of_lt hidx') hInMatch hevPre haDef haTy hEnvA
                    have hbValSh : bVal.shape = bTy.shape.toList :=
                      evalNodes_take_typed sem hwf (Nat.le_of_lt hidx') hInMatch hevPre hbDef hbTy hEnvB
                    have hfused := hlaw.1 trB scaleBits perm trOutTy bTy outTy origA aT bVal y
                      haTSh hbValSh hValid hopJ hopI
                    simp only [lookupAll, hEnvOrig, hEnvB, List.map_cons, List.map_nil, hfused, hsmI, ↓reduceIte]
                  · cases hevI
                | [], hevI | _ :: _ :: _, hevI => simp [shapesMatch] at hevI
        intro env outs hout
        exact evalGraph_dce sem _ hwfR env outs (hsemR env outs hout)
      | none =>
        obtain ⟨optB, hchkB, hrestB⟩ := except_bind_ok_f hrestA
        cases optB with
        | none => cases hrestB
        | some newB =>
          cases hrestB
          obtain ⟨hTrBF, j, hjLt, hjSz, perm, trOutTy, hJOp, hJIn, hJOut, hValid⟩ :=
            matmulCheckTransposeSide_elim hchkB
          subst hTrBF
          have hTrTyEq : trOutTy = bTy := valueType_eq_of_soleProducer hwf hjSz hJOut hbTy
          subst hTrTyEq
          have hwfR : WellFormed (rewriteNodeInPlace g idx (.matmul trA true scaleBits) #[aId, newB]) := by
            apply rewriteNodeInPlace_preservesWF hwf hidx' (.matmul trA true scaleBits) #[aId, newB]
            intro v hv
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl
            · exact hwf.defBeforeUse idx hidx' v (by rw [hIIn]; simp)
            · exact allDefinedIdsBefore_mono_f (Nat.le_of_lt hjLt)
                (hwf.defBeforeUse j hjSz v (by rw [hJIn]; exact List.mem_cons_self ..))
          have hsemR : SemRefines sem g (rewriteNodeInPlace g idx (.matmul trA true scaleBits) #[aId, newB]) := by
            apply rewriteNodeInPlace_preservesSem sem hidx' (.matmul trA true scaleBits) #[aId, newB]
            intro env envIdx envAfter hInMatch hevPre hevI
            obtain ⟨trIns, bT, hluJ, hEnvB, hopJ⟩ :=
              evalNodes_take_node_at_j sem hwf hjLt hidx' hJOut hevPre
            rw [hJIn] at hluJ; rw [hJOp] at hopJ
            cases hEnvOrig : envIdx newB with
            | none => simp [lookupAll, hEnvOrig] at hluJ
            | some origB =>
              simp only [lookupAll, hEnvOrig, Option.some.injEq] at hluJ; subst hluJ
              unfold evalNode at hevI ⊢
              rw [hIOp, hIIn, hIOut] at hevI
              rw [hIOut]
              simp only [lookupAll, hEnvB, List.map_cons, List.map_nil] at hevI
              cases hEnvA : envIdx aId with
              | none => simp [hEnvA] at hevI
              | some aVal =>
                simp only [hEnvA] at hevI
                cases hopI : sem.evalOp (.matmul trA false scaleBits) [aVal, bT] [outTy] with
                | none => simp [hopI] at hevI
                | some outI =>
                  simp only [hopI] at hevI
                  match outI, hevI with
                  | [y], hevI =>
                    split at hevI
                    · rename_i hsmI; simp only [Option.some.injEq] at hevI; subst hevI
                      have haDef : aId ∈ g.allDefinedIdsBefore idx :=
                        hwf.defBeforeUse idx hidx' aId (by rw [hIIn]; simp)
                      have hbDef : bId ∈ g.allDefinedIdsBefore idx :=
                        hwf.defBeforeUse idx hidx' bId (by rw [hIIn]; simp)
                      have haValSh : aVal.shape = aTy.shape.toList :=
                        evalNodes_take_typed sem hwf (Nat.le_of_lt hidx') hInMatch hevPre haDef haTy hEnvA
                      have hbTSh : bT.shape = trOutTy.shape.toList :=
                        evalNodes_take_typed sem hwf (Nat.le_of_lt hidx') hInMatch hevPre hbDef hbTy hEnvB
                      have hfused := hlaw.2 trA scaleBits perm aTy trOutTy outTy aVal origB bT y
                        haValSh hbTSh hValid hopJ hopI
                      simp only [lookupAll, hEnvA, hEnvOrig, List.map_cons, List.map_nil, hfused, hsmI, ↓reduceIte]
                    · cases hevI
                  | [], hevI | _ :: _ :: _, hevI => simp [shapesMatch] at hevI
          intro env outs hout
          exact evalGraph_dce sem _ hwfR env outs (hsemR env outs hout)
    · cases hmatch
  · cases hmatch

private theorem fuseMatmulTransposeLoop_wf (fuel : Nat) (g g' : SSAGraph CoreOp) (acc cnt : Nat)
    (hwf : WellFormed g) (h : fuseMatmulTransposeLoop fuel g acc = .ok (g', cnt)) :
    WellFormed g' := by
  induction fuel generalizing g acc with
  | zero => cases h; exact hwf
  | succ f ih =>
    unfold fuseMatmulTransposeLoop at h
    obtain ⟨opt, hstep, hrest⟩ := except_bind_ok_f h
    cases opt with
    | none => cases hrest; exact hwf
    | some g1 => exact ih g1 (acc + 1) (fuseMatmulTransposeStep_wf hwf hstep) hrest

private theorem fuseMatmulTransposeLoop_sem {α : Type} (sem : OpSemantics CoreOp α)
    (hlaw : MatmulTransposeFusionLaw sem)
    (fuel : Nat) (g g' : SSAGraph CoreOp) (acc cnt : Nat)
    (hwf : WellFormed g) (h : fuseMatmulTransposeLoop fuel g acc = .ok (g', cnt)) :
    SemRefines sem g g' := by
  induction fuel generalizing g acc with
  | zero => cases h; intro env outs hout; exact hout
  | succ f ih =>
    unfold fuseMatmulTransposeLoop at h
    obtain ⟨opt, hstep, hrest⟩ := except_bind_ok_f h
    cases opt with
    | none => cases hrest; intro env outs hout; exact hout
    | some g1 =>
      have hwf1 := fuseMatmulTransposeStep_wf hwf hstep
      have hsem1 := fuseMatmulTransposeStep_sem sem hlaw hwf hstep
      have hsem2 := ih g1 (acc + 1) hwf1 hrest
      intro env outs hout; exact hsem2 env outs (hsem1 env outs hout)

theorem fuseMatmulTransposeLoop_sound : S_fuseMatmulTransposeLoop :=
  fun sem hlaw fuel g g' acc cnt hwf h => fuseMatmulTransposeLoop_sem sem hlaw fuel g g' acc cnt hwf h

private theorem matmulScaleMulCheckSide_wf {g : SSAGraph CoreOp} (hwf : WellFormed g)
    {idx : Nat} (hidx : idx < g.nodes.size)
    {scName : String} {scOutTy : TensorType} {mmId cId : ValueId} {g' : SSAGraph CoreOp}
    (h : matmulScaleMulCheckSide g idx scName scOutTy mmId cId = .ok (some g')) :
    WellFormed g' := by
  unfold matmulScaleMulCheckSide at h
  split at h
  · cases hfp1 : findSoleProducerBefore g.nodes.toList idx mmId with
    | none => simp [hfp1] at h; cases h
    | some mmNd =>
      cases hfp2 : findSoleProducerBefore g.nodes.toList idx cId with
      | none => simp [hfp1, hfp2] at h; cases h
      | some cNd =>
        simp only [hfp1, hfp2] at h
        obtain ⟨j1, hj1Lt, hj1Len, _, hgetJ1, _⟩ := findSoleProducerBefore_some hfp1
        have hj1Sz : j1 < g.nodes.size := by simpa using hj1Len
        have hgetJ1' : g.nodes[j1]'hj1Sz = mmNd := hgetJ1
        split at h
        · rename_i trA trB oldBits aId bId _ _ _ _ _ _ hJ1In _ _ _ _
          split at h
          · split at h
            · split at h
              · obtain ⟨opt, _, hrest⟩ := except_bind_ok_f h
                cases opt with
                | none => cases hrest
                | some newBits =>
                  cases hrest
                  apply wellFormed_dce
                  apply rewriteNodeInPlace_preservesWF hwf hidx (.matmul trA trB newBits) #[aId, bId] (some mmNd.name)
                  intro v hv
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl
                  · exact allDefinedIdsBefore_mono_f (Nat.le_of_lt hj1Lt)
                      (hwf.defBeforeUse j1 hj1Sz v (by rw [hgetJ1', hJ1In]; simp))
                  · exact allDefinedIdsBefore_mono_f (Nat.le_of_lt hj1Lt)
                      (hwf.defBeforeUse j1 hj1Sz v (by rw [hgetJ1', hJ1In]; simp))
              · cases h
            · cases h
          · cases h
        · cases h
  · cases h

private theorem matmulScaleMulCheckSide_sem {α : Type} (sem : OpSemantics CoreOp α)
    (hlaw : MatmulScaleFusionLaw sem)
    {g : SSAGraph CoreOp} (hwf : WellFormed g) (hExact : GraphStepExactMatmulScale g)
    {idx : Nat} (hidx : idx < g.nodes.size)
    {mmId cId outId : ValueId} {scOutTy : TensorType} {g' : SSAGraph CoreOp}
    (hOp : g.nodes[idx].op = .elemBinary .mul)
    (hIn : g.nodes[idx].inputs.toList = [mmId, cId] ∨ g.nodes[idx].inputs.toList = [cId, mmId])
    (hOut : g.nodes[idx].outputs.toList = [(outId, scOutTy)])
    (h : matmulScaleMulCheckSide g idx g.nodes[idx].name scOutTy mmId cId = .ok (some g')) :
    SemRefines sem g g' := by
  unfold matmulScaleMulCheckSide at h
  split at h
  · cases hfp1 : findSoleProducerBefore g.nodes.toList idx mmId with
    | none => simp [hfp1] at h; cases h
    | some mmNd =>
      cases hfp2 : findSoleProducerBefore g.nodes.toList idx cId with
      | none => simp [hfp1, hfp2] at h; cases h
      | some cNd =>
        simp only [hfp1, hfp2] at h
        obtain ⟨j1, hj1Lt, hj1Len, midTy1, hgetJ1, hJ1Out0⟩ := findSoleProducerBefore_some hfp1
        obtain ⟨j2, hj2Lt, hj2Len, midTy2, hgetJ2, hJ2Out0⟩ := findSoleProducerBefore_some hfp2
        have hj1Sz : j1 < g.nodes.size := by simpa using hj1Len
        have hj2Sz : j2 < g.nodes.size := by simpa using hj2Len
        have hgetJ1' : g.nodes[j1]'hj1Sz = mmNd := hgetJ1
        have hgetJ2' : g.nodes[j2]'hj2Sz = cNd := hgetJ2
        split at h
        · rename_i trA trB oldBits aId bId mmOutIdJ mmOutTy cPay cOutIdJ cTy hJ1Op hJ1In hJ1Out1 hJ2Op hJ2In hJ2Out1
          split at h
          · rename_i hNum1
            cases hF64 : cPay.toFloat64? with
            | none => simp [hF64] at h; cases h
            | some vs =>
              simp only [hF64] at h
              split at h
              · rename_i hcond
                simp only [Bool.and_eq_true] at hcond
                have hTyEq : mmOutTy = scOutTy := tensorType_eq_of_beq_f hcond.1
                have hVs1 : vs.size = 1 := beq_iff_eq.mp hcond.2
                have hNum1' : cTy.numElems = 1 := beq_iff_eq.mp hNum1
                have hMid1Eq : midTy1 = mmOutTy := by
                  rw [hJ1Out0] at hJ1Out1; exact congrArg Prod.snd (List.cons.inj hJ1Out1).1
                have hMid2Eq : midTy2 = cTy := by
                  rw [hJ2Out0] at hJ2Out1; exact congrArg Prod.snd (List.cons.inj hJ2Out1).1
                subst hTyEq
                obtain ⟨opt, hSc, hrest⟩ := except_bind_ok_f h
                cases opt with
                | none => cases hrest
                | some newBits =>
                  cases hrest
                  obtain ⟨qSc, hqSc, qOld, qNew, hqOld, hqNew, hqEq⟩ :=
                    (hExact idx hidx).2.2.2 mmId cId outId mmOutTy mmNd cNd trA trB oldBits newBits
                      aId bId mmOutIdJ cOutIdJ mmOutTy cTy cPay vs hOp hIn hOut hfp1 hfp2
                      hJ1Op hJ1In hJ1Out1 hJ2Op hJ2In hJ2Out1 hF64 hVs1 hSc
                  have hwfR : WellFormed (rewriteNodeInPlace g idx (.matmul trA trB newBits) #[aId, bId] (some mmNd.name)) := by
                    apply rewriteNodeInPlace_preservesWF hwf hidx (.matmul trA trB newBits) #[aId, bId] (some mmNd.name)
                    intro v hv
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl
                    · exact allDefinedIdsBefore_mono_f (Nat.le_of_lt hj1Lt)
                        (hwf.defBeforeUse j1 hj1Sz v (by rw [hgetJ1', hJ1In]; simp))
                    · exact allDefinedIdsBefore_mono_f (Nat.le_of_lt hj1Lt)
                        (hwf.defBeforeUse j1 hj1Sz v (by rw [hgetJ1', hJ1In]; simp))
                  have hsemR : SemRefines sem g (rewriteNodeInPlace g idx (.matmul trA trB newBits) #[aId, bId] (some mmNd.name)) := by
                    apply rewriteNodeInPlace_preservesSem sem hidx (.matmul trA trB newBits) #[aId, bId] (some mmNd.name)
                    intro env envIdx envAfter _ hevPre hevI
                    obtain ⟨mmIns, tm, hlu1, hEnvM, hop1⟩ :=
                      evalNodes_take_node_at_j sem hwf hj1Lt hidx (hgetJ1'.symm ▸ hJ1Out0) hevPre
                    obtain ⟨cIns, tc, hlu2, hEnvC, hop2⟩ :=
                      evalNodes_take_node_at_j sem hwf hj2Lt hidx (hgetJ2'.symm ▸ hJ2Out0) hevPre
                    rw [hgetJ1', hJ1In] at hlu1; rw [hgetJ1', hJ1Op, hMid1Eq] at hop1
                    rw [hgetJ2', hJ2In] at hlu2; rw [hgetJ2', hJ2Op, hMid2Eq] at hop2
                    simp only [lookupAll, Option.some.injEq] at hlu2; subst hlu2
                    cases hEnvA : envIdx aId with
                    | none => simp [lookupAll, hEnvA] at hlu1
                    | some ta =>
                      cases hEnvB : envIdx bId with
                      | none => simp [lookupAll, hEnvA, hEnvB] at hlu1
                      | some tb =>
                        simp only [lookupAll, hEnvA, hEnvB, Option.some.injEq] at hlu1; subst hlu1
                        unfold evalNode at hevI ⊢
                        rw [hOp, hOut] at hevI; rw [hOut]
                        simp only [List.map_cons, List.map_nil] at hevI ⊢
                        have hmulIn : ∃ mulIns, lookupAll envIdx g.nodes[idx].inputs.toList = some mulIns ∧
                            (mulIns = [tm, tc] ∨ mulIns = [tc, tm]) := by
                          rcases hIn with hIn1 | hIn2
                          · exact ⟨[tm, tc], by simp [hIn1, lookupAll, hEnvM, hEnvC], Or.inl rfl⟩
                          · exact ⟨[tc, tm], by simp [hIn2, lookupAll, hEnvM, hEnvC], Or.inr rfl⟩
                        obtain ⟨mulIns, hluI, hmulIns⟩ := hmulIn
                        rw [hluI] at hevI
                        cases hopI : sem.evalOp (.elemBinary .mul) mulIns [mmOutTy] with
                        | none => simp [hopI] at hevI
                        | some outI =>
                          simp only [hopI] at hevI
                          match outI, hevI with
                          | [ty], hevI =>
                            split at hevI
                            · rename_i hsmI; simp only [Option.some.injEq] at hevI; subst hevI
                              have hmulOp : sem.evalOp (.elemBinary .mul) [tm, tc] [mmOutTy] = some [ty] ∨
                                  sem.evalOp (.elemBinary .mul) [tc, tm] [mmOutTy] = some [ty] := by
                                rcases hmulIns with rfl | rfl <;> simp [hopI]
                              have hfused := hlaw.2.2.2 trA trB oldBits newBits qOld qSc qNew
                                cPay vs cTy mmOutTy ta tb tm tc ty hNum1' hF64 hVs1 hqOld hqSc hqNew hqEq hop2 hop1 hmulOp
                              simp only [lookupAll, hEnvA, hEnvB, hfused, hsmI, ↓reduceIte]
                            · cases hevI
                          | [], hevI | _ :: _ :: _, hevI => simp [shapesMatch] at hevI
                  intro env outs hout
                  exact evalGraph_dce sem _ hwfR env outs (hsemR env outs hout)
              · cases h
          · cases h
        · cases h
  · cases h

private theorem fuseMatmulScaleStep_wf {g g' : SSAGraph CoreOp} (hwf : WellFormed g)
    (h : fuseMatmulScaleStep g = .ok (some g')) : WellFormed g' := by
  unfold fuseMatmulScaleStep at h
  obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatchExcept_some h
  have hidx' : idx < g.nodes.size := by simpa using hidx
  simp only [Nat.zero_add] at hmatch
  rw [show g.nodes.toList[idx] = g.nodes[idx] from rfl] at hmatch
  split at hmatch
  · -- scalarMul
    rename_i scBits mmId _ scOutTy _ _ _
    split at hmatch
    · cases hfp : findSoleProducerBefore g.nodes.toList idx mmId with
      | none => simp [hfp] at hmatch; cases hmatch
      | some mmNd =>
        simp only [hfp] at hmatch
        obtain ⟨j, hjLt, hjLen, _, hgetJ, _⟩ := findSoleProducerBefore_some hfp
        have hjSz : j < g.nodes.size := by simpa using hjLen
        have hgetJ' : g.nodes[j]'hjSz = mmNd := hgetJ
        split at hmatch
        · rename_i trA trB oldBits aId bId _ _ _ hJIn _
          split at hmatch
          · obtain ⟨opt, _, hrest⟩ := except_bind_ok_f hmatch
            cases opt with
            | none => cases hrest
            | some newBits =>
              cases hrest
              apply wellFormed_dce
              apply rewriteNodeInPlace_preservesWF hwf hidx' (.matmul trA trB newBits) #[aId, bId] (some mmNd.name)
              intro v hv
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl
              · exact allDefinedIdsBefore_mono_f (Nat.le_of_lt hjLt)
                  (hwf.defBeforeUse j hjSz v (by rw [hgetJ', hJIn]; simp))
              · exact allDefinedIdsBefore_mono_f (Nat.le_of_lt hjLt)
                  (hwf.defBeforeUse j hjSz v (by rw [hgetJ', hJIn]; simp))
          · cases hmatch
        · cases hmatch
    · cases hmatch
  · -- scalarDiv
    rename_i scBits mmId _ scOutTy _ _ _
    split at hmatch
    · cases hfp : findSoleProducerBefore g.nodes.toList idx mmId with
      | none => simp [hfp] at hmatch; cases hmatch
      | some mmNd =>
        simp only [hfp] at hmatch
        obtain ⟨j, hjLt, hjLen, _, hgetJ, _⟩ := findSoleProducerBefore_some hfp
        have hjSz : j < g.nodes.size := by simpa using hjLen
        have hgetJ' : g.nodes[j]'hjSz = mmNd := hgetJ
        split at hmatch
        · rename_i trA trB oldBits aId bId _ _ _ hJIn _
          split at hmatch
          · obtain ⟨opt, _, hrest⟩ := except_bind_ok_f hmatch
            cases opt with
            | none => cases hrest
            | some newBits =>
              cases hrest
              apply wellFormed_dce
              apply rewriteNodeInPlace_preservesWF hwf hidx' (.matmul trA trB newBits) #[aId, bId] (some mmNd.name)
              intro v hv
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl
              · exact allDefinedIdsBefore_mono_f (Nat.le_of_lt hjLt)
                  (hwf.defBeforeUse j hjSz v (by rw [hgetJ', hJIn]; simp))
              · exact allDefinedIdsBefore_mono_f (Nat.le_of_lt hjLt)
                  (hwf.defBeforeUse j hjSz v (by rw [hgetJ', hJIn]; simp))
          · cases hmatch
        · cases hmatch
    · cases hmatch
  · -- elemBinary .div
    rename_i mmId cId _ scOutTy _ _ _
    split at hmatch
    · cases hfp1 : findSoleProducerBefore g.nodes.toList idx mmId with
      | none => simp [hfp1] at hmatch; cases hmatch
      | some mmNd =>
        cases hfp2 : findSoleProducerBefore g.nodes.toList idx cId with
        | none => simp [hfp1, hfp2] at hmatch; cases hmatch
        | some cNd =>
          simp only [hfp1, hfp2] at hmatch
          obtain ⟨j1, hj1Lt, hj1Len, _, hgetJ1, _⟩ := findSoleProducerBefore_some hfp1
          have hj1Sz : j1 < g.nodes.size := by simpa using hj1Len
          have hgetJ1' : g.nodes[j1]'hj1Sz = mmNd := hgetJ1
          split at hmatch
          · rename_i trA trB oldBits aId bId _ _ _ _ _ _ hJ1In _ _ _ _
            split at hmatch
            · split at hmatch
              · split at hmatch
                · obtain ⟨opt, _, hrest⟩ := except_bind_ok_f hmatch
                  cases opt with
                  | none => cases hrest
                  | some newBits =>
                    cases hrest
                    apply wellFormed_dce
                    apply rewriteNodeInPlace_preservesWF hwf hidx' (.matmul trA trB newBits) #[aId, bId] (some mmNd.name)
                    intro v hv
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
                    rcases hv with rfl | rfl
                    · exact allDefinedIdsBefore_mono_f (Nat.le_of_lt hj1Lt)
                        (hwf.defBeforeUse j1 hj1Sz v (by rw [hgetJ1', hJ1In]; simp))
                    · exact allDefinedIdsBefore_mono_f (Nat.le_of_lt hj1Lt)
                        (hwf.defBeforeUse j1 hj1Sz v (by rw [hgetJ1', hJ1In]; simp))
                · cases hmatch
              · cases hmatch
            · cases hmatch
          · cases hmatch
    · cases hmatch
  · -- elemBinary .mul
    rename_i aId bId _ scOutTy _ _ _
    obtain ⟨opt, hchk1, hrest⟩ := except_bind_ok_f hmatch
    cases opt with
    | some g1 => cases hrest; exact matmulScaleMulCheckSide_wf hwf hidx' hchk1
    | none => exact matmulScaleMulCheckSide_wf hwf hidx' hrest
  · cases hmatch

private theorem fuseMatmulScaleStep_sem {α : Type} (sem : OpSemantics CoreOp α)
    (hlaw : MatmulScaleFusionLaw sem)
    {g g' : SSAGraph CoreOp} (hwf : WellFormed g) (hExact : GraphStepExactMatmulScale g)
    (h : fuseMatmulScaleStep g = .ok (some g')) : SemRefines sem g g' := by
  unfold fuseMatmulScaleStep at h
  obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatchExcept_some h
  have hidx' : idx < g.nodes.size := by simpa using hidx
  simp only [Nat.zero_add] at hmatch
  rw [show g.nodes.toList[idx] = g.nodes[idx] from rfl] at hmatch
  split at hmatch
  · -- scalarMul
    rename_i scBits mmId outId scOutTy hIOp hIIn hIOut
    split at hmatch
    · cases hfp : findSoleProducerBefore g.nodes.toList idx mmId with
      | none => simp [hfp] at hmatch; cases hmatch
      | some mmNd =>
        simp only [hfp] at hmatch
        obtain ⟨j, hjLt, hjLen, midTy, hgetJ, hJOut0⟩ := findSoleProducerBefore_some hfp
        have hjSz : j < g.nodes.size := by simpa using hjLen
        have hgetJ' : g.nodes[j]'hjSz = mmNd := hgetJ
        split at hmatch
        · rename_i trA trB oldBits aId bId mmOutIdJ mmOutTy hJOp hJIn hJOut1
          split at hmatch
          · rename_i hTyBeq
            have hTyEq : mmOutTy = scOutTy := tensorType_eq_of_beq_f hTyBeq
            have hMidEq : midTy = mmOutTy := by
              rw [hJOut0] at hJOut1; exact congrArg Prod.snd (List.cons.inj hJOut1).1
            subst hTyEq
            obtain ⟨opt, hSc, hrest⟩ := except_bind_ok_f hmatch
            cases opt with
            | none => cases hrest
            | some newBits =>
              cases hrest
              obtain ⟨qSc, hqSc, qOld, qNew, hqOld, hqNew, hqEq⟩ :=
                (hExact idx hidx').1 scBits mmId outId mmOutTy mmNd trA trB oldBits newBits
                  aId bId mmOutIdJ mmOutTy hIOp hIIn hIOut hfp hJOp hJIn hJOut1 hSc
              have hwfR : WellFormed (rewriteNodeInPlace g idx (.matmul trA trB newBits) #[aId, bId] (some mmNd.name)) := by
                apply rewriteNodeInPlace_preservesWF hwf hidx' (.matmul trA trB newBits) #[aId, bId] (some mmNd.name)
                intro v hv
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl
                · exact allDefinedIdsBefore_mono_f (Nat.le_of_lt hjLt)
                    (hwf.defBeforeUse j hjSz v (by rw [hgetJ', hJIn]; simp))
                · exact allDefinedIdsBefore_mono_f (Nat.le_of_lt hjLt)
                    (hwf.defBeforeUse j hjSz v (by rw [hgetJ', hJIn]; simp))
              have hsemR : SemRefines sem g (rewriteNodeInPlace g idx (.matmul trA trB newBits) #[aId, bId] (some mmNd.name)) := by
                apply rewriteNodeInPlace_preservesSem sem hidx' (.matmul trA trB newBits) #[aId, bId] (some mmNd.name)
                intro env envIdx envAfter _ hevPre hevI
                obtain ⟨mmIns, tm, hluJ, hEnvM, hopJ⟩ :=
                  evalNodes_take_node_at_j sem hwf hjLt hidx' (hgetJ'.symm ▸ hJOut0) hevPre
                rw [hgetJ', hJIn] at hluJ; rw [hgetJ', hJOp, hMidEq] at hopJ
                cases hEnvA : envIdx aId with
                | none => simp [lookupAll, hEnvA] at hluJ
                | some ta =>
                  cases hEnvB : envIdx bId with
                  | none => simp [lookupAll, hEnvA, hEnvB] at hluJ
                  | some tb =>
                    simp only [lookupAll, hEnvA, hEnvB, Option.some.injEq] at hluJ; subst hluJ
                    unfold evalNode at hevI ⊢
                    rw [hIOp, hIIn, hIOut] at hevI; rw [hIOut]
                    simp only [lookupAll, hEnvM, List.map_cons, List.map_nil] at hevI ⊢
                    cases hopI : sem.evalOp (.elemUnary (.scalarMul scBits)) [tm] [mmOutTy] with
                    | none => simp [hopI] at hevI
                    | some outI =>
                      simp only [hopI] at hevI
                      match outI, hevI with
                      | [ty], hevI =>
                        split at hevI
                        · rename_i hsmI; simp only [Option.some.injEq] at hevI; subst hevI
                          have hfused := hlaw.1 trA trB oldBits scBits newBits qOld qSc qNew
                            ta tb tm ty mmOutTy hqOld hqSc hqNew hqEq hopJ hopI
                          simp only [hEnvA, hEnvB, hfused, hsmI, ↓reduceIte]
                        · cases hevI
                      | [], hevI | _ :: _ :: _, hevI => simp [shapesMatch] at hevI
              intro env outs hout
              exact evalGraph_dce sem _ hwfR env outs (hsemR env outs hout)
          · cases hmatch
        · cases hmatch
    · cases hmatch
  · -- scalarDiv
    rename_i scBits mmId outId scOutTy hIOp hIIn hIOut
    split at hmatch
    · cases hfp : findSoleProducerBefore g.nodes.toList idx mmId with
      | none => simp [hfp] at hmatch; cases hmatch
      | some mmNd =>
        simp only [hfp] at hmatch
        obtain ⟨j, hjLt, hjLen, midTy, hgetJ, hJOut0⟩ := findSoleProducerBefore_some hfp
        have hjSz : j < g.nodes.size := by simpa using hjLen
        have hgetJ' : g.nodes[j]'hjSz = mmNd := hgetJ
        split at hmatch
        · rename_i trA trB oldBits aId bId mmOutIdJ mmOutTy hJOp hJIn hJOut1
          split at hmatch
          · rename_i hTyBeq
            have hTyEq : mmOutTy = scOutTy := tensorType_eq_of_beq_f hTyBeq
            have hMidEq : midTy = mmOutTy := by
              rw [hJOut0] at hJOut1; exact congrArg Prod.snd (List.cons.inj hJOut1).1
            subst hTyEq
            obtain ⟨opt, hSc, hrest⟩ := except_bind_ok_f hmatch
            cases opt with
            | none => cases hrest
            | some newBits =>
              cases hrest
              obtain ⟨qSc, hqSc, qOld, qNew, hqOld, hqNew, hqNe, hqEq⟩ :=
                (hExact idx hidx').2.1 scBits mmId outId mmOutTy mmNd trA trB oldBits newBits
                  aId bId mmOutIdJ mmOutTy hIOp hIIn hIOut hfp hJOp hJIn hJOut1 hSc
              have hwfR : WellFormed (rewriteNodeInPlace g idx (.matmul trA trB newBits) #[aId, bId] (some mmNd.name)) := by
                apply rewriteNodeInPlace_preservesWF hwf hidx' (.matmul trA trB newBits) #[aId, bId] (some mmNd.name)
                intro v hv
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl
                · exact allDefinedIdsBefore_mono_f (Nat.le_of_lt hjLt)
                    (hwf.defBeforeUse j hjSz v (by rw [hgetJ', hJIn]; simp))
                · exact allDefinedIdsBefore_mono_f (Nat.le_of_lt hjLt)
                    (hwf.defBeforeUse j hjSz v (by rw [hgetJ', hJIn]; simp))
              have hsemR : SemRefines sem g (rewriteNodeInPlace g idx (.matmul trA trB newBits) #[aId, bId] (some mmNd.name)) := by
                apply rewriteNodeInPlace_preservesSem sem hidx' (.matmul trA trB newBits) #[aId, bId] (some mmNd.name)
                intro env envIdx envAfter _ hevPre hevI
                obtain ⟨mmIns, tm, hluJ, hEnvM, hopJ⟩ :=
                  evalNodes_take_node_at_j sem hwf hjLt hidx' (hgetJ'.symm ▸ hJOut0) hevPre
                rw [hgetJ', hJIn] at hluJ; rw [hgetJ', hJOp, hMidEq] at hopJ
                cases hEnvA : envIdx aId with
                | none => simp [lookupAll, hEnvA] at hluJ
                | some ta =>
                  cases hEnvB : envIdx bId with
                  | none => simp [lookupAll, hEnvA, hEnvB] at hluJ
                  | some tb =>
                    simp only [lookupAll, hEnvA, hEnvB, Option.some.injEq] at hluJ; subst hluJ
                    unfold evalNode at hevI ⊢
                    rw [hIOp, hIIn, hIOut] at hevI; rw [hIOut]
                    simp only [lookupAll, hEnvM, List.map_cons, List.map_nil] at hevI ⊢
                    cases hopI : sem.evalOp (.elemUnary (.scalarDiv scBits)) [tm] [mmOutTy] with
                    | none => simp [hopI] at hevI
                    | some outI =>
                      simp only [hopI] at hevI
                      match outI, hevI with
                      | [ty], hevI =>
                        split at hevI
                        · rename_i hsmI; simp only [Option.some.injEq] at hevI; subst hevI
                          have hfused := hlaw.2.1 trA trB oldBits scBits newBits qOld qSc qNew
                            ta tb tm ty mmOutTy hqOld hqSc hqNew hqNe hqEq hopJ hopI
                          simp only [hEnvA, hEnvB, hfused, hsmI, ↓reduceIte]
                        · cases hevI
                      | [], hevI | _ :: _ :: _, hevI => simp [shapesMatch] at hevI
              intro env outs hout
              exact evalGraph_dce sem _ hwfR env outs (hsemR env outs hout)
          · cases hmatch
        · cases hmatch
    · cases hmatch
  · -- elemBinary .div
    rename_i mmId cId outId scOutTy hIOp hIIn hIOut
    split at hmatch
    · cases hfp1 : findSoleProducerBefore g.nodes.toList idx mmId with
      | none => simp [hfp1] at hmatch; cases hmatch
      | some mmNd =>
        cases hfp2 : findSoleProducerBefore g.nodes.toList idx cId with
        | none => simp [hfp1, hfp2] at hmatch; cases hmatch
        | some cNd =>
          simp only [hfp1, hfp2] at hmatch
          obtain ⟨j1, hj1Lt, hj1Len, midTy1, hgetJ1, hJ1Out0⟩ := findSoleProducerBefore_some hfp1
          obtain ⟨j2, hj2Lt, hj2Len, midTy2, hgetJ2, hJ2Out0⟩ := findSoleProducerBefore_some hfp2
          have hj1Sz : j1 < g.nodes.size := by simpa using hj1Len
          have hj2Sz : j2 < g.nodes.size := by simpa using hj2Len
          have hgetJ1' : g.nodes[j1]'hj1Sz = mmNd := hgetJ1
          have hgetJ2' : g.nodes[j2]'hj2Sz = cNd := hgetJ2
          split at hmatch
          · rename_i trA trB oldBits aId bId mmOutIdJ mmOutTy cPay cOutIdJ cTy hJ1Op hJ1In hJ1Out1 hJ2Op hJ2In hJ2Out1
            split at hmatch
            · rename_i hNum1
              cases hF64 : cPay.toFloat64? with
              | none => simp [hF64] at hmatch; cases hmatch
              | some vs =>
                simp only [hF64] at hmatch
                split at hmatch
                · rename_i hcond
                  simp only [Bool.and_eq_true] at hcond
                  have hTyEq : mmOutTy = scOutTy := tensorType_eq_of_beq_f hcond.1
                  have hVs1 : vs.size = 1 := beq_iff_eq.mp hcond.2
                  have hNum1' : cTy.numElems = 1 := beq_iff_eq.mp hNum1
                  have hMid1Eq : midTy1 = mmOutTy := by
                    rw [hJ1Out0] at hJ1Out1; exact congrArg Prod.snd (List.cons.inj hJ1Out1).1
                  have hMid2Eq : midTy2 = cTy := by
                    rw [hJ2Out0] at hJ2Out1; exact congrArg Prod.snd (List.cons.inj hJ2Out1).1
                  subst hTyEq
                  obtain ⟨opt, hSc, hrest⟩ := except_bind_ok_f hmatch
                  cases opt with
                  | none => cases hrest
                  | some newBits =>
                    cases hrest
                    obtain ⟨qSc, hqSc, qOld, qNew, hqOld, hqNew, hqNe, hqEq⟩ :=
                      (hExact idx hidx').2.2.1 mmId cId outId mmOutTy mmNd cNd trA trB oldBits newBits
                        aId bId mmOutIdJ cOutIdJ mmOutTy cTy cPay vs hIOp hIIn hIOut hfp1 hfp2
                        hJ1Op hJ1In hJ1Out1 hJ2Op hJ2In hJ2Out1 hF64 hVs1 hSc
                    have hwfR : WellFormed (rewriteNodeInPlace g idx (.matmul trA trB newBits) #[aId, bId] (some mmNd.name)) := by
                      apply rewriteNodeInPlace_preservesWF hwf hidx' (.matmul trA trB newBits) #[aId, bId] (some mmNd.name)
                      intro v hv
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
                      rcases hv with rfl | rfl
                      · exact allDefinedIdsBefore_mono_f (Nat.le_of_lt hj1Lt)
                          (hwf.defBeforeUse j1 hj1Sz v (by rw [hgetJ1', hJ1In]; simp))
                      · exact allDefinedIdsBefore_mono_f (Nat.le_of_lt hj1Lt)
                          (hwf.defBeforeUse j1 hj1Sz v (by rw [hgetJ1', hJ1In]; simp))
                    have hsemR : SemRefines sem g (rewriteNodeInPlace g idx (.matmul trA trB newBits) #[aId, bId] (some mmNd.name)) := by
                      apply rewriteNodeInPlace_preservesSem sem hidx' (.matmul trA trB newBits) #[aId, bId] (some mmNd.name)
                      intro env envIdx envAfter _ hevPre hevI
                      obtain ⟨mmIns, tm, hlu1, hEnvM, hop1⟩ :=
                        evalNodes_take_node_at_j sem hwf hj1Lt hidx' (hgetJ1'.symm ▸ hJ1Out0) hevPre
                      obtain ⟨cIns, tc, hlu2, hEnvC, hop2⟩ :=
                        evalNodes_take_node_at_j sem hwf hj2Lt hidx' (hgetJ2'.symm ▸ hJ2Out0) hevPre
                      rw [hgetJ1', hJ1In] at hlu1; rw [hgetJ1', hJ1Op, hMid1Eq] at hop1
                      rw [hgetJ2', hJ2In] at hlu2; rw [hgetJ2', hJ2Op, hMid2Eq] at hop2
                      simp only [lookupAll, Option.some.injEq] at hlu2; subst hlu2
                      cases hEnvA : envIdx aId with
                      | none => simp [lookupAll, hEnvA] at hlu1
                      | some ta =>
                        cases hEnvB : envIdx bId with
                        | none => simp [lookupAll, hEnvA, hEnvB] at hlu1
                        | some tb =>
                          simp only [lookupAll, hEnvA, hEnvB, Option.some.injEq] at hlu1; subst hlu1
                          unfold evalNode at hevI ⊢
                          rw [hIOp, hIIn, hIOut] at hevI; rw [hIOut]
                          simp only [lookupAll, hEnvM, hEnvC, List.map_cons, List.map_nil] at hevI ⊢
                          cases hopI : sem.evalOp (.elemBinary .div) [tm, tc] [mmOutTy] with
                          | none => simp [hopI] at hevI
                          | some outI =>
                            simp only [hopI] at hevI
                            match outI, hevI with
                            | [ty], hevI =>
                              split at hevI
                              · rename_i hsmI; simp only [Option.some.injEq] at hevI; subst hevI
                                have hfused := hlaw.2.2.1 trA trB oldBits newBits qOld qSc qNew
                                  cPay vs cTy mmOutTy ta tb tm tc ty hNum1' hF64 hVs1 hqOld hqSc hqNew hqNe hqEq hop2 hop1 hopI
                                simp only [hEnvA, hEnvB, hfused, hsmI, ↓reduceIte]
                              · cases hevI
                            | [], hevI | _ :: _ :: _, hevI => simp [shapesMatch] at hevI
                    intro env outs hout
                    exact evalGraph_dce sem _ hwfR env outs (hsemR env outs hout)
                · cases hmatch
            · cases hmatch
          · cases hmatch
    · cases hmatch
  · -- elemBinary .mul
    rename_i aId bId outId scOutTy hIOp hIIn hIOut
    obtain ⟨opt, hchk1, hrest⟩ := except_bind_ok_f hmatch
    cases opt with
    | some g1 =>
      cases hrest
      exact matmulScaleMulCheckSide_sem sem hlaw hwf hExact hidx' hIOp (Or.inl hIIn) hIOut hchk1
    | none =>
      exact matmulScaleMulCheckSide_sem sem hlaw hwf hExact hidx' hIOp (Or.inr hIIn) hIOut hrest
  · cases hmatch

private theorem fuseMatmulScaleLoop_wf (fuel : Nat) (g g' : SSAGraph CoreOp) (acc cnt : Nat)
    (hwf : WellFormed g) (h : fuseMatmulScaleLoop fuel g acc = .ok (g', cnt)) :
    WellFormed g' := by
  induction fuel generalizing g acc with
  | zero => cases h; exact hwf
  | succ f ih =>
    unfold fuseMatmulScaleLoop at h
    obtain ⟨opt, hstep, hrest⟩ := except_bind_ok_f h
    cases opt with
    | none => cases hrest; exact hwf
    | some g1 => exact ih g1 (acc + 1) (fuseMatmulScaleStep_wf hwf hstep) hrest

private theorem fuseMatmulScaleLoop_sem {α : Type} (sem : OpSemantics CoreOp α)
    (hlaw : MatmulScaleFusionLaw sem)
    (fuel : Nat) (g g' : SSAGraph CoreOp) (acc cnt : Nat)
    (hwf : WellFormed g) (hExact : GraphExactMatmulScalesAux fuel g)
    (h : fuseMatmulScaleLoop fuel g acc = .ok (g', cnt)) :
    SemRefines sem g g' := by
  induction fuel generalizing g acc with
  | zero => cases h; intro env outs hout; exact hout
  | succ f ih =>
    unfold fuseMatmulScaleLoop at h
    obtain ⟨opt, hstep, hrest⟩ := except_bind_ok_f h
    cases opt with
    | none => cases hrest; intro env outs hout; exact hout
    | some g1 =>
      have hwf1 := fuseMatmulScaleStep_wf hwf hstep
      have hsem1 := fuseMatmulScaleStep_sem sem hlaw hwf hExact.1 hstep
      have hsem2 := ih g1 (acc + 1) hwf1 (hExact.2 g1 hstep) hrest
      intro env outs hout; exact hsem2 env outs (hsem1 env outs hout)

theorem fuseMatmulCore_wf : WF_fuseMatmulCore := by
  intro g g' cnt hwf h
  unfold fuseMatmulCore at h
  obtain ⟨⟨g1, cnt1⟩, h1, h2⟩ := except_bind_ok_f h
  exact fuseMatmulScaleLoop_wf _ g1 g' cnt1 cnt (fuseMatmulTransposeLoop_wf _ g g1 0 cnt1 hwf h1) h2

theorem fuseMatmulCore_sound : S_fuseMatmulCore := by
  intro α sem hTr hSc g g' cnt hwf hExact h
  unfold fuseMatmulCore at h
  obtain ⟨⟨g1, cnt1⟩, h1, h2⟩ := except_bind_ok_f h
  have hwf1 := fuseMatmulTransposeLoop_wf _ g g1 0 cnt1 hwf h1
  have hsem1 := fuseMatmulTransposeLoop_sem sem hTr _ g g1 0 cnt1 hwf h1
  have hsem2 := fuseMatmulScaleLoop_sem sem hSc _ g1 g' cnt1 cnt hwf1 (hExact g1 cnt1 h1) h2
  intro env outs hout; exact hsem2 env outs (hsem1 env outs hout)

theorem coreFuse_wf : WF_coreFuse := by
  intro g g' actCnt mmCnt hwf h
  unfold coreFuse at h
  obtain ⟨⟨g4, mm4⟩, h4, hret⟩ := except_bind_ok_f h
  cases hret
  have hwf1 := wellFormed_fuseSiluCore g hwf
  have hwf2 := fuseConvAddBiasCore_wf _ hwf1
  have hwf3 := wellFormed_fuseConvActCore _ hwf2
  exact fuseMatmulCore_wf _ g' mmCnt hwf3 h4

theorem coreFuse_sound : S_coreFuse := by
  intro α sem hSilu hBias hAct hTr hSc g g' actCnt mmCnt hwf hExact h
  unfold coreFuse at h
  obtain ⟨⟨g4, mm4⟩, h4, hret⟩ := except_bind_ok_f h
  cases hret
  have hwf1 := wellFormed_fuseSiluCore g hwf
  have hwf2 := fuseConvAddBiasCore_wf _ hwf1
  have hwf3 := wellFormed_fuseConvActCore _ hwf2
  have h1 := s_fuseSiluCore_unfolded sem hSilu g hwf
  have h2 := fuseConvAddBiasCore_sound sem hBias _ hwf1
  have h3 := s_fuseConvActCore_unfolded sem hAct _ hwf2
  have h4s := fuseMatmulCore_sound sem hTr hSc _ g' mmCnt hwf3 hExact h4
  intro env outs hout
  exact h4s env outs (h3 env outs (h2 env outs (h1 env outs hout)))

-- ============================================================================
-- 5. `highFuse` (`Conv + BatchNorm` & `Conv + Gelu`) WF Preservation & Soundness
-- ============================================================================

private theorem readBnConstBefore_elim {g : SSAGraph HighOp} {idx : Nat} {vid : ValueId}
    {ctx label : String} {p : ConstPayload} {vs : Array Float}
    (h : readBnConstBefore g idx vid ctx label = .ok (p, vs)) :
    ∃ j, ∃ (_ : j < idx), ∃ (hjSz : j < g.nodes.size), ∃ (cTy : TensorType),
      (g.nodes[j]'hjSz).op = .core (.const p) ∧
      (g.nodes[j]'hjSz).inputs.toList = [] ∧
      (g.nodes[j]'hjSz).outputs.toList = [(vid, cTy)] ∧
      p.toFloat64? = some vs := by
  unfold readBnConstBefore at h
  cases hfp : findSoleProducerBefore g.nodes.toList idx vid with
  | none => simp [hfp] at h
  | some cNd =>
    simp only [hfp] at h
    obtain ⟨j, hjLt, hjLen, midTy, hgetJ, hJOut0⟩ := findSoleProducerBefore_some hfp
    have hjSz : j < g.nodes.size := by simpa using hjLen
    have hgetJ' : g.nodes[j]'hjSz = cNd := hgetJ
    split at h
    · rename_i p' _ cTy' hJOp hJIn _
      cases hF64 : p'.toFloat64? with
      | none => simp [hF64] at h
      | some vs' =>
        simp only [hF64] at h
        cases h
        exact ⟨j, hjLt, hjSz, midTy, hgetJ'.symm ▸ hJOp, hgetJ'.symm ▸ hJIn, hgetJ'.symm ▸ hJOut0, hF64⟩
    · cases h

private theorem fuseConvBatchNormStep_wf {g g' : SSAGraph HighOp} (hwf : WellFormed g)
    (h : fuseConvBatchNormStep g = .ok (some g')) : WellFormed g' := by
  unfold fuseConvBatchNormStep at h
  obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatchExceptHigh_some h
  have hidx' : idx < g.nodes.size := by simpa using hidx
  simp only [Nat.zero_add] at hmatch
  rw [show g.nodes.toList[idx] = g.nodes[idx] from rfl] at hmatch
  split at hmatch
  · rename_i eps xId scaleId bId meanId varId _ bnOutTy _ _ _
    cases hcc : (g.consumerCount xId == 1) with
    | false => simp only [hcc, Bool.false_eq_true, ↓reduceIte] at hmatch; cases hmatch
    | true =>
      simp only [hcc, ↓reduceIte] at hmatch
      cases hfpC : findSoleProducerBefore g.nodes.toList idx xId with
      | none => rw [hfpC] at hmatch; cases hmatch
      | some convNd =>
        rw [hfpC] at hmatch; dsimp only at hmatch
        obtain ⟨jC, hjCLt, hjCLen, _, hgetJC, _⟩ := findSoleProducerBefore_some hfpC
        have hjCSz : jC < g.nodes.size := by simpa using hjCLen
        have hgetJC' : g.nodes[jC]'hjCSz = convNd := hgetJC
        split at hmatch
        · rename_i kh kw sh sw pads groups _ _ convOutTy _ _
          cases hTyEqB : (convOutTy == bnOutTy) with
          | false => simp only [hTyEqB, Bool.false_eq_true, ↓reduceIte] at hmatch; cases hmatch
          | true =>
            simp only [hTyEqB, ↓reduceIte] at hmatch
            split at hmatch
            · cases hmatch
            · rename_i inXId wId biasId? hParsed
              have hinXMem : inXId ∈ convNd.inputs.toList := by
                cases hCI : convNd.inputs.toList with
                | nil => simp [hCI] at hParsed
                | cons a r1 =>
                  cases r1 with
                  | nil => simp [hCI] at hParsed
                  | cons b r2 =>
                    cases r2 with
                    | nil => simp [hCI] at hParsed; rcases hParsed with ⟨rfl, _, _⟩; exact List.mem_cons_self ..
                    | cons c r3 =>
                      cases r3 with
                      | nil => simp [hCI] at hParsed; rcases hParsed with ⟨rfl, _, _⟩; exact List.mem_cons_self ..
                      | cons _ _ => simp [hCI] at hParsed
              have hinXDef : inXId ∈ g.allDefinedIdsBefore idx :=
                allDefinedIdsBefore_mono_f (Nat.le_of_lt hjCLt)
                  (hwf.defBeforeUse jC hjCSz inXId (by rw [hgetJC']; exact hinXMem))
              cases hfpW : findSoleProducerBefore g.nodes.toList idx wId with
              | none => rw [hfpW] at hmatch; cases hmatch
              | some wNd =>
                rw [hfpW] at hmatch; dsimp only at hmatch
                obtain ⟨jW, _, hjWLen, _, hgetJW, _⟩ := findSoleProducerBefore_some hfpW
                have hjWSz : jW < g.nodes.size := by simpa using hjWLen
                have hgetJW' : g.nodes[jW]'hjWSz = wNd := hgetJW
                split at hmatch
                · rename_i wPay wOutId wTy _ _ hWOut1
                  have hWPos : ∀ d ∈ wTy.shape.toList, d > 0 :=
                    hwf.nodeOutputsPositive jW hjWSz (wOutId, wTy) (by rw [hgetJW', hWOut1]; exact List.mem_cons_self ..)
                  cases wPay with
                  | quant _ => cases hmatch
                  | f32 _ | fp16 _ =>
                    dsimp only at hmatch
                    split at hmatch
                    · cases hmatch
                    · split at hmatch
                      · rename_i wF64Orig _
                        split at hmatch
                        · cases hmatch
                        · rename_i hNotBad
                          have hCoutPos : wTy.shape[0]! > 0 := by
                            simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hNotBad
                            omega
                          obtain ⟨_, _, hmatch⟩ := except_bind_ok_f hmatch
                          obtain ⟨_, _, hmatch⟩ := except_bind_ok_f hmatch
                          obtain ⟨_, _, hmatch⟩ := except_bind_ok_f hmatch
                          obtain ⟨_, _, hmatch⟩ := except_bind_ok_f hmatch
                          obtain ⟨_, _, hmatch⟩ := except_bind_ok_f hmatch
                          obtain ⟨_, _, hmatch⟩ := except_bind_ok_f hmatch
                          cases hmatch
                          apply wellFormed_dce
                          unfold insertBeforeAndRewriteHigh
                          rw [Array.getElem?_eq_getElem hidx']
                          exact insertBeforeAndRewrite_preservesWF hwf hidx' _ _ rfl
                            (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> rfl)
                            (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, IRNode.outputIds,
                                  List.map_cons, List.map_nil, List.cons_append, List.nil_append,
                                  List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true]
                                exact ⟨Nat.ne_of_lt (Nat.lt_succ_self g.nextValueId), List.not_mem_nil⟩)
                            (by intro v hv
                                simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, IRNode.outputIds,
                                  List.map_cons, List.map_nil, List.cons_append, List.nil_append,
                                  List.mem_cons, List.not_mem_nil, or_false] at hv
                                rcases hv with rfl | rfl
                                · exact not_mem_allDefinedIds_of_ge_nextValueId g (Nat.le_refl _)
                                · exact not_mem_allDefinedIds_of_ge_nextValueId g (Nat.le_succ _))
                            (by intro p hp o ho d hd
                                simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                                rcases hp with rfl | rfl
                                · simp only [List.mem_singleton] at ho; subst ho; exact hWPos d hd
                                · simp only [List.mem_singleton] at ho; subst ho
                                  simp only [List.mem_singleton] at hd; subst hd; exact hCoutPos)
                            (by intro v hv
                                simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
                                rcases hv with rfl | rfl | rfl
                                · exact List.mem_append_left _ hinXDef
                                · exact List.mem_append_right _ (by simp [IRNode.outputIds])
                                · exact List.mem_append_right _ (by simp [IRNode.outputIds]))
                      · cases hmatch
                · cases hmatch
        · cases hmatch
  · cases hmatch

private theorem fuseConvBatchNormStep_sem {α : Type} (sem : OpSemantics HighOp α)
    (hlaw : ConvBatchNormFusionLaw sem)
    {g g' : SSAGraph HighOp} (hwf : WellFormed g) (hExact : GraphStepExactBnFold g)
    (h : fuseConvBatchNormStep g = .ok (some g')) : SemRefines sem g g' := by
  have hwfOut := fuseConvBatchNormStep_wf hwf h
  unfold fuseConvBatchNormStep at h
  obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatchExceptHigh_some h
  have hidx' : idx < g.nodes.size := by simpa using hidx
  simp only [Nat.zero_add] at hmatch
  rw [show g.nodes.toList[idx] = g.nodes[idx] from rfl] at hmatch
  split at hmatch
  · rename_i eps xId scaleId bId meanId varId bnOutId bnOutTy hIOp hIIn hIOut
    cases hcc : (g.consumerCount xId == 1) with
    | false => simp only [hcc, Bool.false_eq_true, ↓reduceIte] at hmatch; cases hmatch
    | true =>
      simp only [hcc, ↓reduceIte] at hmatch
      have hccEq : g.consumerCount xId = 1 := beq_iff_eq.mp hcc
      cases hfpC : findSoleProducerBefore g.nodes.toList idx xId with
      | none => rw [hfpC] at hmatch; cases hmatch
      | some convNd =>
        rw [hfpC] at hmatch; dsimp only at hmatch
        obtain ⟨jC, hjCLt, hjCLen, midTyC, hgetJC, hJCOut0⟩ := findSoleProducerBefore_some hfpC
        have hjCSz : jC < g.nodes.size := by simpa using hjCLen
        have hgetJC' : g.nodes[jC]'hjCSz = convNd := hgetJC
        split at hmatch
        · rename_i kh kw sh sw pads groups hasBias convOutIdJ convOutTy hJCOp hJCOut1
          cases hTyBeq : (convOutTy == bnOutTy) with
          | false => simp only [hTyBeq, Bool.false_eq_true, ↓reduceIte] at hmatch; cases hmatch
          | true =>
            simp only [hTyBeq, ↓reduceIte] at hmatch
            have hTyEq : convOutTy = bnOutTy := tensorType_eq_of_beq_f hTyBeq
            have hMidCEq : midTyC = convOutTy := by
              rw [hJCOut0] at hJCOut1; exact congrArg Prod.snd (List.cons.inj hJCOut1).1
            subst hTyEq
            split at hmatch
            · cases hmatch
            · rename_i inXId wId biasId? hParsed
              have hConvInsForm :
                  (biasId? = none ∧ convNd.inputs.toList = [inXId, wId]) ∨
                  (∃ bid, biasId? = some bid ∧ convNd.inputs.toList = [inXId, wId, bid]) := by
                cases hCI : convNd.inputs.toList with
                | nil => simp [hCI] at hParsed
                | cons a r1 =>
                  cases r1 with
                  | nil => simp [hCI] at hParsed
                  | cons b r2 =>
                    cases r2 with
                    | nil =>
                      simp [hCI] at hParsed; rcases hParsed with ⟨rfl, rfl, rfl⟩
                      exact Or.inl ⟨rfl, rfl⟩
                    | cons c r3 =>
                      cases r3 with
                      | nil =>
                        simp [hCI] at hParsed; rcases hParsed with ⟨rfl, rfl, rfl⟩
                        exact Or.inr ⟨c, rfl, rfl⟩
                      | cons _ _ => simp [hCI] at hParsed
              have hConvMatch : (match convNd.inputs.toList with
                  | [a, b] => (a, b, none) = (inXId, wId, biasId?)
                  | [a, b, c] => (a, b, some c) = (inXId, wId, biasId?)
                  | _ => False) := by
                rcases hConvInsForm with ⟨rfl, hCI⟩ | ⟨bid, rfl, hCI⟩ <;> simp [hCI]
              have hinXDef : inXId ∈ g.allDefinedIds := by
                apply allDefinedIdsBefore_sub_all
                apply hwf.defBeforeUse jC hjCSz inXId
                rw [hgetJC']
                rcases hConvInsForm with ⟨_, hCI⟩ | ⟨_, _, hCI⟩ <;> rw [hCI] <;> exact List.mem_cons_self ..
              cases hfpW : findSoleProducerBefore g.nodes.toList idx wId with
              | none => rw [hfpW] at hmatch; cases hmatch
              | some wNd =>
                rw [hfpW] at hmatch; dsimp only at hmatch
                obtain ⟨jW, hjWLt, hjWLen, midTyW, hgetJW, hJWOut0⟩ := findSoleProducerBefore_some hfpW
                have hjWSz : jW < g.nodes.size := by simpa using hjWLen
                have hgetJW' : g.nodes[jW]'hjWSz = wNd := hgetJW
                split at hmatch
                · rename_i wPay wOutId wTy hJWOp hJWIn hJWOut1
                  have hMidWEq : midTyW = wTy := by
                    rw [hJWOut0] at hJWOut1; exact congrArg Prod.snd (List.cons.inj hJWOut1).1
                  have hWPos : ∀ d ∈ wTy.shape.toList, d > 0 :=
                    hwf.nodeOutputsPositive jW hjWSz (wOutId, wTy) (by rw [hgetJW', hJWOut1]; exact List.mem_cons_self ..)
                  have hStep : ∀ (wF64Orig : Array Float) (hWShape4 : wTy.shape.size = 4)
                      (hWF64 : wPay.toFloat64? = some wF64Orig)
                      (hNotBad : (wTy.shape[0]! == 0 || wF64Orig.isEmpty || wF64Orig.size % wTy.shape[0]! != 0) = false)
                      (convBiasOrig : Array Float)
                      (hBiasRead : readConvBiasBefore g idx biasId? wTy.shape[0]! s!"node '{g.nodes[idx].name}' (Conv+BatchNormalization)" = .ok convBiasOrig)
                      (scalePay bnBPay meanPay varPay : ConstPayload)
                      (scale bVec mean variance factor bnBiasShift : Array Float)
                      (hScR : readBnConstBefore g idx scaleId s!"node '{g.nodes[idx].name}' (Conv+BatchNormalization)" "scale" = .ok (scalePay, scale))
                      (hBR : readBnConstBefore g idx bId s!"node '{g.nodes[idx].name}' (Conv+BatchNormalization)" "B" = .ok (bnBPay, bVec))
                      (hMR : readBnConstBefore g idx meanId s!"node '{g.nodes[idx].name}' (Conv+BatchNormalization)" "mean" = .ok (meanPay, mean))
                      (hVR : readBnConstBefore g idx varId s!"node '{g.nodes[idx].name}' (Conv+BatchNormalization)" "var" = .ok (varPay, variance))
                      (hAff : computeBNAffineF64 scale bVec mean variance eps wTy.shape[0]! s!"node '{g.nodes[idx].name}' (Conv+BatchNormalization)" = .ok (factor, bnBiasShift)),
                      let folded := foldBNAffineWeights wF64Orig convBiasOrig factor bnBiasShift wTy.shape[0]!
                      let newWNode : IRNode HighOp := {
                        name := s!"{convNd.name}_bn_w", op := .core (.const (.f32 folded.1)), inputs := #[],
                        outputs := #[(g.nextValueId, { shape := wTy.shape, dtype := .f32 })] }
                      let newBNode : IRNode HighOp := {
                        name := s!"{convNd.name}_bn_b", op := .core (.const (.f32 folded.2)), inputs := #[],
                        outputs := #[(g.nextValueId + 1, { shape := #[wTy.shape[0]!], dtype := .f32 })] }
                      SemRefines sem g (dce (insertBeforeAndRewriteHigh g idx [newWNode, newBNode]
                        (.core (.conv kh kw sh sw pads groups true .none)) #[inXId, g.nextValueId, g.nextValueId + 1] (some convNd.name))) := by
                    intro wF64Orig hWShape4 hWF64 hNotBad convBiasOrig hBiasRead
                      scalePay bnBPay meanPay varPay scale bVec mean variance factor bnBiasShift
                      hScR hBR hMR hVR hAff folded newWNode newBNode
                    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hNotBad
                    have hCoutPos : wTy.shape[0]! > 0 := by omega
                    have hWSizePos : wF64Orig.size > 0 := by
                      have hne := hNotBad.1.2
                      cases hsz : wF64Orig.size with
                      | zero =>
                        have hemp : wF64Orig.isEmpty = true := Array.isEmpty_iff_size_eq_zero.mpr hsz
                        rw [hemp] at hne; cases hne
                      | succ _ => omega
                    have hMod0 : wF64Orig.size % wTy.shape[0]! = 0 := hNotBad.2
                    obtain ⟨jS, hjSLt, hjSSz, scTy, hJSOp, hJSIn, hJSOut, hScF64⟩ := readBnConstBefore_elim hScR
                    obtain ⟨jB, hjBLt, hjBSz, bnBTy, hJBOp, hJBIn, hJBOut, hBF64⟩ := readBnConstBefore_elim hBR
                    obtain ⟨jM, hjMLt, hjMSz, mTy, hJMOp, hJMIn, hJMOut, hMF64⟩ := readBnConstBefore_elim hMR
                    obtain ⟨jV, hjVLt, hjVSz, vTy, hJVOp, hJVIn, hJVOut, hVF64⟩ := readBnConstBefore_elim hVR
                    have hBiasFormForExact :
                        biasId? = none ∧ convBiasOrig = Array.replicate wTy.shape[0]! 0.0 ∨
                        ∃ (bid : ValueId) (biasNd : IRNode HighOp) (bPay : ConstPayload) (bOutId : ValueId) (bTy : TensorType),
                          biasId? = some bid ∧
                          findSoleProducerBefore g.nodes.toList idx bid = some biasNd ∧
                          biasNd.op = .core (.const bPay) ∧
                          biasNd.inputs.toList = [] ∧
                          biasNd.outputs.toList = [(bOutId, bTy)] ∧
                          bPay.toFloat64? = some convBiasOrig ∧
                          convBiasOrig.size = wTy.shape[0]! := by
                      cases hbi : biasId? with
                      | none =>
                        rw [hbi] at hBiasRead; unfold readConvBiasBefore at hBiasRead
                        simp only [Pure.pure, Except.pure, Except.ok.injEq] at hBiasRead
                        exact Or.inl ⟨rfl, hBiasRead.symm⟩
                      | some bid =>
                        rw [hbi] at hBiasRead; unfold readConvBiasBefore at hBiasRead; dsimp only at hBiasRead
                        cases hfpBi : findSoleProducerBefore g.nodes.toList idx bid with
                        | none => simp [hfpBi] at hBiasRead
                        | some biasNd =>
                          simp only [hfpBi] at hBiasRead
                          split at hBiasRead
                          · rename_i bPay bOutId bTy hBiOp hBiIn hBiOut
                            cases hBiF : bPay.toFloat64? with
                            | none => simp [hBiF] at hBiasRead
                            | some bv =>
                              simp only [hBiF] at hBiasRead
                              split at hBiasRead
                              · cases hBiasRead
                              · rename_i hBvEq
                                have hBvEq' : bv.size = wTy.shape[0]! := by simpa [bne_iff_ne] using hBvEq
                                simp only [Pure.pure, Except.pure, Except.ok.injEq] at hBiasRead; subst hBiasRead
                                exact Or.inr ⟨bid, biasNd, bPay, bOutId, bTy, rfl, hfpBi, hBiOp, hBiIn, hBiOut, hBiF, hBvEq'⟩
                          · cases hBiasRead
                    have hFindS : ∃ (sNd : IRNode HighOp) (oId : ValueId) (oTy : TensorType),
                        findSoleProducerBefore g.nodes.toList idx scaleId = some sNd ∧
                        sNd.op = .core (.const scalePay) ∧ sNd.inputs.toList = [] ∧
                        sNd.outputs.toList = [(oId, oTy)] ∧ scalePay.toFloat64? = some scale :=
                      ⟨g.nodes[jS], scaleId, scTy, findSoleProducerBefore_of_unique hwf hjSLt hjSSz hJSOut,
                        hJSOp, hJSIn, hJSOut, hScF64⟩
                    have hFindB : ∃ (bNd : IRNode HighOp) (oId : ValueId) (oTy : TensorType),
                        findSoleProducerBefore g.nodes.toList idx bId = some bNd ∧
                        bNd.op = .core (.const bnBPay) ∧ bNd.inputs.toList = [] ∧
                        bNd.outputs.toList = [(oId, oTy)] ∧ bnBPay.toFloat64? = some bVec :=
                      ⟨g.nodes[jB], bId, bnBTy, findSoleProducerBefore_of_unique hwf hjBLt hjBSz hJBOut,
                        hJBOp, hJBIn, hJBOut, hBF64⟩
                    have hFindM : ∃ (mNd : IRNode HighOp) (oId : ValueId) (oTy : TensorType),
                        findSoleProducerBefore g.nodes.toList idx meanId = some mNd ∧
                        mNd.op = .core (.const meanPay) ∧ mNd.inputs.toList = [] ∧
                        mNd.outputs.toList = [(oId, oTy)] ∧ meanPay.toFloat64? = some mean :=
                      ⟨g.nodes[jM], meanId, mTy, findSoleProducerBefore_of_unique hwf hjMLt hjMSz hJMOut,
                        hJMOp, hJMIn, hJMOut, hMF64⟩
                    have hFindV : ∃ (vNd : IRNode HighOp) (oId : ValueId) (oTy : TensorType),
                        findSoleProducerBefore g.nodes.toList idx varId = some vNd ∧
                        vNd.op = .core (.const varPay) ∧ vNd.inputs.toList = [] ∧
                        vNd.outputs.toList = [(oId, oTy)] ∧ varPay.toFloat64? = some variance :=
                      ⟨g.nodes[jV], varId, vTy, findSoleProducerBefore_of_unique hwf hjVLt hjVSz hJVOut,
                        hJVOp, hJVIn, hJVOut, hVF64⟩
                    obtain ⟨qEps, wOrig, bOrig, scaleR, bnBR, meanR, varR, invStdR, factorR, bnShiftR, wNewR, bNewR,
                      hEpsR, hWOrigR, hBOrigR, hScR', hBR', hMR', hVR', hWNewR, hBNewR, hAffRat⟩ :=
                      hExact idx hidx' eps xId scaleId bId meanId varId bnOutId convOutTy convNd wNd
                        kh kw sh sw pads groups hasBias convOutIdJ convOutTy inXId wId biasId?
                        wPay wOutId wTy wF64Orig convBiasOrig scale bVec mean variance factor bnBiasShift
                        scalePay bnBPay meanPay varPay
                        hIOp hIIn hIOut hccEq hfpC hJCOp hJCOut1 rfl hConvMatch hfpW hJWOp hJWIn hJWOut1
                        hWShape4 hCoutPos hWF64 hWSizePos hMod0 hBiasFormForExact hFindS hFindB hFindM hFindV hAff
                    have hwfPre : WellFormed (insertBeforeAndRewriteHigh g idx [newWNode, newBNode]
                        (.core (.conv kh kw sh sw pads groups true .none)) #[inXId, g.nextValueId, g.nextValueId + 1] (some convNd.name)) := by
                      unfold insertBeforeAndRewriteHigh; rw [Array.getElem?_eq_getElem hidx']
                      dsimp only
                      refine insertBeforeAndRewrite_preservesWF hwf hidx' [newWNode, newBNode] _ rfl ?_ ?_ ?_ ?_ ?_
                      · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                        rcases hp with rfl | rfl <;> rfl
                      · simp only [newWNode, newBNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                          IRNode.outputIds, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
                          List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true]
                        exact ⟨Nat.ne_of_lt (Nat.lt_succ_self g.nextValueId), List.not_mem_nil⟩
                      · intro v hv
                        simp only [newWNode, newBNode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                          IRNode.outputIds, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
                          List.mem_cons, List.not_mem_nil, or_false] at hv
                        rcases hv with rfl | rfl
                        · exact not_mem_allDefinedIds_of_ge_nextValueId g (Nat.le_refl _)
                        · exact not_mem_allDefinedIds_of_ge_nextValueId g (Nat.le_succ _)
                      · intro p hp o ho d hd
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                        rcases hp with rfl | rfl
                        · simp only [newWNode, List.mem_singleton] at ho; subst ho; exact hWPos d hd
                        · simp only [newBNode, List.mem_singleton] at ho; subst ho
                          simp only [List.mem_singleton] at hd; subst hd; exact hCoutPos
                      · intro v hv
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
                        rcases hv with rfl | rfl | rfl
                        · apply List.mem_append_left
                          apply allDefinedIdsBefore_mono_f (Nat.le_of_lt hjCLt)
                          apply hwf.defBeforeUse jC hjCSz v
                          rw [hgetJC']
                          rcases hConvInsForm with ⟨_, hCI⟩ | ⟨_, _, hCI⟩ <;> rw [hCI] <;> exact List.mem_cons_self ..
                        · exact List.mem_append_right _ (by simp [IRNode.outputIds, newWNode])
                        · exact List.mem_append_right _ (by simp [IRNode.outputIds, newBNode])
                    have hsemPre : SemRefines sem g (insertBeforeAndRewriteHigh g idx [newWNode, newBNode]
                        (.core (.conv kh kw sh sw pads groups true .none)) #[inXId, g.nextValueId, g.nextValueId + 1] (some convNd.name)) := by
                      unfold insertBeforeAndRewriteHigh; rw [Array.getElem?_eq_getElem hidx']
                      apply insertBeforeAndRewrite_preservesSem sem hwf hidx'
                      intro env envIdx envAfter _ hevPre hevI
                      obtain ⟨cIns, tc, hluC, hEnvC, hopC⟩ :=
                        evalNodes_take_node_at_j sem hwf hjCLt hidx' (hgetJC'.symm ▸ hJCOut0) hevPre
                      obtain ⟨wIns, tw, hluW, hEnvW, hopW⟩ :=
                        evalNodes_take_node_at_j sem hwf hjWLt hidx' (hgetJW'.symm ▸ hJWOut0) hevPre
                      obtain ⟨sIns, tS, hluS, hEnvS, hopS⟩ :=
                        evalNodes_take_node_at_j sem hwf hjSLt hidx' hJSOut hevPre
                      obtain ⟨bIns, tB, hluB, hEnvB, hopB⟩ :=
                        evalNodes_take_node_at_j sem hwf hjBLt hidx' hJBOut hevPre
                      obtain ⟨mIns, tM, hluM, hEnvM, hopM⟩ :=
                        evalNodes_take_node_at_j sem hwf hjMLt hidx' hJMOut hevPre
                      obtain ⟨vIns, tV, hluV, hEnvV, hopV⟩ :=
                        evalNodes_take_node_at_j sem hwf hjVLt hidx' hJVOut hevPre
                      rw [hgetJC', hJCOp, hMidCEq] at hopC
                      rw [hgetJW', hJWOp, hMidWEq] at hopW; rw [hgetJW', hJWIn] at hluW
                      simp only [lookupAll, Option.some.injEq] at hluW; subst hluW
                      rw [hJSOp] at hopS; rw [hJSIn] at hluS; simp only [lookupAll, Option.some.injEq] at hluS; subst hluS
                      rw [hJBOp] at hopB; rw [hJBIn] at hluB; simp only [lookupAll, Option.some.injEq] at hluB; subst hluB
                      rw [hJMOp] at hopM; rw [hJMIn] at hluM; simp only [lookupAll, Option.some.injEq] at hluM; subst hluM
                      rw [hJVOp] at hopV; rw [hJVIn] at hluV; simp only [lookupAll, Option.some.injEq] at hluV; subst hluV
                      have hxAndIns : ∃ tx, envIdx inXId = some tx ∧
                          (cIns = [tx, tw] ∧ (∀ oc, oc < wTy.shape[0]! → bOrig.getD oc 0 = 0) ∨
                            ∃ (bPay : ConstPayload) (bTy : TensorType) (bVal : TensorVal α),
                              bPay.toFloat64? = some convBiasOrig ∧
                              convBiasOrig.size = wTy.shape[0]! ∧
                              sem.evalOp (.core (.const bPay)) [] [bTy] = some [bVal] ∧
                              cIns = [tx, tw, bVal]) := by
                        rcases hConvInsForm with ⟨rfl, hCI⟩ | ⟨bid, rfl, hCI⟩
                        · unfold readConvBiasBefore at hBiasRead
                          simp only [Pure.pure, Except.pure, Except.ok.injEq] at hBiasRead; subst hBiasRead
                          rw [hgetJC', hCI] at hluC
                          cases hEnvX : envIdx inXId with
                          | none => simp [lookupAll, hEnvX] at hluC
                          | some tx =>
                            simp only [lookupAll, hEnvX, hEnvW, Option.some.injEq] at hluC; subst hluC
                            have hB0 : bOrig = Array.replicate wTy.shape[0]! (0 : Rat) := by
                              rw [f64ArrayToRat?_replicate_zero] at hBOrigR
                              exact (Option.some.inj hBOrigR).symm
                            refine ⟨tx, rfl, Or.inl ⟨rfl, fun oc hoc => ?_⟩⟩
                            rw [hB0]; simp [Array.getD, hoc]
                        · unfold readConvBiasBefore at hBiasRead
                          dsimp only at hBiasRead
                          cases hfpBi : findSoleProducerBefore g.nodes.toList idx bid with
                          | none => simp [hfpBi] at hBiasRead
                          | some biasNd =>
                            simp only [hfpBi] at hBiasRead
                            obtain ⟨jBi, hjBiLt, hjBiLen, midTyBi, hgetJBi, hJBiOut0⟩ := findSoleProducerBefore_some hfpBi
                            have hjBiSz : jBi < g.nodes.size := by simpa using hjBiLen
                            have hgetJBi' : g.nodes[jBi]'hjBiSz = biasNd := hgetJBi
                            split at hBiasRead
                            · rename_i bPay _ _ hJBiOp hJBiIn _
                              cases hBiF64 : bPay.toFloat64? with
                              | none => simp [hBiF64] at hBiasRead
                              | some bv =>
                                simp only [hBiF64] at hBiasRead
                                split at hBiasRead
                                · cases hBiasRead
                                · rename_i hBvEq
                                  have hBvEq' : bv.size = wTy.shape[0]! := by simpa [bne_iff_ne] using hBvEq
                                  simp only [Pure.pure, Except.pure, Except.ok.injEq] at hBiasRead; subst hBiasRead
                                  obtain ⟨biIns, tBi, hluBi, hEnvBi, hopBi⟩ :=
                                    evalNodes_take_node_at_j sem hwf hjBiLt hidx' (hgetJBi'.symm ▸ hJBiOut0) hevPre
                                  rw [hgetJBi', hJBiIn] at hluBi; rw [hgetJBi', hJBiOp] at hopBi
                                  simp only [lookupAll, Option.some.injEq] at hluBi; subst hluBi
                                  rw [hgetJC', hCI] at hluC
                                  cases hEnvX : envIdx inXId with
                                  | none => simp [lookupAll, hEnvX] at hluC
                                  | some tx =>
                                    simp only [lookupAll, hEnvX, hEnvW, hEnvBi, Option.some.injEq] at hluC; subst hluC
                                    exact ⟨tx, rfl, Or.inr ⟨bPay, midTyBi, tBi, hBiF64, hBvEq', hopBi, rfl⟩⟩
                            · cases hBiasRead
                      obtain ⟨tx, hEnvX, hInsSpec⟩ := hxAndIns
                      unfold evalNode at hevI
                      rw [hIOp, hIIn, hIOut] at hevI
                      simp only [lookupAll, hEnvC, hEnvS, hEnvB, hEnvM, hEnvV, List.map_cons, List.map_nil] at hevI
                      cases hopI : sem.evalOp (.batchNorm eps) [tc, tS, tB, tM, tV] [convOutTy] with
                      | none => simp [hopI] at hevI
                      | some outI =>
                        simp only [hopI] at hevI
                        match outI, hevI with
                        | [ty], hevI =>
                          split at hevI
                          · rename_i hsmI; simp only [Option.some.injEq] at hevI; subst hevI
                            obtain ⟨wNew, bNew, hwNewSh, hbNewSh, hwNewEv, hbNewEv, hFusedConv⟩ :=
                              hlaw kh kw sh sw pads groups hasBias eps
                                wPay scalePay bnBPay meanPay varPay wTy scTy bnBTy mTy vTy convOutTy
                                wF64Orig convBiasOrig scale bVec mean variance folded.1 folded.2
                                qEps wOrig bOrig scaleR bnBR meanR varR invStdR factorR bnShiftR wNewR bNewR
                                tx tw tS tB tM tV tc ty cIns
                                hWShape4 hEpsR hWF64 hWOrigR hBOrigR hopW hInsSpec
                                hScF64 hBF64 hMF64 hVF64 hScR' hBR' hMR' hVR' hWNewR hBNewR hAffRat
                                hopS hopB hopM hopV hopC hopI
                            let envPre1 := Env.set envIdx g.nextValueId wNew
                            let envPre2 := Env.set envPre1 (g.nextValueId + 1) bNew
                            have hwNewEv' : sem.evalOp (.core (.const (.f32 folded.1))) [] [{ shape := wTy.shape, dtype := .f32 }] = some [wNew] := hwNewEv
                            have hbNewEv' : sem.evalOp (.core (.const (.f32 folded.2))) [] [{ shape := #[wTy.shape[0]!], dtype := .f32 }] = some [bNew] := hbNewEv
                            have hWNodeEv : evalNode sem envIdx newWNode = some envPre1 := by
                              unfold evalNode
                              dsimp only [newWNode]
                              simp only [lookupAll, List.map_cons, List.map_nil, hwNewEv', shapesMatch,
                                hwNewSh, beq_self_eq_true, Bool.and_self, ↓reduceIte, bindOutputs, envPre1]
                            have hBNodeEv : evalNode sem envPre1 newBNode = some envPre2 := by
                              unfold evalNode
                              dsimp only [newBNode]
                              simp only [lookupAll, List.map_cons, List.map_nil, hbNewEv', shapesMatch,
                                hbNewSh, beq_self_eq_true, Bool.and_self, ↓reduceIte, bindOutputs, envPre2]
                            have hPreEv : evalNodes sem envIdx [newWNode, newBNode] = some envPre2 := by
                              simp only [evalNodes, hWNodeEv, hBNodeEv]
                            have hxNe1 : (inXId == g.nextValueId) = false :=
                              beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (nextValueId_gt_allDefinedIds g hinXDef))
                            have hxNe2 : (inXId == g.nextValueId + 1) = false :=
                              beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (Nat.lt_succ_of_lt (nextValueId_gt_allDefinedIds g hinXDef)))
                            have hwNe : (g.nextValueId == g.nextValueId + 1) = false :=
                              beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (Nat.lt_succ_self g.nextValueId))
                            have hNewEv : evalNode sem envPre2 { g.nodes[idx] with
                                name := convNd.name
                                op := .core (.conv kh kw sh sw pads groups true .none)
                                inputs := #[inXId, g.nextValueId, g.nextValueId + 1] } =
                                some (bindOutputs envPre2 [(bnOutId, convOutTy)] [ty]) := by
                              unfold evalNode; dsimp only; rw [hIOut]
                              simp only [lookupAll, envPre2, envPre1, Env.set, hxNe2, hxNe1, hwNe,
                                beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hEnvX,
                                List.map_cons, List.map_nil, hFusedConv, hsmI]
                            refine ⟨envPre2, bindOutputs envPre2 [(bnOutId, convOutTy)] [ty], hPreEv, hNewEv, ?_⟩
                            intro v hv
                            have hvNe1 : (v == g.nextValueId) = false :=
                              beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (nextValueId_gt_allDefinedIds g hv))
                            have hvNe2 : (v == g.nextValueId + 1) = false :=
                              beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (Nat.lt_succ_of_lt (nextValueId_gt_allDefinedIds g hv)))
                            exact bindOutputs_agree envIdx envPre2 [(bnOutId, convOutTy)] [ty] v
                              (by simp [envPre2, envPre1, Env.set, hvNe2, hvNe1])
                          · cases hevI
                        | [], hevI | _ :: _ :: _, hevI => simp [shapesMatch] at hevI
                    intro env outs hout
                    exact evalGraph_dce sem _ hwfPre env outs (hsemPre env outs hout)
                  cases hPayEq : wPay with
                  | quant _ => rw [hPayEq] at hmatch; cases hmatch
                  | f32 _ | fp16 _ =>
                    rw [hPayEq] at hmatch; dsimp only at hmatch
                    split at hmatch
                    · cases hmatch
                    · rename_i hWShape4Ne
                      have hWShape4 : wTy.shape.size = 4 := by
                        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hWShape4Ne; exact hWShape4Ne
                      cases hWF64 : wPay.toFloat64? with
                      | none => rw [hPayEq] at hWF64; simp [hWF64] at hmatch
                      | some wF64Orig =>
                        have hWF64' : (match hPayEq with | _ => wPay).toFloat64? = some wF64Orig := hWF64
                        rw [← hPayEq] at hmatch
                        simp only [hWF64] at hmatch
                        split at hmatch
                        · cases hmatch
                        · rename_i hNotBad
                          have hNotBad' : (wTy.shape[0]! == 0 || wF64Orig.isEmpty || wF64Orig.size % wTy.shape[0]! != 0) = false :=
                            Bool.eq_false_iff.mpr hNotBad
                          obtain ⟨convBiasOrig, hBiasRead, hmatch⟩ := except_bind_ok_f hmatch
                          obtain ⟨⟨scalePay, scale⟩, hScR, hmatch⟩ := except_bind_ok_f hmatch
                          obtain ⟨⟨bnBPay, bVec⟩, hBR, hmatch⟩ := except_bind_ok_f hmatch
                          obtain ⟨⟨meanPay, mean⟩, hMR, hmatch⟩ := except_bind_ok_f hmatch
                          obtain ⟨⟨varPay, variance⟩, hVR, hmatch⟩ := except_bind_ok_f hmatch
                          obtain ⟨⟨factor, bnBiasShift⟩, hAff, hmatch⟩ := except_bind_ok_f hmatch
                          cases hmatch
                          exact hStep wF64Orig hWShape4 hWF64 hNotBad' convBiasOrig hBiasRead
                            scalePay bnBPay meanPay varPay scale bVec mean variance factor bnBiasShift
                            hScR hBR hMR hVR hAff
                · cases hmatch
        · cases hmatch
  · cases hmatch

private theorem fuseConvBatchNormLoop_wf (fuel : Nat) (g g' : SSAGraph HighOp) (acc cnt : Nat)
    (hwf : WellFormed g) (h : fuseConvBatchNormLoop fuel g acc = .ok (g', cnt)) :
    WellFormed g' := by
  induction fuel generalizing g acc with
  | zero => cases h; exact hwf
  | succ f ih =>
    unfold fuseConvBatchNormLoop at h
    obtain ⟨opt, hstep, hrest⟩ := except_bind_ok_f h
    cases opt with
    | none => cases hrest; exact hwf
    | some g1 => exact ih g1 (acc + 1) (fuseConvBatchNormStep_wf hwf hstep) hrest

private theorem fuseConvBatchNormLoop_sem {α : Type} (sem : OpSemantics HighOp α)
    (hlaw : ConvBatchNormFusionLaw sem)
    (fuel : Nat) (g g' : SSAGraph HighOp) (acc cnt : Nat)
    (hwf : WellFormed g) (hExact : GraphExactBnFoldsAux fuel g)
    (h : fuseConvBatchNormLoop fuel g acc = .ok (g', cnt)) :
    SemRefines sem g g' := by
  induction fuel generalizing g acc with
  | zero => cases h; intro env outs hout; exact hout
  | succ f ih =>
    unfold fuseConvBatchNormLoop at h
    obtain ⟨opt, hstep, hrest⟩ := except_bind_ok_f h
    cases opt with
    | none => cases hrest; intro env outs hout; exact hout
    | some g1 =>
      have hwf1 := fuseConvBatchNormStep_wf hwf hstep
      have hsem1 := fuseConvBatchNormStep_sem sem hlaw hwf hExact.1 hstep
      have hsem2 := ih g1 (acc + 1) hwf1 (hExact.2 g1 hstep) hrest
      intro env outs hout; exact hsem2 env outs (hsem1 env outs hout)

private theorem ruleFuseConvGelu_preservesWF : ruleFuseConvGelu.PreservesWF := by
  intro g g' hwf happ
  unfold ruleFuseConvGelu at happ
  obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatch_some happ
  have hidx' : idx < g.nodes.size := by simpa using hidx
  simp only [Nat.zero_add] at hmatch
  rw [show g.nodes.toList[idx] = g.nodes[idx] from rfl] at hmatch
  split at hmatch
  · rename_i inId _ geluOutTy _ _ _
    split at hmatch
    · cases hfp : findSoleProducerBefore g.nodes.toList idx inId with
      | none => simp [hfp] at hmatch
      | some convNd =>
        simp only [hfp] at hmatch
        obtain ⟨j, hjLt, hjLen, _, hgetJ, _⟩ := findSoleProducerBefore_some hfp
        have hjSz : j < g.nodes.size := by simpa using hjLen
        have hgetJ' : g.nodes[j]'hjSz = convNd := hgetJ
        split at hmatch
        · rename_i kh kw sh sw pads groups hasBias _ _ _ _
          split at hmatch
          · simp only [Option.some.injEq] at hmatch; subst hmatch
            apply rewriteNodeInPlace_preservesWF hwf hidx'
              (.core (.conv kh kw sh sw pads groups hasBias (.lut .gelu))) convNd.inputs (some convNd.name)
            intro v hv
            exact allDefinedIdsBefore_mono_f (Nat.le_of_lt hjLt)
              (hwf.defBeforeUse j hjSz v (by rw [hgetJ']; exact hv))
          · cases hmatch
        · cases hmatch
    · cases hmatch
  · cases hmatch

private theorem ruleFuseConvGelu_preservesSem {α : Type} (sem : OpSemantics HighOp α)
    (hlaw : ConvGeluFusionLaw sem) : ruleFuseConvGelu.PreservesSem sem := by
  intro g g' hwf happ
  unfold ruleFuseConvGelu at happ
  obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatch_some happ
  have hidx' : idx < g.nodes.size := by simpa using hidx
  simp only [Nat.zero_add] at hmatch
  rw [show g.nodes.toList[idx] = g.nodes[idx] from rfl] at hmatch
  split at hmatch
  · rename_i inId outId geluOutTy hIOp hIIn hIOut
    split at hmatch
    · cases hfp : findSoleProducerBefore g.nodes.toList idx inId with
      | none => simp [hfp] at hmatch
      | some convNd =>
        simp only [hfp] at hmatch
        obtain ⟨j, hjLt, hjLen, midTy, hgetJ, hJOut0⟩ := findSoleProducerBefore_some hfp
        have hjSz : j < g.nodes.size := by simpa using hjLen
        have hgetJ' : g.nodes[j]'hjSz = convNd := hgetJ
        split at hmatch
        · rename_i kh kw sh sw pads groups hasBias _ convOutTy hJOp hJOut1
          split at hmatch
          · rename_i hcond
            simp only [Bool.and_eq_true] at hcond
            have hTyEq : convOutTy = geluOutTy := tensorType_eq_of_beq_f hcond.1.1
            have hMidEq : midTy = convOutTy := by
              rw [hJOut0] at hJOut1; exact congrArg Prod.snd (List.cons.inj hJOut1).1
            simp only [Option.some.injEq] at hmatch; subst hmatch
            apply rewriteNodeInPlace_preservesSem sem hidx'
              (.core (.conv kh kw sh sw pads groups hasBias (.lut .gelu))) convNd.inputs (some convNd.name)
            intro env envIdx envAfter _ hevPre hevI
            obtain ⟨convIns, c, hluJ, hEnvIn, hopJ⟩ :=
              evalNodes_take_node_at_j sem hwf hjLt hidx' (hgetJ'.symm ▸ hJOut0) hevPre
            rw [hgetJ'] at hluJ hopJ; rw [hJOp, hMidEq] at hopJ
            unfold evalNode at hevI ⊢
            rw [hIOp, hIIn, hIOut] at hevI; rw [hIOut]
            simp only [lookupAll, hEnvIn, List.map_cons, List.map_nil] at hevI
            cases hopI : sem.evalOp (.gelu .exact) [c] [geluOutTy] with
            | none => simp [hopI] at hevI
            | some outI =>
              simp only [hopI] at hevI
              match outI, hevI with
              | [y], hevI =>
                split at hevI
                · rename_i hsmI; simp only [Option.some.injEq] at hevI; subst hevI
                  have hfused := hlaw kh kw sh sw pads groups hasBias convIns c y convOutTy geluOutTy hTyEq hopJ hopI
                  simp only [hluJ, List.map_cons, List.map_nil, hfused, hsmI, ↓reduceIte]
                · cases hevI
              | [], hevI | _ :: _ :: _, hevI => simp [shapesMatch] at hevI
          · cases hmatch
        · cases hmatch
    · cases hmatch
  · cases hmatch

theorem fuseConvGeluPass_sound : S_fuseConvGeluPass := by
  intro α sem hGelu g hwf
  rw [show (fuseConvGeluPass g).1 = dce (applyRewrites (g.nodes.size + 1) [ruleFuseConvGelu] g) by
    unfold fuseConvGeluPass; dsimp only; rw [applyRewritesCounted_fst]]
  have hrules : ∀ r ∈ [ruleFuseConvGelu], r.PreservesWF ∧ r.PreservesSem sem := by
    rintro r hr; simp only [List.mem_singleton] at hr; subst hr
    exact ⟨ruleFuseConvGelu_preservesWF, ruleFuseConvGelu_preservesSem sem hGelu⟩
  have hrew := evalGraph_applyRewrites sem (g.nodes.size + 1) [ruleFuseConvGelu] hrules
  intro env outs hout
  exact evalGraph_dce sem _ (hrew.1 g hwf) env outs (hrew.2 g hwf env outs hout)

theorem highFuse_wf : WF_highFuse := by
  intro g g' bnCnt geluCnt hwf h
  unfold highFuse at h
  obtain ⟨⟨g1, bn1⟩, h1, hret⟩ := except_bind_ok_f h
  dsimp only at hret
  cases h2 : fuseConvGeluPass g1 with
  | mk g2 gelu2 =>
    rw [h2] at hret
    cases hret
    have hwf1 : WellFormed g1 := fuseConvBatchNormLoop_wf _ g g1 0 bnCnt hwf h1
    have hg2 : g2 = dce (applyRewrites (g1.nodes.size + 1) [ruleFuseConvGelu] g1) := by
      have hfst := congrArg Prod.fst h2.symm
      simpa [fuseConvGeluPass, applyRewritesCounted_fst] using hfst
    rw [hg2]
    obtain ⟨sem, hGelu, _⟩ := highFusionLawsInhabited
    have hrules : ∀ r ∈ [ruleFuseConvGelu], r.PreservesWF ∧ r.PreservesSem sem := by
      rintro r hr; simp only [List.mem_singleton] at hr; subst hr
      exact ⟨ruleFuseConvGelu_preservesWF, ruleFuseConvGelu_preservesSem sem hGelu⟩
    exact wellFormed_dce _ ((evalGraph_applyRewrites sem (g1.nodes.size + 1) [ruleFuseConvGelu] hrules).1 g1 hwf1)

theorem highFuse_sound : S_highFuse := by
  intro α sem hBn hGelu g g' bnCnt geluCnt hwf hExact h
  unfold highFuse at h
  obtain ⟨⟨g1, bn1⟩, h1, hret⟩ := except_bind_ok_f h
  dsimp only at hret
  cases h2 : fuseConvGeluPass g1 with
  | mk g2 gelu2 =>
    rw [h2] at hret
    cases hret
    have hwf1 : WellFormed g1 := fuseConvBatchNormLoop_wf _ g g1 0 bnCnt hwf h1
    have hsem1 : SemRefines sem g g1 := fuseConvBatchNormLoop_sem sem hBn _ g g1 0 bnCnt hwf hExact h1
    have hsem2 : SemRefines sem g1 g2 := by
      have hfst : g2 = (fuseConvGeluPass g1).1 := congrArg Prod.fst h2.symm
      rw [hfst]; exact fuseConvGeluPass_sound sem hGelu g1 hwf1
    intro env outs hout
    exact hsem2 env outs (hsem1 env outs hout)

-- ============================================================================
-- 6. Bit-Exact `coreFp16Sem` Proofs (Group 1) & E2E Concurrent HWX Composition
-- ============================================================================

-- 6a. `q15ToFp16` normalization & non-NaN properties

private theorem uint16_eq_of_toNat_eq {a b : UInt16} (h : a.toNat = b.toNat) : a = b :=
  UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem nat_log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; simp
  · exact (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le ha) h)

private theorem uint16_exp_ne_31_of_and_ne {v : UInt16} (hfin : (v &&& 0x7c00) ≠ 0x7c00) :
    ((v >>> 10) &&& 0x1f).toNat ≠ 31 := by
  intro h31
  apply hfin
  apply uint16_eq_of_toNat_eq
  rw [UInt16.toNat_and]
  change (v.toNat &&& 0x7c00) = 0x7c00
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases h10 : 10 ≤ i ∧ i < 15
  · have hbit : Nat.testBit (((v >>> 10) &&& 0x1f).toNat) (i - 10) = true := by
      rw [h31]
      have hdec : ∀ j : Nat, j < 5 → Nat.testBit 31 j = true := by decide
      exact hdec (i - 10) (by omega)
    have hvBit : Nat.testBit v.toNat i = true := by
      simp only [UInt16.toNat_and, UInt16.toNat_shiftRight, Nat.testBit_and,
        Nat.testBit_shiftRight, Bool.and_eq_true] at hbit
      have hadd : 10 + (i - 10) = i := by omega
      rw [← hadd]; exact hbit.1
    have hmask : Nat.testBit 0x7c00 i = true := by
      have hdec : ∀ j : Nat, j < 15 → 10 ≤ j → Nat.testBit 0x7c00 j = true := by decide
      exact hdec i h10.2 h10.1
    rw [hvBit, hmask]; rfl
  · have hmask : Nat.testBit 0x7c00 i = false := by
      by_cases hlt16 : i < 16
      · have hdec : ∀ j : Nat, j < 16 → ¬(10 ≤ j ∧ j < 15) → Nat.testBit 0x7c00 j = false := by decide
        exact hdec i hlt16 h10
      · exact Nat.testBit_lt_two_pow (by
          have : 0x7c00 < 2 ^ 16 := by decide
          exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega : 16 ≤ i)))
    rw [hmask, Bool.and_false]

private theorem uint16_and_0x7c00_of_lt_1024 {f : Nat} (hf : f < 1024) :
    f.toUInt16 &&& 0x7c00 = 0 := by
  apply uint16_eq_of_toNat_eq
  rw [UInt16.toNat_and, UInt16.toNat_ofNat]
  change (f % 65536 &&& 0x7c00) = 0
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit, Nat.mod_eq_of_lt (by omega)]
  by_cases hlt10 : i < 10
  · have hmask : Nat.testBit 0x7c00 i = false := by
      have hdec : ∀ j : Nat, j < 10 → Nat.testBit 0x7c00 j = false := by decide
      exact hdec i hlt10
    rw [hmask, Bool.and_false]
  · have hfBit : Nat.testBit f i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hf (Nat.le_trans (show 1024 ≤ 2 ^ 10 by decide) (Nat.pow_le_pow_right (by omega) (by omega : 10 ≤ i))))
    rw [hfBit, Bool.false_and]

private theorem uint16_exp_shift_and_0x7c00 {e : Nat} (he1 : 1 ≤ e) (he2 : e < 31) :
    ((e.toUInt16 <<< 10) &&& 0x7c00) ≠ 0x7c00 ∧ ((e.toUInt16 <<< 10) &&& 0x7c00) ≠ 0 := by
  have hdecide : ∀ n : Nat, n < 31 → 1 ≤ n →
      ((n.toUInt16 <<< 10) &&& 0x7c00) ≠ 0x7c00 ∧ ((n.toUInt16 <<< 10) &&& 0x7c00) ≠ 0 := by
    decide
  exact hdecide e he2 he1

private theorem q15ToFp16_valid (a : MacAcc) :
    let u := q15ToFp16 a
    u = 0x0000 ∨ u = 0x7c00 ∨ u = 0xfc00 ∨ ((u &&& 0x7c00) ≠ 0x7c00 ∧ u ≠ 0x8000) := by
  unfold q15ToFp16
  dsimp only
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inl rfl)
    · split
      · exact Or.inr (Or.inr (Or.inl rfl))
      · split
        · exact Or.inl rfl
        · rename_i _ _ _ hValNe
          have hmPos : 0 < a.val.natAbs := by
            simp only [beq_iff_eq] at hValNe
            exact Int.natAbs_pos.mpr hValNe
          split
          · rename_i hmLt4
            apply Or.inr ∘ Or.inr ∘ Or.inr
            have hmCases : a.val.natAbs = 1 ∨ a.val.natAbs = 2 ∨ a.val.natAbs = 3 := by omega
            by_cases hneg : a.val < 0
            · simp only [hneg, ↓reduceIte]
              rcases hmCases with h1 | h2 | h3
              · rw [h1]; decide
              · rw [h2]; decide
              · rw [h3]; decide
            · simp only [hneg, ↓reduceIte]
              rcases hmCases with h1 | h2 | h3
              · rw [h1]; decide
              · rw [h2]; decide
              · rw [h3]; decide
          · rename_i hmGe4
            have hm4 : 4 ≤ a.val.natAbs := by omega
            let m := a.val.natAbs
            let k := Nat.log2 m
            have hkGe2 : 2 ≤ k := by
              have h1 : Nat.log2 4 ≤ Nat.log2 m := nat_log2_mono hm4
              have h2 : Nat.log2 4 = 2 := by decide
              omega
            have hmLo : 2 ^ k ≤ m := Nat.log2_self_le (by omega)
            have hmHi : m < 2 ^ (k + 1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self k)
            let pair : Nat × Nat :=
              if k ≤ 10 then (k - 1, m <<< (10 - k))
              else
                let s := k - 10
                let rounded := (m + (1 <<< (s - 1))) >>> s
                if rounded == 2048 then (k - 1 + 1, 1024) else (k - 1, rounded)
            have hPairBounds : 1 ≤ pair.1 ∧ 1024 ≤ pair.2 ∧ pair.2 < 2048 := by
              dsimp only [pair]
              split
              · rename_i hkLe10
                refine ⟨by omega, ?_, ?_⟩
                · rw [Nat.shiftLeft_eq]
                  have hpow : 2 ^ k * 2 ^ (10 - k) = 1024 := by
                    rw [← Nat.pow_add, Nat.add_sub_cancel' hkLe10]
                  have := Nat.mul_le_mul_right (2 ^ (10 - k)) hmLo
                  omega
                · rw [Nat.shiftLeft_eq]
                  have hpow : 2 ^ (k + 1) * 2 ^ (10 - k) = 2048 := by
                    rw [← Nat.pow_add, show k + 1 + (10 - k) = 11 by omega]
                  have hpos : 0 < 2 ^ (10 - k) := Nat.pow_pos (by omega)
                  have := Nat.mul_lt_mul_of_pos_right hmHi hpos
                  omega
              · rename_i hkGt10
                have hsGe1 : 1 ≤ k - 10 := by omega
                let s := k - 10
                have h2sPos : 0 < 2 ^ s := Nat.pow_pos (by omega)
                have hpowLo : 1024 * 2 ^ s = 2 ^ k := by
                  have : 1024 = 2 ^ 10 := by decide
                  rw [this, ← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
                have hpowHi : 2048 * 2 ^ s = 2 ^ (k + 1) := by
                  have : 2048 = 2 ^ 11 := by decide
                  rw [this, ← Nat.pow_add, show 11 + s = k + 1 by omega]
                have hhalfLt : 1 <<< (s - 1) < 2 ^ s := by
                  rw [Nat.shiftLeft_eq, Nat.one_mul]
                  exact Nat.pow_lt_pow_right (by omega) (by omega)
                have hRGe : 1024 ≤ (m + (1 <<< (s - 1))) >>> s := by
                  rw [Nat.shiftRight_eq_div_pow]
                  exact (Nat.le_div_iff_mul_le h2sPos).mpr (by
                    calc 1024 * 2 ^ s = 2 ^ k := hpowLo
                      _ ≤ m := hmLo
                      _ ≤ m + (1 <<< (s - 1)) := Nat.le_add_right _ _)
                have hRLe : (m + (1 <<< (s - 1))) >>> s ≤ 2048 := by
                  rw [Nat.shiftRight_eq_div_pow]
                  have hlt : (m + (1 <<< (s - 1))) / 2 ^ s < 2049 :=
                    (Nat.div_lt_iff_lt_mul h2sPos).mpr (by
                      have h2049 : 2049 * 2 ^ s = 2048 * 2 ^ s + 2 ^ s := by
                        show (2048 + 1) * 2 ^ s = _; rw [Nat.add_mul, Nat.one_mul]
                      omega)
                  omega
                split
                · exact ⟨by omega, by omega, by omega⟩
                · rename_i hne2048
                  have hne : (m + (1 <<< (s - 1))) >>> s ≠ 2048 := by simpa [s] using hne2048
                  exact ⟨by omega, hRGe, Nat.lt_of_le_of_ne hRLe hne⟩
            change let sign : UInt16 := if a.val < 0 then 0x8000 else 0x0000
              let u := if pair.1 ≥ 31 then sign ||| 0x7c00 else sign ||| (pair.1.toUInt16 <<< 10) ||| (pair.2 - 1024).toUInt16
              u = 0x0000 ∨ u = 0x7c00 ∨ u = 0xfc00 ∨ ((u &&& 0x7c00) ≠ 0x7c00 ∧ u ≠ 0x8000)
            dsimp only
            split
            · by_cases hneg : a.val < 0
              · simp only [hneg, ↓reduceIte]; exact Or.inr (Or.inr (Or.inl (by decide)))
              · simp only [hneg, ↓reduceIte]; exact Or.inr (Or.inl (by decide))
            · rename_i hexpLt31
              apply Or.inr ∘ Or.inr ∘ Or.inr
              have hfLt : pair.2 - 1024 < 1024 := by omega
              have hSignAnd : ((if a.val < 0 then (0x8000 : UInt16) else 0x0000) &&& (0x7c00 : UInt16)) = 0 := by
                by_cases hneg : a.val < 0 <;> simp [hneg] <;> decide
              have hfAnd : ((pair.2 - 1024).toUInt16 &&& (0x7c00 : UInt16)) = 0 := uint16_and_0x7c00_of_lt_1024 hfLt
              have hMask : (((if a.val < 0 then (0x8000 : UInt16) else 0x0000) |||
                  (pair.1.toUInt16 <<< 10) ||| (pair.2 - 1024).toUInt16) &&& (0x7c00 : UInt16)) =
                  ((pair.1.toUInt16 <<< 10) &&& (0x7c00 : UInt16)) := by
                apply uint16_eq_of_toNat_eq
                apply Nat.eq_of_testBit_eq
                intro i
                simp only [UInt16.toNat_and, UInt16.toNat_or, Nat.testBit_and, Nat.testBit_or]
                have hs0 : (Nat.testBit (if a.val < 0 then (0x8000 : UInt16) else 0x0000).toNat i &&
                    Nat.testBit (0x7c00 : UInt16).toNat i) = false := by
                  have h := congrArg (fun x : UInt16 => Nat.testBit x.toNat i) hSignAnd
                  simpa [UInt16.toNat_and, Nat.testBit_and] using h
                have hf0 : (Nat.testBit (pair.2 - 1024).toUInt16.toNat i &&
                    Nat.testBit (0x7c00 : UInt16).toNat i) = false := by
                  have h := congrArg (fun x : UInt16 => Nat.testBit x.toNat i) hfAnd
                  simpa [UInt16.toNat_and, Nat.testBit_and] using h
                cases hbit : Nat.testBit (0x7c00 : UInt16).toNat i <;> simp_all
              have ⟨hNeInf, hNeZero⟩ := uint16_exp_shift_and_0x7c00 hPairBounds.1 (by omega)
              refine ⟨by rw [hMask]; exact hNeInf, ?_⟩
              intro hEqNeg0
              have hAnd := congrArg (fun x : UInt16 => x &&& 0x7c00) hEqNeg0
              rw [hMask] at hAnd
              exact hNeZero (hAnd.trans (by decide))

private theorem neNorm_eq_of_valid {u : UInt16}
    (hu : u = 0x0000 ∨ u = 0x7c00 ∨ u = 0xfc00 ∨ ((u &&& 0x7c00) ≠ 0x7c00 ∧ u ≠ 0x8000)) :
    neNorm u = u := by
  unfold neNorm
  rcases hu with rfl | rfl | rfl | ⟨hfin, hne⟩
  · decide
  · decide
  · decide
  · have hne1 : (u == 0x8000) = false := by simp [hne]
    have hne2 : ((u &&& 0x7c00) == 0x7c00) = false := by simp [hfin]
    simp [hne1, hne2]

private theorem f16ToExtRaw_eq_f16ToExt_of_fin_norm {v : UInt16}
    (hfin : (v &&& 0x7c00) ≠ 0x7c00) (hneNeg0 : v ≠ 0x8000) :
    f16ToExtRaw v = f16ToExt v := by
  have hnorm : neNorm v = v := neNorm_eq_of_valid (Or.inr (Or.inr (Or.inr ⟨hfin, hneNeg0⟩)))
  unfold f16ToExtRaw f16ToExt
  rw [hnorm]
  have hZeroIff : ((v &&& 0x7fff) == 0) = (v == 0) := by
    by_cases hv0 : v = 0
    · subst hv0; decide
    · have h1 : (v == 0) = false := by simp [hv0]
      have h2 : ((v &&& 0x7fff) == 0) = false := by
        simp only [beq_eq_false_iff_ne]
        intro hand
        have hcases : v = 0 ∨ v = 0x8000 := by
          have hb := congrArg UInt16.toBitVec hand
          have hlo : v.toNat % 32768 = 0 := by
            have := congrArg UInt16.toNat hand
            simpa [UInt16.toNat_and, Nat.and_two_pow_sub_one_eq_mod (n := 15)] using this
          have hlt := v.toNat_lt
          have hvCases : v.toNat = 0 ∨ v.toNat = 32768 := by omega
          rcases hvCases with h0 | h8
          · exact Or.inl (uint16_eq_of_toNat_eq h0)
          · exact Or.inr (uint16_eq_of_toNat_eq h8)
        rcases hcases with h0 | h8
        · exact hv0 h0
        · exact hneNeg0 h8
      rw [h1, h2]
  rw [hZeroIff]
  dsimp only
  by_cases hv0 : (v == 0) = true
  · simp only [hv0, ↓reduceIte]
  · have hexpNe31 : (((v >>> 10) &&& 0x1f).toNat == 31) = false :=
      beq_eq_false_iff_ne.mpr (uint16_exp_ne_31_of_and_ne hfin)
    simp only [hv0, hexpNe31, Bool.false_eq_true, ↓reduceIte]

private theorem preScale_ge_one_props {p : UInt16}
    (hfin : isFiniteNormF16 p = true) (hge : (p &&& 0x7fff) ≥ 0x3c00) :
    (p &&& 0x7c00) ≠ 0x7c00 ∧ p ≠ 0x8000 ∧
    (f16ToExt p).isInf = false ∧ 1024 ≤ (f16ToExt p).mant ∧ (-10 : Int) ≤ (f16ToExt p).exp := by
  unfold isFiniteNormF16 f16IsFinite at hfin
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hfin
  have hneInf : (p &&& 0x7c00) ≠ 0x7c00 := hfin.1
  have hnorm : neNorm p = p := hfin.2
  have hneNeg0 : p ≠ 0x8000 := by
    intro heq; subst heq; exact absurd hnorm (by decide)
  have hpNe0 : p ≠ 0 := by
    intro heq; subst heq; exact absurd hge (by decide)
  have hexpGe15 : 15 ≤ ((p >>> 10) &&& 0x1f).toNat := by
    have hmagGe : 0x3c00 ≤ (p &&& 0x7fff).toNat := hge
    have hmagEq : (p &&& 0x7fff).toNat = p.toNat % 32768 := by
      simpa [UInt16.toNat_and] using Nat.and_two_pow_sub_one_eq_mod p.toNat 15
    have hexpEq : ((p >>> 10) &&& 0x1f).toNat = (p.toNat % 32768) / 1024 := by
      have h1 : (p >>> 10).toNat = p.toNat / 1024 := by
        simp [UInt16.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
      have h2 : ((p >>> 10) &&& 0x1f).toNat = (p >>> 10).toNat % 32 := by
        simpa [UInt16.toNat_and] using Nat.and_two_pow_sub_one_eq_mod (p >>> 10).toNat 5
      rw [h2, h1]; omega
    omega
  have hexpLt31 : ((p >>> 10) &&& 0x1f).toNat < 31 := by
    have hlt32 : ((p >>> 10) &&& 0x1f).toNat < 32 := by
      have h2 : ((p >>> 10) &&& 0x1f).toNat = (p >>> 10).toNat % 32 := by
        simpa [UInt16.toNat_and] using Nat.and_two_pow_sub_one_eq_mod (p >>> 10).toNat 5
      rw [h2]; exact Nat.mod_lt _ (by omega)
    have hne31 := uint16_exp_ne_31_of_and_ne hneInf
    omega
  refine ⟨hneInf, hneNeg0, ?_, ?_, ?_⟩
  all_goals
    unfold f16ToExt
    rw [hnorm]
    have h0 : (p == 0) = false := beq_eq_false_iff_ne.mpr hpNe0
    have h31 : (((p >>> 10) &&& 0x1f).toNat == 31) = false := beq_eq_false_iff_ne.mpr (by omega)
    have h0e : (((p >>> 10) &&& 0x1f).toNat == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp only [h0, h31, h0e, Bool.false_eq_true, ↓reduceIte]
    try omega

private theorem clampExt_extMul_inf_raw_eq (s : Bool) {p : ExtF16}
    (hfin : p.isInf = false) (hmant : 1024 ≤ p.mant) (hexp : (-10 : Int) ≤ p.exp) :
    clampExt (extMul (extInf s) p) =
      clampExt (extMul { sign := s, isInf := false, mant := 1024, exp := 6 } p) := by
  have hmNe0 : p.mant ≠ 0 := by omega
  have hLHS : clampExt (extMul (extInf s) p) = extInf (s != p.sign) := by
    simp [extMul, extInf, clampExt, hfin, hmNe0]
  rw [hLHS]
  unfold extMul
  have h1024Ne0 : (1024 == 0) = false := rfl
  have hmNe0B : (p.mant == 0) = false := beq_eq_false_iff_ne.mpr hmNe0
  simp only [hfin, Bool.false_eq_true, ↓reduceIte, h1024Ne0, hmNe0B, Bool.or_false]
  unfold normRtaz
  have hprodGe : 1048576 ≤ 1024 * p.mant := by omega
  have hprodNe0 : (1024 * p.mant == 0) = false := by simp; omega
  simp only [hprodNe0, Bool.false_eq_true, ↓reduceIte]
  let m := 1024 * p.mant
  let msb := Nat.log2 m
  have hmsbGe20 : 20 ≤ msb := by
    have h1 : Nat.log2 1048576 ≤ Nat.log2 m := nat_log2_mono hprodGe
    have h2 : Nat.log2 1048576 = 20 := by decide
    omega
  have hNotLe10 : ¬(Nat.log2 (1024 * p.mant) ≤ 10) := by change ¬(msb ≤ 10); omega
  simp only [hNotLe10, ↓reduceIte]
  let shift := msb - 10
  have hshiftGe10 : 10 ≤ shift := by omega
  have h2shPos : 0 < 2 ^ shift := Nat.pow_pos (by omega)
  have hmLo : 2 ^ msb ≤ m := Nat.log2_self_le (by omega)
  have hqGe : 1024 ≤ (m + (1 <<< (shift - 1))) >>> shift := by
    rw [Nat.shiftRight_eq_div_pow]
    have hpow : 1024 * 2 ^ shift = 2 ^ msb := by
      have : 1024 = 2 ^ 10 := by decide
      rw [this, ← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    exact (Nat.le_div_iff_mul_le h2shPos).mpr (by
      calc 1024 * 2 ^ shift = 2 ^ msb := hpow
        _ ≤ m := hmLo
        _ ≤ m + (1 <<< (shift - 1)) := Nat.le_add_right _ _)
  split
  · rename_i hq2048
    have hqShiftNe : ((m + (1 <<< (shift - 1))) >>> shift >>> 1) ≠ 0 := by
      rw [Nat.shiftRight_eq_div_pow]; omega
    unfold clampExt
    have hge6 : (6 + p.exp + (shift : Int) + 1) ≥ 6 := by omega
    dsimp only [shift, msb, m] at hqShiftNe hge6
    simp [hqShiftNe, hge6]
  · unfold clampExt
    have hqNe : (m + (1 <<< (shift - 1))) >>> shift ≠ 0 := by omega
    have hge6 : (6 + p.exp + (shift : Int)) ≥ 6 := by omega
    dsimp only [shift, msb, m] at hqNe hge6
    simp [hqNe, hge6]

private theorem lutTable_eval_fromConv_eq (tbl : LutTable) (preScale : UInt16) (a : MacAcc)
    (hSc : (preScale == 0x3c00 || (isFiniteNormF16 preScale && (preScale &&& 0x7fff) >= 0x3c00)) = true) :
    tbl.eval preScale none (q15ToFp16 a) true = tbl.eval preScale none (q15ToFp16 a) false := by
  have hu := q15ToFp16_valid a
  have hnorm : neNorm (q15ToFp16 a) = q15ToFp16 a := neNorm_eq_of_valid hu
  have hxEq :
      (let x0 := f16ToExt (neNorm (q15ToFp16 a))
       if preScale == 0x3c00 then x0 else clampExt (extMul x0 (f16ToExt preScale))) =
      (if preScale == 0x3c00 then f16ToExt (q15ToFp16 a)
       else clampExt (extMul (f16ToExtRaw (q15ToFp16 a)) (f16ToExtRaw preScale))) := by
    dsimp only
    rw [hnorm]
    by_cases h1 : preScale == 0x3c00
    · simp [h1]
    · simp only [h1, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hSc
      simp only [h1, Bool.false_eq_true, ↓reduceIte]
      have ⟨hpFin, hpNeNeg0, hpNotInf, hpMant, hpExp⟩ := preScale_ge_one_props hSc.1 hSc.2
      rw [f16ToExtRaw_eq_f16ToExt_of_fin_norm hpFin hpNeNeg0]
      rcases hu with h0 | hPosInf | hNegInf | ⟨huFin, huNeNeg0⟩
      · rw [h0]
        have : f16ToExtRaw 0x0000 = f16ToExt 0x0000 := by decide
        rw [this]
      · rw [hPosInf]
        have h1 : f16ToExt 0x7c00 = extInf false := by decide
        have h2 : f16ToExtRaw 0x7c00 = { sign := false, isInf := false, mant := 1024, exp := 6 } := by decide
        rw [h1, h2]
        exact clampExt_extMul_inf_raw_eq false hpNotInf hpMant hpExp
      · rw [hNegInf]
        have h1 : f16ToExt 0xfc00 = extInf true := by decide
        have h2 : f16ToExtRaw 0xfc00 = { sign := true, isInf := false, mant := 1024, exp := 6 } := by decide
        rw [h1, h2]
        exact clampExt_extMul_inf_raw_eq true hpNotInf hpMant hpExp
      · rw [f16ToExtRaw_eq_f16ToExt_of_fin_norm huFin huNeNeg0]
  have hArgEq :
      (if true = true then
        let x0 := f16ToExt (neNorm (q15ToFp16 a))
        if preScale == 0x3c00 then x0 else clampExt (extMul x0 (f16ToExt preScale))
      else
        match (none : Option UInt16) with
        | some sh =>
          let xRaw := q15ToFp16 (macAdd (biasToQ15 (neNorm (q15ToFp16 a))) (biasToQ15 (neNorm sh)))
          let x0 := f16ToExt xRaw
          if preScale == 0x3c00 then x0 else clampExt (extMul x0 (f16ToExt preScale))
        | none =>
          if preScale == 0x3c00 then f16ToExt (q15ToFp16 a)
          else clampExt (extMul (f16ToExtRaw (q15ToFp16 a)) (f16ToExtRaw preScale))) =
      (if false = true then
        let x0 := f16ToExt (neNorm (q15ToFp16 a))
        if preScale == 0x3c00 then x0 else clampExt (extMul x0 (f16ToExt preScale))
      else
        match (none : Option UInt16) with
        | some sh =>
          let xRaw := q15ToFp16 (macAdd (biasToQ15 (neNorm (q15ToFp16 a))) (biasToQ15 (neNorm sh)))
          let x0 := f16ToExt xRaw
          if preScale == 0x3c00 then x0 else clampExt (extMul x0 (f16ToExt preScale))
        | none =>
          if preScale == 0x3c00 then f16ToExt (q15ToFp16 a)
          else clampExt (extMul (f16ToExtRaw (q15ToFp16 a)) (f16ToExtRaw preScale))) := hxEq
  unfold LutTable.eval
  rw [hArgEq]

-- 6b. `convAct_bitExact_coreFp16Sem`

private theorem bitExact_convAct_desc {neAct : NeActSpec} {convAct : ConvActivation} {actOp : NeActOpDesc}
    (hAct : neActToConvAct neAct = some convAct)
    (hBit : isBitExactConvAct neAct = true)
    (hExt : extractNeActOp? neAct = some actOp) :
    ∃ actDesc : ConvActDesc,
      extractConvAct? convAct = some actDesc ∧
      actDesc.inputShift? = none ∧
      ∀ a : MacAcc, actDesc.eval (q15ToFp16 a) = actOp.eval (q15ToFp16 a) := by
  unfold isBitExactConvAct at hBit
  rw [hExt] at hBit
  cases neAct with
  | copy => simp [neActToConvAct] at hAct
  | relu =>
    simp only [neActToConvAct, Option.some.injEq] at hAct; subst hAct
    simp only [extractNeActOp?, Option.some.injEq] at hExt; subst hExt
    exact ⟨.relu, rfl, rfl, fun _ => rfl⟩
  | lut lspec =>
    simp only [neActToConvAct, Option.some.injEq] at hAct; subst hAct
    cases actOp with
    | copy => cases hBit
    | relu =>
      exfalso
      cases lspec <;> simp [extractNeActOp?] at hExt
      all_goals
        try (rcases hExt with ⟨_, hExt⟩)
        repeat (first | cases hExt | split at hExt)
    | relu6 => exact ⟨.lut .relu6, by simp [extractConvAct?, hExt], rfl, fun _ => rfl⟩
    | clip lo hi => exact ⟨.lut (.clip lo hi), by simp [extractConvAct?, hExt], rfl, fun _ => rfl⟩
    | abs => exact ⟨.lut .abs, by simp [extractConvAct?, hExt], rfl, fun _ => rfl⟩
    | sign => exact ⟨.lut .sign, by simp [extractConvAct?, hExt], rfl, fun _ => rfl⟩
    | threshold a => exact ⟨.lut (.threshold a), by simp [extractConvAct?, hExt], rfl, fun _ => rfl⟩
    | thresholdedRelu a => exact ⟨.lut (.thresholdedRelu a), by simp [extractConvAct?, hExt], rfl, fun _ => rfl⟩
    | clampMax v => exact ⟨.lut (.clampMax v), by simp [extractConvAct?, hExt], rfl, fun _ => rfl⟩
    | clampMin v => exact ⟨.lut (.clampMin v), by simp [extractConvAct?, hExt], rfl, fun _ => rfl⟩
    | generalLut tbl preScale shift? =>
      cases shift? with
      | some _ => cases hBit
      | none =>
        refine ⟨.lut (.generalLut tbl preScale none), ?_, rfl, ?_⟩
        · simp [extractConvAct?, hExt]
        · intro a
          exact lutTable_eval_fromConv_eq tbl preScale a hBit

private theorem evalCoreConvVal_bitExact_act
    (kh kw sy sx : Nat) (pads : Array Nat) (groups : Nat)
    (neAct : NeActSpec) (convAct : ConvActivation)
    (x w : TensorVal UInt16) (b? : Option (TensorVal UInt16))
    (c y : TensorVal UInt16) (outTy : TensorType)
    (hAct : neActToConvAct neAct = some convAct)
    (hBit : isBitExactConvAct neAct = true)
    (hConv : evalCoreConvVal kh kw sy sx pads groups .none x w b? outTy = some [c])
    (hLut : coreFp16EvalCompute (.lut neAct) [c] [outTy] = some [y]) :
    evalCoreConvVal kh kw sy sx pads groups convAct x w b? outTy = some [y] := by
  unfold evalCoreConvVal at hConv ⊢
  cases hdt : outTy.dtype != .fp16 with
  | true => simp [hdt] at hConv
  | false =>
    simp only [hdt, Bool.false_eq_true, ↓reduceIte] at hConv ⊢
    cases hxD : parseDims4DList? x.shape with
    | none => simp [hxD] at hConv
    | some inD =>
      cases hoD : parseDims4D? outTy.shape with
      | none => simp [hxD, hoD] at hConv
      | some outD =>
        simp only [hxD, hoD, extractConvAct?] at hConv
        cases hGeom : checkCoreConvGeom? inD outD kh kw sy sx pads groups with
        | none => simp [hGeom] at hConv
        | some geom =>
          rcases geom with ⟨pt, pl, isDw⟩
          simp only [hGeom] at hConv
          split at hConv
          · rename_i hxSh
            split at hConv
            · rename_i hWB
              simp only [effectiveConvBias?, ConvActDesc.inputShift?, ConvActDesc.eval,
                Option.some.injEq, List.cons.injEq, and_true] at hConv
              subst hConv
              unfold coreFp16EvalCompute at hLut
              simp only [hdt, Bool.false_eq_true, ↓reduceIte, hoD] at hLut
              cases hExt : extractNeActOp? neAct with
              | none => simp [hExt] at hLut
              | some actOp =>
                simp only [hExt] at hLut
                have hcSh : ∀ t : Tensor UInt16 outD, (tensorToTensorVal outD t).shape = [1, outD.c, outD.h, outD.w] := fun _ => rfl
                simp only [hcSh, ↓reduceDIte, tensorValToTensor_tensorToTensorVal,
                  Option.some.injEq, List.cons.injEq, and_true] at hLut
                subst hLut
                obtain ⟨actDesc, hExtC, hNoShift, hEvalEq⟩ := bitExact_convAct_desc hAct hBit hExt
                simp only [hExtC, hGeom, hxSh, ↓reduceDIte, hWB, ↓reduceIte,
                  effectiveConvBias?, hNoShift]
                congr 3
                funext ch r col
                exact hEvalEq _
            · cases hConv
          · cases hConv

theorem convAct_bitExact_coreFp16Sem : S_convAct_bitExact_coreFp16Sem := by
  intro kh kw sh sw pads groups hasBias neAct convAct convIns c y convTy outTy hAct hBit hTyEq hConv hLut
  subst hTyEq
  change coreFp16EvalCompute (.conv kh kw sh sw pads groups hasBias .none) convIns [convTy] = some [c] at hConv
  change coreFp16EvalCompute (.lut neAct) [c] [convTy] = some [y] at hLut
  change coreFp16EvalCompute (.conv kh kw sh sw pads groups hasBias convAct) convIns [convTy] = some [y]
  unfold coreFp16EvalCompute at hConv ⊢
  cases hasBias with
  | false =>
    match convIns with
    | [x, w] => exact evalCoreConvVal_bitExact_act kh kw sh sw pads groups neAct convAct x w none c y convTy hAct hBit hConv hLut
    | [x, w, b] => simp at hConv
    | [] | [_] | _ :: _ :: _ :: _ :: _ => cases hConv
  | true =>
    match convIns with
    | [x, w] => simp at hConv
    | [x, w, b] => exact evalCoreConvVal_bitExact_act kh kw sh sw pads groups neAct convAct x w (some b) c y convTy hAct hBit hConv hLut
    | [] | [_] | _ :: _ :: _ :: _ :: _ => cases hConv

-- 6c. `fuseConvActCore_bitExact_coreFp16Sem` (narrowed `GraphBitExactConvActs`)

private theorem ruleFuseConvAct_preserves_bitExact {g g' : SSAGraph CoreOp}
    (hwf : WellFormed g) (hBit : GraphBitExactConvActs g)
    (happ : ruleFuseConvAct.apply g = some g') :
    GraphBitExactConvActs g' := by
  unfold ruleFuseConvAct at happ
  obtain ⟨fIdx, hfIdx, hmatch⟩ := findFirstNodeMatch_some happ
  have hfIdx' : fIdx < g.nodes.size := by simpa using hfIdx
  simp only [Nat.zero_add] at hmatch
  rw [show g.nodes.toList[fIdx] = g.nodes[fIdx] from rfl] at hmatch
  split at hmatch
  · rename_i neAct0 inId0 _ _ _ _ _
    cases hna : neActToConvAct neAct0 with
    | none => simp [hna] at hmatch
    | some convAct0 =>
      simp only [hna] at hmatch
      have hConvActNeNone : convAct0 ≠ .none := by
        cases neAct0 <;> simp [neActToConvAct] at hna <;> subst hna <;> intro h <;> cases h
      split at hmatch
      · cases hfp : findSoleProducerBefore g.nodes.toList fIdx inId0 with
        | none => simp [hfp] at hmatch
        | some convNd0 =>
          simp only [hfp] at hmatch
          split at hmatch
          · rename_i kh0 kw0 sh0 sw0 pads0 groups0 hasBias0 _ _ _ _
            split at hmatch
            · simp only [Option.some.injEq] at hmatch; subst hmatch
              intro k hk neAct inId convNd kh kw sh sw pads groups hasBias hOp hIn hFus hProd hConvOp
              have hkSz : k < g.nodes.size := by simpa [rewriteNodeInPlace] using hk
              have hgetK : (rewriteNodeInPlace g fIdx
                  (.conv kh0 kw0 sh0 sw0 pads0 groups0 hasBias0 convAct0) convNd0.inputs (some convNd0.name)).nodes[k]'hk =
                  if fIdx = k then
                    { g.nodes[k]'hkSz with
                      name := convNd0.name
                      op := .conv kh0 kw0 sh0 sw0 pads0 groups0 hasBias0 convAct0
                      inputs := convNd0.inputs }
                  else g.nodes[k]'hkSz := by
                change (g.nodes.modify fIdx _)[k]'(by simp [hkSz]) = _; rw [Array.getElem_modify]; split <;> rfl
              by_cases hke : fIdx = k
              · subst hke; simp only [↓reduceIte] at hgetK; rw [hgetK] at hOp; cases hOp
              · simp only [hke, ↓reduceIte] at hgetK
                obtain ⟨j, hjLt, hjLen, midTy, hgetJ', hJOut'⟩ := findSoleProducerBefore_some hProd
                have hjSz : j < g.nodes.size := by simpa [rewriteNodeInPlace] using hjLen
                have hgetJ : (rewriteNodeInPlace g fIdx
                    (.conv kh0 kw0 sh0 sw0 pads0 groups0 hasBias0 convAct0) convNd0.inputs (some convNd0.name)).nodes[j]'(by simpa [rewriteNodeInPlace] using hjSz) =
                    if fIdx = j then
                      { g.nodes[j]'hjSz with
                        name := convNd0.name
                        op := .conv kh0 kw0 sh0 sw0 pads0 groups0 hasBias0 convAct0
                        inputs := convNd0.inputs }
                    else g.nodes[j]'hjSz := by
                  change (g.nodes.modify fIdx _)[j]'(by simp [hjSz]) = _; rw [Array.getElem_modify]; split <;> rfl
                have hconvEq : _ = convNd := hgetJ.symm.trans hgetJ'
                by_cases hje : fIdx = j
                · simp only [hje, ↓reduceIte] at hconvEq
                  rw [← hconvEq] at hConvOp
                  exact absurd (by injection hConvOp) hConvActNeNone
                · simp only [hje, ↓reduceIte] at hconvEq
                  have hJOutG : (g.nodes[j]'hjSz).outputs.toList = [(inId, midTy)] := by
                    rw [hconvEq]; exact hJOut'
                  have hProdG : findSoleProducerBefore g.nodes.toList k inId = some convNd := by
                    rw [← hconvEq]; exact findSoleProducerBefore_of_unique hwf hjLt hjSz hJOutG
                  exact hBit k hkSz neAct inId convNd kh kw sh sw pads groups hasBias
                    (hgetK ▸ hOp) (hgetK ▸ hIn) hFus hProdG hConvOp
            · cases hmatch
          · cases hmatch
      · cases hmatch
  · cases hmatch

private theorem ruleFuseConvAct_bitExact_sem {g g' : SSAGraph CoreOp}
    (hwf : WellFormed g) (hBit : GraphBitExactConvActs g)
    (happ : ruleFuseConvAct.apply g = some g') :
    SemRefines coreFp16Sem g g' := by
  unfold ruleFuseConvAct at happ
  obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatch_some happ
  have hidx' : idx < g.nodes.size := by simpa using hidx
  simp only [Nat.zero_add] at hmatch
  rw [show g.nodes.toList[idx] = g.nodes[idx] from rfl] at hmatch
  split at hmatch
  · rename_i neAct inId actOutId actOutTy hIOp hIIn hIOut
    cases hna : neActToConvAct neAct with
    | none => simp [hna] at hmatch
    | some convAct =>
      simp only [hna] at hmatch
      split at hmatch
      · cases hfp : findSoleProducerBefore g.nodes.toList idx inId with
        | none => simp [hfp] at hmatch
        | some convNd =>
          simp only [hfp] at hmatch
          obtain ⟨j, hjLt, hjLen, midTy, hgetJ, hJOut0⟩ := findSoleProducerBefore_some hfp
          have hjSz : j < g.nodes.size := by simpa using hjLen
          have hgetJ' : g.nodes[j]'hjSz = convNd := hgetJ
          split at hmatch
          · rename_i kh kw sh sw pads groups hasBias convOutId convOutTy hJOp hJOut1
            split at hmatch
            · rename_i hcond
              simp only [Bool.and_eq_true] at hcond
              have hTyEq : convOutTy = actOutTy := tensorType_eq_of_beq_f hcond.1
              have hMidEq : midTy = convOutTy := by
                rw [hJOut0] at hJOut1; exact congrArg Prod.snd (List.cons.inj hJOut1).1
              have hBitAct : isBitExactConvAct neAct = true :=
                hBit idx hidx' neAct inId convNd kh kw sh sw pads groups hasBias
                  hIOp hIIn (by rw [hna]; simp) hfp hJOp
              simp only [Option.some.injEq] at hmatch; subst hmatch
              apply rewriteNodeInPlace_preservesSem coreFp16Sem hidx'
                (.conv kh kw sh sw pads groups hasBias convAct) convNd.inputs (some convNd.name)
              intro env envIdx envAfter _ hevPre hevI
              obtain ⟨convIns, c, hluJ, hEnvIn, hopJ⟩ :=
                evalNodes_take_node_at_j coreFp16Sem hwf hjLt hidx' (hgetJ'.symm ▸ hJOut0) hevPre
              rw [hgetJ'] at hluJ hopJ; rw [hJOp, hMidEq] at hopJ
              unfold evalNode at hevI ⊢
              rw [hIOp, hIIn, hIOut] at hevI; rw [hIOut]
              simp only [lookupAll, hEnvIn, List.map_cons, List.map_nil] at hevI
              cases hopI : coreFp16Sem.evalOp (.lut neAct) [c] [actOutTy] with
              | none => simp [hopI] at hevI
              | some outI =>
                simp only [hopI] at hevI
                match outI, hevI with
                | [y], hevI =>
                  split at hevI
                  · rename_i hsmI; simp only [Option.some.injEq] at hevI; subst hevI
                    have hfused := convAct_bitExact_coreFp16Sem kh kw sh sw pads groups hasBias
                      neAct convAct convIns c y convOutTy actOutTy hna hBitAct hTyEq hopJ hopI
                    simp only [hluJ, List.map_cons, List.map_nil, hfused, hsmI, ↓reduceIte]
                  · cases hevI
                | [], hevI | _ :: _ :: _, hevI => simp [shapesMatch] at hevI
            · cases hmatch
          · cases hmatch
      · cases hmatch
  · cases hmatch

private theorem applyRewrites_convAct_bitExact (fuel : Nat) (g : SSAGraph CoreOp)
    (hwf : WellFormed g) (hBit : GraphBitExactConvActs g) :
    WellFormed (applyRewrites fuel [ruleFuseConvAct] g) ∧
    SemRefines coreFp16Sem g (applyRewrites fuel [ruleFuseConvAct] g) := by
  induction fuel generalizing g with
  | zero => exact ⟨hwf, fun _ _ h => h⟩
  | succ f ih =>
    unfold applyRewrites applyFirstRule
    cases happ : ruleFuseConvAct.apply g with
    | none => exact ⟨hwf, fun _ _ h => h⟩
    | some g1 =>
      have hwf1 := ruleFuseConvAct_preservesWF g g1 hwf happ
      have hBit1 := ruleFuseConvAct_preserves_bitExact hwf hBit happ
      have hsem1 := ruleFuseConvAct_bitExact_sem hwf hBit happ
      have ⟨hwf2, hsem2⟩ := ih g1 hwf1 hBit1
      exact ⟨hwf2, fun env outs hout => hsem2 env outs (hsem1 env outs hout)⟩

theorem fuseConvActCore_bitExact_coreFp16Sem : S_fuseConvActCore_bitExact_coreFp16Sem := by
  intro g hwf hBit
  rw [show (fuseConvActCore g).1 = dce (applyRewrites (g.nodes.size + 1) [ruleFuseConvAct] g) by
    unfold fuseConvActCore; dsimp only; rw [applyRewritesCounted_fst]]
  have ⟨hwf1, hsem1⟩ := applyRewrites_convAct_bitExact (g.nodes.size + 1) g hwf hBit
  intro env outs hout
  exact evalGraph_dce coreFp16Sem _ hwf1 env outs (hsem1 env outs hout)

-- 6d. `matmulTranspose4D_bitExact_coreFp16Sem`

private theorem evalTranspose_0132_data {h r c : Nat} (hh : 0 < h) (hr : 0 < r) (hc : 0 < c)
    {orig tT : TensorVal UInt16} (hSh : orig.shape = [1, h, r, c])
    (hTr : evalTranspose #[0, 1, 3, 2] orig = some tT) :
    ∃ hTSh : tT.shape = [1, h, c, r],
      ∀ (bi : Fin h) (ci : Fin c) (ri : Fin r),
        tT.data ⟨flatIdx4D { c := h, h := c, w := r } bi.val ci.val ri.val,
          hTSh ▸ flatIdx4D_lt { c := h, h := c, w := r } bi ci ri⟩ =
        orig.data ⟨flatIdx4D { c := h, h := r, w := c } bi.val ri.val ci.val,
          hSh ▸ flatIdx4D_lt { c := h, h := r, w := c } bi ri ci⟩ := by
  cases orig with | mk oSh oData =>
  dsimp only at hSh; subst hSh
  unfold evalTranspose at hTr
  have hPermValid : isValidPerm #[0, 1, 3, 2] = true := by
    unfold isValidPerm; rw [← Array.all_toList]; decide
  have hInv : invPerm #[0, 1, 3, 2] = #[0, 1, 3, 2] := by decide
  have hAllPos : ([1, h, r, c].all (· > 0)) = true := by simp [hh, hr, hc]
  have hLen4 : (#[0, 1, 3, 2].size == [1, h, r, c].length) = true := rfl
  have hnPos : 0 < shapeProd [1, h, r, c] := by
    rw [shapeProd_dimsToShape4D { c := h, h := r, w := c }]
    exact Nat.mul_pos hh (Nat.mul_pos hr hc)
  simp only [hPermValid, hLen4, hAllPos, Bool.and_self, ↓reduceIte, hnPos, ↓reduceDIte,
    Option.some.injEq] at hTr
  subst hTr
  refine ⟨rfl, ?_⟩
  intro bi ci ri
  dsimp only
  rw [hInv]
  have hcrPos : 0 < c * r := Nat.mul_pos hc hr
  have hcrLt : ci.val * r + ri.val < c * r := by
    have h1 : (ci.val + 1) * r ≤ c * r := Nat.mul_le_mul_right r ci.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hidxLt : flatIdx4D { c := h, h := c, w := r } bi.val ci.val ri.val < h * (c * r) := by
    have := flatIdx4D_lt { c := h, h := c, w := r } bi ci ri
    rwa [shapeProd_dimsToShape4D] at this
  have hUnf : unflatten (transposeShape [1, h, r, c] #[0, 1, 3, 2])
      (flatIdx4D { c := h, h := c, w := r } bi.val ci.val ri.val) = [0, bi.val, ci.val, ri.val] := by
    change unflatten [1, h, c, r] (bi.val * (c * r) + ci.val * r + ri.val) = [0, bi.val, ci.val, ri.val]
    have hsp1 : shapeProd [h, c, r] = h * (c * r) := by simp [shapeProd, Nat.mul_one]
    have hsp2 : shapeProd [c, r] = c * r := by simp [shapeProd, Nat.mul_one]
    have hsp3 : shapeProd [r] = r := by simp [shapeProd, Nat.mul_one]
    have hAssoc : bi.val * (c * r) + ci.val * r + ri.val = bi.val * (c * r) + (ci.val * r + ri.val) :=
      Nat.add_assoc ..
    have hDiv0 : (bi.val * (c * r) + ci.val * r + ri.val) / (h * (c * r)) = 0 :=
      Nat.div_eq_of_lt hidxLt
    have hMod0 : (bi.val * (c * r) + ci.val * r + ri.val) % (h * (c * r)) =
        bi.val * (c * r) + ci.val * r + ri.val := Nat.mod_eq_of_lt hidxLt
    have hDiv1 : (bi.val * (c * r) + ci.val * r + ri.val) / (c * r) = bi.val := by
      rw [hAssoc, Nat.mul_comm bi.val (c * r), Nat.mul_add_div hcrPos, Nat.div_eq_of_lt hcrLt, Nat.add_zero]
    have hMod1 : (bi.val * (c * r) + ci.val * r + ri.val) % (c * r) = ci.val * r + ri.val := by
      rw [hAssoc, Nat.mul_comm bi.val (c * r), Nat.mul_add_mod, Nat.mod_eq_of_lt hcrLt]
    have hDiv2 : (ci.val * r + ri.val) / r = ci.val := by
      rw [Nat.mul_comm ci.val r, Nat.mul_add_div hr, Nat.div_eq_of_lt ri.isLt, Nat.add_zero]
    have hMod2 : (ci.val * r + ri.val) % r = ri.val := by
      rw [Nat.mul_comm ci.val r, Nat.mul_add_mod, Nat.mod_eq_of_lt ri.isLt]
    simp only [unflatten, shapeProd, Nat.mul_one, hDiv0, hMod0, hDiv1, hMod1, hDiv2, hMod2, Nat.div_one]
  rw [hUnf]
  have hFlat : flatIndex [1, h, r, c] [0, bi.val, ri.val, ci.val] =
      flatIdx4D { c := h, h := r, w := c } bi.val ri.val ci.val := by
    simp [flatIndex, flatIdx4D, shapeProd, Nat.mul_one, Nat.zero_add, Nat.add_assoc]
  have hLen4' : [1, h, r, c].length = 4 := rfl
  have hInCoords : (List.range 4).map (fun a => [0, bi.val, ci.val, ri.val].getD (#[0, 1, 3, 2].getD a 0) 0) =
      [0, bi.val, ri.val, ci.val] := rfl
  rw [hLen4', hInCoords, hFlat]
  have hlt : flatIdx4D { c := h, h := r, w := c } bi.val ri.val ci.val < shapeProd [1, h, r, c] :=
    flatIdx4D_lt { c := h, h := r, w := c } bi ri ci
  simp only [hlt, ↓reduceDIte]

private theorem parseDims4D_of_shape {c h w : Nat} (hc : 0 < c) (hh : 0 < h) (hw : 0 < w) :
    parseDims4D? #[1, c, h, w] = some { c := c, h := h, w := w } := by
  unfold parseDims4D?
  simp [hc, hh, hw]

private theorem parseDims4DList_of_shape {c h w : Nat} (hc : 0 < c) (hh : 0 < h) (hw : 0 < w) :
    parseDims4DList? [1, c, h, w] = some { c := c, h := h, w := w } := by
  unfold parseDims4DList?
  simp [hc, hh, hw]

theorem matmulTranspose4D_bitExact_coreFp16Sem : S_matmulTranspose4D_bitExact_coreFp16Sem := by
  constructor
  · -- RHS fold (`trB = false -> true`)
    intro trA scaleBits h m k n a origB bT outTy hkGt1 hnLe128 haSh hbSh houtSh hTr
    change (evalTranspose #[0, 1, 3, 2] origB).map (fun r => [r]) = some [bT] at hTr
    simp only [Option.map_eq_some_iff, List.cons.injEq, and_true] at hTr
    obtain ⟨bT', hTr', rfl⟩ := hTr
    change evalCoreMatmulVal trA false scaleBits a bT' outTy = evalCoreMatmulVal trA true scaleBits a origB outTy
    have hOrigPos : 0 < h ∧ 0 < n ∧ 0 < k := by
      unfold evalTranspose at hTr'
      split at hTr'
      · rename_i hcond
        rw [hbSh] at hcond
        simp only [Bool.and_eq_true, List.all_cons, List.all_nil, decide_eq_true_eq] at hcond
        exact ⟨hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2.1⟩
      · cases hTr'
    obtain ⟨hhPos, hnPos, hkPos⟩ := hOrigPos
    obtain ⟨hbTSh, hbTData⟩ := evalTranspose_0132_data hhPos hnPos hkPos hbSh hTr'
    unfold evalCoreMatmulVal
    cases hdt : outTy.dtype != .fp16 with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [houtSh]
      by_cases hmPos : 0 < m
      · let aDims := if trA then ({ c := h, h := k, w := m } : Vane.Pe.TensorDims) else { c := h, h := m, w := k }
        have haD : parseDims4DList? a.shape = some aDims := by
          rw [haSh]; cases trA <;> exact parseDims4DList_of_shape hhPos (by assumption) (by assumption)
        have hbTD : parseDims4DList? bT'.shape = some { c := h, h := k, w := n } := by
          rw [hbTSh]; exact parseDims4DList_of_shape hhPos hkPos hnPos
        have hbD : parseDims4DList? origB.shape = some { c := h, h := n, w := k } := by
          rw [hbSh]; exact parseDims4DList_of_shape hhPos hnPos hkPos
        have hoD : parseDims4D? #[1, h, m, n] = some { c := h, h := m, w := n } :=
          parseDims4D_of_shape hhPos hmPos hnPos
        rw [haD, hbTD, hbD, hoD]
        have haEq : a.shape = [1, aDims.c, aDims.h, aDims.w] := by
          rw [haSh]; cases trA <;> rfl
        simp only [haEq, hbTSh, hbSh, ↓reduceDIte]
        have hModeEq : parseCoreMatmulMode? trA false scaleBits
              aDims { c := h, h := k, w := n } { c := h, h := m, w := n } =
            parseCoreMatmulMode? trA true scaleBits
              aDims { c := h, h := n, w := k } { c := h, h := m, w := n } := by
          unfold parseCoreMatmulMode?
          cases trA <;> simp [aDims, hnLe128]
        rw [hModeEq]
        cases hMode : parseCoreMatmulMode? trA true scaleBits
            aDims { c := h, h := n, w := k } { c := h, h := m, w := n } with
        | none => rfl
        | some res =>
          rcases res with ⟨is4D, heads, m', k', n'⟩
          have his4D : is4D = true := by
            unfold parseCoreMatmulMode? at hMode
            cases trA <;> simp [aDims, hnLe128] at hMode <;> exact hMode.2.2.1
          subst his4D
          have hnormB : ((true && k != 1) || false) = ((true && n != 1) || true) := by
            have hkNe1 : (k != 1) = true := by simp; omega
            simp [hkNe1]
          dsimp only
          congr 3
          funext ch r col
          congr 1
          funext ki
          rw [hnormB]
          simp only [↓reduceIte]
          by_cases hc : ch.val < h ∧ ki < k ∧ col.val < n
          · simp only [hc, and_self, ↓reduceDIte, tensorValToTensor]
            rw [hbTData ⟨ch.val, hc.1⟩ ⟨ki, hc.2.1⟩ ⟨col.val, hc.2.2⟩]
          · have hc2 : ¬(ch.val < h ∧ col.val < n ∧ ki < k) := fun h2 => hc ⟨h2.1, h2.2.2, h2.2.1⟩
            simp only [hc, hc2, ↓reduceDIte]
      · have hoNone : parseDims4D? #[1, h, m, n] = none := by
          unfold parseDims4D?; simp [show ¬(0 < m) from hmPos]
        rw [hoNone]
        cases parseDims4DList? a.shape <;> cases parseDims4DList? bT'.shape <;> cases parseDims4DList? origB.shape <;> rfl
  · -- LHS fold (`trA = false -> true`)
    intro trB scaleBits h m k n origA aT b outTy hmGt1 hkLe128 haSh hbSh houtSh hTr
    change (evalTranspose #[0, 1, 3, 2] origA).map (fun r => [r]) = some [aT] at hTr
    simp only [Option.map_eq_some_iff, List.cons.injEq, and_true] at hTr
    obtain ⟨aT', hTr', rfl⟩ := hTr
    change evalCoreMatmulVal false trB scaleBits aT' b outTy = evalCoreMatmulVal true trB scaleBits origA b outTy
    have hOrigPos : 0 < h ∧ 0 < k ∧ 0 < m := by
      unfold evalTranspose at hTr'
      split at hTr'
      · rename_i hcond
        rw [haSh] at hcond
        simp only [Bool.and_eq_true, List.all_cons, List.all_nil, decide_eq_true_eq] at hcond
        exact ⟨hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2.1⟩
      · cases hTr'
    obtain ⟨hhPos, hkPos, hmPos⟩ := hOrigPos
    obtain ⟨haTSh, haTData⟩ := evalTranspose_0132_data hhPos hkPos hmPos haSh hTr'
    unfold evalCoreMatmulVal
    cases hdt : outTy.dtype != .fp16 with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [houtSh]
      by_cases hnPos : 0 < n
      · let bDims := if trB then ({ c := h, h := n, w := k } : Vane.Pe.TensorDims) else { c := h, h := k, w := n }
        have haTD : parseDims4DList? aT'.shape = some { c := h, h := m, w := k } := by
          rw [haTSh]; exact parseDims4DList_of_shape hhPos hmPos hkPos
        have haD : parseDims4DList? origA.shape = some { c := h, h := k, w := m } := by
          rw [haSh]; exact parseDims4DList_of_shape hhPos hkPos hmPos
        have hbD : parseDims4DList? b.shape = some bDims := by
          rw [hbSh]; cases trB <;> exact parseDims4DList_of_shape hhPos (by assumption) (by assumption)
        have hoD : parseDims4D? #[1, h, m, n] = some { c := h, h := m, w := n } :=
          parseDims4D_of_shape hhPos hmPos hnPos
        rw [haTD, haD, hbD, hoD]
        have hbEq : b.shape = [1, bDims.c, bDims.h, bDims.w] := by
          rw [hbSh]; cases trB <;> rfl
        simp only [haTSh, haSh, hbEq, ↓reduceDIte]
        have hModeEq : parseCoreMatmulMode? false trB scaleBits
              { c := h, h := m, w := k } bDims { c := h, h := m, w := n } =
            parseCoreMatmulMode? true trB scaleBits
              { c := h, h := k, w := m } bDims { c := h, h := m, w := n } := by
          unfold parseCoreMatmulMode?
          cases trB <;> simp [bDims, hkLe128]
        rw [hModeEq]
        cases hMode : parseCoreMatmulMode? true trB scaleBits
            { c := h, h := k, w := m } bDims { c := h, h := m, w := n } with
        | none => rfl
        | some res =>
          rcases res with ⟨is4D, heads, m', k', n'⟩
          have his4D : is4D = true := by
            unfold parseCoreMatmulMode? at hMode
            cases trB <;> simp [bDims, hkLe128] at hMode <;> exact hMode.2.2.1
          subst his4D
          have hnormA : ((true && m != 1) || false) = ((true && k != 1) || true) := by
            have hmNe1 : (m != 1) = true := by simp; omega
            simp [hmNe1]
          dsimp only
          congr 3
          funext ch r col
          congr 2
          funext ki
          rw [hnormA]
          simp only [↓reduceIte]
          by_cases hc : ch.val < h ∧ r.val < m ∧ ki < k
          · simp only [hc, and_self, ↓reduceDIte, tensorValToTensor]
            rw [haTData ⟨ch.val, hc.1⟩ ⟨r.val, hc.2.1⟩ ⟨ki, hc.2.2⟩]
          · have hc2 : ¬(ch.val < h ∧ ki < k ∧ r.val < m) := fun h2 => hc ⟨h2.1, h2.2.2, h2.2.1⟩
            simp only [hc, hc2, ↓reduceDIte]
      · have hoNone : parseDims4D? #[1, h, m, n] = none := by
          unfold parseDims4D?; simp [show ¬(0 < n) from hnPos]
        rw [hoNone]
        cases parseDims4DList? aT'.shape <;> cases parseDims4DList? origA.shape <;> cases parseDims4DList? b.shape <;> rfl

-- 6e. Whole-Graph `fuseMatmulTranspose4D_bitExact_coreFp16Sem` & Upgraded E2E Concurrent HWX Composition

private theorem valueType?_rewriteNodeInPlace {Op : Type} (g : SSAGraph Op) (fIdx : Nat)
    (newOp : Op) (newInputs : Array ValueId) (newName? : Option String) (v : ValueId) :
    (rewriteNodeInPlace g fIdx newOp newInputs newName?).valueType? v = g.valueType? v := by
  unfold SSAGraph.valueType? rewriteNodeInPlace
  dsimp only
  cases hIn : g.inputs.find? (fun e => e.1 == v) with
  | some e => rfl
  | none =>
    rw [← Array.findSome?_toList, ← Array.findSome?_toList]
    have haux : ∀ (l1 l2 : List (IRNode Op)),
        l1.length = l2.length →
        (∀ i (h1 : i < l1.length) (h2 : i < l2.length), l1[i].outputs = l2[i].outputs) →
        l1.findSome? (fun nd => (nd.outputs.find? fun o => o.1 == v).map Prod.snd) =
        l2.findSome? (fun nd => (nd.outputs.find? fun o => o.1 == v).map Prod.snd) := by
      intro l1
      induction l1 with
      | nil => intro l2 hlen _; cases l2 with | nil => rfl | cons _ _ => simp at hlen
      | cons a1 r1 ih =>
        intro l2 hlen hall
        cases l2 with
        | nil => simp at hlen
        | cons a2 r2 =>
          simp only [List.findSome?_cons]
          have h0 : a1.outputs = a2.outputs := hall 0 (by simp) (by simp)
          rw [h0]
          cases (a2.outputs.find? fun o => o.1 == v).map Prod.snd with
          | some x => rfl
          | none => exact ih r2 (by simpa using hlen) (fun i h1 h2 => hall (i + 1) (by simp; omega) (by simp; omega))
    apply haux _ _ (by simp)
    intro i h1 h2
    have hiSz : i < g.nodes.size := by simpa using h2
    change ((g.nodes.modify fIdx _)[i]'(by simp [hiSz])).outputs = g.nodes[i].outputs
    rw [Array.getElem_modify]; split <;> rfl

private theorem dce_preserves_bitExactMatmul4D {g : SSAGraph CoreOp} (hwf : WellFormed g)
    (hBit : GraphBitExactMatmul4D g) : GraphBitExactMatmul4D (dce g) := by
  intro k hk trA trB scaleBits aId bId outId outTy aTy bTy hOp hIn hOut haTy hbTy
  have hsub : (dce g).nodes.toList.Sublist g.nodes.toList := dceNodes_sublist_f _ _
  have haTyG := valueType?_dce_eq hwf haTy
  have hbTyG := valueType?_dce_eq hwf hbTy
  constructor
  · intro trNd perm origAId origATy hTrAF hfp hTrOp hTrIn hOrigTy
    obtain ⟨j, hjLt, hjLen, midTy, hgetJ, hJOut⟩ := findSoleProducerBefore_some hfp
    obtain ⟨j', k', hjk', hk'Len, heqJ, heqK⟩ := sublist_lift_pair hsub hjLt (by simpa using hk)
    have hk'Sz : k' < g.nodes.size := by simpa using hk'Len
    have hj'Sz : j' < g.nodes.size := by omega
    have hndK : g.nodes[k']'hk'Sz = (dce g).nodes[k]'hk := heqK
    have hndJ : g.nodes[j']'hj'Sz = trNd := heqJ.trans hgetJ
    have hfpG : findSoleProducerBefore g.nodes.toList k' aId = some trNd := by
      rw [← hndJ]; exact findSoleProducerBefore_of_unique hwf hjk' hj'Sz (hndJ.symm ▸ hJOut)
    exact (hBit k' hk'Sz trA trB scaleBits aId bId outId outTy aTy bTy
      (hndK.symm ▸ hOp) (hndK.symm ▸ hIn) (hndK.symm ▸ hOut) haTyG hbTyG).1
      trNd perm origAId origATy hTrAF hfpG hTrOp hTrIn (valueType?_dce_eq hwf hOrigTy)
  · intro trNd perm origBId origBTy hTrBF hfp hTrOp hTrIn hOrigTy
    obtain ⟨j, hjLt, hjLen, midTy, hgetJ, hJOut⟩ := findSoleProducerBefore_some hfp
    obtain ⟨j', k', hjk', hk'Len, heqJ, heqK⟩ := sublist_lift_pair hsub hjLt (by simpa using hk)
    have hk'Sz : k' < g.nodes.size := by simpa using hk'Len
    have hj'Sz : j' < g.nodes.size := by omega
    have hndK : g.nodes[k']'hk'Sz = (dce g).nodes[k]'hk := heqK
    have hndJ : g.nodes[j']'hj'Sz = trNd := heqJ.trans hgetJ
    have hfpG : findSoleProducerBefore g.nodes.toList k' bId = some trNd := by
      rw [← hndJ]; exact findSoleProducerBefore_of_unique hwf hjk' hj'Sz (hndJ.symm ▸ hJOut)
    exact (hBit k' hk'Sz trA trB scaleBits aId bId outId outTy aTy bTy
      (hndK.symm ▸ hOp) (hndK.symm ▸ hIn) (hndK.symm ▸ hOut) haTyG hbTyG).2
      trNd perm origBId origBTy hTrBF hfpG hTrOp hTrIn (valueType?_dce_eq hwf hOrigTy)

private theorem ruleFuseConvAct_preserves_bitExactMatmul4D {g g' : SSAGraph CoreOp}
    (hwf : WellFormed g) (hBit : GraphBitExactMatmul4D g)
    (happ : ruleFuseConvAct.apply g = some g') : GraphBitExactMatmul4D g' := by
  unfold ruleFuseConvAct at happ
  obtain ⟨fIdx, hfIdx, hmatch⟩ := findFirstNodeMatch_some happ
  have hfIdx' : fIdx < g.nodes.size := by simpa using hfIdx
  simp only [Nat.zero_add] at hmatch
  rw [show g.nodes.toList[fIdx] = g.nodes[fIdx] from rfl] at hmatch
  split at hmatch
  · rename_i neAct0 inId0 _ _ _ _ _
    cases hna : neActToConvAct neAct0 with
    | none => simp [hna] at hmatch
    | some convAct0 =>
      simp only [hna] at hmatch
      split at hmatch
      · cases hfp0 : findSoleProducerBefore g.nodes.toList fIdx inId0 with
        | none => simp [hfp0] at hmatch
        | some convNd0 =>
          simp only [hfp0] at hmatch
          split at hmatch
          · rename_i kh0 kw0 sh0 sw0 pads0 groups0 hasBias0 _ _ _ _
            split at hmatch
            · simp only [Option.some.injEq] at hmatch; subst hmatch
              intro k hk trA trB scaleBits aId bId outId outTy aTy bTy hOp hIn hOut haTy hbTy
              have hkSz : k < g.nodes.size := by simpa [rewriteNodeInPlace] using hk
              rw [valueType?_rewriteNodeInPlace] at haTy hbTy
              have hgetK : (rewriteNodeInPlace g fIdx
                  (.conv kh0 kw0 sh0 sw0 pads0 groups0 hasBias0 convAct0) convNd0.inputs (some convNd0.name)).nodes[k]'hk =
                  if fIdx = k then
                    { g.nodes[k]'hkSz with
                      name := convNd0.name
                      op := .conv kh0 kw0 sh0 sw0 pads0 groups0 hasBias0 convAct0
                      inputs := convNd0.inputs }
                  else g.nodes[k]'hkSz := by
                change (g.nodes.modify fIdx _)[k]'(by simp [hkSz]) = _; rw [Array.getElem_modify]; split <;> rfl
              by_cases hke : fIdx = k
              · subst hke; simp only [↓reduceIte] at hgetK; rw [hgetK] at hOp; cases hOp
              · simp only [hke, ↓reduceIte] at hgetK
                constructor
                · intro trNd perm origAId origATy hTrAF hfp hTrOp hTrIn hOrigTy
                  rw [valueType?_rewriteNodeInPlace] at hOrigTy
                  obtain ⟨j, hjLt, hjLen, midTy, hgetJ', hJOut'⟩ := findSoleProducerBefore_some hfp
                  have hjSz : j < g.nodes.size := by simpa [rewriteNodeInPlace] using hjLen
                  have hgetJ : (rewriteNodeInPlace g fIdx
                      (.conv kh0 kw0 sh0 sw0 pads0 groups0 hasBias0 convAct0) convNd0.inputs (some convNd0.name)).nodes[j]'(by simpa [rewriteNodeInPlace] using hjSz) =
                      if fIdx = j then
                        { g.nodes[j]'hjSz with
                          name := convNd0.name
                          op := .conv kh0 kw0 sh0 sw0 pads0 groups0 hasBias0 convAct0
                          inputs := convNd0.inputs }
                      else g.nodes[j]'hjSz := by
                    change (g.nodes.modify fIdx _)[j]'(by simp [hjSz]) = _; rw [Array.getElem_modify]; split <;> rfl
                  have htrEq : _ = trNd := hgetJ.symm.trans hgetJ'
                  by_cases hje : fIdx = j
                  · simp only [hje, ↓reduceIte] at htrEq; rw [← htrEq] at hTrOp; cases hTrOp
                  · simp only [hje, ↓reduceIte] at htrEq
                    have hfpG : findSoleProducerBefore g.nodes.toList k aId = some trNd := by
                      rw [← htrEq]; exact findSoleProducerBefore_of_unique hwf hjLt hjSz (htrEq.symm ▸ hJOut')
                    exact (hBit k hkSz trA trB scaleBits aId bId outId outTy aTy bTy
                      (hgetK ▸ hOp) (hgetK ▸ hIn) (hgetK ▸ hOut) haTy hbTy).1
                      trNd perm origAId origATy hTrAF hfpG hTrOp hTrIn hOrigTy
                · intro trNd perm origBId origBTy hTrBF hfp hTrOp hTrIn hOrigTy
                  rw [valueType?_rewriteNodeInPlace] at hOrigTy
                  obtain ⟨j, hjLt, hjLen, midTy, hgetJ', hJOut'⟩ := findSoleProducerBefore_some hfp
                  have hjSz : j < g.nodes.size := by simpa [rewriteNodeInPlace] using hjLen
                  have hgetJ : (rewriteNodeInPlace g fIdx
                      (.conv kh0 kw0 sh0 sw0 pads0 groups0 hasBias0 convAct0) convNd0.inputs (some convNd0.name)).nodes[j]'(by simpa [rewriteNodeInPlace] using hjSz) =
                      if fIdx = j then
                        { g.nodes[j]'hjSz with
                          name := convNd0.name
                          op := .conv kh0 kw0 sh0 sw0 pads0 groups0 hasBias0 convAct0
                          inputs := convNd0.inputs }
                      else g.nodes[j]'hjSz := by
                    change (g.nodes.modify fIdx _)[j]'(by simp [hjSz]) = _; rw [Array.getElem_modify]; split <;> rfl
                  have htrEq : _ = trNd := hgetJ.symm.trans hgetJ'
                  by_cases hje : fIdx = j
                  · simp only [hje, ↓reduceIte] at htrEq; rw [← htrEq] at hTrOp; cases hTrOp
                  · simp only [hje, ↓reduceIte] at htrEq
                    have hfpG : findSoleProducerBefore g.nodes.toList k bId = some trNd := by
                      rw [← htrEq]; exact findSoleProducerBefore_of_unique hwf hjLt hjSz (htrEq.symm ▸ hJOut')
                    exact (hBit k hkSz trA trB scaleBits aId bId outId outTy aTy bTy
                      (hgetK ▸ hOp) (hgetK ▸ hIn) (hgetK ▸ hOut) haTy hbTy).2
                      trNd perm origBId origBTy hTrBF hfpG hTrOp hTrIn hOrigTy
            · cases hmatch
          · cases hmatch
      · cases hmatch
  · cases hmatch

private theorem fuseConvActCore_preserves_bitExactMatmul4D (g : SSAGraph CoreOp)
    (hwf : WellFormed g) (hBit : GraphBitExactMatmul4D g) :
    GraphBitExactMatmul4D (fuseConvActCore g).1 := by
  rw [show (fuseConvActCore g).1 = dce (applyRewrites (g.nodes.size + 1) [ruleFuseConvAct] g) by
    unfold fuseConvActCore; dsimp only; rw [applyRewritesCounted_fst]]
  have haux : ∀ (fuel : Nat) (g0 : SSAGraph CoreOp), WellFormed g0 → GraphBitExactMatmul4D g0 →
      WellFormed (applyRewrites fuel [ruleFuseConvAct] g0) ∧
      GraphBitExactMatmul4D (applyRewrites fuel [ruleFuseConvAct] g0) := by
    intro fuel
    induction fuel with
    | zero => intro g0 hw hb; exact ⟨hw, hb⟩
    | succ f ih =>
      intro g0 hw hb
      unfold applyRewrites applyFirstRule
      cases happ : ruleFuseConvAct.apply g0 with
      | none => exact ⟨hw, hb⟩
      | some g1 =>
        exact ih g1 (ruleFuseConvAct_preservesWF g0 g1 hw happ)
          (ruleFuseConvAct_preserves_bitExactMatmul4D hw hb happ)
  have ⟨hwf1, hBit1⟩ := haux (g.nodes.size + 1) g hwf hBit
  exact dce_preserves_bitExactMatmul4D hwf1 hBit1

private theorem fuseMatmulTransposeStep_preserves_bitExactMatmul4D {g g' : SSAGraph CoreOp}
    (hwf : WellFormed g) (hBit : GraphBitExactMatmul4D g)
    (h : fuseMatmulTransposeStep g = .ok (some g')) : GraphBitExactMatmul4D g' := by
  unfold fuseMatmulTransposeStep at h
  obtain ⟨fIdx, hfIdx, hmatch⟩ := findFirstNodeMatchExcept_some h
  have hfIdx' : fIdx < g.nodes.size := by simpa using hfIdx
  simp only [Nat.zero_add] at hmatch
  rw [show g.nodes.toList[fIdx] = g.nodes[fIdx] from rfl] at hmatch
  split at hmatch
  · rename_i trA0 trB0 scaleBits0 aId0 bId0 outId0 outTy0 hIOp hIIn hIOut
    split at hmatch
    · rename_i aTy0 bTy0 haTy0 hbTy0
      obtain ⟨optA, hchkA, hrestA⟩ := except_bind_ok_f hmatch
      cases optA with
      | some newA =>
        cases hrestA
        obtain ⟨hTrAF0, j0, hj0Lt, hj0Sz, perm0, trOutTy0, hJ0Op, hJ0In, hJ0Out, _⟩ :=
          matmulCheckTransposeSide_elim hchkA
        subst hTrAF0
        have hwfR : WellFormed (rewriteNodeInPlace g fIdx (.matmul true trB0 scaleBits0) #[newA, bId0]) := by
          apply rewriteNodeInPlace_preservesWF hwf hfIdx' (.matmul true trB0 scaleBits0) #[newA, bId0]
          intro v hv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · exact allDefinedIdsBefore_mono_f (Nat.le_of_lt hj0Lt)
              (hwf.defBeforeUse j0 hj0Sz v (by rw [hJ0In]; exact List.mem_cons_self ..))
          · exact hwf.defBeforeUse fIdx hfIdx' v (by rw [hIIn]; simp)
        apply dce_preserves_bitExactMatmul4D hwfR
        intro k hk trA trB scaleBits aId bId outId outTy aTy bTy hOp hIn hOut haTy hbTy
        have hkSz : k < g.nodes.size := by simpa [rewriteNodeInPlace] using hk
        rw [valueType?_rewriteNodeInPlace] at haTy hbTy
        have hgetK : (rewriteNodeInPlace g fIdx (.matmul true trB0 scaleBits0) #[newA, bId0]).nodes[k]'hk =
            if fIdx = k then
              { g.nodes[k]'hkSz with op := .matmul true trB0 scaleBits0, inputs := #[newA, bId0] }
            else g.nodes[k]'hkSz := by
          change (g.nodes.modify fIdx _)[k]'(by simp [hkSz]) = _; rw [Array.getElem_modify]; split <;> rfl
        by_cases hke : fIdx = k
        · subst hke
          simp only [↓reduceIte] at hgetK
          rw [hgetK] at hOp hIn hOut
          injection hOp with hTrAEq hTrBEq hScEq; subst hTrAEq hTrBEq hScEq
          simp only [List.cons.injEq, and_true] at hIn
          rcases hIn with ⟨rfl, rfl⟩
          rw [hIOut] at hOut; simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hOut
          rcases hOut with ⟨rfl, rfl⟩
          rw [hbTy0] at hbTy; cases hbTy
          constructor
          · intro _ _ _ _ hF; cases hF
          · intro trNd perm origBId origBTy hTrBF hfp hTrOp hTrIn hOrigTy
            rw [valueType?_rewriteNodeInPlace] at hOrigTy
            obtain ⟨j, hjLt, hjLen, midTy, hgetJ', hJOut'⟩ := findSoleProducerBefore_some hfp
            have hjSz : j < g.nodes.size := by simpa [rewriteNodeInPlace] using hjLen
            have hgetJ : (rewriteNodeInPlace g fIdx (.matmul true trB0 scaleBits0) #[newA, bId0]).nodes[j]'(by simpa [rewriteNodeInPlace] using hjSz) =
                g.nodes[j]'hjSz := by
              change (g.nodes.modify fIdx _)[j]'(by simp [hjSz]) = _; rw [Array.getElem_modify]
              have hne : fIdx ≠ j := by omega
              simp [hne]
            have htrEq : g.nodes[j]'hjSz = trNd := hgetJ.symm.trans hgetJ'
            have hfpBG : findSoleProducerBefore g.nodes.toList fIdx bId0 = some trNd := by
              rw [← htrEq]; exact findSoleProducerBefore_of_unique hwf hjLt hjSz (htrEq.symm ▸ hJOut')
            have hfpAG : findSoleProducerBefore g.nodes.toList fIdx aId0 = some (g.nodes[j0]'hj0Sz) :=
              findSoleProducerBefore_of_unique hwf hj0Lt hj0Sz hJ0Out
            have hLhs := (hBit fIdx hfIdx' false trB0 scaleBits0 aId0 bId0 outId0 outTy0 aTy0 bTy0
              hIOp hIIn hIOut haTy0 hbTy0).1 (g.nodes[j0]'hj0Sz) perm0 newA aTy rfl hfpAG hJ0Op hJ0In haTy
            have hRhs := (hBit fIdx hfIdx' false trB0 scaleBits0 aId0 bId0 outId0 outTy0 aTy0 bTy0
              hIOp hIIn hIOut haTy0 hbTy0).2 trNd perm origBId origBTy hTrBF hfpBG hTrOp hTrIn hOrigTy
            rcases hLhs with ⟨_, h1, m1, k1, n1, _, _, hOrigASh, hATy1, hBTy1, hOut1⟩
            rcases hRhs with ⟨hPermB, h2, m2, k2, n2, hk2Gt, hn2Le, hATy2, hOrigBSh, hBTy2, hOut2⟩
            have hEqA : #[1, h1, m1, k1] = #[1, h2, m2, k2] := hATy1.symm.trans hATy2
            have hListA := congrArg Array.toList hEqA; simp at hListA
            obtain ⟨rfl, rfl, rfl⟩ := hListA
            exact ⟨hPermB, h1, m1, k1, n2, hk2Gt, hn2Le, hOrigASh, hOrigBSh, hBTy2, hOut2⟩
        · simp only [hke, ↓reduceIte] at hgetK
          constructor
          · intro trNd perm origAId origATy hTrAF hfp hTrOp hTrIn hOrigTy
            rw [valueType?_rewriteNodeInPlace] at hOrigTy
            obtain ⟨j, hjLt, hjLen, midTy, hgetJ', hJOut'⟩ := findSoleProducerBefore_some hfp
            have hjSz : j < g.nodes.size := by simpa [rewriteNodeInPlace] using hjLen
            have hgetJ : (rewriteNodeInPlace g fIdx (.matmul true trB0 scaleBits0) #[newA, bId0]).nodes[j]'(by simpa [rewriteNodeInPlace] using hjSz) =
                if fIdx = j then
                  { g.nodes[j]'hjSz with op := .matmul true trB0 scaleBits0, inputs := #[newA, bId0] }
                else g.nodes[j]'hjSz := by
              change (g.nodes.modify fIdx _)[j]'(by simp [hjSz]) = _; rw [Array.getElem_modify]; split <;> rfl
            have htrEq : _ = trNd := hgetJ.symm.trans hgetJ'
            by_cases hje : fIdx = j
            · simp only [hje, ↓reduceIte] at htrEq; rw [← htrEq] at hTrOp; cases hTrOp
            · simp only [hje, ↓reduceIte] at htrEq
              have hfpG : findSoleProducerBefore g.nodes.toList k aId = some trNd := by
                rw [← htrEq]; exact findSoleProducerBefore_of_unique hwf hjLt hjSz (htrEq.symm ▸ hJOut')
              exact (hBit k hkSz trA trB scaleBits aId bId outId outTy aTy bTy
                (hgetK ▸ hOp) (hgetK ▸ hIn) (hgetK ▸ hOut) haTy hbTy).1
                trNd perm origAId origATy hTrAF hfpG hTrOp hTrIn hOrigTy
          · intro trNd perm origBId origBTy hTrBF hfp hTrOp hTrIn hOrigTy
            rw [valueType?_rewriteNodeInPlace] at hOrigTy
            obtain ⟨j, hjLt, hjLen, midTy, hgetJ', hJOut'⟩ := findSoleProducerBefore_some hfp
            have hjSz : j < g.nodes.size := by simpa [rewriteNodeInPlace] using hjLen
            have hgetJ : (rewriteNodeInPlace g fIdx (.matmul true trB0 scaleBits0) #[newA, bId0]).nodes[j]'(by simpa [rewriteNodeInPlace] using hjSz) =
                if fIdx = j then
                  { g.nodes[j]'hjSz with op := .matmul true trB0 scaleBits0, inputs := #[newA, bId0] }
                else g.nodes[j]'hjSz := by
              change (g.nodes.modify fIdx _)[j]'(by simp [hjSz]) = _; rw [Array.getElem_modify]; split <;> rfl
            have htrEq : _ = trNd := hgetJ.symm.trans hgetJ'
            by_cases hje : fIdx = j
            · simp only [hje, ↓reduceIte] at htrEq; rw [← htrEq] at hTrOp; cases hTrOp
            · simp only [hje, ↓reduceIte] at htrEq
              have hfpG : findSoleProducerBefore g.nodes.toList k bId = some trNd := by
                rw [← htrEq]; exact findSoleProducerBefore_of_unique hwf hjLt hjSz (htrEq.symm ▸ hJOut')
              exact (hBit k hkSz trA trB scaleBits aId bId outId outTy aTy bTy
                (hgetK ▸ hOp) (hgetK ▸ hIn) (hgetK ▸ hOut) haTy hbTy).2
                trNd perm origBId origBTy hTrBF hfpG hTrOp hTrIn hOrigTy
      | none =>
        obtain ⟨optB, hchkB, hrestB⟩ := except_bind_ok_f hrestA
        cases optB with
        | none => cases hrestB
        | some newB =>
          cases hrestB
          obtain ⟨hTrBF0, j0, hj0Lt, hj0Sz, perm0, trOutTy0, hJ0Op, hJ0In, hJ0Out, _⟩ :=
            matmulCheckTransposeSide_elim hchkB
          subst hTrBF0
          have hwfR : WellFormed (rewriteNodeInPlace g fIdx (.matmul trA0 true scaleBits0) #[aId0, newB]) := by
            apply rewriteNodeInPlace_preservesWF hwf hfIdx' (.matmul trA0 true scaleBits0) #[aId0, newB]
            intro v hv
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl
            · exact hwf.defBeforeUse fIdx hfIdx' v (by rw [hIIn]; simp)
            · exact allDefinedIdsBefore_mono_f (Nat.le_of_lt hj0Lt)
                (hwf.defBeforeUse j0 hj0Sz v (by rw [hJ0In]; exact List.mem_cons_self ..))
          apply dce_preserves_bitExactMatmul4D hwfR
          intro k hk trA trB scaleBits aId bId outId outTy aTy bTy hOp hIn hOut haTy hbTy
          have hkSz : k < g.nodes.size := by simpa [rewriteNodeInPlace] using hk
          rw [valueType?_rewriteNodeInPlace] at haTy hbTy
          have hgetK : (rewriteNodeInPlace g fIdx (.matmul trA0 true scaleBits0) #[aId0, newB]).nodes[k]'hk =
              if fIdx = k then
                { g.nodes[k]'hkSz with op := .matmul trA0 true scaleBits0, inputs := #[aId0, newB] }
              else g.nodes[k]'hkSz := by
            change (g.nodes.modify fIdx _)[k]'(by simp [hkSz]) = _; rw [Array.getElem_modify]; split <;> rfl
          by_cases hke : fIdx = k
          · subst hke
            simp only [↓reduceIte] at hgetK
            rw [hgetK] at hOp hIn hOut
            injection hOp with hTrAEq hTrBEq hScEq; subst hTrAEq hTrBEq hScEq
            simp only [List.cons.injEq, and_true] at hIn
            rcases hIn with ⟨rfl, rfl⟩
            rw [hIOut] at hOut; simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hOut
            rcases hOut with ⟨rfl, rfl⟩
            rw [haTy0] at haTy; cases haTy
            constructor
            · intro trNd perm origAId origATy hTrAF hfp hTrOp hTrIn hOrigTy
              rw [valueType?_rewriteNodeInPlace] at hOrigTy
              obtain ⟨j, hjLt, hjLen, midTy, hgetJ', hJOut'⟩ := findSoleProducerBefore_some hfp
              have hjSz : j < g.nodes.size := by simpa [rewriteNodeInPlace] using hjLen
              have hgetJ : (rewriteNodeInPlace g fIdx (.matmul trA0 true scaleBits0) #[aId0, newB]).nodes[j]'(by simpa [rewriteNodeInPlace] using hjSz) =
                  g.nodes[j]'hjSz := by
                change (g.nodes.modify fIdx _)[j]'(by simp [hjSz]) = _; rw [Array.getElem_modify]
                have hne : fIdx ≠ j := by omega
                simp [hne]
              have htrEq : g.nodes[j]'hjSz = trNd := hgetJ.symm.trans hgetJ'
              have hfpAG : findSoleProducerBefore g.nodes.toList fIdx aId0 = some trNd := by
                rw [← htrEq]; exact findSoleProducerBefore_of_unique hwf hjLt hjSz (htrEq.symm ▸ hJOut')
              have hfpBG : findSoleProducerBefore g.nodes.toList fIdx bId0 = some (g.nodes[j0]'hj0Sz) :=
                findSoleProducerBefore_of_unique hwf hj0Lt hj0Sz hJ0Out
              have hLhs := (hBit fIdx hfIdx' trA0 false scaleBits0 aId0 bId0 outId0 outTy0 aTy0 bTy0
                hIOp hIIn hIOut haTy0 hbTy0).1 trNd perm origAId origATy hTrAF hfpAG hTrOp hTrIn hOrigTy
              have hRhs := (hBit fIdx hfIdx' trA0 false scaleBits0 aId0 bId0 outId0 outTy0 aTy0 bTy0
                hIOp hIIn hIOut haTy0 hbTy0).2 (g.nodes[j0]'hj0Sz) perm0 newB bTy rfl hfpBG hJ0Op hJ0In hbTy
              rcases hLhs with ⟨hPermA, h1, m1, k1, n1, hm1Gt, hk1Le, hOrigASh, hATy1, hBTy1, hOut1⟩
              rcases hRhs with ⟨_, h2, m2, k2, n2, _, _, hATy2, hOrigBSh, hBTy2, hOut2⟩
              have hEqB : #[1, h1, k1, n1] = #[1, h2, k2, n2] := hBTy1.symm.trans hBTy2
              have hListB := congrArg Array.toList hEqB; simp at hListB
              obtain ⟨rfl, rfl, rfl⟩ := hListB
              exact ⟨hPermA, h1, m1, k1, n1, hm1Gt, hk1Le, hOrigASh, hATy1, hOrigBSh, hOut1⟩
            · intro _ _ _ _ hF; cases hF
          · simp only [hke, ↓reduceIte] at hgetK
            constructor
            · intro trNd perm origAId origATy hTrAF hfp hTrOp hTrIn hOrigTy
              rw [valueType?_rewriteNodeInPlace] at hOrigTy
              obtain ⟨j, hjLt, hjLen, midTy, hgetJ', hJOut'⟩ := findSoleProducerBefore_some hfp
              have hjSz : j < g.nodes.size := by simpa [rewriteNodeInPlace] using hjLen
              have hgetJ : (rewriteNodeInPlace g fIdx (.matmul trA0 true scaleBits0) #[aId0, newB]).nodes[j]'(by simpa [rewriteNodeInPlace] using hjSz) =
                  if fIdx = j then
                    { g.nodes[j]'hjSz with op := .matmul trA0 true scaleBits0, inputs := #[aId0, newB] }
                  else g.nodes[j]'hjSz := by
                change (g.nodes.modify fIdx _)[j]'(by simp [hjSz]) = _; rw [Array.getElem_modify]; split <;> rfl
              have htrEq : _ = trNd := hgetJ.symm.trans hgetJ'
              by_cases hje : fIdx = j
              · simp only [hje, ↓reduceIte] at htrEq; rw [← htrEq] at hTrOp; cases hTrOp
              · simp only [hje, ↓reduceIte] at htrEq
                have hfpG : findSoleProducerBefore g.nodes.toList k aId = some trNd := by
                  rw [← htrEq]; exact findSoleProducerBefore_of_unique hwf hjLt hjSz (htrEq.symm ▸ hJOut')
                exact (hBit k hkSz trA trB scaleBits aId bId outId outTy aTy bTy
                  (hgetK ▸ hOp) (hgetK ▸ hIn) (hgetK ▸ hOut) haTy hbTy).1
                  trNd perm origAId origATy hTrAF hfpG hTrOp hTrIn hOrigTy
            · intro trNd perm origBId origBTy hTrBF hfp hTrOp hTrIn hOrigTy
              rw [valueType?_rewriteNodeInPlace] at hOrigTy
              obtain ⟨j, hjLt, hjLen, midTy, hgetJ', hJOut'⟩ := findSoleProducerBefore_some hfp
              have hjSz : j < g.nodes.size := by simpa [rewriteNodeInPlace] using hjLen
              have hgetJ : (rewriteNodeInPlace g fIdx (.matmul trA0 true scaleBits0) #[aId0, newB]).nodes[j]'(by simpa [rewriteNodeInPlace] using hjSz) =
                  if fIdx = j then
                    { g.nodes[j]'hjSz with op := .matmul trA0 true scaleBits0, inputs := #[aId0, newB] }
                  else g.nodes[j]'hjSz := by
                change (g.nodes.modify fIdx _)[j]'(by simp [hjSz]) = _; rw [Array.getElem_modify]; split <;> rfl
              have htrEq : _ = trNd := hgetJ.symm.trans hgetJ'
              by_cases hje : fIdx = j
              · simp only [hje, ↓reduceIte] at htrEq; rw [← htrEq] at hTrOp; cases hTrOp
              · simp only [hje, ↓reduceIte] at htrEq
                have hfpG : findSoleProducerBefore g.nodes.toList k bId = some trNd := by
                  rw [← htrEq]; exact findSoleProducerBefore_of_unique hwf hjLt hjSz (htrEq.symm ▸ hJOut')
                exact (hBit k hkSz trA trB scaleBits aId bId outId outTy aTy bTy
                  (hgetK ▸ hOp) (hgetK ▸ hIn) (hgetK ▸ hOut) haTy hbTy).2
                  trNd perm origBId origBTy hTrBF hfpG hTrOp hTrIn hOrigTy
    · cases hmatch
  · cases hmatch

private theorem fuseMatmulTransposeStep_bitExact_coreFp16Sem {g g' : SSAGraph CoreOp}
    (hwf : WellFormed g) (hBit : GraphBitExactMatmul4D g)
    (h : fuseMatmulTransposeStep g = .ok (some g')) : SemRefines coreFp16Sem g g' := by
  unfold fuseMatmulTransposeStep at h
  obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatchExcept_some h
  have hidx' : idx < g.nodes.size := by simpa using hidx
  simp only [Nat.zero_add] at hmatch
  rw [show g.nodes.toList[idx] = g.nodes[idx] from rfl] at hmatch
  split at hmatch
  · rename_i trA trB scaleBits aId bId outId outTy hIOp hIIn hIOut
    split at hmatch
    · rename_i aTy bTy haTy hbTy
      obtain ⟨optA, hchkA, hrestA⟩ := except_bind_ok_f hmatch
      cases optA with
      | some newA =>
        cases hrestA
        obtain ⟨hTrAF, j, hjLt, hjSz, perm, trOutTy, hJOp, hJIn, hJOut, _⟩ :=
          matmulCheckTransposeSide_elim hchkA
        subst hTrAF
        have hTrTyEq : trOutTy = aTy := valueType_eq_of_soleProducer hwf hjSz hJOut haTy
        subst hTrTyEq
        have hNewADefJ : newA ∈ g.allDefinedIdsBefore j :=
          hwf.defBeforeUse j hjSz newA (by rw [hJIn]; exact List.mem_cons_self ..)
        have hNewADefIdx : newA ∈ g.allDefinedIdsBefore idx :=
          allDefinedIdsBefore_mono_f (Nat.le_of_lt hjLt) hNewADefJ
        have hNewASome := valueType?_isSome_of_mem_allDefinedIds (allDefinedIdsBefore_sub_all hNewADefIdx)
        cases hOrigATy : g.valueType? newA with
        | none => simp [hOrigATy] at hNewASome
        | some origATy =>
          have hfpJ : findSoleProducerBefore g.nodes.toList idx aId = some (g.nodes[j]'hjSz) :=
            findSoleProducerBefore_of_unique hwf hjLt hjSz hJOut
          obtain ⟨rfl, hH, m, k, n, hmGt1, hkLe128, hOrigASh, haTySh, hbTySh, houtSh⟩ :=
            (hBit idx hidx' false trB scaleBits aId bId outId outTy trOutTy bTy
              hIOp hIIn hIOut haTy hbTy).1 (g.nodes[j]'hjSz) perm newA origATy rfl hfpJ hJOp hJIn hOrigATy
          have hwfR : WellFormed (rewriteNodeInPlace g idx (.matmul true trB scaleBits) #[newA, bId]) := by
            apply rewriteNodeInPlace_preservesWF hwf hidx' (.matmul true trB scaleBits) #[newA, bId]
            intro v hv
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl
            · exact hNewADefIdx
            · exact hwf.defBeforeUse idx hidx' v (by rw [hIIn]; simp)
          have hsemR : SemRefines coreFp16Sem g (rewriteNodeInPlace g idx (.matmul true trB scaleBits) #[newA, bId]) := by
            apply rewriteNodeInPlace_preservesSem coreFp16Sem hidx' (.matmul true trB scaleBits) #[newA, bId]
            intro env envIdx envAfter hInMatch hevPre hevI
            obtain ⟨trIns, aT, hluJ, hEnvA, hopJ⟩ :=
              evalNodes_take_node_at_j coreFp16Sem hwf hjLt hidx' hJOut hevPre
            rw [hJIn] at hluJ; rw [hJOp] at hopJ
            cases hEnvOrig : envIdx newA with
            | none => simp [lookupAll, hEnvOrig] at hluJ
            | some origA =>
              simp only [lookupAll, hEnvOrig, Option.some.injEq] at hluJ; subst hluJ
              unfold evalNode at hevI ⊢
              rw [hIOp, hIIn, hIOut] at hevI; rw [hIOut]
              simp only [lookupAll, hEnvA, List.map_cons, List.map_nil] at hevI
              cases hEnvB : envIdx bId with
              | none => simp [hEnvB] at hevI
              | some bVal =>
                simp only [hEnvB] at hevI
                have hbDef : bId ∈ g.allDefinedIdsBefore idx := hwf.defBeforeUse idx hidx' bId (by rw [hIIn]; simp)
                have hOrigShVal : origA.shape = [1, hH, k, m] := by
                  rw [evalNodes_take_typed coreFp16Sem hwf (Nat.le_of_lt hidx') hInMatch hevPre hNewADefIdx hOrigATy hEnvOrig, hOrigASh]
                have hbShVal : bVal.shape = (if trB then [1, hH, n, k] else [1, hH, k, n]) := by
                  rw [evalNodes_take_typed coreFp16Sem hwf (Nat.le_of_lt hidx') hInMatch hevPre hbDef hbTy hEnvB, hbTySh]
                  cases trB <;> rfl
                have hopJ' : coreFp16Sem.evalOp (.transpose #[0, 1, 3, 2]) [origA]
                    [{ shape := #[1, hH, m, k], dtype := .fp16 }] = some [aT] := hopJ
                have hEqMm := matmulTranspose4D_bitExact_coreFp16Sem.2 trB scaleBits hH m k n
                  origA aT bVal outTy hmGt1 hkLe128 hOrigShVal hbShVal houtSh hopJ'
                simp only [lookupAll, hEnvOrig, hEnvB, List.map_cons, List.map_nil, ← hEqMm]
                exact hevI
          intro env outs hout
          exact evalGraph_dce coreFp16Sem _ hwfR env outs (hsemR env outs hout)
      | none =>
        obtain ⟨optB, hchkB, hrestB⟩ := except_bind_ok_f hrestA
        cases optB with
        | none => cases hrestB
        | some newB =>
          cases hrestB
          obtain ⟨hTrBF, j, hjLt, hjSz, perm, trOutTy, hJOp, hJIn, hJOut, _⟩ :=
            matmulCheckTransposeSide_elim hchkB
          subst hTrBF
          have hTrTyEq : trOutTy = bTy := valueType_eq_of_soleProducer hwf hjSz hJOut hbTy
          subst hTrTyEq
          have hNewBDefJ : newB ∈ g.allDefinedIdsBefore j :=
            hwf.defBeforeUse j hjSz newB (by rw [hJIn]; exact List.mem_cons_self ..)
          have hNewBDefIdx : newB ∈ g.allDefinedIdsBefore idx :=
            allDefinedIdsBefore_mono_f (Nat.le_of_lt hjLt) hNewBDefJ
          have hNewBSome := valueType?_isSome_of_mem_allDefinedIds (allDefinedIdsBefore_sub_all hNewBDefIdx)
          cases hOrigBTy : g.valueType? newB with
          | none => simp [hOrigBTy] at hNewBSome
          | some origBTy =>
            have hfpJ : findSoleProducerBefore g.nodes.toList idx bId = some (g.nodes[j]'hjSz) :=
              findSoleProducerBefore_of_unique hwf hjLt hjSz hJOut
            obtain ⟨rfl, hH, m, k, n, hkGt1, hnLe128, haTySh, hOrigBSh, hbTySh, houtSh⟩ :=
              (hBit idx hidx' trA false scaleBits aId bId outId outTy aTy trOutTy
                hIOp hIIn hIOut haTy hbTy).2 (g.nodes[j]'hjSz) perm newB origBTy rfl hfpJ hJOp hJIn hOrigBTy
            have hwfR : WellFormed (rewriteNodeInPlace g idx (.matmul trA true scaleBits) #[aId, newB]) := by
              apply rewriteNodeInPlace_preservesWF hwf hidx' (.matmul trA true scaleBits) #[aId, newB]
              intro v hv
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl
              · exact hwf.defBeforeUse idx hidx' v (by rw [hIIn]; simp)
              · exact hNewBDefIdx
            have hsemR : SemRefines coreFp16Sem g (rewriteNodeInPlace g idx (.matmul trA true scaleBits) #[aId, newB]) := by
              apply rewriteNodeInPlace_preservesSem coreFp16Sem hidx' (.matmul trA true scaleBits) #[aId, newB]
              intro env envIdx envAfter hInMatch hevPre hevI
              obtain ⟨trIns, bT, hluJ, hEnvB, hopJ⟩ :=
                evalNodes_take_node_at_j coreFp16Sem hwf hjLt hidx' hJOut hevPre
              rw [hJIn] at hluJ; rw [hJOp] at hopJ
              cases hEnvOrig : envIdx newB with
              | none => simp [lookupAll, hEnvOrig] at hluJ
              | some origB =>
                simp only [lookupAll, hEnvOrig, Option.some.injEq] at hluJ; subst hluJ
                unfold evalNode at hevI ⊢
                rw [hIOp, hIIn, hIOut] at hevI; rw [hIOut]
                simp only [lookupAll, hEnvB, List.map_cons, List.map_nil] at hevI
                cases hEnvA : envIdx aId with
                | none => simp [hEnvA] at hevI
                | some aVal =>
                  simp only [hEnvA] at hevI
                  have haDef : aId ∈ g.allDefinedIdsBefore idx := hwf.defBeforeUse idx hidx' aId (by rw [hIIn]; simp)
                  have haShVal : aVal.shape = (if trA then [1, hH, k, m] else [1, hH, m, k]) := by
                    rw [evalNodes_take_typed coreFp16Sem hwf (Nat.le_of_lt hidx') hInMatch hevPre haDef haTy hEnvA, haTySh]
                    cases trA <;> rfl
                  have hOrigShVal : origB.shape = [1, hH, n, k] := by
                    rw [evalNodes_take_typed coreFp16Sem hwf (Nat.le_of_lt hidx') hInMatch hevPre hNewBDefIdx hOrigBTy hEnvOrig, hOrigBSh]
                  have hopJ' : coreFp16Sem.evalOp (.transpose #[0, 1, 3, 2]) [origB]
                      [{ shape := #[1, hH, k, n], dtype := .fp16 }] = some [bT] := hopJ
                  have hEqMm := matmulTranspose4D_bitExact_coreFp16Sem.1 trA scaleBits hH m k n
                    aVal origB bT outTy hkGt1 hnLe128 haShVal hOrigShVal houtSh hopJ'
                  simp only [lookupAll, hEnvA, hEnvOrig, List.map_cons, List.map_nil, ← hEqMm]
                  exact hevI
            intro env outs hout
            exact evalGraph_dce coreFp16Sem _ hwfR env outs (hsemR env outs hout)
    · cases hmatch
  · cases hmatch

private theorem fuseMatmulTransposeLoop_bitExact_coreFp16Sem (fuel : Nat) (g g' : SSAGraph CoreOp)
    (acc cnt : Nat) (hwf : WellFormed g) (hBit : GraphBitExactMatmul4D g)
    (h : fuseMatmulTransposeLoop fuel g acc = .ok (g', cnt)) :
    SemRefines coreFp16Sem g g' := by
  induction fuel generalizing g acc with
  | zero => cases h; intro env outs hout; exact hout
  | succ f ih =>
    unfold fuseMatmulTransposeLoop at h
    obtain ⟨opt, hstep, hrest⟩ := except_bind_ok_f h
    cases opt with
    | none => cases hrest; intro env outs hout; exact hout
    | some g1 =>
      have hwf1 := fuseMatmulTransposeStep_wf hwf hstep
      have hBit1 := fuseMatmulTransposeStep_preserves_bitExactMatmul4D hwf hBit hstep
      have hsem1 := fuseMatmulTransposeStep_bitExact_coreFp16Sem hwf hBit hstep
      have hsem2 := ih g1 (acc + 1) hwf1 hBit1 hrest
      intro env outs hout; exact hsem2 env outs (hsem1 env outs hout)

theorem fuseMatmulTranspose4D_bitExact_coreFp16Sem : S_fuseMatmulTranspose4D_bitExact_coreFp16Sem :=
  fun g g' cnt hwf hBit h => fuseMatmulTransposeLoop_bitExact_coreFp16Sem _ g g' 0 cnt hwf hBit h

theorem e2e_strict_verified_fused_concurrent_sound : S_e2e_strict_verified_fused_concurrent := by
  intro g0 g1 mmTrCnt fuel opts stripMode allowW aneProg aneOut cm
    hwf0 hBitConv0 hBitMm0 hStrict gConv hMmTr g2 hLower hComp
  have hwfConv : WellFormed gConv := wellFormed_fuseConvActCore g0 hwf0
  have hsemConv : SemRefines coreFp16Sem g0 gConv :=
    fuseConvActCore_bitExact_coreFp16Sem g0 hwf0 hBitConv0
  have hBitMmConv : GraphBitExactMatmul4D gConv :=
    fuseConvActCore_preserves_bitExactMatmul4D g0 hwf0 hBitMm0
  have hwf1 : WellFormed g1 := fuseMatmulTransposeLoop_wf _ gConv g1 0 mmTrCnt hwfConv hMmTr
  have hsem1 : SemRefines coreFp16Sem gConv g1 :=
    fuseMatmulTranspose4D_bitExact_coreFp16Sem gConv g1 mmTrCnt hwfConv hBitMmConv hMmTr
  obtain ⟨hCore, summary, fps, hFp, hSz, hFresh, hDon, hEval1⟩ :=
    e2e_strict_verified_concurrent_sound g1 fuel opts stripMode allowW
      aneProg aneOut cm hwf1 hStrict hLower hComp
  refine ⟨hCore, summary, fps, hFp, hSz, hFresh, hDon, ?_⟩
  intro env ysCore hNonNaN hEval0
  exact hEval1 env ysCore hNonNaN (hsem1 env ysCore (hsemConv env ysCore hEval0))

-- ============================================================================
-- 8. Concrete Kernel-Checked Firing Witnesses (`S_fusion_concrete_firing_witnesses`)
-- ============================================================================

private theorem float_eq_of_toBits {a b : Float} (h : a.toBits = b.toBits) : a = b := by
  cases a with | ofModel ma =>
  cases b with | ofModel mb =>
  cases ma with | mk ba va =>
  cases mb with | mk bb vb =>
  dsimp only [Float.toBits] at h
  subst h; rfl

private theorem float_sqrt_4 : Float.sqrt 4.0 = 2.0 := by
  apply float_eq_of_toBits
  dsimp only [Float.sqrt, Float.Model.sqrt, Float.Model.UnpackedFloat.sqrt,
    Float.Model.UnpackedFloat.sqrtCore]
  have h4 : (4.0 : Float).toModel.unpack =
      Float.Model.UnpackedFloat.finite .positive 4503599627370496 (-50) (by decide) := rfl
  rw [h4]; dsimp only
  have hte : min ((-50 : Int).ediv 2)
      (Float.Model.Format.binary64.targetExponent
        ((Float.Model.totalExponent 4503599627370496 (-50) + 1).ediv 2)) = -51 := by decide
  rw [hte]
  have hsh : (4503599627370496 <<< (-50 - 2 * (-51 : Int)).toNat) =
      4503599627370496 * 4503599627370496 := by decide
  rw [hsh, nat_sqrt_mul_self]
  decide

private theorem forIn_range_one {m : Type → Type} [Monad m] [LawfulMonad m] {β : Type}
    (init : β) (f : Nat → β → m (ForInStep β)) :
    forIn [:1] init f = (f 0 init >>= fun s => match s with | .done b => pure b | .yield b => pure b) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp; rfl

private theorem computeFoldedScale_div2_concrete (nm : String) :
    computeFoldedScale nm 0x3c00 (f16ToFloat 0x4000) true = .ok (some 0x3800) := by
  unfold computeFoldedScale
  have h2 : f16ToFloat 0x4000 = 2.0 := float_eq_of_toBits (by decide)
  have h1 : f16ToFloat 0x3c00 = 1.0 := float_eq_of_toBits (by decide)
  have hne0 : ((2.0 : Float) == 0.0) = false := by decide
  have hdiv : (1.0 : Float) / 2.0 = 0.5 := float_eq_of_toBits (by decide)
  have hf16 : floatToF16CanonicalZero 0.5 = 0x3800 := by decide
  simp only [h2, h1, Bool.true_and, hne0, Bool.false_eq_true, ↓reduceIte, hdiv, hf16, pure, Except.pure]
  split
  · rfl
  · rename_i hneg
    exact absurd (by decide) hneg

private theorem computeBNAffineF64_concrete (ctx : String) :
    computeBNAffineF64 #[2.0] #[3.0] #[1.0] #[4.0] 0.0 1 ctx = .ok (#[1.0], #[2.0]) := by
  unfold computeBNAffineF64
  have h1 : ((0.0 : Float).isNaN || (0.0 : Float).isInf || decide ((0.0 : Float) < 0.0)) = false := by decide
  have h2 : ¬((4.0 : Float) < 0.0) := by decide
  have h3 : (4.0 : Float) + 0.0 = 4.0 := float_eq_of_toBits (by decide)
  have h4 : (decide ((4.0 : Float) <= 0.0) || (4.0 : Float).isNaN || (4.0 : Float).isInf) = false := by decide
  have h5 : (2.0 : Float) / 2.0 = 1.0 := float_eq_of_toBits (by decide)
  have h6 : ((1.0 : Float).isNaN || (1.0 : Float).isInf) = false := by decide
  have h7 : (3.0 : Float) - (1.0 : Float) * 1.0 = 2.0 := float_eq_of_toBits (by decide)
  have hg4 : (#[4.0] : Array Float)[0]! = 4.0 := rfl
  have hg2 : (#[2.0] : Array Float)[0]! = 2.0 := rfl
  have hg3 : (#[3.0] : Array Float)[0]! = 3.0 := rfl
  have hg1 : (#[1.0] : Array Float)[0]! = 1.0 := rfl
  simp only [List.size_toArray, List.length_cons, List.length_nil, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte, h1, forIn_range_one, hg4, hg2, hg3, hg1,
    h2, h3, h4, float_sqrt_4, h5, h6, h7, bind, Except.bind, pure, Except.pure]
  rfl

private theorem foldBNAffineWeights_concrete :
    foldBNAffineWeights #[1.0] #[1.0] #[1.0] #[2.0] 1 = (#[1.0], #[3.0]) := by
  unfold foldBNAffineWeights
  have h1 : (1.0 : Float) * 1.0 = 1.0 := float_eq_of_toBits (by decide)
  have h2 : (1.0 : Float) + 2.0 = 3.0 := float_eq_of_toBits (by decide)
  have hg1 : (#[1.0] : Array Float)[0]! = 1.0 := rfl
  have hg2 : (#[2.0] : Array Float)[0]! = 2.0 := rfl
  simp only [Id.run, forIn_range_one, List.size_toArray, List.length_cons, List.length_nil,
    Nat.div_one, Nat.zero_mul, Nat.zero_add, hg1, hg2, h1, h2, bind, pure]
  rfl

private def witnessTy2 : TensorType := { shape := #[1, 1, 2, 2], dtype := .fp16 }
private def witnessTy1 : TensorType := { shape := #[1, 1, 1, 1], dtype := .fp16 }
private def witnessWTy4 : TensorType := { shape := #[1, 1, 1, 1], dtype := .f32 }
private def witnessTy1f32 : TensorType := { shape := #[1], dtype := .f32 }

private def witnessMmDivGraph : SSAGraph CoreOp := {
  target := .h16
  inputs := #[(0, "a", witnessTy2), (1, "b", witnessTy2)]
  nodes := #[
    { name := "mm", op := .matmul false false 0x3c00, inputs := #[0, 1], outputs := #[(2, witnessTy2)] },
    { name := "div", op := .elemUnary (.scalarDiv 0x4000), inputs := #[2], outputs := #[(3, witnessTy2)] }
  ]
  outputs := #[3]
}

private def witnessMmDivFused : SSAGraph CoreOp := {
  target := .h16
  inputs := #[(0, "a", witnessTy2), (1, "b", witnessTy2)]
  nodes := #[
    { name := "mm", op := .matmul false false 0x3800, inputs := #[0, 1], outputs := #[(3, witnessTy2)] }
  ]
  outputs := #[3]
}

private theorem witness_matmulDiv_firing :
    WellFormed witnessMmDivGraph ∧
    GraphExactMatmulScales witnessMmDivGraph ∧
    (∃ nd ∈ witnessMmDivGraph.nodes.toList, nd.op = .matmul false false 0x3c00) ∧
    (∃ nd ∈ witnessMmDivGraph.nodes.toList, nd.op = .elemUnary (.scalarDiv 0x4000)) ∧
    fuseMatmulCore witnessMmDivGraph = .ok (witnessMmDivFused, 1) ∧
    (1 : Nat) ≥ 1 ∧
    (∃ nd ∈ witnessMmDivFused.nodes.toList, nd.op = .matmul false false 0x3800) := by
  have hTrLoop : fuseMatmulTransposeLoop (witnessMmDivGraph.nodes.size + 1) witnessMmDivGraph 0 =
      .ok (witnessMmDivGraph, 0) := rfl
  have hScaleStep1 : fuseMatmulScaleStep witnessMmDivGraph = .ok (some witnessMmDivFused) := by
    change (match computeFoldedScale "div" 0x3c00 (f16ToFloat 0x4000) true with
      | Except.error e => Except.error e
      | Except.ok (some newBits) =>
        Except.ok (some (dce (rewriteNodeInPlace witnessMmDivGraph 1
          (.matmul false false newBits) #[0, 1] (some "mm"))))
      | Except.ok none => Except.ok none) = Except.ok (some witnessMmDivFused)
    rw [computeFoldedScale_div2_concrete]; rfl
  have hScaleStep2 : fuseMatmulScaleStep witnessMmDivFused = .ok none := rfl
  have hFuseMm : fuseMatmulCore witnessMmDivGraph = .ok (witnessMmDivFused, 1) := by
    unfold fuseMatmulCore
    rw [hTrLoop]
    dsimp only [bind, Except.bind]
    unfold fuseMatmulScaleLoop
    rw [hScaleStep1]
    dsimp only [bind, Except.bind]
    unfold fuseMatmulScaleLoop
    rw [hScaleStep2]
    rfl
  refine ⟨?_, ?_, ?_, ?_, hFuseMm, by omega, ?_⟩
  · refine ⟨?_, ?_, by decide, ?_, ?_, by decide⟩
    · intro i hi; match i, hi with | 0, _ => rfl | 1, _ => rfl
    · intro i hi d hd; match i, hi with
      | 0, _ | 1, _ => change d ∈ [1, 1, 2, 2] at hd; simp at hd; rcases hd with rfl | rfl <;> omega
    · intro i hi v hv; match i, hi with
      | 0, _ => change v ∈ [0, 1] at hv; change v ∈ [0, 1]; exact hv
      | 1, _ => change v ∈ [2] at hv; change v ∈ [0, 1, 2]; simp at hv ⊢; exact Or.inr (Or.inr hv)
    · intro i hi o ho d hd; match i, hi with
      | 0, _ => change o ∈ [(2, witnessTy2)] at ho; simp at ho; subst ho; change d ∈ [1, 1, 2, 2] at hd; simp at hd; rcases hd with rfl | rfl <;> omega
      | 1, _ => change o ∈ [(3, witnessTy2)] at ho; simp at ho; subst ho; change d ∈ [1, 1, 2, 2] at hd; simp at hd; rcases hd with rfl | rfl <;> omega
  · intro g1 cnt1 hTr1
    rw [hTrLoop] at hTr1
    cases hTr1
    refine ⟨?_, ?_⟩
    · intro idx hidx
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro _ _ _ _ _ _ _ _ _ _ _ _ _ hop; match idx, hidx with | 0, _ | 1, _ => cases hop
      · intro scBits mmId outId scOutTy mmNd trA trB oldBits newBits aId bId mmOutId mmOutTy
          hop hin hout hprod hmmOp hmmIn hmmOut hcfs
        match idx, hidx with
        | 0, _ => cases hop
        | 1, _ =>
          cases hop
          change [2] = [mmId] at hin; cases hin
          change some witnessMmDivGraph.nodes[0] = some mmNd at hprod
          cases hprod
          cases hmmOp
          change computeFoldedScale "div" 0x3c00 (f16ToFloat 0x4000) true = .ok (some newBits) at hcfs
          rw [computeFoldedScale_div2_concrete] at hcfs
          cases hcfs
          refine ⟨2, rfl, 1, mkRat 1 2, rfl, rfl, by decide, ?_⟩
          rw [Rat.div_def, Rat.one_mul, Rat.inv_def]; rfl
      · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hop; match idx, hidx with | 0, _ | 1, _ => cases hop
      · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hop; match idx, hidx with | 0, _ | 1, _ => cases hop
    · intro g1' hstep1
      rw [hScaleStep1] at hstep1
      cases hstep1
      refine ⟨?_, ?_⟩
      · intro idx hidx
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro _ _ _ _ _ _ _ _ _ _ _ _ _ hop; match idx, hidx with | 0, _ => cases hop
        · intro _ _ _ _ _ _ _ _ _ _ _ _ _ hop; match idx, hidx with | 0, _ => cases hop
        · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hop; match idx, hidx with | 0, _ => cases hop
        · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hop; match idx, hidx with | 0, _ => cases hop
      · intro g2' hstep2
        rw [hScaleStep2] at hstep2; cases hstep2
  · exact ⟨witnessMmDivGraph.nodes[0]'(by decide), by simp [witnessMmDivGraph], rfl⟩
  · exact ⟨witnessMmDivGraph.nodes[1]'(by decide), by simp [witnessMmDivGraph], rfl⟩
  · exact ⟨witnessMmDivFused.nodes[0]'(by decide), by simp [witnessMmDivFused], rfl⟩

private def witnessConvBnGraph : SSAGraph HighOp := {
  target := .h16
  inputs := #[(0, "x", witnessTy1)]
  nodes := #[
    { name := "w", op := .core (.const (.f32 #[1.0])), inputs := #[], outputs := #[(1, witnessWTy4)] },
    { name := "b", op := .core (.const (.f32 #[1.0])), inputs := #[], outputs := #[(2, witnessTy1f32)] },
    { name := "scale", op := .core (.const (.f32 #[2.0])), inputs := #[], outputs := #[(3, witnessTy1f32)] },
    { name := "bn_b", op := .core (.const (.f32 #[3.0])), inputs := #[], outputs := #[(4, witnessTy1f32)] },
    { name := "mean", op := .core (.const (.f32 #[1.0])), inputs := #[], outputs := #[(5, witnessTy1f32)] },
    { name := "var", op := .core (.const (.f32 #[4.0])), inputs := #[], outputs := #[(6, witnessTy1f32)] },
    { name := "conv", op := .core (.conv 1 1 1 1 #[0, 0, 0, 0] 1 true .none),
      inputs := #[0, 1, 2], outputs := #[(7, witnessTy1)] },
    { name := "bn", op := .batchNorm 0.0, inputs := #[7, 3, 4, 5, 6], outputs := #[(8, witnessTy1)] }
  ]
  outputs := #[8]
}

private def witnessConvBnFused : SSAGraph HighOp := {
  target := .h16
  inputs := #[(0, "x", witnessTy1)]
  nodes := #[
    { name := "conv_bn_w", op := .core (.const (.f32 #[1.0])), inputs := #[], outputs := #[(9, witnessWTy4)] },
    { name := "conv_bn_b", op := .core (.const (.f32 #[3.0])), inputs := #[], outputs := #[(10, witnessTy1f32)] },
    { name := "conv", op := .core (.conv 1 1 1 1 #[0, 0, 0, 0] 1 true .none),
      inputs := #[0, 9, 10], outputs := #[(8, witnessTy1)] }
  ]
  outputs := #[8]
}

private theorem findFirstNodeMatchExceptHigh_at_last {β : Type}
    (f : Nat → IRNode HighOp → Except String (Option β))
    (pre : List (IRNode HighOp)) (last : IRNode HighOp) (start : Nat)
    (hpre : ∀ k (hk : k < pre.length), f (start + k) pre[k] = .ok none) :
    findFirstNodeMatchExceptHigh f start (pre ++ [last]) = f (start + pre.length) last := by
  induction pre generalizing start with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.add_zero, findFirstNodeMatchExceptHigh,
      bind, Except.bind, pure, Except.pure]
    cases f start last with
    | error e => rfl
    | ok opt => cases opt <;> rfl
  | cons nd rest ih =>
    simp only [List.cons_append, List.length_cons, findFirstNodeMatchExceptHigh, bind, Except.bind]
    have h0 : f start nd = .ok none := hpre 0 (by simp)
    rw [h0]; dsimp only
    have hrest : ∀ k (hk : k < rest.length), f (start + 1 + k) rest[k] = .ok none := by
      intro k hk
      have := hpre (k + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using this
    rw [ih (start + 1) hrest, Nat.add_assoc, Nat.add_comm 1 rest.length]

private theorem fuseConvBatchNormStep_fires_at_last {g : SSAGraph HighOp}
    {pre : List (IRNode HighOp)} {bnNd convNd wNd : IRNode HighOp}
    {eps : Float} {xId scaleId bId meanId varId bnOutId : ValueId} {bnOutTy : TensorType}
    {kh kw sh sw : Nat} {pads : Array Nat} {groups : Nat} {hasBias : Bool}
    {convOutId inXId wId biasId : ValueId}
    {wF64Orig convBiasOrig scaleF64 bVecF64 meanF64 varF64 : Array Float}
    {scalePay bnBPay meanPay varPay : ConstPayload}
    {wOutId : ValueId} {wTy : TensorType}
    {factor bnShift wNew bNew : Array Float}
    (hnodes : g.nodes.toList = pre ++ [bnNd])
    (hpre : ∀ nd ∈ pre, ∀ eps', nd.op ≠ .batchNorm eps')
    (hbnOp : bnNd.op = .batchNorm eps)
    (hbnIn : bnNd.inputs.toList = [xId, scaleId, bId, meanId, varId])
    (hbnOut : bnNd.outputs.toList = [(bnOutId, bnOutTy)])
    (hcc : (g.consumerCount xId == 1) = true)
    (hconv : findSoleProducerBefore g.nodes.toList pre.length xId = some convNd)
    (hconvOp : convNd.op = .core (.conv kh kw sh sw pads groups hasBias .none))
    (hconvOut : convNd.outputs.toList = [(convOutId, bnOutTy)])
    (hOutEq : (bnOutTy == bnOutTy) = true)
    (hconvIn : convNd.inputs.toList = [inXId, wId, biasId])
    (hw : findSoleProducerBefore g.nodes.toList pre.length wId = some wNd)
    (hwOp : wNd.op = .core (.const (.f32 wF64Orig)))
    (hwIn : wNd.inputs.toList = [])
    (hwOut : wNd.outputs.toList = [(wOutId, wTy)])
    (hsz4 : (wTy.shape.size != 4) = false)
    (hchk : (wTy.shape[0]! == 0 || wF64Orig.isEmpty || wF64Orig.size % wTy.shape[0]! != 0) = false)
    (hrb : readConvBiasBefore g pre.length (some biasId) wTy.shape[0]!
      s!"node '{bnNd.name}' (Conv+BatchNormalization)" = .ok convBiasOrig)
    (hrs : readBnConstBefore g pre.length scaleId
      s!"node '{bnNd.name}' (Conv+BatchNormalization)" "scale" = .ok (scalePay, scaleF64))
    (hrbn : readBnConstBefore g pre.length bId
      s!"node '{bnNd.name}' (Conv+BatchNormalization)" "B" = .ok (bnBPay, bVecF64))
    (hrm : readBnConstBefore g pre.length meanId
      s!"node '{bnNd.name}' (Conv+BatchNormalization)" "mean" = .ok (meanPay, meanF64))
    (hrv : readBnConstBefore g pre.length varId
      s!"node '{bnNd.name}' (Conv+BatchNormalization)" "var" = .ok (varPay, varF64))
    (hcomp : computeBNAffineF64 scaleF64 bVecF64 meanF64 varF64 eps wTy.shape[0]!
      s!"node '{bnNd.name}' (Conv+BatchNormalization)" = .ok (factor, bnShift))
    (hfold : foldBNAffineWeights wF64Orig convBiasOrig factor bnShift wTy.shape[0]! = (wNew, bNew)) :
    fuseConvBatchNormStep g = .ok (some (dce (insertBeforeAndRewriteHigh g pre.length
      [{ name := s!"{convNd.name}_bn_w", op := .core (.const (.f32 wNew)), inputs := #[],
         outputs := #[(g.nextValueId, { shape := wTy.shape, dtype := .f32 })] },
       { name := s!"{convNd.name}_bn_b", op := .core (.const (.f32 bNew)), inputs := #[],
         outputs := #[(g.nextValueId + 1, { shape := #[wTy.shape[0]!], dtype := .f32 })] }]
      (.core (.conv kh kw sh sw pads groups true .none))
      #[inXId, g.nextValueId, g.nextValueId + 1] (some convNd.name)))) := by
  unfold fuseConvBatchNormStep
  rw [hnodes, findFirstNodeMatchExceptHigh_at_last]
  · simp only [Nat.zero_add, hbnOp, hbnIn, hbnOut, hcc, ↓reduceIte, ← hnodes, hconv,
      hconvOp, hconvOut, hOutEq, hconvIn, hw, hwOp, hwIn, hwOut,
      ConstPayload.toFloat64?, hsz4, Bool.false_eq_true, hchk,
      hrb, hrs, hrbn, hrm, hrv, hcomp, hfold, bind, Except.bind, pure, Except.pure]
  · intro k hk
    have hne := hpre pre[k] (List.getElem_mem hk)
    cases h : pre[k].op with
    | batchNorm eps' => exact absurd h (hne eps')
    | _ => rfl

private theorem witness_convBn_dce :
    dce (insertBeforeAndRewriteHigh witnessConvBnGraph 7
      [{ name := "conv_bn_w", op := .core (.const (.f32 #[1.0])), inputs := #[],
         outputs := #[(9, witnessWTy4)] },
       { name := "conv_bn_b", op := .core (.const (.f32 #[3.0])), inputs := #[],
         outputs := #[(10, witnessTy1f32)] }]
      (.core (.conv 1 1 1 1 #[0, 0, 0, 0] 1 true .none)) #[0, 9, 10] (some "conv")) =
    witnessConvBnFused := rfl

private theorem witness_convBn_step1 :
    fuseConvBatchNormStep witnessConvBnGraph = .ok (some witnessConvBnFused) := by
  let pre := witnessConvBnGraph.nodes.toList.take 7
  have hstep := fuseConvBatchNormStep_fires_at_last
    (g := witnessConvBnGraph) (pre := pre) (bnNd := witnessConvBnGraph.nodes[7])
    (convNd := witnessConvBnGraph.nodes[6]) (wNd := witnessConvBnGraph.nodes[0])
    (eps := 0.0) (xId := 7) (scaleId := 3) (bId := 4) (meanId := 5) (varId := 6)
    (bnOutId := 8) (bnOutTy := witnessTy1)
    (kh := 1) (kw := 1) (sh := 1) (sw := 1) (pads := #[0, 0, 0, 0]) (groups := 1) (hasBias := true)
    (convOutId := 7) (inXId := 0) (wId := 1) (biasId := 2)
    (wF64Orig := #[1.0]) (convBiasOrig := #[1.0]) (scaleF64 := #[2.0])
    (bVecF64 := #[3.0]) (meanF64 := #[1.0]) (varF64 := #[4.0])
    (scalePay := .f32 #[2.0]) (bnBPay := .f32 #[3.0]) (meanPay := .f32 #[1.0]) (varPay := .f32 #[4.0])
    (wOutId := 1) (wTy := witnessWTy4)
    (factor := #[1.0]) (bnShift := #[2.0]) (wNew := #[1.0]) (bNew := #[3.0])
    rfl
    (fun nd hnd eps' => by
      change nd ∈ [witnessConvBnGraph.nodes[0], witnessConvBnGraph.nodes[1],
        witnessConvBnGraph.nodes[2], witnessConvBnGraph.nodes[3],
        witnessConvBnGraph.nodes[4], witnessConvBnGraph.nodes[5],
        witnessConvBnGraph.nodes[6]] at hnd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
      rcases hnd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> intro h <;> cases h)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (computeBNAffineF64_concrete _) foldBNAffineWeights_concrete
  exact hstep.trans (congrArg (Except.ok ∘ some) witness_convBn_dce)

private theorem witness_convBn_firing :
    WellFormed witnessConvBnGraph ∧
    GraphExactBnFolds witnessConvBnGraph ∧
    (∃ nd ∈ witnessConvBnGraph.nodes.toList, nd.op = .batchNorm 0.0) ∧
    highFuse witnessConvBnGraph = .ok (witnessConvBnFused, 1, 0) ∧
    (1 : Nat) ≥ 1 ∧
    (∃ nd ∈ witnessConvBnFused.nodes.toList, nd.op = .core (.const (.f32 #[1.0]))) ∧
    (∃ nd ∈ witnessConvBnFused.nodes.toList, nd.op = .core (.const (.f32 #[3.0]))) := by
  have hBnStep1 : fuseConvBatchNormStep witnessConvBnGraph = .ok (some witnessConvBnFused) :=
    witness_convBn_step1
  have hBnStep2 : fuseConvBatchNormStep witnessConvBnFused = .ok none := rfl
  have hBnPass : fuseConvBatchNormPass witnessConvBnGraph = .ok (witnessConvBnFused, 1) := by
    unfold fuseConvBatchNormPass
    unfold fuseConvBatchNormLoop
    rw [hBnStep1]
    dsimp only [bind, Except.bind]
    unfold fuseConvBatchNormLoop
    rw [hBnStep2]
    rfl
  have hHighFuse : highFuse witnessConvBnGraph = .ok (witnessConvBnFused, 1, 0) := by
    unfold highFuse
    rw [hBnPass]
    rfl
  refine ⟨?_, ?_, ?_, hHighFuse, by omega, ?_, ?_⟩
  · refine ⟨?_, ?_, by decide, ?_, ?_, by decide⟩
    · intro i hi; match i, hi with | 0, _ => rfl
    · intro i hi d hd; match i, hi with | 0, _ => change d ∈ [1, 1, 1, 1] at hd; simp at hd; subst hd; omega
    · intro i hi v hv; match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => change v ∈ ([] : List ValueId) at hv; cases hv
      | 6, _ => change v ∈ [0, 1, 2] at hv; change v ∈ [0, 1, 2, 3, 4, 5, 6]; simp at hv ⊢; rcases hv with rfl | rfl | rfl <;> simp
      | 7, _ => change v ∈ [7, 3, 4, 5, 6] at hv; change v ∈ [0, 1, 2, 3, 4, 5, 6, 7]; simp at hv ⊢; rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp
    · intro i hi o ho d hd; match i, hi with
      | 0, _ => change o ∈ [(1, witnessWTy4)] at ho; simp at ho; subst ho; change d ∈ [1, 1, 1, 1] at hd; simp at hd; subst hd; omega
      | 1, _ => change o ∈ [(2, witnessTy1f32)] at ho; simp at ho; subst ho; change d ∈ [1] at hd; simp at hd; subst hd; omega
      | 2, _ => change o ∈ [(3, witnessTy1f32)] at ho; simp at ho; subst ho; change d ∈ [1] at hd; simp at hd; subst hd; omega
      | 3, _ => change o ∈ [(4, witnessTy1f32)] at ho; simp at ho; subst ho; change d ∈ [1] at hd; simp at hd; subst hd; omega
      | 4, _ => change o ∈ [(5, witnessTy1f32)] at ho; simp at ho; subst ho; change d ∈ [1] at hd; simp at hd; subst hd; omega
      | 5, _ => change o ∈ [(6, witnessTy1f32)] at ho; simp at ho; subst ho; change d ∈ [1] at hd; simp at hd; subst hd; omega
      | 6, _ => change o ∈ [(7, witnessTy1)] at ho; simp at ho; subst ho; change d ∈ [1, 1, 1, 1] at hd; simp at hd; subst hd; omega
      | 7, _ => change o ∈ [(8, witnessTy1)] at ho; simp at ho; subst ho; change d ∈ [1, 1, 1, 1] at hd; simp at hd; subst hd; omega
  · refine ⟨?_, ?_⟩
    · intro idx hidx eps xId scaleId bId meanId varId bnOutId bnOutTy convNd wNd
        kh kw sh sw pads groups hasBias convOutId convOutTy inXId wId biasId?
        wPay wOutId wTy wF64Orig convBiasOrig scaleF64 bVecF64 meanF64 varF64 factorF64 bnShiftF64
        scalePay bnBPay meanPay varPay
        hBnOp hBnIn hBnOut _ hConvProd hConvOp _ _ hConvIn hWProd hWOp _ hWOut _ _cout _ hWF64 _ _
        hBiasCase hScCase hBCase hMCase hVCase hCompBn
      have hIdxCases : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 := by
        have : witnessConvBnGraph.nodes.size = 8 := rfl
        omega
      rcases hIdxCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · cases hBnOp
      · cases hBnOp
      · cases hBnOp
      · cases hBnOp
      · cases hBnOp
      · cases hBnOp
      · cases hBnOp
      · cases hBnOp
        change [7, 3, 4, 5, 6] = [xId, scaleId, bId, meanId, varId] at hBnIn
        simp only [List.cons.injEq, and_true] at hBnIn
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hBnIn
        change some witnessConvBnGraph.nodes[6] = some convNd at hConvProd
        cases hConvProd
        cases hConvOp
        change (0, 1, some 2) = (inXId, wId, biasId?) at hConvIn
        simp only [Prod.mk.injEq] at hConvIn
        obtain ⟨rfl, rfl, rfl⟩ := hConvIn
        change some witnessConvBnGraph.nodes[0] = some wNd at hWProd
        cases hWProd
        cases hWOp
        change [(1, witnessWTy4)] = [(wOutId, wTy)] at hWOut
        simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hWOut
        obtain ⟨rfl, rfl⟩ := hWOut
        have hWOrigEq : wF64Orig = #[1.0] := (Option.some.inj hWF64).symm
        subst hWOrigEq
        have hBiasEq : convBiasOrig = #[1.0] := by
          rcases hBiasCase with ⟨hN, _⟩ | ⟨bid, biasNd, bPay, bOutId, bTy, hSome, hBProd, hBOp, _, _, hBF64, _⟩
          · cases hN
          · cases hSome
            change some witnessConvBnGraph.nodes[1] = some biasNd at hBProd
            cases hBProd; cases hBOp; exact (Option.some.inj hBF64).symm
        subst hBiasEq
        have hScEq : scaleF64 = #[2.0] := by
          obtain ⟨sNd, _, _, hP, hO, _, _, hF⟩ := hScCase
          change some witnessConvBnGraph.nodes[2] = some sNd at hP; cases hP; cases hO; exact (Option.some.inj hF).symm
        have hBEq : bVecF64 = #[3.0] := by
          obtain ⟨bNd, _, _, hP, hO, _, _, hF⟩ := hBCase
          change some witnessConvBnGraph.nodes[3] = some bNd at hP; cases hP; cases hO; exact (Option.some.inj hF).symm
        have hMEq : meanF64 = #[1.0] := by
          obtain ⟨mNd, _, _, hP, hO, _, _, hF⟩ := hMCase
          change some witnessConvBnGraph.nodes[4] = some mNd at hP; cases hP; cases hO; exact (Option.some.inj hF).symm
        have hVEq : varF64 = #[4.0] := by
          obtain ⟨vNd, _, _, hP, hO, _, _, hF⟩ := hVCase
          change some witnessConvBnGraph.nodes[5] = some vNd at hP; cases hP; cases hO; exact (Option.some.inj hF).symm
        subst hScEq hBEq hMEq hVEq
        change computeBNAffineF64 #[2.0] #[3.0] #[1.0] #[4.0] 0.0 1
          "node 'bn' (Conv+BatchNormalization)" = .ok (factorF64, bnShiftF64) at hCompBn
        rw [computeBNAffineF64_concrete] at hCompBn
        cases hCompBn
        dsimp only [_cout]
        rw [show witnessWTy4.shape[0]! = 1 from rfl,
            show (#[1.0] : Array Float).size / 1 = 1 from by decide,
            foldBNAffineWeights_concrete]
        refine ⟨0, #[1], #[1], #[2], #[3], #[1], #[4], #[mkRat 1 2], #[1], #[2], #[1], #[3],
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
        refine ⟨by decide, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
        intro oc hoc
        have hoc0 : oc = 0 := by omega
        subst hoc0
        have hHalf : (mkRat 1 2) = { num := 1, den := 2, den_nz := by decide, reduced := by decide } := rfl
        refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩
        · simp [hHalf, Rat.add_zero, Rat.mul_def, Rat.normalize]
        · simp [hHalf, Rat.mul_def, Rat.normalize]
        · simp [Rat.mul_one, Rat.sub_def, Rat.normalize]
        · simp [Rat.mul_one, Rat.add_def, Rat.normalize]
        · intro k hk
          have hk0 : k = 0 := by omega
          subst hk0; simp [Rat.mul_one]
    · intro g1' hstep1
      rw [hBnStep1] at hstep1
      cases hstep1
      refine ⟨?_, ?_⟩
      · intro idx hidx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hBnOp
        match idx, hidx with
        | 0, _ | 1, _ | 2, _ => cases hBnOp
      · intro g2' hstep2
        rw [hBnStep2] at hstep2; cases hstep2
  · exact ⟨witnessConvBnGraph.nodes[7]'(by decide), by simp [witnessConvBnGraph], rfl⟩
  · exact ⟨witnessConvBnFused.nodes[0]'(by decide), by simp [witnessConvBnFused], rfl⟩
  · exact ⟨witnessConvBnFused.nodes[1]'(by decide), by simp [witnessConvBnFused], rfl⟩

private def witnessConvReluGraph : SSAGraph CoreOp := {
  target := .h16
  inputs := #[(0, "x", witnessTy1)]
  nodes := #[
    { name := "w", op := .const (.f32 #[1.0]), inputs := #[], outputs := #[(1, witnessWTy4)] },
    { name := "conv", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none,
      inputs := #[0, 1], outputs := #[(2, witnessTy1)] },
    { name := "relu", op := .lut .relu, inputs := #[2], outputs := #[(3, witnessTy1)] }
  ]
  outputs := #[3]
}

private def witnessConvReluStep1 : SSAGraph CoreOp := {
  target := .h16
  inputs := #[(0, "x", witnessTy1)]
  nodes := #[
    { name := "w", op := .const (.f32 #[1.0]), inputs := #[], outputs := #[(1, witnessWTy4)] },
    { name := "conv", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none,
      inputs := #[0, 1], outputs := #[(2, witnessTy1)] },
    { name := "conv", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .relu,
      inputs := #[0, 1], outputs := #[(3, witnessTy1)] }
  ]
  outputs := #[3]
}

private theorem witnessConvRelu_prod1 :
    witnessConvReluGraph.producerOf? 1 = some (0, witnessConvReluGraph.nodes[0], 0) := by
  unfold SSAGraph.producerOf?
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  simp [witnessConvReluGraph, List.range', Std.Legacy.Range.forIn'_eq_forIn'_range']

private theorem witnessConvRelu_notQuant :
    isConvQuantWeightCore witnessConvReluGraph witnessConvReluGraph.nodes[1] = false := by
  unfold isConvQuantWeightCore isDequantProducerCore
  change (match witnessConvReluGraph.producerOf? 1 with
    | some (_, nd, _) => match nd.op with | .dequantize _ => true | _ => false
    | none => false) = false
  rw [witnessConvRelu_prod1]; rfl

private theorem witnessConvRelu_rule1 :
    ruleFuseConvAct.apply witnessConvReluGraph = some witnessConvReluStep1 := by
  have hstep : ∀ (f : Nat → IRNode CoreOp → Option (SSAGraph CoreOp)),
      f 0 witnessConvReluGraph.nodes[0] = none → f 1 witnessConvReluGraph.nodes[1] = none →
      findFirstNodeMatch f 0 witnessConvReluGraph.nodes.toList = f 2 witnessConvReluGraph.nodes[2] := by
    intro f h0 h1
    have heq : witnessConvReluGraph.nodes.toList =
        [witnessConvReluGraph.nodes[0], witnessConvReluGraph.nodes[1], witnessConvReluGraph.nodes[2]] := rfl
    rw [heq]
    simp only [findFirstNodeMatch, h0, h1]
    cases f 2 witnessConvReluGraph.nodes[2] <;> rfl
  unfold ruleFuseConvAct
  dsimp only
  rw [hstep _ rfl rfl]
  have h2 : witnessConvReluGraph.nodes[2] =
      { name := "relu", op := .lut .relu, inputs := #[2], outputs := #[(3, witnessTy1)] } := rfl
  have h1 : witnessConvReluGraph.nodes[1] =
      { name := "conv", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none,
        inputs := #[0, 1], outputs := #[(2, witnessTy1)] } := rfl
  have hc : (witnessConvReluGraph.consumerCount 2 == 1) = true := rfl
  have hp : findSoleProducerBefore witnessConvReluGraph.nodes.toList 2 2 = some witnessConvReluGraph.nodes[1] := rfl
  have heq : (witnessTy1 == witnessTy1) = true := rfl
  have hrw : rewriteNodeInPlace witnessConvReluGraph 2
      (.conv 1 1 1 1 #[0, 0, 0, 0] 1 false .relu) #[0, 1] (some "conv") = witnessConvReluStep1 := rfl
  rw [h2]; dsimp only [neActToConvAct]
  rw [hc]; simp only [↓reduceIte, hp]
  rw [witnessConvRelu_notQuant]
  rw [h1]; simp only [heq, Bool.not_false, Bool.true_or, Bool.and_self, ↓reduceIte, hrw]

private theorem witness_convRelu_firing :
    WellFormed witnessConvReluGraph ∧
    GraphBitExactConvActs witnessConvReluGraph ∧
    (fuseConvActCore witnessConvReluGraph).2 ≥ 1 := by
  have hcnt : (fuseConvActCore witnessConvReluGraph).2 = 1 := by
    have h2 : ruleFuseConvAct.apply witnessConvReluStep1 = none := rfl
    unfold fuseConvActCore
    rw [show witnessConvReluGraph.nodes.size + 1 = 4 from rfl]
    unfold applyRewritesCounted
    simp only [applyFirstRule, witnessConvRelu_rule1]
    unfold applyRewritesCounted
    simp only [applyFirstRule, h2]
  refine ⟨?_, ?_, by omega⟩
  · refine ⟨?_, ?_, by decide, ?_, ?_, by decide⟩
    · intro i hi; match i, hi with | 0, _ => rfl
    · intro i hi d hd; match i, hi with | 0, _ => change d ∈ [1, 1, 1, 1] at hd; simp at hd; subst hd; omega
    · intro i hi v hv; match i, hi with
      | 0, _ => change v ∈ ([] : List ValueId) at hv; cases hv
      | 1, _ => change v ∈ [0, 1] at hv; change v ∈ [0, 1]; exact hv
      | 2, _ => change v ∈ [2] at hv; change v ∈ [0, 1, 2]; simp at hv ⊢; exact Or.inr (Or.inr hv)
    · intro i hi o ho d hd; match i, hi with
      | 0, _ => change o ∈ [(1, witnessWTy4)] at ho; simp at ho; subst ho; change d ∈ [1, 1, 1, 1] at hd; simp at hd; subst hd; omega
      | 1, _ => change o ∈ [(2, witnessTy1)] at ho; simp at ho; subst ho; change d ∈ [1, 1, 1, 1] at hd; simp at hd; subst hd; omega
      | 2, _ => change o ∈ [(3, witnessTy1)] at ho; simp at ho; subst ho; change d ∈ [1, 1, 1, 1] at hd; simp at hd; subst hd; omega
  · intro idx hidx neAct _ _ _ _ _ _ _ _ _ hop _ _ _ _
    match idx, hidx with
    | 0, _ | 1, _ => cases hop
    | 2, _ => cases hop; rfl

private def witnessMmTr4DGraph : SSAGraph CoreOp := {
  target := .h16
  inputs := #[(0, "a", witnessTy2), (1, "b", witnessTy2)]
  nodes := #[
    { name := "tr", op := .transpose #[0, 1, 3, 2], inputs := #[1], outputs := #[(2, witnessTy2)] },
    { name := "mm", op := .matmul false false 0x3c00, inputs := #[0, 2], outputs := #[(3, witnessTy2)] }
  ]
  outputs := #[3]
}

private def witnessMmTr4DFused : SSAGraph CoreOp := {
  target := .h16
  inputs := #[(0, "a", witnessTy2), (1, "b", witnessTy2)]
  nodes := #[
    { name := "mm", op := .matmul false true 0x3c00, inputs := #[0, 1], outputs := #[(3, witnessTy2)] }
  ]
  outputs := #[3]
}

private theorem witness_matmulTr4D_firing :
    WellFormed witnessMmTr4DGraph ∧
    GraphBitExactMatmul4D witnessMmTr4DGraph ∧
    fuseMatmulTransposeLoop (witnessMmTr4DGraph.nodes.size + 1) witnessMmTr4DGraph 0 = .ok (witnessMmTr4DFused, 1) ∧
    (1 : Nat) ≥ 1 := by
  refine ⟨?_, ?_, rfl, by omega⟩
  · refine ⟨?_, ?_, by decide, ?_, ?_, by decide⟩
    · intro i hi; match i, hi with | 0, _ => rfl | 1, _ => rfl
    · intro i hi d hd; match i, hi with
      | 0, _ | 1, _ => change d ∈ [1, 1, 2, 2] at hd; simp at hd; rcases hd with rfl | rfl <;> omega
    · intro i hi v hv; match i, hi with
      | 0, _ => change v ∈ [1] at hv; change v ∈ [0, 1]; simp at hv ⊢; exact Or.inr hv
      | 1, _ => change v ∈ [0, 2] at hv; change v ∈ [0, 1, 2]; simp at hv ⊢; rcases hv with rfl | rfl <;> simp
    · intro i hi o ho d hd; match i, hi with
      | 0, _ => change o ∈ [(2, witnessTy2)] at ho; simp at ho; subst ho; change d ∈ [1, 1, 2, 2] at hd; simp at hd; rcases hd with rfl | rfl <;> omega
      | 1, _ => change o ∈ [(3, witnessTy2)] at ho; simp at ho; subst ho; change d ∈ [1, 1, 2, 2] at hd; simp at hd; rcases hd with rfl | rfl <;> omega
  · intro idx hidx trA trB scaleBits aId bId outId outTy aTy bTy hop hin hout haTy hbTy
    match idx, hidx with
    | 0, _ => cases hop
    | 1, _ =>
      cases hop
      change [0, 2] = [aId, bId] at hin
      change [(3, witnessTy2)] = [(outId, outTy)] at hout
      simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hin hout
      obtain ⟨rfl, rfl⟩ := hin
      obtain ⟨rfl, rfl⟩ := hout
      change some witnessTy2 = some aTy at haTy
      change some witnessTy2 = some bTy at hbTy
      cases haTy; cases hbTy
      constructor
      · intro trNd perm origAId origATy _ hprod
        change (none : Option (IRNode CoreOp)) = some trNd at hprod; cases hprod
      · intro trNd perm origBId origBTy _ hprod htrOp htrIn horigTy
        change some witnessMmTr4DGraph.nodes[0] = some trNd at hprod
        cases hprod; cases htrOp
        change [1] = [origBId] at htrIn; cases htrIn
        change some witnessTy2 = some origBTy at horigTy; cases horigTy
        exact ⟨rfl, 1, 2, 2, 2, by omega, by omega, rfl, rfl, rfl, rfl⟩

theorem fusion_concrete_firing_witnesses : S_fusion_concrete_firing_witnesses :=
  ⟨⟨witnessMmDivGraph, witnessMmDivFused, 1, witness_matmulDiv_firing⟩,
   ⟨witnessConvBnGraph, witnessConvBnFused, 1, 0, witness_convBn_firing⟩,
   ⟨witnessConvReluGraph, witness_convRelu_firing⟩,
   ⟨witnessMmTr4DGraph, witnessMmTr4DFused, 1, witness_matmulTr4D_firing⟩⟩

end Vane.Proofs.V2
