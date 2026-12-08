module

public import Vane.IR.Rewrite
public import Vane.IR.Passes.DCE
import Vane.Proofs.ProofHelpers

public section

namespace Vane.Proofs

open Vane.IR

-- ============================================================================
-- 23. Parameterized SSA TensorIR, Rewriter & Polymorphic evalCore Proofs (C1)
-- ============================================================================

theorem list_nodup_getElem_inj {α : Type} {l : List α} (hnd : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (heq : l[i] = l[j]) : i = j :=
  ProofHelpers.list_nodup_getElem_inj hnd hi hj heq

private theorem list_nodup_of_getElem_inj {α : Type} {l : List α}
    (hinj : ∀ i j (hi : i < l.length) (hj : j < l.length), l[i] = l[j] → i = j) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih fun i j hi hj h => ?_⟩
    · obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem
      exact Nat.noConfusion (hinj 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) hjeq.symm)
    · exact Nat.succ.inj (hinj (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) h)

private theorem list_nodup_map_on {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    refine List.nodup_cons.mpr ⟨fun hmem => ?_,
      ih (fun a ha b hb => hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) hnd.2⟩
    obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hmem
    exact hnd.1 (hinj y (List.mem_cons_of_mem _ hy) x (List.mem_cons_self ..) hfy ▸ hy)

private theorem flatMap_eq_of_map_eq {α β : Type} {f : α → List β} :
    ∀ {l1 l2 : List α}, l1.map f = l2.map f → l1.flatMap f = l2.flatMap f
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    have ⟨h1, h2⟩ := List.cons.inj h
    simp only [List.flatMap_cons, h1, flatMap_eq_of_map_eq h2]

private theorem dtype_eq_of_beq {a b : DType} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h | exact congrArg DType.pal (beq_iff_eq.mp h)

theorem tensorType_eq_of_beq {a b : TensorType} (h : (a == b) = true) : a = b := by
  cases a; cases b
  have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
  rw [beq_iff_eq.mp h1, dtype_eq_of_beq h2]

theorem array_toList_modify_split {α : Type} {a : Array α} {idx : Nat}
    (hidx : idx < a.size) (f : α → α) :
    (a.modify idx f).toList = a.toList.take idx ++ [f a[idx]] ++ a.toList.drop (idx + 1) := by
  have hlen : idx < (a.modify idx f).toList.length := by
    rw [Array.length_toList, Array.size_modify]; exact hidx
  rw [ProofHelpers.list_split_at hlen]
  congr 1
  · congr 1
    · refine List.ext_getElem (by simp only [List.length_take, Array.length_toList, Array.size_modify]) fun k _ hk2 => ?_
      have hne : idx ≠ k := Nat.ne_of_gt (Nat.lt_min.mp (List.length_take ▸ hk2)).1
      simp only [List.getElem_take, Array.getElem_toList, Array.getElem_modify, hne, ↓reduceIte]
    · simp only [Array.getElem_toList, Array.getElem_modify, ↓reduceIte]
  · refine List.ext_getElem (by simp only [List.length_drop, Array.length_toList, Array.size_modify]) fun k _ _ => ?_
    have hne : idx ≠ idx + 1 + k := Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self idx) (Nat.le_add_right _ k))
    simp only [List.getElem_drop, Array.getElem_toList, Array.getElem_modify, hne, ↓reduceIte]

-- 23.1 Validator soundness (`validateGraph_ok_implies_wellFormed`) & SSA acyclicity

private theorem checkList_ok {α : Type} {p : α → Bool} {err : α → String} {xs : List α}
    (h : checkList p err xs = .ok ()) : ∀ x ∈ xs, p x = true := by
  induction xs with
  | nil => intro _ hx; cases hx
  | cons a rest ih =>
    unfold checkList at h
    obtain ⟨hpa, hrest⟩ := ProofHelpers.except_ite_fail_ok h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hpa
    · exact ih hrest x hmem

private theorem checkIdxRange_ok {lo hi : Nat} {f : Nat → Except String Unit}
    (h : checkIdxRange lo hi f = .ok ()) :
    ∀ i, lo ≤ i → i < hi → f i = .ok () := by
  intro i hlo hhi
  induction hd : hi - lo generalizing lo with
  | zero => exact absurd (Nat.sub_pos_of_lt (Nat.lt_of_le_of_lt hlo hhi)) (hd ▸ Nat.lt_irrefl 0)
  | succ r ih =>
    have hlt : lo < hi := Nat.lt_of_le_of_lt hlo hhi
    unfold checkIdxRange at h
    simp only [hlt, ↓reduceDIte] at h
    cases hflo : f lo with
    | error _ => simp only [hflo] at h; cases h
    | ok u =>
      cases u
      simp only [hflo] at h
      by_cases heq : i = lo
      · exact heq ▸ hflo
      · exact ih h (Nat.lt_of_le_of_ne hlo (Ne.symm heq))
          (by rw [Nat.sub_add_eq, hd, Nat.add_sub_cancel])

private theorem validateUniqueIds_nodup {ids : List ValueId}
    (h : validateUniqueIds ids = .ok ()) : ids.Nodup := by
  induction ids with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    unfold validateUniqueIds at h
    split at h
    · cases h
    · rename_i hne
      exact List.nodup_cons.mpr ⟨fun hmem => hne (List.elem_eq_true_of_mem hmem), ih h⟩

private theorem hasPositiveDims_iff (ty : TensorType) :
    ty.hasPositiveDims = true ↔ ∀ d ∈ ty.shape.toList, d > 0 := by
  simp only [TensorType.hasPositiveDims, Array.all_eq_true_iff_forall_mem, decide_eq_true_eq]
  exact ⟨fun h d hd => h d (Array.mem_def.mpr hd), fun h d hd => h d (Array.mem_def.mp hd)⟩

/-- Executable `validateGraph` soundness: any graph accepted by `validateGraph` satisfies
    every Prop-level invariant of `WellFormed`. -/
theorem validateGraph_ok_implies_wellFormed {Op : Type} (g : SSAGraph Op)
    (hok : validateGraph g = .ok ()) : WellFormed g := by
  unfold validateGraph at hok
  obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, hIn, hUniq, hNodes, hOuts⟩ := ProofHelpers.except_bind_3 hok
  have hInAt : ∀ i (hi : i < g.inputs.size),
      g.inputs[i].1 = i ∧ g.inputs[i].2.2.hasPositiveDims = true := by
    intro i hi
    have hiOk := checkIdxRange_ok hIn i (Nat.zero_le i) hi
    simp only [hi, ↓reduceDIte] at hiOk
    split at hiOk; · cases hiOk
    split at hiOk; · cases hiOk
    rename_i hne hpos
    simp only [bne_iff_ne, ne_eq, Decidable.not_not, Bool.not_eq_true', Bool.not_eq_false] at hne hpos
    exact ⟨hne, hpos⟩
  have hNdAt : ∀ i (hi : i < g.nodes.size),
      (∀ v ∈ g.nodes[i].inputs.toList, v ∈ g.allDefinedIdsBefore i) ∧
      (∀ o ∈ g.nodes[i].outputs.toList, o.2.hasPositiveDims = true) := by
    intro i hi
    unfold validateGraphNodes at hNodes
    have hiOk := checkIdxRange_ok hNodes i (Nat.zero_le i) hi
    dsimp only at hiOk
    simp only [hi, ↓reduceDIte] at hiOk
    split at hiOk; · cases hiOk
    rename_i hchk
    exact ⟨fun v hv => List.mem_of_elem_eq_true (checkList_ok hchk v hv),
           fun o ho => checkList_ok hiOk o ho⟩
  exact {
    inputsDense := fun i hi => (hInAt i hi).1
    inputsPositive := fun i hi d hd => (hasPositiveDims_iff _).mp (hInAt i hi).2 d hd
    uniqueIds := validateUniqueIds_nodup hUniq
    defBeforeUse := fun i hi => (hNdAt i hi).1
    nodeOutputsPositive := fun i hi o ho d hd => (hasPositiveDims_iff _).mp ((hNdAt i hi).2 o ho) d hd
    outputsValid := fun v hv => List.mem_of_elem_eq_true (checkList_ok hOuts v hv)
  }

theorem nodup_append_disjoint {α : Type} {l1 l2 : List α}
    (h : (l1 ++ l2).Nodup) : ∀ x, x ∈ l1 → x ∉ l2 :=
  fun x hx1 hx2 => (List.nodup_append.mp h).2.2 x hx1 x hx2 rfl

theorem allDefinedIds_split {Op : Type} (g : SSAGraph Op) (k : Nat) :
    g.allDefinedIds = g.allDefinedIdsBefore k ++ (g.nodes.toList.drop k).flatMap IRNode.outputIds := by
  unfold SSAGraph.allDefinedIds SSAGraph.allDefinedIdsBefore
  rw [List.append_assoc, ← List.flatMap_append, List.take_append_drop]

theorem sublist_flatMap {α β : Type} (f : α → List β) {l1 l2 : List α}
    (h : l1.Sublist l2) : (l1.flatMap f).Sublist (l2.flatMap f) := by
  induction h with
  | slnil => exact .slnil
  | cons _ _ ih => exact ih.trans (List.sublist_append_right _ _)
  | cons_cons _ _ ih => exact (List.Sublist.refl _).append ih

theorem allDefinedIds_eq_before_size {Op : Type} (g : SSAGraph Op) :
    g.allDefinedIds = g.allDefinedIdsBefore g.nodes.size := by
  unfold SSAGraph.allDefinedIds SSAGraph.allDefinedIdsBefore
  rw [List.take_of_length_le (Nat.le_of_eq Array.length_toList)]

theorem allDefinedIdsBefore_mono {Op : Type} {g : SSAGraph Op} {k m : Nat}
    (hkm : k ≤ m) {v : ValueId} (hv : v ∈ g.allDefinedIdsBefore k) :
    v ∈ g.allDefinedIdsBefore m := by
  unfold SSAGraph.allDefinedIdsBefore at hv ⊢
  rcases List.mem_append.mp hv with h1 | h2
  · exact List.mem_append_left _ h1
  · refine List.mem_append_right _ ?_
    have hsub : (g.nodes.toList.take k).Sublist (g.nodes.toList.take m) := by
      rw [← Nat.min_eq_left hkm, ← List.take_take]
      exact List.take_sublist _ _
    exact (sublist_flatMap IRNode.outputIds hsub).subset h2

theorem mem_drop_outputIds {Op : Type} {g : SSAGraph Op} {k j : Nat}
    (hkj : k ≤ j) (hj : j < g.nodes.size) {v : ValueId} (hv : v ∈ g.nodes[j].outputIds) :
    v ∈ (g.nodes.toList.drop k).flatMap IRNode.outputIds :=
  List.mem_flatMap.mpr ⟨g.nodes[j], by
    have hlt : j - k < (g.nodes.toList.drop k).length := by
      rw [List.length_drop, Array.length_toList]; exact Nat.sub_lt_sub_right hkj hj
    have hget : (g.nodes.toList.drop k)[j - k]'hlt = g.nodes[j] := by
      simp only [List.getElem_drop, Nat.add_sub_cancel' hkj, Array.getElem_toList]
    exact hget ▸ List.getElem_mem hlt, hv⟩

theorem mem_allDefinedIdsBefore_of_output {Op : Type} {g : SSAGraph Op} {j m : Nat}
    (hjm : j < m) (hj : j < g.nodes.size) {v : ValueId} (hv : v ∈ g.nodes[j].outputIds) :
    v ∈ g.allDefinedIdsBefore m :=
  List.mem_append_right _ <| List.mem_flatMap.mpr ⟨g.nodes[j], by
    have hlt : j < (g.nodes.toList.take m).length := by
      rw [List.length_take, Array.length_toList]; exact Nat.lt_min.mpr ⟨hjm, hj⟩
    have hget : (g.nodes.toList.take m)[j]'hlt = g.nodes[j] := by
      simp only [List.getElem_take, Array.getElem_toList]
    exact hget ▸ List.getElem_mem hlt, hv⟩

theorem wellFormed_not_in_drop {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g)
    {k : Nat} {v : ValueId} (hv : v ∈ g.allDefinedIdsBefore k) :
    v ∉ (g.nodes.toList.drop k).flatMap IRNode.outputIds :=
  fun hv2 => (List.nodup_append.mp (allDefinedIds_split g k ▸ hwf.uniqueIds)).2.2 v hv v hv2 rfl

theorem wellFormed_before_ne_output {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g)
    {k j : Nat} (hkj : k ≤ j) (hj : j < g.nodes.size) {v w : ValueId}
    (hv : v ∈ g.allDefinedIdsBefore k) (hw : w ∈ g.nodes[j].outputIds) : v ≠ w :=
  fun heq => wellFormed_not_in_drop hwf (allDefinedIdsBefore_mono hkj hv)
    (heq ▸ mem_drop_outputIds (Nat.le_refl j) hj hw)

theorem wellFormed_not_in_take_drop {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g)
    {k idx : Nat} {v : ValueId} (hv : v ∈ g.allDefinedIdsBefore k) :
    v ∉ ((g.nodes.toList.take idx).drop k).flatMap IRNode.outputIds :=
  fun hm => wellFormed_not_in_drop hwf hv
    ((sublist_flatMap IRNode.outputIds (List.drop_take ▸ List.take_sublist _ _)).subset hm)

/-- Strict SSA acyclicity: in any `WellFormed` graph, if node `i` consumes a value `v`
    produced by node `j`, then strictly `j < i`. -/
theorem wellFormed_acyclic {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g)
    {i j : Nat} (hi : i < g.nodes.size) (hj : j < g.nodes.size)
    {v : ValueId} (huse : v ∈ g.nodes[i].inputs.toList) (hdef : v ∈ g.nodes[j].outputIds) :
    j < i :=
  Classical.byContradiction fun hge =>
    wellFormed_not_in_drop hwf (hwf.defBeforeUse i hi v huse)
      (mem_drop_outputIds (Nat.le_of_not_lt hge) hj hdef)

theorem modifyNode_preservesWF {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g)
    {idx : Nat} (f : IRNode Op → IRNode Op)
    (hOut : ∀ nd, (f nd).outputs = nd.outputs)
    (hIn : ∀ (hidx : idx < g.nodes.size), ∀ v ∈ (f g.nodes[idx]).inputs.toList, v ∈ g.allDefinedIdsBefore idx) :
    WellFormed { g with nodes := g.nodes.modify idx f } := by
  let g' : SSAGraph Op := { g with nodes := g.nodes.modify idx f }
  have hsz : g'.nodes.size = g.nodes.size := Array.size_modify
  have houtSame : ∀ k (hk : k < g.nodes.size), (g'.nodes[k]'(hsz.symm ▸ hk)).outputs = g.nodes[k].outputs := by
    intro k hk
    change ((g.nodes.modify idx f)[k]'(hsz.symm ▸ hk)).outputs = g.nodes[k].outputs
    rw [Array.getElem_modify]; split
    · exact hOut _
    · rfl
  have houtIdsMap : g'.nodes.toList.map IRNode.outputIds = g.nodes.toList.map IRNode.outputIds :=
    List.ext_getElem (by simp only [List.length_map, Array.length_toList, hsz]) fun i _ h2 => by
      have hi : i < g.nodes.size := by simpa only [List.length_map, Array.length_toList] using h2
      simp only [List.getElem_map, Array.getElem_toList, IRNode.outputIds, houtSame i hi]
  have hallBeforeEq : ∀ k, g'.allDefinedIdsBefore k = g.allDefinedIdsBefore k := fun k => by
    unfold SSAGraph.allDefinedIdsBefore SSAGraph.inputIds
    exact congrArg (g.inputs.toList.map Prod.fst ++ ·)
      (flatMap_eq_of_map_eq (by rw [List.map_take, List.map_take, houtIdsMap]))
  have hallEq : g'.allDefinedIds = g.allDefinedIds := by
    rw [allDefinedIds_eq_before_size, allDefinedIds_eq_before_size, hsz, hallBeforeEq]
  refine ⟨hwf.inputsDense, hwf.inputsPositive, hallEq ▸ hwf.uniqueIds, ?_, ?_, ?_⟩
  · intro k hk v hv
    have hkSz : k < g.nodes.size := hsz ▸ hk
    change v ∈ g'.allDefinedIdsBefore k; rw [hallBeforeEq]
    change v ∈ ((g.nodes.modify idx f)[k]'hk).inputs.toList at hv
    rw [Array.getElem_modify] at hv
    by_cases hke : idx = k
    · subst hke; simp only [↓reduceIte] at hv; exact hIn hkSz v hv
    · simp only [hke, ↓reduceIte] at hv; exact hwf.defBeforeUse k hkSz v hv
  · intro k hk o ho d hd
    have hkSz : k < g.nodes.size := hsz ▸ hk
    exact hwf.nodeOutputsPositive k hkSz o (houtSame k hkSz ▸ ho) d hd
  · intro v hv; change v ∈ g'.allDefinedIds; rw [hallEq]; exact hwf.outputsValid v hv

-- 23.2 Permutation algebra: identity, composition, associativity, bijectivity & inverses

/-- `isIdentityPerm p = true` iff `p = idPerm p.size`. -/
theorem isIdentityPerm_iff (p : Array Nat) :
    isIdentityPerm p = true ↔ p = idPerm p.size := by
  unfold isIdentityPerm
  exact beq_iff_eq

/-- Element-wise characterization of `isIdentityPerm`. -/
theorem isIdentityPerm_iff_get (p : Array Nat) :
    isIdentityPerm p = true ↔ ∀ i (hi : i < p.size), p[i] = i := by
  rw [isIdentityPerm_iff]
  refine ⟨fun h i hi => ?_, fun h => Array.ext (by simp only [idPerm, Array.size_ofFn]) fun i hi _ => by
    simp only [idPerm, Array.getElem_ofFn]; exact h i hi⟩
  have hget := congrArg (fun a : Array Nat => a[i]?) h
  rw [Array.getElem?_eq_getElem hi, idPerm, Array.getElem?_eq_getElem (by rw [Array.size_ofFn]; exact hi)] at hget
  simpa only [Array.getElem_ofFn, Option.some.injEq] using hget

private theorem listNodupB_iff {α : Type} [BEq α] [LawfulBEq α] (l : List α) :
    listNodupB l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [listNodupB]
  | cons x xs ih => simp [listNodupB, ih]

/-- Executable `isValidPerm` matches Prop-level `ValidPerm`. -/
theorem isValidPerm_iff (p : Array Nat) :
    isValidPerm p = true ↔ ValidPerm p := by
  unfold isValidPerm ValidPerm
  simp only [Bool.and_eq_true, listNodupB_iff, Array.all_eq_true_iff_forall_mem, decide_eq_true_eq]
  exact ⟨fun ⟨h, hnd⟩ => ⟨fun i hi => h _ (Array.getElem_mem hi), hnd⟩,
         fun ⟨h, hnd⟩ => ⟨fun x hx => by obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hx; exact h i hi, hnd⟩⟩

/-- `idPerm n` is always a valid permutation. -/
theorem validPerm_idPerm (n : Nat) : ValidPerm (idPerm n) := by
  refine ⟨fun i hi => by simp only [idPerm, Array.size_ofFn, Array.getElem_ofFn] at hi ⊢; exact hi, ?_⟩
  have hlist : (idPerm n).toList = List.range n :=
    List.ext_getElem (by simp only [idPerm, Array.length_toList, Array.size_ofFn, List.length_range]) fun i _ _ => by
      simp only [idPerm, Array.getElem_toList, Array.getElem_ofFn, List.getElem_range]
  exact hlist ▸ List.nodup_range

private theorem composePerm_getElem (p1 p2 : Array Nat) (hp2 : ValidPerm p2)
    (hsz : p1.size = p2.size) (i : Nat) (hi : i < p2.size) :
    (composePerm p1 p2)[i]'(by rw [composePerm, Array.size_map]; exact hi) = p1[p2[i]]'(by rw [hsz]; exact hp2.1 i hi) := by
  simp only [composePerm, Array.getElem_map, Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem (hsz.symm ▸ hp2.1 i hi), Option.getD_some]

/-- Left identity law for `composePerm`. -/
theorem composePerm_id_left (p : Array Nat) (hp : ValidPerm p) :
    composePerm (idPerm p.size) p = p :=
  Array.ext (by simp only [composePerm, Array.size_map]) fun i _ hi => by
    rw [composePerm_getElem _ _ hp (by simp only [idPerm, Array.size_ofFn]) i hi]
    simp only [idPerm, Array.getElem_ofFn]

/-- Right identity law for `composePerm`. -/
theorem composePerm_id_right (p : Array Nat) :
    composePerm p (idPerm p.size) = p :=
  Array.ext (by simp only [composePerm, idPerm, Array.size_map, Array.size_ofFn]) fun i _ hi => by
    simp only [composePerm, idPerm, Array.getElem_map, Array.getElem_ofFn,
      Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]

/-- Associativity of `composePerm` on equal-length valid permutations. -/
theorem composePerm_assoc (p1 p2 p3 : Array Nat)
    (_hp2 : ValidPerm p2) (hp3 : ValidPerm p3)
    (_h12 : p1.size = p2.size) (h23 : p2.size = p3.size) :
    composePerm (composePerm p1 p2) p3 = composePerm p1 (composePerm p2 p3) := by
  refine Array.ext (by simp only [composePerm, Array.size_map]) fun i hi1 _ => ?_
  have hi3 : i < p3.size := by simpa only [composePerm, Array.size_map] using hi1
  have h3lt : p3[i] < p2.size := h23 ▸ hp3.1 i hi3
  simp only [composePerm, Array.getElem_map, Array.getD_eq_getD_getElem?,
    Array.getElem?_map, Array.getElem?_eq_getElem h3lt, Option.map_some, Option.getD_some]

/-- Bijectivity preservation: composing two valid equal-length permutations yields a valid permutation. -/
theorem validPerm_composePerm (p1 p2 : Array Nat)
    (hp1 : ValidPerm p1) (hp2 : ValidPerm p2) (hsz : p1.size = p2.size) :
    ValidPerm (composePerm p1 p2) := by
  refine ⟨fun i hi => ?_, list_nodup_of_getElem_inj fun i j hi hj heq => ?_⟩
  · have hi2 : i < p2.size := by simpa only [composePerm, Array.size_map] using hi
    have hp2i : p2[i] < p1.size := hsz ▸ hp2.1 i hi2
    rw [composePerm_getElem p1 p2 hp2 hsz i hi2]
    simpa only [composePerm, Array.size_map, ← hsz] using hp1.1 _ hp2i
  · have hi2 : i < p2.size := by simpa only [composePerm, Array.length_toList, Array.size_map] using hi
    have hj2 : j < p2.size := by simpa only [composePerm, Array.length_toList, Array.size_map] using hj
    have hp2i : p2[i] < p1.size := hsz ▸ hp2.1 i hi2
    have hp2j : p2[j] < p1.size := hsz ▸ hp2.1 j hj2
    have h1 : (composePerm p1 p2)[i]'(by rw [composePerm, Array.size_map]; exact hi2) =
        (composePerm p1 p2)[j]'(by rw [composePerm, Array.size_map]; exact hj2) := heq
    rw [composePerm_getElem p1 p2 hp2 hsz i hi2, composePerm_getElem p1 p2 hp2 hsz j hj2] at h1
    exact ProofHelpers.list_nodup_getElem_inj hp2.2 (by rw [Array.length_toList]; exact hi2) (by rw [Array.length_toList]; exact hj2)
      (ProofHelpers.list_nodup_getElem_inj hp1.2
        (by simp only [Array.length_toList, Array.getElem_toList]; exact hp2i)
        (by simp only [Array.length_toList, Array.getElem_toList]; exact hp2j) h1)

-- Pigeonhole surjectivity for valid permutations (needed for `invPerm` and `evalTranspose`)

private theorem nodup_subset_range_perm (l : List Nat) (hnd : l.Nodup)
    (hlt : ∀ x ∈ l, x < l.length) : ∀ a < l.length, a ∈ l := by
  generalize hn : l.length = n
  induction n generalizing l with
  | zero => intro _ ha; exact absurd ha (Nat.not_lt_zero _)
  | succ m ih =>
    intro a ha
    refine Classical.byContradiction fun haMem => ?_
    let f : Nat → Nat := fun x => if x < a then x else x - 1
    let ys := l.map f
    have hysLen : ys.length = m + 1 := by rw [List.length_map, hn]
    have hysLt : ∀ y ∈ ys, y < m := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      have hxlt : x < m + 1 := hn ▸ hlt x hx
      have hxne : x ≠ a := fun h => haMem (h ▸ hx)
      dsimp only [f]
      by_cases hxa : x < a
      · simp only [hxa, ↓reduceIte]; exact Nat.lt_of_lt_of_le hxa (Nat.le_of_lt_succ ha)
      · simp only [hxa, ↓reduceIte]
        have hgt : a < x := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hxa) (Ne.symm hxne)
        have hxpos : 0 < x := Nat.lt_of_le_of_lt (Nat.zero_le a) hgt
        exact Nat.sub_lt_right_of_lt_add hxpos hxlt
    have hysNd : ys.Nodup := list_nodup_map_on (fun x1 hx1 x2 hx2 h => by
      have hx1ne : x1 ≠ a := fun h' => haMem (h' ▸ hx1)
      have hx2ne : x2 ≠ a := fun h' => haMem (h' ▸ hx2)
      dsimp only [f] at h
      by_cases h1 : x1 < a <;> by_cases h2 : x2 < a
      · simp only [h1, h2, ↓reduceIte] at h; exact h
      · simp only [h1, h2, ↓reduceIte] at h
        have hgt2 : a < x2 := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h2) (Ne.symm hx2ne)
        exact absurd (h ▸ h1) (Nat.not_lt_of_ge (Nat.le_sub_one_of_lt hgt2))
      · simp only [h1, h2, ↓reduceIte] at h
        have hgt1 : a < x1 := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (Ne.symm hx1ne)
        exact absurd (h.symm ▸ h2) (Nat.not_lt_of_ge (Nat.le_sub_one_of_lt hgt1))
      · simp only [h1, h2, ↓reduceIte] at h
        have hpos1 : 1 ≤ x1 := Nat.lt_of_le_of_lt (Nat.zero_le a) (Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (Ne.symm hx1ne))
        have hpos2 : 1 ≤ x2 := Nat.lt_of_le_of_lt (Nat.zero_le a) (Nat.lt_of_le_of_ne (Nat.le_of_not_lt h2) (Ne.symm hx2ne))
        have h' := congrArg (· + 1) h
        rwa [Nat.sub_add_cancel hpos1, Nat.sub_add_cancel hpos2] at h') hnd
    cases hysEq : ys with
    | nil => simp only [hysEq, List.length_nil] at hysLen; cases hysLen
    | cons y0 yrest =>
      rw [hysEq] at hysLen hysNd hysLt
      rw [List.nodup_cons] at hysNd
      have hyrLen : yrest.length = m := Nat.succ.inj hysLen
      exact hysNd.1 (ih yrest hysNd.2 (fun y hy => hyrLen ▸ hysLt y (List.mem_cons_of_mem _ hy))
        hyrLen y0 (hysLt y0 (List.mem_cons_self ..)))

private theorem findIdxNat_lt (l : List Nat) (target : Nat) (hmem : target ∈ l) :
    findIdxNat l target < l.length := by
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
    unfold findIdxNat; split
    · exact Nat.zero_lt_succ _
    · rename_i hne
      rcases List.mem_cons.mp hmem with rfl | hm
      · exact absurd (beq_self_eq_true target) hne
      · exact Nat.add_comm 1 _ ▸ Nat.succ_lt_succ (ih hm)

private theorem findIdxNat_lt_and_get (l : List Nat) (target : Nat) (hmem : target ∈ l) :
    findIdxNat l target < l.length ∧
    l[findIdxNat l target]'(findIdxNat_lt l target hmem) = target := by
  refine ⟨findIdxNat_lt l target hmem, ?_⟩
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
    unfold findIdxNat; split
    · rename_i heq; simp only [List.getElem_cons_zero, beq_iff_eq.mp heq]
    · rename_i hne
      rcases List.mem_cons.mp hmem with rfl | hm
      · exact absurd (beq_self_eq_true target) hne
      · have hidx : 1 + findIdxNat xs target = findIdxNat xs target + 1 := Nat.add_comm 1 _
        simp only [hidx, List.getElem_cons_succ]
        exact ih hm

private theorem findIdxNat_getElem (l : List Nat) (hnd : l.Nodup) (k : Nat) (hk : k < l.length) :
    findIdxNat l l[k] = k := by
  induction l generalizing k with
  | nil => cases hk
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    cases k with
    | zero => simp only [List.getElem_cons_zero, findIdxNat, beq_self_eq_true, ↓reduceIte]
    | succ k' =>
      have hk' : k' < xs.length := Nat.lt_of_succ_lt_succ hk
      have hne : x ≠ xs[k'] := fun h => hnd.1 (h ▸ List.getElem_mem hk')
      simp only [List.getElem_cons_succ, findIdxNat, beq_eq_false_iff_ne.mpr hne,
                 Bool.false_eq_true, ↓reduceIte]
      rw [ih hnd.2 k' hk', Nat.add_comm]

private theorem validPerm_mem_toList {p : Array Nat} (hp : ValidPerm p) {a : Nat} (ha : a < p.size) :
    a ∈ p.toList :=
  nodup_subset_range_perm p.toList hp.2 (fun _ hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [Array.getElem_toList, Array.length_toList]
    exact hp.1 i (Array.length_toList ▸ hi)) a (Array.length_toList.symm ▸ ha)

/-- For any valid permutation `p` and `a < p.size`, `invPerm p` satisfies `(invPerm p)[a] < p.size`
    and `p[(invPerm p)[a]] = a`. -/
theorem invPerm_right (p : Array Nat) (hp : ValidPerm p) (a : Nat) (ha : a < p.size) :
    (invPerm p)[a]'(by simp [invPerm, ha]) < p.size ∧
    p[(invPerm p)[a]'(by simp [invPerm, ha])]'(by
      simp only [invPerm, Array.getElem_ofFn]
      have hmem : a ∈ p.toList := nodup_subset_range_perm p.toList hp.2
        (fun x hx => by
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
          have hi' : i < p.size := by simpa using hi
          simpa using hp.1 i hi') a (by simpa using ha)
      have := (findIdxNat_lt_and_get p.toList a hmem).1
      simpa using this) = a := by
  obtain ⟨hlt, hget⟩ := findIdxNat_lt_and_get p.toList a (validPerm_mem_toList hp ha)
  exact ⟨by simpa only [invPerm, Array.getElem_ofFn, Array.length_toList] using hlt,
         by simpa only [invPerm, Array.getElem_ofFn, Array.getElem_toList] using hget⟩

/-- For any valid permutation `p` and `k < p.size`, `(invPerm p)[p[k]] = k`. -/
theorem invPerm_left (p : Array Nat) (hp : ValidPerm p) (k : Nat) (hk : k < p.size) :
    (invPerm p)[p[k]]'(by simp [invPerm]; exact hp.1 k hk) = k := by
  have h := findIdxNat_getElem p.toList hp.2 k (Array.length_toList.symm ▸ hk)
  simpa only [invPerm, Array.getElem_ofFn, Array.getElem_toList] using h

/-- `invPerm (idPerm n) = idPerm n`. -/
theorem invPerm_idPerm (n : Nat) : invPerm (idPerm n) = idPerm n :=
  Array.ext (by simp only [invPerm, idPerm, Array.size_ofFn]) fun i _ hi => by
    simpa only [idPerm, Array.getElem_ofFn] using
      invPerm_left (idPerm n) (validPerm_idPerm n) i (by simpa only [idPerm, Array.size_ofFn] using hi)

/-- For valid equal-length permutations `p1, p2`, `invPerm (composePerm p1 p2)` matches
    `composePerm (invPerm p2) (invPerm p1)`. -/
theorem invPerm_composePerm (p1 p2 : Array Nat) (hp1 : ValidPerm p1) (hp2 : ValidPerm p2)
    (hsz : p1.size = p2.size) :
    invPerm (composePerm p1 p2) = composePerm (invPerm p2) (invPerm p1) := by
  have hcomp := validPerm_composePerm p1 p2 hp1 hp2 hsz
  refine Array.ext (by simp only [invPerm, composePerm, Array.size_ofFn, Array.size_map, hsz]) fun a ha1 ha2 => ?_
  have ha : a < p1.size := by simpa only [composePerm, invPerm, Array.size_map, Array.size_ofFn] using ha2
  let b := (invPerm p1)[a]'(by simp only [invPerm, Array.size_ofFn]; exact ha)
  have hbLt1 : b < p1.size := (invPerm_right p1 hp1 a ha).1
  have hget1 : p1[b]'hbLt1 = a := (invPerm_right p1 hp1 a ha).2
  have hbLt2 : b < p2.size := hsz ▸ hbLt1
  let k := (invPerm p2)[b]'(by simp only [invPerm, Array.size_ofFn]; exact hbLt2)
  have hkLt2 : k < p2.size := (invPerm_right p2 hp2 b hbLt2).1
  have hget2 : p2[k]'hkLt2 = b := (invPerm_right p2 hp2 b hbLt2).2
  have hkComp : (composePerm p1 p2)[k]'(by rw [composePerm, Array.size_map]; exact hkLt2) = a := by
    rw [composePerm_getElem p1 p2 hp2 hsz k hkLt2]; simpa only [hget2] using hget1
  have hEq : (invPerm (composePerm p1 p2))[a]'ha1 = k := by
    simpa only [hkComp] using invPerm_left (composePerm p1 p2) hcomp k (by rw [composePerm, Array.size_map]; exact hkLt2)
  rw [hEq]
  have hbLtInv : (invPerm p1)[a]'(by simp only [invPerm, Array.size_ofFn]; exact ha) < (invPerm p2).size := by
    simp only [invPerm, Array.size_ofFn]; exact hbLt2
  simp only [composePerm, Array.getElem_map, Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem hbLtInv, Option.getD_some]
  rfl

-- 23.3 Row-major index bijection & exact polymorphic tensor view equivalence

/-- `shapeProd s > 0` whenever every dimension in `s` is strictly positive. -/
theorem shapeProd_pos (s : List Nat) (h : ∀ d ∈ s, d > 0) : shapeProd s > 0 := by
  induction s with
  | nil => exact Nat.zero_lt_one
  | cons d ds ih =>
    exact Nat.mul_pos (h d (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- `unflatten s idx` always has length `s.length`. -/
theorem unflatten_length (s : List Nat) (idx : Nat) : (unflatten s idx).length = s.length := by
  induction s generalizing idx with
  | nil => rfl
  | cons _ ds ih => simp only [unflatten, List.length_cons, ih]

/-- Every coordinate produced by `unflatten s idx` (for `idx < shapeProd s`) is in-bounds `< s[i]`. -/
theorem unflatten_lt (s : List Nat) (hpos : ∀ d ∈ s, d > 0) (idx : Nat) (hidx : idx < shapeProd s) :
    ∀ i (hi : i < s.length), (unflatten s idx)[i]'(by rw [unflatten_length]; exact hi) < s[i] := by
  induction s generalizing idx with
  | nil => intro _ hi; cases hi
  | cons d ds ih =>
    have hpos' := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    rintro (_ | i') hi
    · exact Nat.div_lt_of_lt_mul (by simpa only [shapeProd, List.getElem_cons_zero, Nat.mul_comm] using hidx)
    · exact ih hpos' (idx % shapeProd ds) (Nat.mod_lt idx (shapeProd_pos ds hpos')) i' (Nat.lt_of_succ_lt_succ hi)

/-- `flatIndex s cs < shapeProd s` whenever `cs` has length `s.length` and every `cs[i] < s[i]`. -/
theorem flatIndex_lt (s cs : List Nat) (hlen : cs.length = s.length)
    (hlt : ∀ i (hi : i < s.length), cs[i]'(by rw [hlen]; exact hi) < s[i]) :
    flatIndex s cs < shapeProd s := by
  induction s generalizing cs with
  | nil => exact Nat.zero_lt_one
  | cons d ds ih =>
    cases cs with
    | nil => cases hlen
    | cons c rest =>
      have hc : c < d := hlt 0 (Nat.zero_lt_succ _)
      have hrest := ih rest (Nat.succ.inj hlen) fun i hi => hlt (i + 1) (Nat.succ_lt_succ hi)
      exact ProofHelpers.mul_add_lt_mul hc hrest

/-- Left inverse: `flatIndex s (unflatten s idx) = idx` for all `idx < shapeProd s`. -/
theorem flatIndex_unflatten (s : List Nat) (hpos : ∀ d ∈ s, d > 0) (idx : Nat) (hidx : idx < shapeProd s) :
    flatIndex s (unflatten s idx) = idx := by
  induction s generalizing idx with
  | nil => exact (Nat.lt_one_iff.mp hidx).symm
  | cons d ds ih =>
    have hpos' := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    simp only [unflatten, flatIndex]
    rw [ih hpos' (idx % shapeProd ds) (Nat.mod_lt idx (shapeProd_pos ds hpos')), Nat.mul_comm]
    exact Nat.div_add_mod idx (shapeProd ds)

/-- Right inverse: `unflatten s (flatIndex s cs) = cs` for all in-bounds coordinates `cs`. -/
theorem unflatten_flatIndex (s cs : List Nat) (hpos : ∀ d ∈ s, d > 0)
    (hlen : cs.length = s.length)
    (hlt : ∀ i (hi : i < s.length), cs[i]'(by rw [hlen]; exact hi) < s[i]) :
    unflatten s (flatIndex s cs) = cs := by
  induction s generalizing cs with
  | nil => cases cs with | nil => rfl | cons _ _ => cases hlen
  | cons d ds ih =>
    cases cs with
    | nil => cases hlen
    | cons c rest =>
      have hpos' := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
      have hlen' : rest.length = ds.length := Nat.succ.inj hlen
      have hlt' : ∀ i (hi : i < ds.length), rest[i]'(by rw [hlen']; exact hi) < ds[i] :=
        fun i hi => hlt (i + 1) (Nat.succ_lt_succ hi)
      have hrestLt := flatIndex_lt ds rest hlen' hlt'
      simp only [flatIndex, unflatten]
      rw [ProofHelpers.mul_add_div hrestLt, ProofHelpers.mul_add_mod hrestLt]
      exact congrArg (c :: ·) (ih rest hpos' hlen' hlt')

theorem list_all_pos_iff (s : List Nat) :
    s.all (· > 0) = true ↔ ∀ d ∈ s, d > 0 := by
  simp only [List.all_eq_true, decide_eq_true_eq]

private theorem tensorVal_ext {α : Type} {t1 t2 : TensorVal α}
    (hsh : t1.shape = t2.shape)
    (hdata : ∀ (i : Nat) (h1 : i < shapeProd t1.shape) (h2 : i < shapeProd t2.shape),
      t1.data ⟨i, h1⟩ = t2.data ⟨i, h2⟩) : t1 = t2 := by
  cases t1; cases t2; dsimp only at hsh hdata; subst hsh
  congr 1; exact funext fun idx => hdata idx.val idx.isLt idx.isLt

/-- Exact element-for-element identity transpose equivalence over arbitrary scalar type `α`. -/
theorem evalTranspose_id {α : Type} (t : TensorVal α) (hpos : ∀ d ∈ t.shape, d > 0) :
    evalTranspose (idPerm t.shape.length) t = some t := by
  let id := idPerm t.shape.length
  have hv : isValidPerm id = true := (isValidPerm_iff _).mpr (validPerm_idPerm t.shape.length)
  have hsz : id.size = t.shape.length := Array.size_ofFn
  have hall : t.shape.all (· > 0) = true := (list_all_pos_iff t.shape).mpr hpos
  have hn : 0 < shapeProd t.shape := shapeProd_pos t.shape hpos
  have houtSh : transposeShape t.shape id = t.shape :=
    List.ext_getElem (by simp only [transposeShape, id, idPerm, List.length_map, Array.length_toList, Array.size_ofFn]) fun i _ h2 => by
      simp only [transposeShape, id, idPerm, List.getElem_map, Array.getElem_toList, Array.getElem_ofFn,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
  unfold evalTranspose
  simp only [show idPerm t.shape.length = id from rfl, hv, hsz, beq_self_eq_true, hall,
             Bool.and_self, ↓reduceIte, hn, ↓reduceDIte]
  refine congrArg some (tensorVal_ext houtSh fun i _ h2 => ?_)
  have hcoords :
      ((List.range t.shape.length).map fun a =>
        (unflatten (transposeShape t.shape id) i).getD ((invPerm id).getD a 0) 0) =
      unflatten t.shape i := by
    rw [houtSh, show invPerm id = id from invPerm_idPerm _]
    refine List.ext_getElem (by rw [List.length_map, List.length_range, unflatten_length]) fun k hk1 _ => ?_
    have hk : k < t.shape.length := by simpa only [List.length_map, List.length_range] using hk1
    have hkUnf : k < (unflatten t.shape i).length := (unflatten_length _ _).symm ▸ hk
    simp only [List.getElem_map, List.getElem_range, Array.getD_eq_getD_getElem?,
      id, idPerm, Array.getElem?_ofFn, hk, ↓reduceDIte, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkUnf]
  dsimp only
  simp only [hcoords, flatIndex_unflatten t.shape hpos i h2, h2, ↓reduceDIte]

private theorem transposeShape_compose (s : List Nat) (p1 p2 : Array Nat)
    (hp2 : ValidPerm p2) (hsz12 : p1.size = p2.size) :
    transposeShape (transposeShape s p1) p2 = transposeShape s (composePerm p1 p2) := by
  refine List.ext_getElem (by simp only [transposeShape, composePerm, List.length_map, Array.length_toList, Array.size_map]) fun k hk1 _ => ?_
  have hk : k < p2.size := by simpa only [transposeShape, List.length_map, Array.length_toList] using hk1
  have hp2k : p2[k] < p1.size := hsz12 ▸ hp2.1 k hk
  simp only [transposeShape, composePerm, List.getElem_map, Array.getElem_toList, Array.toList_map,
    List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (Array.length_toList.symm ▸ hp2k),
    Array.getElem_toList, Option.map_some, Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem hp2k, Option.getD_some]

private theorem transposeShape_pos (s : List Nat) (p : Array Nat)
    (hp : ValidPerm p) (hsz : p.size = s.length) (hpos : ∀ d ∈ s, d > 0) :
    ∀ d ∈ transposeShape s p, d > 0 := by
  intro d hd
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hd
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
  have hk' : k < p.size := Array.length_toList ▸ hk
  have hlt : p[k]'hk' < s.length := hsz ▸ hp.1 k hk'
  simp only [Array.getElem_toList, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  exact hpos _ (List.getElem_mem hlt)

private theorem transpose_unflatten_flatIndex (s : List Nat) (p : Array Nat)
    (hp : ValidPerm p) (hsz : p.size = s.length) (hpos : ∀ d ∈ s, d > 0)
    (i : Nat) (hi : i < shapeProd (transposeShape s p)) :
    let coords := (List.range s.length).map fun b =>
      (unflatten (transposeShape s p) i).getD ((invPerm p).getD b 0) 0
    flatIndex s coords < shapeProd s ∧ unflatten s (flatIndex s coords) = coords := by
  intro coords
  have hlen : coords.length = s.length := by rw [List.length_map, List.length_range]
  have hlt : ∀ b (hb : b < s.length), coords[b]'(by rw [hlen]; exact hb) < s[b] := by
    intro b hb
    have hbp : b < p.size := hsz ▸ hb
    have ⟨hinvLt, hinvGet⟩ := invPerm_right p hp b hbp
    have htsLen : (invPerm p)[b]'(by rw [invPerm, Array.size_ofFn]; exact hbp) < (transposeShape s p).length := by
      rw [transposeShape, List.length_map, Array.length_toList]; exact hinvLt
    have hbpInv : b < (invPerm p).size := by rw [invPerm, Array.size_ofFn]; exact hbp
    have htsUnf : (invPerm p)[b]'hbpInv < (unflatten (transposeShape s p) i).length := by
      rw [unflatten_length]; exact htsLen
    simp only [coords, List.getElem_map, List.getElem_range, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem hbpInv, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htsUnf]
    have hltOut := unflatten_lt (transposeShape s p) (transposeShape_pos s p hp hsz hpos) i hi
      ((invPerm p)[b]'(by rw [invPerm, Array.size_ofFn]; exact hbp)) htsLen
    have hdimEq : (transposeShape s p)[(invPerm p)[b]'(by rw [invPerm, Array.size_ofFn]; exact hbp)]'htsLen = s[b] := by
      simp only [transposeShape, List.getElem_map, Array.getElem_toList, hinvGet,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
    exact hdimEq ▸ hltOut
  exact ⟨flatIndex_lt s coords hlen hlt, unflatten_flatIndex s coords hpos hlen hlt⟩

/-- Exact element-for-element composed transpose equivalence:
    `evalTranspose p2 (evalTranspose p1 t) = evalTranspose (composePerm p1 p2) t`. -/
theorem evalTranspose_compose {α : Type} (p1 p2 : Array Nat) (t t1 : TensorVal α)
    (hp1 : ValidPerm p1) (hp2 : ValidPerm p2) (hsz : p1.size = p2.size)
    (ht1 : evalTranspose p1 t = some t1) :
    evalTranspose p2 t1 = evalTranspose (composePerm p1 p2) t := by
  unfold evalTranspose at ht1
  have hv1 : isValidPerm p1 = true := (isValidPerm_iff p1).mpr hp1
  simp only [hv1, Bool.true_and] at ht1
  split at ht1
  · rename_i hcond1
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond1
    obtain ⟨hp1Len, hallPos⟩ := hcond1
    have hpos : ∀ d ∈ t.shape, d > 0 := (list_all_pos_iff t.shape).mp hallPos
    have hn : 0 < shapeProd t.shape := shapeProd_pos t.shape hpos
    simp only [hn, ↓reduceDIte, Option.some.injEq] at ht1
    subst ht1
    have hpos1 := transposeShape_pos t.shape p1 hp1 hp1Len hpos
    have hall1 : (transposeShape t.shape p1).all (· > 0) = true := (list_all_pos_iff _).mpr hpos1
    have hlen1 : (transposeShape t.shape p1).length = p2.size := by
      rw [transposeShape, List.length_map, Array.length_toList, hsz]
    have hn1 : 0 < shapeProd (transposeShape t.shape p1) := shapeProd_pos _ hpos1
    have hv2 : isValidPerm p2 = true := (isValidPerm_iff p2).mpr hp2
    have hvC : isValidPerm (composePerm p1 p2) = true :=
      (isValidPerm_iff _).mpr (validPerm_composePerm p1 p2 hp1 hp2 hsz)
    have hcompLen : (composePerm p1 p2).size = t.shape.length := by
      rw [composePerm, Array.size_map, ← hsz, hp1Len]
    unfold evalTranspose
    simp only [hv2, hlen1, beq_self_eq_true, hall1, Bool.and_self, ↓reduceIte, hn1, ↓reduceDIte,
               hvC, hcompLen, hallPos, hn]
    congr 1
    have hshEq := transposeShape_compose t.shape p1 p2 hp2 hsz
    refine tensorVal_ext hshEq fun i hi1 _ => ?_
    dsimp only
    have ⟨hf1Lt, hunf1⟩ := transpose_unflatten_flatIndex (transposeShape t.shape p1) p2 hp2 hlen1.symm hpos1 i hi1
    simp only [hlen1] at hf1Lt hunf1
    rw [dite_eq_left_of_eq_true (eq_true hf1Lt)]
    simp only [hunf1]
    have hfinalCoords :
        ((List.range t.shape.length).map fun a =>
          ((List.range p2.size).map fun b =>
            (unflatten (transposeShape (transposeShape t.shape p1) p2) i).getD ((invPerm p2).getD b 0) 0).getD
            ((invPerm p1).getD a 0) 0) =
        ((List.range t.shape.length).map fun a =>
          (unflatten (transposeShape t.shape (composePerm p1 p2)) i).getD
            ((invPerm (composePerm p1 p2)).getD a 0) 0) := by
      refine List.ext_getElem (by simp only [List.length_map, List.length_range]) fun a ha1 _ => ?_
      have ha1' : a < p1.size := hp1Len.symm ▸ (by simpa only [List.length_map, List.length_range] using ha1)
      have ha1Inv : a < (invPerm p1).size := by rw [invPerm, Array.size_ofFn]; exact ha1'
      have hinv1Lt : (invPerm p1)[a]'ha1Inv < p1.size := (invPerm_right p1 hp1 a ha1').1
      have hinv1Range : (invPerm p1)[a]'ha1Inv < (List.range p2.size).length := by
        rw [List.length_range, ← hsz]; exact hinv1Lt
      simp only [List.getElem_map, List.getElem_range]
      rw [invPerm_composePerm p1 p2 hp1 hp2 hsz]
      simp only [composePerm,
        Array.getD_eq_getD_getElem?, Array.getElem?_map,
        Array.getElem?_eq_getElem ha1Inv, Option.map_some, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hinv1Range, List.getElem_range, hshEq]
    simp only [hfinalCoords]
  · cases ht1

/-- Exact identity `Reshape` equivalence over arbitrary scalar type `α`. -/
theorem evalReshape_id {α : Type} (t : TensorVal α) (hpos : ∀ d ∈ t.shape, d > 0) :
    evalReshape t.shape.toArray t = some t := by
  unfold evalReshape
  have hall : (t.shape.toArray.all fun x => decide (x > 0)) = true :=
    Array.all_eq_true_iff_forall_mem.mpr fun d hd => decide_eq_true (hpos d (Array.mem_def.mp hd))
  simp only [List.toList_toArray, ↓reduceDIte, hall, ↓reduceIte]

/-- Exact composed `Reshape` equivalence: `evalReshape s2 (evalReshape s1 t) = evalReshape s2 t`. -/
theorem evalReshape_compose {α : Type} (s1 s2 : Array Nat) (t t1 : TensorVal α)
    (ht1 : evalReshape s1 t = some t1) :
    evalReshape s2 t1 = evalReshape s2 t := by
  unfold evalReshape at ht1 ⊢
  split at ht1
  · rename_i h1
    split at ht1
    · simp only [Option.some.injEq] at ht1; subst ht1; dsimp only
      by_cases h2 : shapeProd s2.toList = shapeProd s1.toList
      · rw [dite_eq_left_of_eq_true (eq_true h2), dite_eq_left_of_eq_true (eq_true (h2.trans h1))]
      · have h2t : shapeProd s2.toList ≠ shapeProd t.shape := fun hc => h2 (hc.trans h1.symm)
        rw [dite_eq_right_of_eq_false (eq_false h2), dite_eq_right_of_eq_false (eq_false h2t)]
    · cases ht1
  · cases ht1

/-- Exact full-span identity `Slice` equivalence over arbitrary scalar type `α`. -/
theorem evalSlice_id {α : Type} (t : TensorVal α) (hpos : ∀ d ∈ t.shape, d > 0) :
    evalSlice (Array.replicate t.shape.length 0) t.shape.toArray
      (Array.replicate t.shape.length 1) t = some t := by
  have hrep : ∀ v i, i < t.shape.length → (Array.replicate t.shape.length v).getD i 0 = v :=
    fun v i hi => by
      have hi' : i < (Array.replicate t.shape.length v).size := by rw [Array.size_replicate]; exact hi
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi',
        Option.getD_some, Array.getElem_replicate]
  have he : ∀ i (hi : i < t.shape.length), t.shape.toArray.getD i 0 = t.shape[i] :=
    fun i hi => by
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [List.size_toArray]; exact hi),
        Option.getD_some, List.getElem_toArray]
  let b := Array.replicate t.shape.length 0
  let s := Array.replicate t.shape.length 1
  have hv : validSliceParams t.shape b t.shape.toArray s = true := by
    unfold validSliceParams
    simp only [b, s, Array.size_replicate, List.size_toArray, beq_self_eq_true, Bool.true_and,
               List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    intro i hi
    simp only [hrep 0 i hi, he i hi, hrep 1 i hi, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, Option.getD_some]
    exact ⟨⟨Nat.zero_lt_one, hpos _ (List.getElem_mem hi)⟩, Nat.le_refl _⟩
  have hall : t.shape.all (· > 0) = true := (list_all_pos_iff t.shape).mpr hpos
  have hn : 0 < shapeProd t.shape := shapeProd_pos t.shape hpos
  have houtSh : sliceShape t.shape b t.shape.toArray s = t.shape :=
    List.ext_getElem (by simp only [sliceShape, List.length_map, List.length_range]) fun i _ h2 => by
      have hgt : t.shape[i] > 0 := hpos _ (List.getElem_mem h2)
      simp only [b, s, sliceShape, sliceAxisDim, List.getElem_map, List.getElem_range,
                 hrep 0 i h2, he i h2, hrep 1 i h2]
      have hnotle : ¬ t.shape[i] ≤ 0 := Nat.not_le_of_gt hgt
      have hcond : (1 == 0 || decide (t.shape[i] ≤ 0)) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
        exact ⟨Nat.one_ne_zero, hnotle⟩
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  unfold evalSlice
  simp only [show Array.replicate t.shape.length 0 = b from rfl,
             show Array.replicate t.shape.length 1 = s from rfl,
             hv, hall, Bool.and_self, ↓reduceIte, hn, ↓reduceDIte]
  refine congrArg some (tensorVal_ext houtSh fun i _ h2 => ?_)
  dsimp only
  have hcoords :
      ((List.range t.shape.length).map fun k =>
        b.getD k 0 + (unflatten (sliceShape t.shape b t.shape.toArray s) i).getD k 0 * s.getD k 0) =
      unflatten t.shape i := by
    rw [houtSh]
    refine List.ext_getElem (by rw [List.length_map, List.length_range, unflatten_length]) fun k hk1 _ => ?_
    have hk : k < t.shape.length := by simpa only [List.length_map, List.length_range] using hk1
    have hkUnf : k < (unflatten t.shape i).length := (unflatten_length _ _).symm ▸ hk
    simp only [b, s, List.getElem_map, List.getElem_range, hrep 0 k hk, hrep 1 k hk,
               Nat.zero_add, Nat.mul_one, List.getD_eq_getElem?_getD,
               List.getElem?_eq_getElem hkUnf, Option.getD_some]
  simp only [hcoords, flatIndex_unflatten t.shape hpos i h2, h2, ↓reduceDIte]

-- 23.4 Generic `applyRewrites` and `runPasses` compositionality theorems

private theorem applyFirstRule_mem {Op : Type} {rules : List (RewriteRule Op)} {g g' : SSAGraph Op}
    (h : applyFirstRule rules g = some g') :
    ∃ r ∈ rules, r.apply g = some g' := by
  induction rules with
  | nil => cases h
  | cons r rest ih =>
    unfold applyFirstRule at h
    cases hr : r.apply g with
    | some g1 =>
      simp only [hr, Option.some.injEq] at h
      exact ⟨r, List.mem_cons_self .., h ▸ hr⟩
    | none =>
      simp only [hr] at h
      obtain ⟨r', hmem, happ⟩ := ih h
      exact ⟨r', List.mem_cons_of_mem _ hmem, happ⟩

theorem applyRewrites_preservesWF {Op : Type} (fuel : Nat) (rules : List (RewriteRule Op))
    (hrules : ∀ r ∈ rules, r.PreservesWF) :
    PreservesWF (applyRewrites fuel rules) := by
  induction fuel with
  | zero => exact fun _ h => h
  | succ _ ih =>
    intro g hwf
    unfold applyRewrites
    cases hstep : applyFirstRule rules g with
    | none => exact hwf
    | some g' =>
      obtain ⟨r, hmem, happ⟩ := applyFirstRule_mem hstep
      exact ih g' (hrules r hmem g g' hwf happ)

/-- Generic `applyRewrites` soundness combinator: if every rule in `rules` preserves
    `WellFormed` and `SemRefines sem`, then `applyRewrites fuel rules` preserves both
    `WellFormed` and `SemRefines sem` for any fuel bound `fuel`. -/
theorem evalGraph_applyRewrites {Op α : Type} (sem : OpSemantics Op α)
    (fuel : Nat) (rules : List (RewriteRule Op))
    (hrules : ∀ r ∈ rules, r.PreservesWF ∧ r.PreservesSem sem) :
    PreservesWF (applyRewrites fuel rules) ∧ PreservesSem sem (applyRewrites fuel rules) := by
  refine ⟨applyRewrites_preservesWF fuel rules (fun r hr => (hrules r hr).1), ?_⟩
  induction fuel with
  | zero => exact fun _ _ _ _ h => h
  | succ _ ih =>
    intro g hwf env outs hout
    unfold applyRewrites
    cases hstep : applyFirstRule rules g with
    | none => exact hout
    | some g' =>
      obtain ⟨r, hmem, happ⟩ := applyFirstRule_mem hstep
      exact ih g' ((hrules r hmem).1 g g' hwf happ) env outs
        ((hrules r hmem).2 g g' hwf happ env outs hout)

/-- The graph component of `applyRewritesCounted` is identical to `applyRewrites`. -/
theorem applyRewritesCounted_fst {Op : Type} (fuel : Nat) (rules : List (RewriteRule Op))
    (g : SSAGraph Op) :
    (applyRewritesCounted fuel rules g).1 = applyRewrites fuel rules g := by
  induction fuel generalizing g with
  | zero => rfl
  | succ _ ih =>
    unfold applyRewritesCounted applyRewrites
    cases applyFirstRule rules g with
    | none => rfl
    | some g' => exact ih g'

/-- `runPasses` compositionality for `WellFormed` preservation. -/
theorem runPasses_preservesWF {Op : Type} (passes : List (SSAGraph Op → SSAGraph Op))
    (hpasses : ∀ p ∈ passes, PreservesWF p) :
    PreservesWF (runPasses passes) := by
  induction passes with
  | nil => exact fun _ h => h
  | cons p ps ih =>
    exact fun g hwf => ih (fun q hq => hpasses q (List.mem_cons_of_mem _ hq))
      (p g) (hpasses p (List.mem_cons_self ..) g hwf)

/-- `runPasses` compositionality for semantic preservation (`PreservesSem`). -/
theorem runPasses_preservesSem {Op α : Type} (sem : OpSemantics Op α)
    (passes : List (SSAGraph Op → SSAGraph Op))
    (hpasses : ∀ p ∈ passes, PreservesWF p ∧ PreservesSem sem p) :
    PreservesSem sem (runPasses passes) := by
  induction passes with
  | nil => exact fun _ _ _ _ h => h
  | cons p ps ih =>
    intro g hwf env outs hout
    have hp := hpasses p (List.mem_cons_self ..)
    exact ih (fun q hq => hpasses q (List.mem_cons_of_mem _ hq))
      (p g) (hp.1 g hwf) env outs (hp.2 g hwf env outs hout)

-- 23.5 Functional Equivalence of `DCE` (`wellFormed_dce`, `evalGraph_dce`)

private theorem lookupAll_rel {α β : Type} (R : TensorVal α → TensorVal β → Prop)
    (L : List (TensorVal α) → List (TensorVal β) → Prop)
    (hNil : L [] []) (hCons : ∀ {x y xs ys}, R x y → L xs ys → L (x :: xs) (y :: ys))
    {env1 : Env α} {env2 : Env β} :
    ∀ {ids : List ValueId},
      (∀ v ∈ ids, Option.Rel R (env1 v) (env2 v)) →
      Option.Rel L (lookupAll env1 ids) (lookupAll env2 ids)
  | [], _ => .some hNil
  | v :: vs, h => by
    simp only [lookupAll]
    have hv := h v (List.mem_cons_self ..)
    have hvs := lookupAll_rel R L hNil hCons (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases he1 : env1 v <;> cases he2 : env2 v <;> rw [he1, he2] at hv
    · exact .none
    · cases hv
    · cases hv
    · cases hv with | some hxy =>
      cases hl1 : lookupAll env1 vs <;> cases hl2 : lookupAll env2 vs <;> rw [hl1, hl2] at hvs
      · exact .none
      · cases hvs
      · cases hvs
      · cases hvs with | some hls => exact .some (hCons hxy hls)

theorem lookupAll_congr {α : Type} {env1 env2 : Env α} {ids : List ValueId}
    (h : ∀ v ∈ ids, env2 v = env1 v) :
    lookupAll env2 ids = lookupAll env1 ids := by
  have hRel := lookupAll_rel (α := α) (β := α) Eq Eq rfl (fun hxy hxs => by rw [hxy, hxs])
    (env1 := env2) (env2 := env1) (ids := ids)
    (fun v hv => by rw [h v hv]; cases env1 v with | none => exact .none | some _ => exact .some rfl)
  cases h1 : lookupAll env2 ids <;> cases h2 : lookupAll env1 ids
  · rfl
  · rw [h1, h2] at hRel; cases hRel
  · rw [h1, h2] at hRel; cases hRel
  · rw [h1, h2] at hRel; cases hRel with | some hEq => exact congrArg some hEq

private theorem envSet_frame {α : Type} (env : Env α) (k v : ValueId) (t : TensorVal α)
    (hne : k ≠ v) : Env.set env k t v = env v := by
  simp only [Env.set, beq_eq_false_iff_ne.mpr (Ne.symm hne), Bool.false_eq_true, ↓reduceIte]

theorem bindOutputs_not_mem {α : Type} (env : Env α)
    (os : List (ValueId × TensorType)) (ts : List (TensorVal α))
    (v : ValueId) (hnot : ∀ o ∈ os, o.1 ≠ v) :
    bindOutputs env os ts v = env v := by
  induction os generalizing env ts with
  | nil => rfl
  | cons o rest ih =>
    cases ts with
    | nil => rfl
    | cons t ts' =>
      rw [bindOutputs, ih (Env.set env o.1 t) ts' (fun x hx => hnot x (List.mem_cons_of_mem _ hx)),
        envSet_frame env o.1 v t (hnot o (List.mem_cons_self ..))]

theorem bindOutputs_agree {α : Type} (env1 env2 : Env α)
    (os : List (ValueId × TensorType)) (ts : List (TensorVal α))
    (v : ValueId) (hagree : env2 v = env1 v) :
    bindOutputs env2 os ts v = bindOutputs env1 os ts v := by
  induction os generalizing env1 env2 ts with
  | nil => exact hagree
  | cons o rest ih =>
    cases ts with
    | nil => exact hagree
    | cons t ts' =>
      refine ih _ _ ts' ?_
      simp only [Env.set]
      split
      · rfl
      · exact hagree

theorem evalNode_some {Op α : Type} {sem : OpSemantics Op α} {env env' : Env α} {nd : IRNode Op}
    (h : evalNode sem env nd = some env') :
    ∃ inVals outVals,
      lookupAll env nd.inputs.toList = some inVals ∧
      sem.evalOp nd.op inVals (nd.outputs.toList.map Prod.snd) = some outVals ∧
      shapesMatch nd.outputs.toList outVals = true ∧
      env' = bindOutputs env nd.outputs.toList outVals := by
  unfold evalNode at h
  cases hlu : lookupAll env nd.inputs.toList <;> simp only [hlu] at h
  · cases h
  · rename_i inVals
    cases hop : sem.evalOp nd.op inVals (nd.outputs.toList.map Prod.snd) <;> simp only [hop] at h
    · cases h
    · rename_i outVals
      split at h
      · rename_i hsm
        exact ⟨inVals, outVals, rfl, hop, hsm, (Option.some.inj h).symm⟩
      · cases h

theorem evalNode_single_some {Op α : Type} {sem : OpSemantics Op α} {env env' : Env α}
    {nd : IRNode Op} {outId : ValueId} {outTy : TensorType}
    (hOut : nd.outputs.toList = [(outId, outTy)])
    (h : evalNode sem env nd = some env') :
    ∃ inVals res,
      lookupAll env nd.inputs.toList = some inVals ∧
      sem.evalOp nd.op inVals [outTy] = some [res] ∧
      shapesMatch [(outId, outTy)] [res] = true ∧
      env' = bindOutputs env [(outId, outTy)] [res] := by
  obtain ⟨inVals, outVals, hlu, hop, hsm, rfl⟩ := evalNode_some h
  rw [hOut] at hop hsm ⊢
  match outVals, hsm, hop with
  | [res], hsm, hop => exact ⟨inVals, res, hlu, hop, hsm, rfl⟩
  | [], hsm, _ | _ :: _ :: _, hsm, _ => simp only [shapesMatch, Bool.and_false] at hsm; cases hsm

theorem semRefines_of_same_inputs {Op α : Type} {sem : OpSemantics Op α}
    {g g' : SSAGraph Op} (hInEq : g'.inputs = g.inputs)
    (h : ∀ env final1, inputShapesMatch env g.inputs.toList = true →
      evalNodes sem env g.nodes.toList = some final1 →
      ∃ final2, evalNodes sem env g'.nodes.toList = some final2 ∧
        lookupAll final2 g'.outputs.toList = lookupAll final1 g.outputs.toList) :
    SemRefines sem g g' := by
  intro env outs hout
  unfold evalGraphOutputs evalGraph at hout ⊢
  rw [hInEq]
  cases hInMatch : inputShapesMatch env g.inputs.toList with
  | false => simp only [hInMatch, Bool.false_eq_true, ↓reduceIte] at hout; cases hout
  | true =>
    simp only [hInMatch, ↓reduceIte] at hout ⊢
    cases hev : evalNodes sem env g.nodes.toList with
    | none => simp only [hev] at hout; cases hout
    | some final1 =>
      obtain ⟨final2, hev2, hlu⟩ := h env final1 hInMatch hev
      simp only [hev] at hout
      simp only [hev2, hlu, hout]

private theorem dce_dead_not_mem {Op : Type} {nd : IRNode Op} {s : List ValueId}
    (hdead : ¬(nd.outputs.toList.any (fun o => s.elem o.1) = true)) {v : ValueId} (hv : v ∈ s) :
    ∀ o ∈ nd.outputs.toList, o.1 ≠ v :=
  fun o ho heq => hdead (List.any_eq_true.mpr ⟨o, ho, List.elem_eq_true_of_mem (heq ▸ hv)⟩)

private theorem evalNodes_dceNodes {Op α : Type} (sem : OpSemantics Op α)
    (nodes : List (IRNode Op)) (needed : List ValueId)
    (env1 env2 final1 : Env α)
    (hagree : ∀ v ∈ (dceNodes nodes needed).2, env2 v = env1 v)
    (heval : evalNodes sem env1 nodes = some final1) :
    ∃ final2, evalNodes sem env2 (dceNodes nodes needed).1 = some final2 ∧
      ∀ v ∈ needed, final2 v = final1 v := by
  induction nodes generalizing env1 env2 with
  | nil =>
    simp only [dceNodes, evalNodes, Option.some.injEq] at heval ⊢
    exact ⟨env2, rfl, heval ▸ hagree⟩
  | cons nd rest ih =>
    simp only [evalNodes] at heval
    cases hnd : evalNode sem env1 nd with
    | none => simp only [hnd] at heval; cases heval
    | some env1' =>
      simp only [hnd] at heval
      obtain ⟨inVals, outVals, hlu, hop, hsm, rfl⟩ := evalNode_some hnd
      unfold dceNodes
      dsimp only
      split
      · rename_i hlive
        simp only [dceNodes, hlive, ↓reduceIte, List.mem_append] at hagree
        have hnd2 : evalNode sem env2 nd = some (bindOutputs env2 nd.outputs.toList outVals) := by
          unfold evalNode
          rw [lookupAll_congr (fun v hv => hagree v (Or.inl hv)), hlu]
          simp only [hop, hsm, ↓reduceIte]
        simp only [evalNodes, hnd2]
        exact ih _ _ (fun v hv => bindOutputs_agree env1 env2 _ outVals v (hagree v (Or.inr hv))) heval
      · rename_i hdead
        simp only [dceNodes, hdead, Bool.false_eq_true, ↓reduceIte] at hagree
        refine ih _ env2 (fun v hv => ?_) heval
        rw [bindOutputs_not_mem env1 _ outVals v (dce_dead_not_mem hdead hv)]
        exact hagree v hv

private theorem dceNodes_sublist {Op : Type} (nodes : List (IRNode Op)) (needed : List ValueId) :
    (dceNodes nodes needed).1.Sublist nodes := by
  induction nodes with
  | nil => exact .slnil
  | cons nd rest ih =>
    unfold dceNodes; dsimp only
    split
    · exact .cons_cons nd ih
    · exact .cons nd ih

private theorem dceNodes_needed_sub {Op : Type} (nodes : List (IRNode Op)) (needed : List ValueId) :
    ∀ v ∈ needed, v ∈ (dceNodes nodes needed).2 := by
  induction nodes with
  | nil => exact fun _ hv => hv
  | cons nd rest ih =>
    intro v hv; unfold dceNodes; dsimp only
    split
    · exact List.mem_append_right _ (ih v hv)
    · exact ih v hv

private theorem dceNodes_kept_inputs_in_needed {Op : Type} (nodes : List (IRNode Op)) (needed : List ValueId) :
    ∀ nd ∈ (dceNodes nodes needed).1, ∀ v ∈ nd.inputs.toList, v ∈ (dceNodes nodes needed).2 := by
  induction nodes with
  | nil => intro _ hnd; cases hnd
  | cons a rest ih =>
    intro nd hnd v hv
    unfold dceNodes at hnd ⊢; dsimp only at hnd ⊢
    split at hnd
    · rename_i hlive
      simp only [hlive, ↓reduceIte, List.mem_append]
      rcases List.mem_cons.mp hnd with rfl | hmem
      · exact Or.inl hv
      · exact Or.inr (ih nd hmem v hv)
    · rename_i hdead
      simp only [hdead, Bool.false_eq_true, ↓reduceIte]
      exact ih nd hnd v hv

private theorem dceNodes_covers_needed {Op : Type} (nodes : List (IRNode Op)) (needed : List ValueId)
    (avail : List ValueId)
    (hdef : ∀ i (hi : i < nodes.length), ∀ v ∈ nodes[i].inputs.toList,
      v ∈ avail ++ (nodes.take i).flatMap IRNode.outputIds)
    (hroot : ∀ v ∈ needed, v ∈ avail ++ nodes.flatMap IRNode.outputIds) :
    (∀ v ∈ (dceNodes nodes needed).2, v ∈ avail ++ (dceNodes nodes needed).1.flatMap IRNode.outputIds) ∧
    (∀ i (hi : i < (dceNodes nodes needed).1.length), ∀ v ∈ (dceNodes nodes needed).1[i].inputs.toList,
      v ∈ avail ++ ((dceNodes nodes needed).1.take i).flatMap IRNode.outputIds) := by
  induction nodes generalizing avail with
  | nil =>
    simp only [dceNodes, List.flatMap_nil, List.append_nil] at hroot ⊢
    exact ⟨hroot, fun _ hi => nomatch hi⟩
  | cons nd rest ih =>
    obtain ⟨hNeedR, hDefR⟩ := ih (avail ++ nd.outputIds)
      (fun i hi v hv => by
        simpa only [List.take_succ_cons, List.flatMap_cons, List.append_assoc] using
          hdef (i + 1) (Nat.succ_lt_succ hi) v (by simpa only [List.getElem_cons_succ] using hv))
      (fun v hv => by simpa only [List.flatMap_cons, List.append_assoc] using hroot v hv)
    have hndIn : ∀ v ∈ nd.inputs.toList, v ∈ avail := fun v hv => by
      simpa only [List.take_zero, List.flatMap_nil, List.append_nil] using
        hdef 0 (Nat.zero_lt_succ _) v (by simpa only [List.getElem_cons_zero] using hv)
    unfold dceNodes; dsimp only
    split
    · refine ⟨fun v hv => ?_, fun i hi v hv => ?_⟩
      · simp only [List.flatMap_cons, ← List.append_assoc]
        rcases List.mem_append.mp hv with hvIn | hvAfter
        · exact List.mem_append_left _ (List.mem_append_left _ (hndIn v hvIn))
        · exact hNeedR v hvAfter
      · cases i with
        | zero =>
          simpa only [List.take_zero, List.flatMap_nil, List.append_nil] using
            hndIn v (by simpa only [List.getElem_cons_zero] using hv)
        | succ i' =>
          simpa only [List.take_succ_cons, List.flatMap_cons, List.append_assoc] using
            hDefR i' (Nat.lt_of_succ_lt_succ hi) v (by simpa only [List.getElem_cons_succ] using hv)
    · rename_i hdead
      have dropOut : ∀ {v xs}, v ∈ (dceNodes rest needed).2 →
          v ∈ (avail ++ nd.outputIds) ++ xs → v ∈ avail ++ xs := by
        intro v xs hvNeed hmem
        simp only [List.mem_append] at hmem ⊢
        rcases hmem with (hAv | hNd) | hRest
        · exact Or.inl hAv
        · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hNd
          exact absurd rfl (dce_dead_not_mem hdead hvNeed o ho)
        · exact Or.inr hRest
      exact ⟨fun v hv => dropOut hv (hNeedR v hv),
             fun i hi v hv => dropOut
               (dceNodes_kept_inputs_in_needed rest needed _ (List.getElem_mem hi) v hv)
               (hDefR i hi v hv)⟩

/-- `DCE` preserves `WellFormed` for every `SSAGraph Op`. -/
theorem wellFormed_dce {Op : Type} : PreservesWF (dce (Op := Op)) := by
  intro g hwf
  have hcov := dceNodes_covers_needed g.nodes.toList g.outputs.toList g.inputIds
    (fun i hi v hv => hwf.defBeforeUse i (Array.length_toList ▸ hi) v hv)
    hwf.outputsValid
  have hsubNodes := dceNodes_sublist g.nodes.toList g.outputs.toList
  refine {
    inputsDense := hwf.inputsDense
    inputsPositive := hwf.inputsPositive
    uniqueIds := ?_
    defBeforeUse := fun i hi v hv => ?_
    nodeOutputsPositive := fun i hi o ho d hd => ?_
    outputsValid := fun v hv => ?_
  }
  · unfold SSAGraph.allDefinedIds dce
    exact List.Nodup.sublist
      ((List.Sublist.refl _).append (sublist_flatMap IRNode.outputIds hsubNodes)) hwf.uniqueIds
  · unfold SSAGraph.allDefinedIdsBefore dce at hi hv ⊢
    simp only [List.size_toArray] at hi
    simpa only [SSAGraph.inputIds, List.toList_toArray] using hcov.2 i hi v hv
  · have hmem : (dce g).nodes[i] ∈ (dceNodes g.nodes.toList g.outputs.toList).1 := by
      simp only [dce, List.getElem_toArray]; exact List.getElem_mem _
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp (hsubNodes.subset hmem)
    have hj' : j < g.nodes.size := Array.length_toList ▸ hj
    have hEq : g.nodes[j]'hj' = (dce g).nodes[i] := (Array.getElem_toList (xs := g.nodes) (i := j) hj).symm.trans hjeq
    exact hwf.nodeOutputsPositive j hj' o (hEq ▸ ho) d hd
  · unfold SSAGraph.allDefinedIds SSAGraph.inputIds dce
    simpa only [SSAGraph.inputIds, List.toList_toArray] using
      hcov.1 v (dceNodes_needed_sub g.nodes.toList g.outputs.toList v hv)

/-- Forward semantic refinement (`SemRefines`) of `DCE`: for every `WellFormed` graph `g` and every
    input environment `env`, if `evalGraphOutputs sem g env = some outs`, then
    `evalGraphOutputs sem (dce g) env = some outs`. -/
theorem evalGraph_dce {Op α : Type} (sem : OpSemantics Op α) :
    PreservesSem sem (dce (Op := Op)) := fun g _ =>
  semRefines_of_same_inputs rfl fun env final1 _ hev =>
    let ⟨final2, hev2, hagree⟩ := evalNodes_dceNodes sem g.nodes.toList g.outputs.toList env env final1
      (fun _ _ => rfl) hev
    ⟨final2, by simpa only [dce, List.toList_toArray] using hev2, lookupAll_congr hagree⟩

end Vane.Proofs
