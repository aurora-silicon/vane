module

public import Vane.IR.Ops
public import Vane.IR.Graph
public import Vane.IR.Validate
public import Vane.IR.Semantics
public import Vane.IR.Rewrite
public import Vane.IR.Passes.DCE
public import Vane.IR.Pipeline
public import Vane.Proofs.WordLayout

@[expose] public section

namespace Vane.Proofs

open Vane.IR

-- ============================================================================
-- 23. Parameterized SSA TensorIR, Rewriter & Polymorphic evalCore Proofs (C1)
-- ============================================================================

private theorem arr_getD_eq {α : Type} (a : Array α) (i : Nat) (d : α) (h : i < a.size) :
    a.getD i d = a[i] := by
  simp [Array.getD, h]

private theorem list_getD_eq {α : Type} (l : List α) (i : Nat) (d : α) (h : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD, h]

theorem list_nodup_getElem_inj {α : Type} {l : List α} (hnd : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (heq : l[i] = l[j]) : i = j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        have hj' : j' < xs.length := by simpa using hj
        exact absurd (heq ▸ List.getElem_mem hj') hnd.1
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        have hi' : i' < xs.length := by simpa using hi
        exact absurd (heq.symm ▸ List.getElem_mem hi') hnd.1
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        have hi' : i' < xs.length := by simpa using hi
        have hj' : j' < xs.length := by simpa using hj
        exact congrArg Nat.succ (ih hnd.2 hi' hj' heq)

private theorem list_nodup_of_getElem_inj {α : Type} {l : List α}
    (hinj : ∀ i j (hi : i < l.length) (hj : j < l.length), l[i] = l[j] → i = j) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem
      have h0 := hinj 0 (j + 1) (by simp) (by simp; omega) (by simpa using hjeq.symm)
      omega
    · apply ih
      intro i j hi hj heq
      have h := hinj (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by simpa using heq)
      omega

private theorem list_nodup_map_on {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (fun a ha b hb => hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) hnd.2⟩
    intro hmem
    obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hmem
    have hxy := hinj y (List.mem_cons_of_mem _ hy) x (List.mem_cons_self ..) hfy
    exact hnd.1 (hxy ▸ hy)

-- 23.1 Validator soundness (`validateGraph_ok_implies_wellFormed`) & SSA acyclicity

private theorem checkList_ok {α : Type} {p : α → Bool} {err : α → String} {xs : List α}
    (h : checkList p err xs = .ok ()) : ∀ x ∈ xs, p x = true := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons a rest ih =>
    unfold checkList at h
    split at h
    · rename_i hpa
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact hpa
      · exact ih h x hmem
    · cases h

private theorem checkIdxRange_ok {lo hi : Nat} {f : Nat → Except String Unit}
    (h : checkIdxRange lo hi f = .ok ()) :
    ∀ i, lo ≤ i → i < hi → f i = .ok () := by
  intro i hlo hhi
  have haux : ∀ d lo, d = hi - lo → checkIdxRange lo hi f = .ok () → lo ≤ i → i < hi → f i = .ok () := by
    intro d
    induction d with
    | zero => intro lo hd _ _ _; omega
    | succ r ih =>
      intro lo hd hchk hlo' hhi'
      have hlt : lo < hi := by omega
      unfold checkIdxRange at hchk
      simp only [hlt, ↓reduceDIte] at hchk
      cases hflo : f lo with
      | error e => simp [hflo] at hchk
      | ok u =>
        cases u
        simp only [hflo] at hchk
        by_cases heq : i = lo
        · subst heq; exact hflo
        · exact ih (lo + 1) (by omega) hchk (by omega) hhi'
  exact haux (hi - lo) lo rfl h hlo hhi

private theorem validateUniqueIds_nodup {ids : List ValueId}
    (h : validateUniqueIds ids = .ok ()) : ids.Nodup := by
  induction ids with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    unfold validateUniqueIds at h
    split at h
    · cases h
    · rename_i hne
      rw [List.nodup_cons]
      refine ⟨?_, ih h⟩
      intro hmem
      have helem : xs.elem x = true := List.elem_eq_true_of_mem hmem
      exact hne helem

private theorem hasPositiveDims_iff (ty : TensorType) :
    ty.hasPositiveDims = true ↔ ∀ d ∈ ty.shape.toList, d > 0 := by
  unfold TensorType.hasPositiveDims
  rw [Array.all_eq_true_iff_forall_mem]
  constructor
  · intro h d hd
    have hdArr : d ∈ ty.shape := Array.mem_def.mpr hd
    simpa using h d hdArr
  · intro h d hd
    have hdList : d ∈ ty.shape.toList := Array.mem_def.mp hd
    simpa using h d hdList

/-- Executable `validateGraph` soundness: any graph accepted by `validateGraph` satisfies
    every Prop-level invariant of `WellFormed`. -/
theorem validateGraph_ok_implies_wellFormed {Op : Type} (g : SSAGraph Op)
    (hok : validateGraph g = .ok ()) : WellFormed g := by
  unfold validateGraph at hok
  obtain ⟨⟨⟩, hIn, hok⟩ := except_bind_ok hok
  obtain ⟨⟨⟩, hUniq, hok⟩ := except_bind_ok hok
  obtain ⟨⟨⟩, hNodes, hOuts⟩ := except_bind_ok hok
  constructor
  · -- inputsDense
    intro i hi
    have hiOk := checkIdxRange_ok hIn i (Nat.zero_le i) hi
    simp only [hi, ↓reduceDIte] at hiOk
    split at hiOk
    · cases hiOk
    · rename_i hne
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne
      exact hne
  · -- inputsPositive
    intro i hi d hd
    have hiOk := checkIdxRange_ok hIn i (Nat.zero_le i) hi
    simp only [hi, ↓reduceDIte] at hiOk
    split at hiOk
    · cases hiOk
    · split at hiOk
      · cases hiOk
      · rename_i hpos
        simp only [Bool.not_eq_true'] at hpos
        have htr : g.inputs[i].2.2.hasPositiveDims = true := by
          cases hb : g.inputs[i].2.2.hasPositiveDims <;> simp_all
        exact (hasPositiveDims_iff _).mp htr d hd
  · -- uniqueIds
    exact validateUniqueIds_nodup hUniq
  · -- defBeforeUse
    intro i hi v hv
    unfold validateGraphNodes at hNodes
    have hiOk := checkIdxRange_ok hNodes i (Nat.zero_le i) hi
    dsimp only at hiOk
    simp only [hi, ↓reduceDIte] at hiOk
    split at hiOk
    · cases hiOk
    · rename_i hchk
      have hel := checkList_ok hchk v hv
      exact List.mem_of_elem_eq_true hel
  · -- nodeOutputsPositive
    intro i hi o ho d hd
    unfold validateGraphNodes at hNodes
    have hiOk := checkIdxRange_ok hNodes i (Nat.zero_le i) hi
    dsimp only at hiOk
    simp only [hi, ↓reduceDIte] at hiOk
    split at hiOk
    · cases hiOk
    · have hpos := checkList_ok hiOk o ho
      exact (hasPositiveDims_iff _).mp hpos d hd
  · -- outputsValid
    intro v hv
    have hel := checkList_ok hOuts v hv
    exact List.mem_of_elem_eq_true hel

theorem nodup_append_disjoint {α : Type} {l1 l2 : List α}
    (h : (l1 ++ l2).Nodup) : ∀ x, x ∈ l1 → x ∉ l2 := by
  intro x hx1 hx2
  rw [List.nodup_append] at h
  exact h.2.2 x hx1 x hx2 rfl

theorem allDefinedIds_split {Op : Type} (g : SSAGraph Op) (k : Nat) :
    g.allDefinedIds = g.allDefinedIdsBefore k ++ (g.nodes.toList.drop k).flatMap IRNode.outputIds := by
  unfold SSAGraph.allDefinedIds SSAGraph.allDefinedIdsBefore
  rw [List.append_assoc, ← List.flatMap_append, List.take_append_drop]

/-- Strict SSA acyclicity: in any `WellFormed` graph, if node `i` consumes a value `v`
    produced by node `j`, then strictly `j < i`. -/
theorem wellFormed_acyclic {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g)
    {i j : Nat} (hi : i < g.nodes.size) (hj : j < g.nodes.size)
    {v : ValueId} (huse : v ∈ g.nodes[i].inputs.toList) (hdef : v ∈ g.nodes[j].outputIds) :
    j < i := by
  have hvBefore : v ∈ g.allDefinedIdsBefore i := hwf.defBeforeUse i hi v huse
  by_cases hlt : j < i
  · exact hlt
  · have hge : i ≤ j := by omega
    have hmemDrop : g.nodes[j] ∈ g.nodes.toList.drop i := by
      have hget : (g.nodes.toList.drop i)[j - i]'(by simp; omega) = g.nodes[j] := by
        simp [List.getElem_drop, Nat.add_sub_cancel' hge]
      rw [← hget]
      exact List.getElem_mem _
    have hvAfter : v ∈ (g.nodes.toList.drop i).flatMap IRNode.outputIds :=
      List.mem_flatMap.mpr ⟨g.nodes[j], hmemDrop, hdef⟩
    have hnodup := hwf.uniqueIds
    rw [allDefinedIds_split g i] at hnodup
    exact absurd hvAfter (nodup_append_disjoint hnodup v hvBefore)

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
  constructor
  · intro h i hi
    have hget := congrArg (fun a : Array Nat => a[i]?) h
    rw [Array.getElem?_eq_getElem hi, idPerm, Array.getElem?_eq_getElem (by simp [hi])] at hget
    simpa using hget
  · intro h
    apply Array.ext
    · simp [idPerm]
    · intro i hi1 hi2
      simp only [idPerm, Array.getElem_ofFn]
      exact h i hi1

private theorem listNodupB_iff {α : Type} [BEq α] [LawfulBEq α] (l : List α) :
    listNodupB l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [listNodupB]
  | cons x xs ih =>
    simp only [listNodupB, Bool.and_eq_true, Bool.not_eq_true', List.nodup_cons, ih]
    constructor
    · intro ⟨hne, hnd⟩
      refine ⟨?_, hnd⟩
      intro hmem
      have : xs.elem x = true := List.elem_eq_true_of_mem hmem
      rw [this] at hne; cases hne
    · intro ⟨hnot, hnd⟩
      refine ⟨?_, hnd⟩
      cases hc : xs.elem x with
      | false => rfl
      | true => exact absurd (List.mem_of_elem_eq_true hc) hnot

/-- Executable `isValidPerm` matches Prop-level `ValidPerm`. -/
theorem isValidPerm_iff (p : Array Nat) :
    isValidPerm p = true ↔ ValidPerm p := by
  unfold isValidPerm ValidPerm
  simp only [Bool.and_eq_true, listNodupB_iff]
  constructor
  · intro ⟨hall, hnd⟩
    refine ⟨?_, hnd⟩
    intro i hi
    have hmem : p[i] ∈ p := Array.getElem_mem hi
    have hlt := Array.all_eq_true_iff_forall_mem.mp hall p[i] hmem
    simpa using hlt
  · intro ⟨hlt, hnd⟩
    refine ⟨?_, hnd⟩
    rw [Array.all_eq_true_iff_forall_mem]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hx
    simpa using hlt i hi

/-- `idPerm n` is always a valid permutation. -/
theorem validPerm_idPerm (n : Nat) : ValidPerm (idPerm n) := by
  constructor
  · intro i hi
    simp only [idPerm, Array.size_ofFn] at hi ⊢
    simp [hi]
  · have hlist : (idPerm n).toList = List.range n := by
      apply List.ext_getElem
      · simp [idPerm]
      · intro i h1 h2
        simp [idPerm]
    rw [hlist]
    exact List.nodup_range

/-- Left identity law for `composePerm`. -/
theorem composePerm_id_left (p : Array Nat) (hp : ValidPerm p) :
    composePerm (idPerm p.size) p = p := by
  apply Array.ext
  · simp [composePerm]
  · intro i hi1 hi2
    simp only [composePerm, Array.getElem_map]
    have hlt : p[i] < (idPerm p.size).size := by
      simp only [idPerm, Array.size_ofFn]
      exact hp.1 i hi2
    rw [arr_getD_eq _ _ _ hlt]
    simp [idPerm]

/-- Right identity law for `composePerm`. -/
theorem composePerm_id_right (p : Array Nat) :
    composePerm p (idPerm p.size) = p := by
  apply Array.ext
  · simp [composePerm, idPerm]
  · intro i hi1 hi2
    simp only [composePerm, idPerm, Array.getElem_map, Array.getElem_ofFn]
    rw [arr_getD_eq _ _ _ hi2]

/-- Associativity of `composePerm` on equal-length valid permutations. -/
theorem composePerm_assoc (p1 p2 p3 : Array Nat)
    (_hp2 : ValidPerm p2) (hp3 : ValidPerm p3)
    (_h12 : p1.size = p2.size) (h23 : p2.size = p3.size) :
    composePerm (composePerm p1 p2) p3 = composePerm p1 (composePerm p2 p3) := by
  apply Array.ext
  · simp [composePerm]
  · intro i hi1 hi2
    have hi3 : i < p3.size := by simpa [composePerm] using hi1
    simp only [composePerm, Array.getElem_map]
    have h3lt : p3[i] < p2.size := by rw [h23]; exact hp3.1 i hi3
    have h3lt' : p3[i] < (p2.map fun idx => p1.getD idx 0).size := by simp [h3lt]
    rw [arr_getD_eq _ _ _ h3lt', Array.getElem_map]
    rw [arr_getD_eq _ _ _ h3lt]

/-- Bijectivity preservation: composing two valid equal-length permutations yields a valid permutation. -/
theorem validPerm_composePerm (p1 p2 : Array Nat)
    (hp1 : ValidPerm p1) (hp2 : ValidPerm p2) (hsz : p1.size = p2.size) :
    ValidPerm (composePerm p1 p2) := by
  have hcompSz : (composePerm p1 p2).size = p2.size := by simp [composePerm]
  constructor
  · intro i hi
    have hi2 : i < p2.size := by omega
    simp only [composePerm, Array.getElem_map, Array.size_map]
    have hp2i : p2[i] < p1.size := by rw [hsz]; exact hp2.1 i hi2
    rw [arr_getD_eq _ _ _ hp2i]
    rw [← hsz]
    exact hp1.1 _ hp2i
  · apply list_nodup_of_getElem_inj
    intro i j hi hj heq
    have hi2 : i < p2.size := by simpa [composePerm] using hi
    have hj2 : j < p2.size := by simpa [composePerm] using hj
    have hp2i : p2[i] < p1.size := by rw [hsz]; exact hp2.1 i hi2
    have hp2j : p2[j] < p1.size := by rw [hsz]; exact hp2.1 j hj2
    have heq' : p1.toList[p2[i]]'(by simpa using hp2i) = p1.toList[p2[j]]'(by simpa using hp2j) := by
      have heq1 : (composePerm p1 p2)[i]'(by omega) = (composePerm p1 p2)[j]'(by omega) := heq
      simp only [composePerm, Array.getElem_map] at heq1
      rw [arr_getD_eq _ _ _ hp2i, arr_getD_eq _ _ _ hp2j] at heq1
      exact heq1
    have hp2eq : p2.toList[i]'(by simpa using hi2) = p2.toList[j]'(by simpa using hj2) :=
      list_nodup_getElem_inj hp1.2 (by simpa using hp2i) (by simpa using hp2j) heq'
    exact list_nodup_getElem_inj hp2.2 (by simpa using hi2) (by simpa using hj2) hp2eq

-- Pigeonhole surjectivity for valid permutations (needed for `invPerm` and `evalTranspose`)

private theorem list_filter_length_le {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length ≤ l.length :=
  List.length_filter_le p l

private theorem nodup_subset_range_perm (l : List Nat) (hnd : l.Nodup)
    (hlt : ∀ x ∈ l, x < l.length) : ∀ a < l.length, a ∈ l := by
  -- Prove by induction on `n = l.length` using erase/subset cardinality
  have hsub : ∀ (n : Nat) (xs : List Nat), xs.Nodup → xs.length = n → (∀ x ∈ xs, x < n) →
      ∀ a < n, a ∈ xs := by
    intro n
    induction n with
    | zero => intro xs _ _ _ a ha; omega
    | succ m ih =>
      intro xs hnd' hlen hlt' a ha
      by_cases haMem : a ∈ xs
      · exact haMem
      · -- If `a ∉ xs`, every element of `xs` is in `{0,..,m} \ {a}`, which has size `m` — contradiction!
        -- Map each element `x` of `xs` to `f x = if x < a then x else x - 1 < m`, injective on `xs`!
        let f : Nat → Nat := fun x => if x < a then x else x - 1
        let ys := xs.map f
        have hysLen : ys.length = m + 1 := by simp [ys, hlen]
        have hysLt : ∀ y ∈ ys, y < m := by
          intro y hy
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          have hxLt : x < m + 1 := hlt' x hx
          have hxNe : x ≠ a := fun heq => haMem (heq ▸ hx)
          dsimp only [f]
          split <;> omega
        have hysNd : ys.Nodup := by
          apply list_nodup_map_on _ hnd'
          intro x1 hx1 x2 hx2 hfeq
          have hne1 : x1 ≠ a := fun heq => haMem (heq ▸ hx1)
          have hne2 : x2 ≠ a := fun heq => haMem (heq ▸ hx2)
          dsimp only [f] at hfeq
          split at hfeq <;> split at hfeq <;> omega
        -- `ys` has length `m + 1`, `Nodup`, all elements `< m`: split off head `y0`, tail has length `m`!
        cases hysEq : ys with
        | nil => rw [hysEq] at hysLen; simp at hysLen
        | cons y0 yrest =>
          rw [hysEq] at hysLen hysNd hysLt
          rw [List.nodup_cons] at hysNd
          have hy0Lt : y0 < m := hysLt y0 (List.mem_cons_self ..)
          have hyrLen : yrest.length = m := by simp at hysLen; exact hysLen
          have hyrLt : ∀ y ∈ yrest, y < m := fun y hy => hysLt y (List.mem_cons_of_mem _ hy)
          have hy0InRest : y0 ∈ yrest := ih yrest hysNd.2 hyrLen hyrLt y0 hy0Lt
          exact absurd hy0InRest hysNd.1
  exact hsub l.length l hnd rfl hlt

private theorem findIdxNat_lt_and_get (l : List Nat) (target : Nat) (hmem : target ∈ l) :
    findIdxNat l target < l.length ∧
    l[findIdxNat l target]'(by
      induction l with
      | nil => cases hmem
      | cons x xs ih =>
        unfold findIdxNat
        split
        · simp
        · rename_i hne
          rcases List.mem_cons.mp hmem with rfl | hm
          · simp at hne
          · have := ih hm; simp; omega) = target := by
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
    unfold findIdxNat
    split
    · rename_i heq
      have hx : x = target := beq_iff_eq.mp heq
      exact ⟨by simp, by simp [hx]⟩
    · rename_i hne
      rcases List.mem_cons.mp hmem with rfl | hm
      · simp at hne
      · obtain ⟨hlt, hget⟩ := ih hm
        refine ⟨by simp; omega, ?_⟩
        have hidx : 1 + findIdxNat xs target = findIdxNat xs target + 1 := Nat.add_comm 1 _
        simp only [hidx, List.getElem_cons_succ]
        exact hget

private theorem findIdxNat_getElem (l : List Nat) (hnd : l.Nodup) (k : Nat) (hk : k < l.length) :
    findIdxNat l l[k] = k := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    cases k with
    | zero => simp [findIdxNat]
    | succ k' =>
      have hk' : k' < xs.length := by simpa using hk
      have hmem : xs[k'] ∈ xs := List.getElem_mem hk'
      have hne : (x == xs[k']) = false := by
        cases hc : (x == xs[k']) with
        | false => rfl
        | true =>
          have heq : x = xs[k'] := beq_iff_eq.mp hc
          exact absurd (heq ▸ hmem) hnd.1
      simp only [List.getElem_cons_succ, findIdxNat, hne, Bool.false_eq_true, ↓reduceIte]
      rw [ih hnd.2 k' hk']
      omega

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
  have hmem : a ∈ p.toList := nodup_subset_range_perm p.toList hp.2
    (fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      have hi' : i < p.size := by simpa using hi
      simpa using hp.1 i hi') a (by simpa using ha)
  obtain ⟨hlt, hget⟩ := findIdxNat_lt_and_get p.toList a hmem
  refine ⟨by simpa [invPerm] using hlt, ?_⟩
  simpa [invPerm] using hget

/-- For any valid permutation `p` and `k < p.size`, `(invPerm p)[p[k]] = k`. -/
theorem invPerm_left (p : Array Nat) (hp : ValidPerm p) (k : Nat) (hk : k < p.size) :
    (invPerm p)[p[k]]'(by simp [invPerm]; exact hp.1 k hk) = k := by
  simp only [invPerm, Array.getElem_ofFn]
  have hk' : k < p.toList.length := by simpa using hk
  have h := findIdxNat_getElem p.toList hp.2 k hk'
  simpa using h

/-- `invPerm (idPerm n) = idPerm n`. -/
theorem invPerm_idPerm (n : Nat) : invPerm (idPerm n) = idPerm n := by
  apply Array.ext
  · simp [invPerm, idPerm]
  · intro i hi1 hi2
    have hi : i < n := by simpa [idPerm] using hi2
    have h := invPerm_left (idPerm n) (validPerm_idPerm n) i (by simpa [idPerm] using hi)
    simpa [idPerm] using h

/-- For valid equal-length permutations `p1, p2`, `invPerm (composePerm p1 p2)` matches
    `composePerm (invPerm p2) (invPerm p1)`. -/
theorem invPerm_composePerm (p1 p2 : Array Nat) (hp1 : ValidPerm p1) (hp2 : ValidPerm p2)
    (hsz : p1.size = p2.size) :
    invPerm (composePerm p1 p2) = composePerm (invPerm p2) (invPerm p1) := by
  have hcomp := validPerm_composePerm p1 p2 hp1 hp2 hsz
  apply Array.ext
  · simp [invPerm, composePerm, hsz]
  · intro a ha1 ha2
    have ha : a < p1.size := by simpa [composePerm, invPerm] using ha2
    have haInv1 : a < (invPerm p1).size := by simp [invPerm, ha]
    let b := (invPerm p1)[a]'haInv1
    have hbLt1 : b < p1.size := (invPerm_right p1 hp1 a ha).1
    have hbLt2 : b < p2.size := by omega
    have hget1 : p1[b]'hbLt1 = a := (invPerm_right p1 hp1 a ha).2
    have hbInv2 : b < (invPerm p2).size := by simp [invPerm, hbLt2]
    let k := (invPerm p2)[b]'hbInv2
    have hkLt2 : k < p2.size := (invPerm_right p2 hp2 b hbLt2).1
    have hget2 : p2[k]'hkLt2 = b := (invPerm_right p2 hp2 b hbLt2).2
    have hkComp : (composePerm p1 p2)[k]'(by simp [composePerm, hkLt2]) = a := by
      simp only [composePerm, Array.getElem_map]
      have hp2k : p2[k]'hkLt2 < p1.size := by rw [hsz]; exact hp2.1 k hkLt2
      rw [arr_getD_eq _ _ _ hp2k]
      simpa [hget2] using hget1
    have hleft := invPerm_left (composePerm p1 p2) hcomp k (by simp [composePerm, hkLt2])
    have hEq : (invPerm (composePerm p1 p2))[a]'ha1 = k := by
      simpa [hkComp] using hleft
    rw [hEq]
    simp only [composePerm, Array.getElem_map]
    rw [arr_getD_eq _ _ _ hbInv2]

-- 23.3 Row-major index bijection & exact polymorphic tensor view equivalence

/-- `shapeProd s > 0` whenever every dimension in `s` is strictly positive. -/
theorem shapeProd_pos (s : List Nat) (h : ∀ d ∈ s, d > 0) : shapeProd s > 0 := by
  induction s with
  | nil => simp [shapeProd]
  | cons d ds ih =>
    simp only [shapeProd]
    have hd : d > 0 := h d (List.mem_cons_self ..)
    have hds : shapeProd ds > 0 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact Nat.mul_pos hd hds

/-- `unflatten s idx` always has length `s.length`. -/
theorem unflatten_length (s : List Nat) (idx : Nat) : (unflatten s idx).length = s.length := by
  induction s generalizing idx with
  | nil => rfl
  | cons _ ds ih => simp [unflatten, ih]

/-- Every coordinate produced by `unflatten s idx` (for `idx < shapeProd s`) is in-bounds `< s[i]`. -/
theorem unflatten_lt (s : List Nat) (hpos : ∀ d ∈ s, d > 0) (idx : Nat) (hidx : idx < shapeProd s) :
    ∀ i (hi : i < s.length), (unflatten s idx)[i]'(by rw [unflatten_length]; exact hi) < s[i] := by
  induction s generalizing idx with
  | nil => intro i hi; simp at hi
  | cons d ds ih =>
    intro i hi
    have hdsPos : shapeProd ds > 0 := shapeProd_pos ds (fun x hx => hpos x (List.mem_cons_of_mem _ hx))
    cases i with
    | zero =>
      simp only [unflatten, List.getElem_cons_zero]
      simp only [shapeProd] at hidx
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
    | succ i' =>
      simp only [unflatten, List.getElem_cons_succ]
      exact ih (fun x hx => hpos x (List.mem_cons_of_mem _ hx)) (idx % shapeProd ds)
        (Nat.mod_lt idx hdsPos) i' (by simpa using hi)

/-- `flatIndex s cs < shapeProd s` whenever `cs` has length `s.length` and every `cs[i] < s[i]`. -/
theorem flatIndex_lt (s cs : List Nat) (hlen : cs.length = s.length)
    (hlt : ∀ i (hi : i < s.length), cs[i]'(by rw [hlen]; exact hi) < s[i]) :
    flatIndex s cs < shapeProd s := by
  induction s generalizing cs with
  | nil => simp [flatIndex, shapeProd]
  | cons d ds ih =>
    cases cs with
    | nil => simp at hlen
    | cons c rest =>
      simp only [flatIndex, shapeProd]
      have hc : c < d := hlt 0 (by simp)
      have hrest : flatIndex ds rest < shapeProd ds :=
        ih rest (by simpa using hlen) (fun i hi => by
          have h := hlt (i + 1) (by simp; omega)
          simpa [List.getElem_cons_succ] using h)
      have hmul : (c + 1) * shapeProd ds ≤ d * shapeProd ds :=
        Nat.mul_le_mul_right (shapeProd ds) hc
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega

/-- Left inverse: `flatIndex s (unflatten s idx) = idx` for all `idx < shapeProd s`. -/
theorem flatIndex_unflatten (s : List Nat) (hpos : ∀ d ∈ s, d > 0) (idx : Nat) (hidx : idx < shapeProd s) :
    flatIndex s (unflatten s idx) = idx := by
  induction s generalizing idx with
  | nil =>
    simp [shapeProd] at hidx
    simp [flatIndex, hidx]
  | cons d ds ih =>
    have hdsPos : shapeProd ds > 0 := shapeProd_pos ds (fun x hx => hpos x (List.mem_cons_of_mem _ hx))
    simp only [unflatten, flatIndex]
    rw [ih (fun x hx => hpos x (List.mem_cons_of_mem _ hx)) (idx % shapeProd ds) (Nat.mod_lt idx hdsPos)]
    have hdm := Nat.div_add_mod idx (shapeProd ds)
    rw [Nat.mul_comm] at hdm
    exact hdm

/-- Right inverse: `unflatten s (flatIndex s cs) = cs` for all in-bounds coordinates `cs`. -/
theorem unflatten_flatIndex (s cs : List Nat) (hpos : ∀ d ∈ s, d > 0)
    (hlen : cs.length = s.length)
    (hlt : ∀ i (hi : i < s.length), cs[i]'(by rw [hlen]; exact hi) < s[i]) :
    unflatten s (flatIndex s cs) = cs := by
  induction s generalizing cs with
  | nil =>
    cases cs with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons d ds ih =>
    cases cs with
    | nil => simp at hlen
    | cons c rest =>
      have hdsPos : shapeProd ds > 0 := shapeProd_pos ds (fun x hx => hpos x (List.mem_cons_of_mem _ hx))
      have hrestLt : flatIndex ds rest < shapeProd ds :=
        flatIndex_lt ds rest (by simpa using hlen)
          (fun i hi => by
            have h := hlt (i + 1) (by simp; omega)
            simpa [List.getElem_cons_succ] using h)
      simp only [flatIndex, unflatten]
      have hdiv : (c * shapeProd ds + flatIndex ds rest) / shapeProd ds = c := by
        rw [Nat.mul_comm c (shapeProd ds), Nat.mul_add_div hdsPos,
            Nat.div_eq_of_lt hrestLt, Nat.add_zero]
      have hmod : (c * shapeProd ds + flatIndex ds rest) % shapeProd ds = flatIndex ds rest := by
        rw [Nat.mul_comm c (shapeProd ds), Nat.mul_add_mod, Nat.mod_eq_of_lt hrestLt]
      rw [hdiv, hmod]
      congr 1
      exact ih rest (fun x hx => hpos x (List.mem_cons_of_mem _ hx)) (by simpa using hlen)
        (fun i hi => by
          have h := hlt (i + 1) (by simp; omega)
          simpa [List.getElem_cons_succ] using h)

theorem list_all_pos_iff (s : List Nat) :
    s.all (· > 0) = true ↔ ∀ d ∈ s, d > 0 := by
  rw [List.all_eq_true]
  constructor
  · intro h d hd; simpa using h d hd
  · intro h d hd; simpa using h d hd

private theorem tensorVal_ext {α : Type} {t1 t2 : TensorVal α}
    (hsh : t1.shape = t2.shape)
    (hdata : ∀ (i : Nat) (h1 : i < shapeProd t1.shape) (h2 : i < shapeProd t2.shape),
      t1.data ⟨i, h1⟩ = t2.data ⟨i, h2⟩) : t1 = t2 := by
  cases t1 with
  | mk s1 d1 =>
    cases t2 with
    | mk s2 d2 =>
      dsimp only at hsh hdata
      subst hsh
      congr 1
      funext idx
      exact hdata idx.val idx.isLt idx.isLt

/-- Exact element-for-element identity transpose equivalence over arbitrary scalar type `α`. -/
theorem evalTranspose_id {α : Type} (t : TensorVal α) (hpos : ∀ d ∈ t.shape, d > 0) :
    evalTranspose (idPerm t.shape.length) t = some t := by
  unfold evalTranspose
  have hv : isValidPerm (idPerm t.shape.length) = true :=
    (isValidPerm_iff _).mpr (validPerm_idPerm t.shape.length)
  have hsz : (idPerm t.shape.length).size = t.shape.length := by simp [idPerm]
  have hall : t.shape.all (· > 0) = true := (list_all_pos_iff t.shape).mpr hpos
  have hn : 0 < shapeProd t.shape := shapeProd_pos t.shape hpos
  simp only [hv, hsz, beq_self_eq_true, hall, Bool.and_self, ↓reduceIte, hn, ↓reduceDIte]
  congr 1
  have houtSh : transposeShape t.shape (idPerm t.shape.length) = t.shape := by
    unfold transposeShape
    apply List.ext_getElem
    · simp [idPerm]
    · intro i h1 h2
      simp only [List.getElem_map, idPerm, Array.toList_ofFn, List.getElem_ofFn]
      exact list_getD_eq t.shape i 0 h2
  apply tensorVal_ext houtSh
  intro i h1 h2
  have hcoords :
      ((List.range t.shape.length).map fun a =>
        (unflatten (transposeShape t.shape (idPerm t.shape.length)) i).getD
          ((invPerm (idPerm t.shape.length)).getD a 0) 0) =
      unflatten t.shape i := by
    rw [houtSh, invPerm_idPerm]
    apply List.ext_getElem
    · simp [unflatten_length]
    · intro k hk1 hk2
      have hk : k < t.shape.length := by simpa using hk1
      simp only [List.getElem_map, List.getElem_range]
      have hid : (idPerm t.shape.length).getD k 0 = k := by
        rw [arr_getD_eq _ _ _ (by simp [idPerm, hk])]
        simp [idPerm]
      rw [hid, list_getD_eq _ _ _ (by rw [unflatten_length]; exact hk)]
  dsimp only
  rw [hcoords, flatIndex_unflatten t.shape hpos i h2]
  simp [h2]

private theorem transposeShape_compose (s : List Nat) (p1 p2 : Array Nat)
    (hp2 : ValidPerm p2) (hsz12 : p1.size = p2.size) :
    transposeShape (transposeShape s p1) p2 = transposeShape s (composePerm p1 p2) := by
  unfold transposeShape composePerm
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    have hk : k < p2.size := by simpa using hk1
    have hp2k : p2[k] < p1.size := by rw [hsz12]; exact hp2.1 k hk
    simp only [List.getElem_map, Array.getElem_toList, Array.toList_map]
    rw [list_getD_eq _ _ _ (by simp; omega)]
    rw [arr_getD_eq _ _ _ hp2k]
    simp

private theorem transposeShape_pos (s : List Nat) (p : Array Nat)
    (hp : ValidPerm p) (hsz : p.size = s.length) (hpos : ∀ d ∈ s, d > 0) :
    ∀ d ∈ transposeShape s p, d > 0 := by
  intro d hd
  unfold transposeShape at hd
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hd
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
  have hk' : k < p.size := by simpa using hk
  have hlt : p[k] < s.length := by rw [← hsz]; exact hp.1 k hk'
  have hEq : s.getD p.toList[k] 0 = s[p[k]] := by
    simpa using list_getD_eq s p[k] 0 hlt
  rw [hEq]
  exact hpos _ (List.getElem_mem hlt)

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
    have hpos1 : ∀ d ∈ transposeShape t.shape p1, d > 0 := transposeShape_pos t.shape p1 hp1 hp1Len hpos
    have hall1 : (transposeShape t.shape p1).all (· > 0) = true := (list_all_pos_iff _).mpr hpos1
    have hlen1 : (transposeShape t.shape p1).length = p2.size := by simp [transposeShape, hsz]
    have hn1 : 0 < shapeProd (transposeShape t.shape p1) := shapeProd_pos _ hpos1
    have hv2 : isValidPerm p2 = true := (isValidPerm_iff p2).mpr hp2
    have hcompValid : ValidPerm (composePerm p1 p2) := validPerm_composePerm p1 p2 hp1 hp2 hsz
    have hvC : isValidPerm (composePerm p1 p2) = true := (isValidPerm_iff _).mpr hcompValid
    have hcompLen : (composePerm p1 p2).size = t.shape.length := by simp [composePerm, ← hsz, hp1Len]
    unfold evalTranspose
    simp only [hv2, hlen1, beq_self_eq_true, hall1, Bool.and_self, ↓reduceIte, hn1, ↓reduceDIte,
               hvC, hcompLen, hallPos, hn]
    congr 1
    have hshEq : transposeShape (transposeShape t.shape p1) p2 =
        transposeShape t.shape (composePerm p1 p2) :=
      transposeShape_compose t.shape p1 p2 hp2 hsz
    apply tensorVal_ext hshEq
    intro i hi1 hi2
    dsimp only
    -- Show `inCoords1` is in-bounds for `transposeShape t.shape p1`, so `unflatten (flatIndex inCoords1) = inCoords1`!
    let outCoords1 := unflatten (transposeShape (transposeShape t.shape p1) p2) i
    let inCoords1 := (List.range (transposeShape t.shape p1).length).map fun b =>
      outCoords1.getD ((invPerm p2).getD b 0) 0
    have hin1Len : inCoords1.length = (transposeShape t.shape p1).length := by simp [inCoords1]
    have hin1Lt : ∀ b (hb : b < (transposeShape t.shape p1).length),
        inCoords1[b]'(by rw [hin1Len]; exact hb) < (transposeShape t.shape p1)[b] := by
      intro b hb
      have hb2 : b < p2.size := by omega
      simp only [inCoords1, List.getElem_map, List.getElem_range]
      have hinvLt : (invPerm p2)[b]'(by simp [invPerm, hb2]) < p2.size := (invPerm_right p2 hp2 b hb2).1
      have hinvGet : p2[(invPerm p2)[b]'(by simp [invPerm, hb2])]'hinvLt = b := (invPerm_right p2 hp2 b hb2).2
      rw [arr_getD_eq _ _ _ (by simp [invPerm, hb2])]
      have houtLen : outCoords1.length = p2.size := by simp [outCoords1, unflatten_length, transposeShape]
      rw [list_getD_eq _ _ _ (by omega)]
      have hltOut := unflatten_lt (transposeShape (transposeShape t.shape p1) p2)
        (transposeShape_pos _ p2 hp2 (by omega) hpos1) i hi1
        ((invPerm p2)[b]'(by simp [invPerm, hb2])) (by simp [transposeShape, hinvLt])
      have hdimEq : (transposeShape (transposeShape t.shape p1) p2)[(invPerm p2)[b]'(by simp [invPerm, hb2])]'(by simp [transposeShape, hinvLt]) =
          (transposeShape t.shape p1)[b] := by
        simp only [transposeShape, List.getElem_map, Array.getElem_toList]
        rw [hinvGet, list_getD_eq (List.map (fun a => t.shape.getD a 0) p1.toList) b 0 (by simpa [transposeShape] using hb)]
        simp
      simpa [outCoords1, hdimEq] using hltOut
    have hf1Lt : flatIndex (transposeShape t.shape p1) inCoords1 < shapeProd (transposeShape t.shape p1) :=
      flatIndex_lt _ inCoords1 hin1Len hin1Lt
    have hf1Lt' :
        flatIndex (transposeShape t.shape p1)
          ((List.range p2.size).map fun a =>
            (unflatten (transposeShape (transposeShape t.shape p1) p2) i).getD ((invPerm p2).getD a 0) 0) <
        shapeProd (transposeShape t.shape p1) := by
      simpa [inCoords1, outCoords1, hlen1] using hf1Lt
    rw [dite_eq_left_of_eq_true (eq_true hf1Lt')]
    have hunf1 :
        unflatten (transposeShape t.shape p1)
          (flatIndex (transposeShape t.shape p1)
            ((List.range p2.size).map fun a =>
              (unflatten (transposeShape (transposeShape t.shape p1) p2) i).getD ((invPerm p2).getD a 0) 0)) =
        inCoords1 := by
      have h0 := unflatten_flatIndex _ inCoords1 hpos1 hin1Len hin1Lt
      simpa [inCoords1, outCoords1, hlen1] using h0
    -- Now show the final coordinates into `t.shape` are identical on LHS and RHS!
    have hfinalCoords :
        ((List.range t.shape.length).map fun a =>
          (unflatten (transposeShape t.shape p1)
            (flatIndex (transposeShape t.shape p1)
              ((List.range p2.size).map fun a =>
                (unflatten (transposeShape (transposeShape t.shape p1) p2) i).getD ((invPerm p2).getD a 0) 0))).getD
            ((invPerm p1).getD a 0) 0) =
        ((List.range t.shape.length).map fun a =>
          (unflatten (transposeShape t.shape (composePerm p1 p2)) i).getD
            ((invPerm (composePerm p1 p2)).getD a 0) 0) := by
      rw [hunf1]
      apply List.ext_getElem
      · simp
      · intro a ha1 ha2
        have ha : a < t.shape.length := by simpa using ha1
        have ha1' : a < p1.size := by omega
        simp only [List.getElem_map, List.getElem_range]
        have hinv1Lt : (invPerm p1)[a]'(by simp [invPerm, ha1']) < p1.size := (invPerm_right p1 hp1 a ha1').1
        rw [arr_getD_eq _ _ _ (by simp [invPerm, ha1'])]
        have hinv1Lt' : (invPerm p1)[a]'(by simp [invPerm, ha1']) < inCoords1.length := by
          rw [hin1Len, hlen1, ← hsz]; exact hinv1Lt
        rw [list_getD_eq _ _ _ hinv1Lt']
        simp only [inCoords1, List.getElem_map, List.getElem_range]
        rw [invPerm_composePerm p1 p2 hp1 hp2 hsz]
        have hcompIdx : (composePerm (invPerm p2) (invPerm p1)).getD a 0 =
            (invPerm p2).getD ((invPerm p1)[a]'(by simp [invPerm, ha1'])) 0 := by
          rw [arr_getD_eq _ _ _ (by simp [composePerm, invPerm, ha1'])]
          simp [composePerm]
        rw [hcompIdx]
        simp only [outCoords1, hshEq]
    have hditeCongr : ∀ (c1 c2 : List Nat), c1 = c2 →
        (if hlt : flatIndex t.shape c1 < shapeProd t.shape then t.data ⟨flatIndex t.shape c1, hlt⟩ else t.data ⟨0, hn⟩) =
        (if hlt : flatIndex t.shape c2 < shapeProd t.shape then t.data ⟨flatIndex t.shape c2, hlt⟩ else t.data ⟨0, hn⟩) := by
      intro c1 c2 hc; subst hc; rfl
    exact hditeCongr _ _ hfinalCoords
  · cases ht1

/-- Exact identity `Reshape` equivalence over arbitrary scalar type `α`. -/
theorem evalReshape_id {α : Type} (t : TensorVal α) (hpos : ∀ d ∈ t.shape, d > 0) :
    evalReshape t.shape.toArray t = some t := by
  unfold evalReshape
  have hall : t.shape.toArray.all (· > 0) = true := by
    rw [Array.all_eq_true_iff_forall_mem]
    intro d hd
    have hdL : d ∈ t.shape := by simpa [Array.mem_def] using hd
    simpa using hpos d hdL
  simp only [List.toList_toArray, ↓reduceDIte, hall, ↓reduceIte]

/-- Exact composed `Reshape` equivalence: `evalReshape s2 (evalReshape s1 t) = evalReshape s2 t`. -/
theorem evalReshape_compose {α : Type} (s1 s2 : Array Nat) (t t1 : TensorVal α)
    (ht1 : evalReshape s1 t = some t1) :
    evalReshape s2 t1 = evalReshape s2 t := by
  unfold evalReshape at ht1 ⊢
  split at ht1
  · rename_i h1
    split at ht1
    · simp only [Option.some.injEq] at ht1
      subst ht1
      dsimp only
      by_cases h2 : shapeProd s2.toList = shapeProd s1.toList
      · have h2t : shapeProd s2.toList = shapeProd t.shape := h2.trans h1
        rw [dite_eq_left_of_eq_true (eq_true h2), dite_eq_left_of_eq_true (eq_true h2t)]
      · have h2t : shapeProd s2.toList ≠ shapeProd t.shape := fun hc => h2 (hc.trans h1.symm)
        rw [dite_eq_right_of_eq_false (eq_false h2), dite_eq_right_of_eq_false (eq_false h2t)]
    · cases ht1
  · cases ht1

/-- Exact full-span identity `Slice` equivalence over arbitrary scalar type `α`. -/
theorem evalSlice_id {α : Type} (t : TensorVal α) (hpos : ∀ d ∈ t.shape, d > 0) :
    evalSlice (Array.replicate t.shape.length 0) t.shape.toArray
      (Array.replicate t.shape.length 1) t = some t := by
  unfold evalSlice
  have hv : validSliceParams t.shape (Array.replicate t.shape.length 0) t.shape.toArray
      (Array.replicate t.shape.length 1) = true := by
    unfold validSliceParams
    simp only [Array.size_replicate, List.size_toArray, beq_self_eq_true, Bool.true_and,
               List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    intro i hi
    have hdi : t.shape.getD i 0 = t.shape[i] := list_getD_eq t.shape i 0 hi
    have hgt : t.shape[i] > 0 := hpos _ (List.getElem_mem hi)
    have hb : (Array.replicate t.shape.length 0).getD i 0 = 0 := by
      rw [arr_getD_eq _ _ _ (by simp [hi])]; simp
    have he : t.shape.toArray.getD i 0 = t.shape[i] := by
      rw [arr_getD_eq _ _ _ (by simp [hi])]; simp
    have hs : (Array.replicate t.shape.length 1).getD i 0 = 1 := by
      rw [arr_getD_eq _ _ _ (by simp [hi])]; simp
    rw [hb, he, hs, hdi]
    exact ⟨⟨by omega, hgt⟩, Nat.le_refl _⟩
  have hall : t.shape.all (· > 0) = true := (list_all_pos_iff t.shape).mpr hpos
  have hn : 0 < shapeProd t.shape := shapeProd_pos t.shape hpos
  simp only [hv, hall, Bool.and_self, ↓reduceIte, hn, ↓reduceDIte]
  congr 1
  have houtSh : sliceShape t.shape (Array.replicate t.shape.length 0) t.shape.toArray
      (Array.replicate t.shape.length 1) = t.shape := by
    unfold sliceShape sliceAxisDim
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      have hb : (Array.replicate t.shape.length 0).getD i 0 = 0 := by
        rw [arr_getD_eq _ _ _ (by simp [h2])]; simp
      have he : t.shape.toArray.getD i 0 = t.shape[i] := by
        rw [arr_getD_eq _ _ _ (by simp [h2])]; simp
      have hs : (Array.replicate t.shape.length 1).getD i 0 = 1 := by
        rw [arr_getD_eq _ _ _ (by simp [h2])]; simp
      have hgt : t.shape[i] > 0 := hpos _ (List.getElem_mem h2)
      simp only [List.getElem_map, List.getElem_range, hb, he, hs]
      have hcond : (1 == 0 || decide (t.shape[i] ≤ 0)) = false := by
        simp; omega
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      omega
  apply tensorVal_ext houtSh
  intro i h1 h2
  dsimp only
  have hcoords :
      ((List.range t.shape.length).map fun k =>
        (Array.replicate t.shape.length 0).getD k 0 +
        (unflatten (sliceShape t.shape (Array.replicate t.shape.length 0) t.shape.toArray
          (Array.replicate t.shape.length 1)) i).getD k 0 *
        (Array.replicate t.shape.length 1).getD k 0) =
      unflatten t.shape i := by
    rw [houtSh]
    apply List.ext_getElem
    · simp [unflatten_length]
    · intro k hk1 hk2
      have hk : k < t.shape.length := by simpa using hk1
      have hb : (Array.replicate t.shape.length 0).getD k 0 = 0 := by
        rw [arr_getD_eq _ _ _ (by simp [hk])]; simp
      have hs : (Array.replicate t.shape.length 1).getD k 0 = 1 := by
        rw [arr_getD_eq _ _ _ (by simp [hk])]; simp
      simp only [List.getElem_map, List.getElem_range, hb, hs, Nat.zero_add, Nat.mul_one]
      exact list_getD_eq _ _ _ (by rw [unflatten_length]; exact hk)
  rw [hcoords, flatIndex_unflatten t.shape hpos i h2]
  simp only [h2, ↓reduceDIte]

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
      subst h
      exact ⟨r, List.mem_cons_self .., hr⟩
    | none =>
      simp only [hr] at h
      obtain ⟨r', hmem, happ⟩ := ih h
      exact ⟨r', List.mem_cons_of_mem _ hmem, happ⟩

/-- Generic `applyRewrites` soundness combinator: if every rule in `rules` preserves
    `WellFormed` and `SemRefines sem`, then `applyRewrites fuel rules` preserves both
    `WellFormed` and `SemRefines sem` for any fuel bound `fuel`. -/
theorem evalGraph_applyRewrites {Op α : Type} (sem : OpSemantics Op α)
    (fuel : Nat) (rules : List (RewriteRule Op))
    (hrules : ∀ r ∈ rules, r.PreservesWF ∧ r.PreservesSem sem) :
    PreservesWF (applyRewrites fuel rules) ∧ PreservesSem sem (applyRewrites fuel rules) := by
  induction fuel with
  | zero =>
    constructor
    · intro g hwf; exact hwf
    · intro g _ env outs h; exact h
  | succ f ih =>
    constructor
    · intro g hwf
      unfold applyRewrites
      cases hstep : applyFirstRule rules g with
      | none => exact hwf
      | some g' =>
        obtain ⟨r, hmem, happ⟩ := applyFirstRule_mem hstep
        have hwf' := (hrules r hmem).1 g g' hwf happ
        exact ih.1 g' hwf'
    · intro g hwf env outs hout
      unfold applyRewrites
      cases hstep : applyFirstRule rules g with
      | none => exact hout
      | some g' =>
        obtain ⟨r, hmem, happ⟩ := applyFirstRule_mem hstep
        have hwf' := (hrules r hmem).1 g g' hwf happ
        have hout' := (hrules r hmem).2 g g' hwf happ env outs hout
        exact ih.2 g' hwf' env outs hout'

/-- The graph component of `applyRewritesCounted` is identical to `applyRewrites`. -/
theorem applyRewritesCounted_fst {Op : Type} (fuel : Nat) (rules : List (RewriteRule Op))
    (g : SSAGraph Op) :
    (applyRewritesCounted fuel rules g).1 = applyRewrites fuel rules g := by
  induction fuel generalizing g with
  | zero => rfl
  | succ f ih =>
    unfold applyRewritesCounted applyRewrites
    cases applyFirstRule rules g with
    | none => rfl
    | some g' => exact ih g'

/-- `runPasses` compositionality for `WellFormed` preservation. -/
theorem runPasses_preservesWF {Op : Type} (passes : List (SSAGraph Op → SSAGraph Op))
    (hpasses : ∀ p ∈ passes, PreservesWF p) :
    PreservesWF (runPasses passes) := by
  induction passes with
  | nil => intro g hwf; exact hwf
  | cons p ps ih =>
    intro g hwf
    unfold runPasses
    have hwf1 := hpasses p (List.mem_cons_self ..) g hwf
    exact ih (fun q hq => hpasses q (List.mem_cons_of_mem _ hq)) (p g) hwf1

/-- `runPasses` compositionality for semantic preservation (`PreservesSem`). -/
theorem runPasses_preservesSem {Op α : Type} (sem : OpSemantics Op α)
    (passes : List (SSAGraph Op → SSAGraph Op))
    (hpasses : ∀ p ∈ passes, PreservesWF p ∧ PreservesSem sem p) :
    PreservesSem sem (runPasses passes) := by
  induction passes with
  | nil => intro g _ env outs h; exact h
  | cons p ps ih =>
    intro g hwf env outs hout
    unfold runPasses
    have hp := hpasses p (List.mem_cons_self ..)
    have hwf1 := hp.1 g hwf
    have hout1 := hp.2 g hwf env outs hout
    exact ih (fun q hq => hpasses q (List.mem_cons_of_mem _ hq)) (p g) hwf1 env outs hout1

-- 23.5 Functional Equivalence of `DCE` (`wellFormed_dce`, `evalGraph_dce`)

theorem lookupAll_congr {α : Type} {env1 env2 : Env α} {ids : List ValueId}
    (h : ∀ v ∈ ids, env2 v = env1 v) :
    lookupAll env2 ids = lookupAll env1 ids := by
  induction ids with
  | nil => rfl
  | cons v vs ih =>
    simp only [lookupAll]
    rw [h v (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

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
      simp only [bindOutputs]
      rw [ih (Env.set env o.1 t) ts' (fun x hx => hnot x (List.mem_cons_of_mem _ hx))]
      have hne : (v == o.1) = false := by
        cases hc : (v == o.1) with
        | false => rfl
        | true => exact absurd (beq_iff_eq.mp hc).symm (hnot o (List.mem_cons_self ..))
      simp [Env.set, hne]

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
      simp only [bindOutputs]
      apply ih
      simp only [Env.set]
      split
      · rfl
      · exact hagree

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
    subst heval
    exact ⟨env2, rfl, hagree⟩
  | cons nd rest ih =>
    simp only [evalNodes] at heval
    cases hnd : evalNode sem env1 nd with
    | none => simp [hnd] at heval
    | some env1' =>
      simp only [hnd] at heval
      unfold dceNodes
      dsimp only
      split
      · -- Node `nd` is KEPT
        rename_i hlive
        have hagreeIn : ∀ v ∈ nd.inputs.toList, env2 v = env1 v := by
          intro v hv
          apply hagree
          simp only [dceNodes, hlive, ↓reduceIte, List.mem_append]
          exact Or.inl hv
        have hagreeAfter : ∀ v ∈ (dceNodes rest needed).2, env2 v = env1 v := by
          intro v hv
          apply hagree
          simp only [dceNodes, hlive, ↓reduceIte, List.mem_append]
          exact Or.inr hv
        -- Evaluate `nd` under `env2`
        unfold evalNode at hnd
        cases hlu : lookupAll env1 nd.inputs.toList with
        | none => simp [hlu] at hnd
        | some inVals =>
          simp only [hlu] at hnd
          cases hop : sem.evalOp nd.op inVals (nd.outputs.toList.map Prod.snd) with
          | none => simp [hop] at hnd
          | some outVals =>
            simp only [hop] at hnd
            split at hnd
            · rename_i hsm
              simp only [Option.some.injEq] at hnd
              subst hnd
              have hnd2 : evalNode sem env2 nd = some (bindOutputs env2 nd.outputs.toList outVals) := by
                unfold evalNode
                rw [lookupAll_congr hagreeIn, hlu]
                dsimp only
                rw [hop]
                dsimp only
                rw [hsm]
                rfl
              simp only [evalNodes, hnd2]
              exact ih (bindOutputs env1 nd.outputs.toList outVals)
                (bindOutputs env2 nd.outputs.toList outVals)
                (fun v hv => bindOutputs_agree env1 env2 nd.outputs.toList outVals v (hagreeAfter v hv))
                heval
            · cases hnd
      · -- Node `nd` is DROPPED (none of its outputs is in `(dceNodes rest needed).2`)
        rename_i hdead
        have hagreeAfter : ∀ v ∈ (dceNodes rest needed).2, env2 v = env1 v := by
          intro v hv
          apply hagree
          simp only [dceNodes, hdead, Bool.false_eq_true, ↓reduceIte]
          exact hv
        unfold evalNode at hnd
        cases hlu : lookupAll env1 nd.inputs.toList with
        | none => simp [hlu] at hnd
        | some inVals =>
          simp only [hlu] at hnd
          cases hop : sem.evalOp nd.op inVals (nd.outputs.toList.map Prod.snd) with
          | none => simp [hop] at hnd
          | some outVals =>
            simp only [hop] at hnd
            split at hnd
            · simp only [Option.some.injEq] at hnd
              subst hnd
              apply ih (bindOutputs env1 nd.outputs.toList outVals) env2 _ heval
              intro v hv
              have hnot : ∀ o ∈ nd.outputs.toList, o.1 ≠ v := by
                intro o ho heq
                subst heq
                have hany : nd.outputs.toList.any (fun o => (dceNodes rest needed).2.elem o.1) = true :=
                  List.any_eq_true.mpr ⟨o, ho, List.elem_eq_true_of_mem hv⟩
                exact hdead hany
              rw [bindOutputs_not_mem env1 nd.outputs.toList outVals v hnot]
              exact hagreeAfter v hv
            · cases hnd

private theorem dceNodes_sublist {Op : Type} (nodes : List (IRNode Op)) (needed : List ValueId) :
    (dceNodes nodes needed).1.Sublist nodes := by
  induction nodes with
  | nil => simp [dceNodes]
  | cons nd rest ih =>
    unfold dceNodes
    dsimp only
    split
    · exact List.Sublist.cons_cons nd ih
    · exact List.Sublist.cons nd ih

private theorem dceNodes_needed_sub {Op : Type} (nodes : List (IRNode Op)) (needed : List ValueId) :
    ∀ v ∈ needed, v ∈ (dceNodes nodes needed).2 := by
  induction nodes with
  | nil => intro v hv; exact hv
  | cons nd rest ih =>
    intro v hv
    unfold dceNodes
    dsimp only
    split
    · exact List.mem_append_right _ (ih v hv)
    · exact ih v hv

private theorem dceNodes_kept_inputs_in_needed {Op : Type} (nodes : List (IRNode Op)) (needed : List ValueId) :
    ∀ nd ∈ (dceNodes nodes needed).1, ∀ v ∈ nd.inputs.toList, v ∈ (dceNodes nodes needed).2 := by
  induction nodes with
  | nil => intro nd hnd; simp [dceNodes] at hnd
  | cons a rest ih =>
    intro nd hnd v hv
    unfold dceNodes at hnd ⊢
    dsimp only at hnd ⊢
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
    exact ⟨hroot, fun i hi => by simp at hi⟩
  | cons nd rest ih =>
    have hdefRest : ∀ i (hi : i < rest.length), ∀ v ∈ rest[i].inputs.toList,
        v ∈ (avail ++ nd.outputIds) ++ (rest.take i).flatMap IRNode.outputIds := by
      intro i hi v hv
      have h := hdef (i + 1) (by simp; omega) v (by simpa using hv)
      simpa [List.take_succ_cons, List.flatMap_cons, List.append_assoc] using h
    have hrootRest : ∀ v ∈ needed, v ∈ (avail ++ nd.outputIds) ++ rest.flatMap IRNode.outputIds := by
      intro v hv
      simpa [List.flatMap_cons, List.append_assoc] using hroot v hv
    obtain ⟨hNeedR, hDefR⟩ := ih (avail ++ nd.outputIds) hdefRest hrootRest
    have hndIn : ∀ v ∈ nd.inputs.toList, v ∈ avail := by
      intro v hv
      have h := hdef 0 (by simp) v (by simpa using hv)
      simpa using h
    unfold dceNodes
    dsimp only
    split
    · -- Node `nd` is kept
      refine ⟨?_, ?_⟩
      · intro v hv
        simp only [List.flatMap_cons, ← List.append_assoc]
        rcases List.mem_append.mp hv with hvIn | hvAfter
        · exact List.mem_append_left _ (List.mem_append_left _ (hndIn v hvIn))
        · exact hNeedR v hvAfter
      · intro i hi v hv
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero] at hv
          simpa using hndIn v hv
        | succ i' =>
          simp only [List.getElem_cons_succ] at hv
          have hi' : i' < (dceNodes rest needed).1.length := by simpa using hi
          have h := hDefR i' hi' v hv
          simpa [List.take_succ_cons, List.flatMap_cons, List.append_assoc] using h
    · -- Node `nd` is dropped: none of `nd.outputIds` is in `(dceNodes rest needed).2`
      rename_i hdead
      have hnotOut : ∀ v ∈ (dceNodes rest needed).2, v ∉ nd.outputIds := by
        intro v hv hvOut
        unfold IRNode.outputIds at hvOut
        obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hvOut
        have hany : nd.outputs.toList.any (fun o => (dceNodes rest needed).2.elem o.1) = true :=
          List.any_eq_true.mpr ⟨o, ho, List.elem_eq_true_of_mem hv⟩
        exact hdead hany
      refine ⟨?_, ?_⟩
      · intro v hv
        have h := hNeedR v hv
        simp only [List.mem_append] at h ⊢
        rcases h with (hAv | hNd) | hRest
        · exact Or.inl hAv
        · exact absurd hNd (hnotOut v hv)
        · exact Or.inr hRest
      · intro i hi v hv
        have h := hDefR i hi v hv
        have hvNeed : v ∈ (dceNodes rest needed).2 :=
          dceNodes_kept_inputs_in_needed rest needed _ (List.getElem_mem hi) v hv
        simp only [List.mem_append] at h ⊢
        rcases h with (hAv | hNd) | hRest
        · exact Or.inl hAv
        · exact absurd hNd (hnotOut v hvNeed)
        · exact Or.inr hRest

theorem sublist_flatMap {α β : Type} (f : α → List β) {l1 l2 : List α}
    (h : l1.Sublist l2) : (l1.flatMap f).Sublist (l2.flatMap f) := by
  induction h with
  | slnil => exact List.Sublist.slnil
  | cons a _ ih =>
    simp only [List.flatMap_cons]
    exact List.Sublist.trans ih (List.sublist_append_right _ _)
  | cons_cons a _ ih =>
    simp only [List.flatMap_cons]
    exact List.Sublist.append (List.Sublist.refl _) ih

/-- `DCE` preserves `WellFormed` for every `SSAGraph Op`. -/
theorem wellFormed_dce {Op : Type} : PreservesWF (dce (Op := Op)) := by
  intro g hwf
  have hcov := dceNodes_covers_needed g.nodes.toList g.outputs.toList g.inputIds
    (fun i hi v hv => hwf.defBeforeUse i (by simpa using hi) v (by simpa using hv))
    (fun v hv => hwf.outputsValid v hv)
  have hsubNodes : (dceNodes g.nodes.toList g.outputs.toList).1.Sublist g.nodes.toList :=
    dceNodes_sublist g.nodes.toList g.outputs.toList
  constructor
  · exact hwf.inputsDense
  · exact hwf.inputsPositive
  · -- uniqueIds: sublist of `g.allDefinedIds`
    unfold SSAGraph.allDefinedIds SSAGraph.inputIds dce
    have hsubAll :
        (g.inputIds ++ (dceNodes g.nodes.toList g.outputs.toList).1.flatMap IRNode.outputIds).Sublist
        g.allDefinedIds :=
      List.Sublist.append (List.Sublist.refl _) (sublist_flatMap IRNode.outputIds hsubNodes)
    simpa [SSAGraph.inputIds] using List.Nodup.sublist hsubAll hwf.uniqueIds
  · -- defBeforeUse
    intro i hi v hv
    unfold SSAGraph.allDefinedIdsBefore dce at hi hv ⊢
    unfold SSAGraph.inputIds
    simp only [List.size_toArray] at hi
    simpa [SSAGraph.inputIds] using hcov.2 i hi v (by simpa using hv)
  · -- nodeOutputsPositive
    intro i hi o ho d hd
    have hmem : (dce g).nodes[i] ∈ g.nodes.toList :=
      hsubNodes.subset (by simp [dce])
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem
    have hj' : j < g.nodes.size := by simpa using hj
    have ho' : o ∈ g.nodes[j].outputs.toList := by
      have : g.nodes[j] = (dce g).nodes[i] := by simpa using hjeq
      rw [this]; exact ho
    exact hwf.nodeOutputsPositive j hj' o ho' d hd
  · -- outputsValid
    intro v hv
    unfold SSAGraph.allDefinedIds SSAGraph.inputIds dce
    simpa [SSAGraph.inputIds] using hcov.1 v (dceNodes_needed_sub g.nodes.toList g.outputs.toList v hv)

/-- Forward semantic refinement (`SemRefines`) of `DCE`: for every `WellFormed` graph `g` and every
    input environment `env`, if `evalGraphOutputs sem g env = some outs`, then
    `evalGraphOutputs sem (dce g) env = some outs`. -/
theorem evalGraph_dce {Op α : Type} (sem : OpSemantics Op α) :
    PreservesSem sem (dce (Op := Op)) := by
  intro g _ env outs hout
  unfold evalGraphOutputs evalGraph at hout ⊢
  dsimp only [dce]
  by_cases hInMatch : inputShapesMatch env g.inputs.toList = true
  · simp only [hInMatch, ↓reduceIte] at hout ⊢
    cases hev : evalNodes sem env g.nodes.toList with
    | none => simp [hev] at hout
    | some final1 =>
      simp only [hev] at hout
      obtain ⟨final2, hev2, hagree⟩ := evalNodes_dceNodes sem g.nodes.toList g.outputs.toList env env final1
        (fun _ _ => rfl) hev
      simp only [hev2]
      rw [lookupAll_congr hagree]
      exact hout
  · simp [hInMatch] at hout

end Vane.Proofs
