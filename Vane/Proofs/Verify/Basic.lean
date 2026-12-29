module

public import Vane.Verify
import all Vane.Verify
import Vane.Proofs.Alloc
import Vane.Proofs.WordLayout
public import Vane.Reach

public section

namespace Vane.Proofs

open Vane.Binary
open Vane.TaskStream
open Vane.Register
open Vane.Reach
open Vane.Verify

-- ============================================================================
-- 19. Whole-Program S1–S5 Hazard Verifier Soundness (Vane.Verify + Vane.Reach)
-- ============================================================================

theorem not_lt_of_sub_eq_zero {a b : Nat} (h : 0 = b - a) : ¬ a < b :=
  Nat.not_lt.mpr (Nat.sub_eq_zero_iff_le.mp h.symm)

theorem lt_of_sub_eq_succ {a b r : Nat} (h : r + 1 = b - a) : a < b :=
  Nat.lt_of_not_le fun hle => Nat.succ_ne_zero r (h.trans (Nat.sub_eq_zero_of_le hle))

theorem sub_succ_eq {a b r : Nat} (h : r + 1 = b - a) : r = b - (a + 1) := by
  rw [Nat.sub_add_eq, ← h]; rfl

theorem succ_le_of_le_ne {a b : Nat} (hle : a ≤ b) (hne : b ≠ a) : a + 1 ≤ b :=
  Nat.lt_of_le_of_ne hle hne.symm

private theorem step_fwd_cond {b : Bool} {j i n : Nat}
    (h : (if !(decide (j < i) && decide (i < n)) = true then false else b) = true) :
    j < i ∧ i < n := by
  cases hc : (decide (j < i) && decide (i < n))
  · rw [hc] at h; cases h
  · simpa only [Bool.and_eq_true, decide_eq_true_eq] using hc

private theorem and_decide_lt_false {a b n : Nat} (h : ¬ (a < b ∧ b < n)) :
    (decide (a < b) && decide (b < n)) = false := by
  rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
  by_cases h1 : a < b
  · exact Or.inr fun h2 => h ⟨h1, h2⟩
  · exact Or.inl h1

private theorem or_eq_true_of_or {a b : Bool} (h : a = true ∨ b = true) : (a || b) = true := by
  rcases h with h | h <;> simp only [h, Bool.true_or, Bool.or_true]

theorem array_mem_toList_getElem! {α : Type} [Inhabited α] {arr : Array α} {x : α}
    (h : x ∈ arr.toList) : ∃ i < arr.size, arr[i]! = x := by
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp h
  have hi' : i < arr.size := Array.length_toList ▸ hi
  exact ⟨i, hi', (getElem!_pos arr i hi').trans (Array.getElem_toList (h := hi) ▸ heq)⟩

private theorem array_push_getElem!_lt {α : Type} [Inhabited α] (arr : Array α) (v : α)
    {n j : Nat} (hsz : arr.size = n) (hj : j < n + 1) :
    (arr.push v)[j]! = if j < n then arr[j]! else v := by
  rw [getElem!_pos (arr.push v) j (by rw [Array.size_push, hsz]; exact hj)]
  by_cases hjn : j < n
  · simp only [hjn, ↓reduceIte]
    have h2 : j < arr.size := hsz ▸ hjn
    rw [Array.getElem_push_lt h2, ← getElem!_pos arr j h2]
  · simp only [hjn, ↓reduceIte]
    have hjEq : j = n := Nat.le_antisymm (Nat.le_of_lt_succ hj) (Nat.le_of_not_lt hjn); subst hjEq
    simp only [Array.getElem_push, hsz, Nat.lt_irrefl, ↓reduceDIte]

private theorem ofFn_getElem! {α : Type} [Inhabited α] {n i : Nat} (f : Fin n → α) (hi : i < n) :
    (Array.ofFn f)[i]! = f ⟨i, hi⟩ := by
  rw [getElem!_pos _ i (by rw [Array.size_ofFn]; exact hi), Array.getElem_ofFn]

private theorem ite_prop_of_bool {c : Bool} {P : Prop} [Decidable P] {T E : Prop}
    (hiff : c = true ↔ P) (ht : c = true → T) (hf : c = false → E) :
    if P then T else E := by
  cases hc : c with
  | true => simp only [hiff.mp hc, ↓reduceIte]; exact ht hc
  | false =>
    have hnp : ¬ P := fun hp => Bool.false_ne_true (hc.symm.trans (hiff.mpr hp))
    simp only [hnp, ↓reduceIte]; exact hf hc

/-- `vIntervalsOverlap` is symmetric. -/
theorem vIntervalsOverlap_symm (lo1 hi1 lo2 hi2 : Nat) :
    vIntervalsOverlap lo1 hi1 lo2 hi2 = vIntervalsOverlap lo2 hi2 lo1 hi1 :=
  Bool.and_comm _ _

/-- `vIntervalsOverlap` is irreflexive on empty intervals (`hi ≤ lo`). -/
theorem vIntervalsOverlap_irrefl_empty (lo hi : Nat) (hempty : hi ≤ lo) :
    vIntervalsOverlap lo hi lo hi = false := by
  unfold vIntervalsOverlap; rw [decide_eq_false (Nat.not_lt.mpr hempty)]; rfl

/-- Whenever two half-open intervals `[lo1, hi1)` and `[lo2, hi2)` share any byte address `a`,
    `vIntervalsOverlap lo1 hi1 lo2 hi2 = true` unconditionally. -/
theorem vIntervalsOverlap_of_witness (lo1 hi1 lo2 hi2 : Nat)
    (hw : ∃ a, lo1 ≤ a ∧ a < hi1 ∧ lo2 ≤ a ∧ a < hi2) :
    vIntervalsOverlap lo1 hi1 lo2 hi2 = true := by
  rcases hw with ⟨a, h1, h2, h3, h4⟩
  unfold vIntervalsOverlap; simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨Nat.lt_of_le_of_lt h1 h4, Nat.lt_of_le_of_lt h3 h2⟩

/-- Exact witness characterization for non-empty intervals: `vIntervalsOverlap lo1 hi1 lo2 hi2 = true`
    iff there exists a byte address `a` belonging to both `[lo1, hi1)` and `[lo2, hi2)`. -/
theorem vIntervalsOverlap_iff_witness (lo1 hi1 lo2 hi2 : Nat)
    (hne1 : lo1 < hi1) (hne2 : lo2 < hi2) :
    vIntervalsOverlap lo1 hi1 lo2 hi2 = true ↔
      ∃ a, lo1 ≤ a ∧ a < hi1 ∧ lo2 ≤ a ∧ a < hi2 := by
  constructor
  · intro h; unfold vIntervalsOverlap at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨max lo1 lo2, Nat.le_max_left _ _, Nat.max_lt.mpr ⟨hne1, h.2⟩,
      Nat.le_max_right _ _, Nat.max_lt.mpr ⟨h.1, hne2⟩⟩
  · exact vIntervalsOverlap_of_witness lo1 hi1 lo2 hi2

/-- Contrapositive soundness: if `vIntervalsOverlap` returns `false`, no byte address `a`
    lies inside both `[lo1, hi1)` and `[lo2, hi2)`. -/
theorem no_shared_byte_of_not_vIntervalsOverlap (lo1 hi1 lo2 hi2 : Nat)
    (h : vIntervalsOverlap lo1 hi1 lo2 hi2 = false) :
    ∀ a, ¬ (lo1 ≤ a ∧ a < hi1 ∧ lo2 ≤ a ∧ a < hi2) := fun a ha => by
  have ht := vIntervalsOverlap_of_witness lo1 hi1 lo2 hi2 ⟨a, ha⟩; rw [h] at ht; cases ht

/-- Every direct whole-task happens-before edge `stepHB fps j i` is strictly forward (`j < i`). -/
theorem stepHB_fwd (fps : Array VerifiedTaskFootprint) (j i : Nat)
    (h : stepHB fps j i = true) : j < i :=
  (step_fwd_cond h).1

/-- Every direct L2 happens-before edge `stepHBL fps j i` is strictly forward (`j < i`). -/
theorem stepHBL_fwd (fps : Array VerifiedTaskFootprint) (j i : Nat)
    (h : stepHBL fps j i = true) : j < i :=
  (step_fwd_cond h).1

/-- Every direct whole-task HB edge implies an L2 HBL edge. -/
theorem stepHB_imp_stepHBL (fps : Array VerifiedTaskFootprint) (j i : Nat)
    (h : stepHB fps j i = true) : stepHBL fps j i = true := by
  have hlt := step_fwd_cond h; unfold stepHBL
  simp only [decide_eq_true hlt.1, decide_eq_true hlt.2, Bool.and_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, h, Bool.true_or]

/-- Formal whole-task happens-before relation on task indices: transitive closure of `stepHB`. -/
@[expose] def HappensBefore (fps : Array VerifiedTaskFootprint) (k i : Nat) : Prop :=
  Relation.TransGen (fun a b => stepHB fps a b = true) k i

/-- Formal L2-level happens-before relation on task indices: transitive closure of `stepHBL`. -/
@[expose] def HappensBeforeL2 (fps : Array VerifiedTaskFootprint) (k i : Nat) : Prop :=
  Relation.TransGen (fun a b => stepHBL fps a b = true) k i

/-- Reflexive-transitive whole-task happens-before (`k = i ∨ HappensBefore fps k i`). -/
@[expose] def HappensBeforeEq (fps : Array VerifiedTaskFootprint) (k i : Nat) : Prop :=
  k = i ∨ HappensBefore fps k i

/-- Reflexive-transitive L2-level happens-before (`k = i ∨ HappensBeforeL2 fps k i`). -/
@[expose] def HappensBeforeL2Eq (fps : Array VerifiedTaskFootprint) (k i : Nat) : Prop :=
  k = i ∨ HappensBeforeL2 fps k i

/-- `HappensBefore` strictly respects program order (`k < i`). -/
theorem happensBefore_lt (fps : Array VerifiedTaskFootprint) {k i : Nat}
    (h : HappensBefore fps k i) : k < i :=
  transGen_lt_of_fwd (stepHB_fwd fps) h

/-- `HappensBefore` is irreflexive. -/
theorem happensBefore_irrefl (fps : Array VerifiedTaskFootprint) (i : Nat) :
    ¬ HappensBefore fps i i := fun h => Nat.lt_irrefl i (happensBefore_lt fps h)

/-- `HappensBefore` is asymmetric. -/
theorem happensBefore_asymm (fps : Array VerifiedTaskFootprint) {a b : Nat}
    (hab : HappensBefore fps a b) : ¬ HappensBefore fps b a := fun hba =>
  Nat.lt_asymm (happensBefore_lt fps hab) (happensBefore_lt fps hba)

/-- `HappensBefore` is transitive. -/
theorem happensBefore_trans (fps : Array VerifiedTaskFootprint) {a b c : Nat}
    (hab : HappensBefore fps a b) (hbc : HappensBefore fps b c) :
    HappensBefore fps a c :=
  Relation.TransGen.trans hab hbc

/-- Whole-task `HappensBefore` implies L2-level `HappensBeforeL2`. -/
theorem happensBefore_imp_l2 (fps : Array VerifiedTaskFootprint) {k i : Nat}
    (h : HappensBefore fps k i) : HappensBeforeL2 fps k i := by
  induction h with
  | single hstep => exact Relation.TransGen.single (stepHB_imp_stepHBL fps _ _ hstep)
  | tail _ hstep ih => exact Relation.TransGen.tail ih (stepHB_imp_stepHBL fps _ _ hstep)

private theorem vLatestEngArraysAux_spec
    (fps : Array VerifiedTaskFootprint) (n : Nat) :
    ∀ rem i lastNe lastPe neArr peArr,
      rem = n - i → i ≤ n → neArr.size = i → peArr.size = i →
      lastNe = vLatestEngBefore fps .ne i → lastPe = vLatestEngBefore fps .pe i →
      (∀ j < i, neArr[j]! = vLatestEngBefore fps .ne j) →
      (∀ j < i, peArr[j]! = vLatestEngBefore fps .pe j) →
      let res := vLatestEngArraysAux fps n i lastNe lastPe neArr peArr
      res.1.size = n ∧ res.2.size = n ∧
      (∀ j < n, res.1[j]! = vLatestEngBefore fps .ne j) ∧
      (∀ j < n, res.2[j]! = vLatestEngBefore fps .pe j) := by
  intro rem; induction rem with
  | zero =>
    intro i lastNe lastPe neArr peArr hrem hiLe hneSz hpeSz _ _ hnePre hpePre
    have hiEq : i = n := Nat.le_antisymm hiLe (Nat.sub_eq_zero_iff_le.mp hrem.symm); subst hiEq
    unfold vLatestEngArraysAux; simp only [Nat.lt_irrefl, ↓reduceDIte]
    exact ⟨hneSz, hpeSz, hnePre, hpePre⟩
  | succ r ih =>
    intro i lastNe lastPe neArr peArr hrem _ hneSz hpeSz hlastNe hlastPe hnePre hpePre
    have hlt : i < n := lt_of_sub_eq_succ hrem
    unfold vLatestEngArraysAux; simp only [hlt, ↓reduceDIte]
    have hpush : ∀ {eng : Engine} {arr : Array (Option Nat)} {last : Option Nat},
        arr.size = i → last = vLatestEngBefore fps eng i →
        (∀ j < i, arr[j]! = vLatestEngBefore fps eng j) →
        ∀ j < i + 1, (arr.push last)[j]! = vLatestEngBefore fps eng j := by
      intro eng arr last hsz hlast hpre j hj
      rw [array_push_getElem!_lt arr last hsz hj]
      by_cases hji : j < i
      · simp only [hji, ↓reduceIte]; exact hpre j hji
      · simp only [hji, ↓reduceIte]; rw [Nat.le_antisymm (Nat.le_of_lt_succ hj) (Nat.le_of_not_lt hji), hlast]
    have hnextEq :
        (match fps[i]? with
         | some fp => match fp.engine with | .ne => (some i, lastPe) | .pe => (lastNe, some i)
         | none => (lastNe, lastPe)) =
        (vLatestEngBefore fps .ne (i + 1), vLatestEngBefore fps .pe (i + 1)) := by
      unfold vLatestEngBefore
      cases hget : fps[i]? with
      | none => simp only [hlastNe, hlastPe]
      | some fp =>
        cases heng : fp.engine <;>
          simp only [heng, hlastNe, hlastPe,
            show (Engine.ne == Engine.ne) = true from rfl, show (Engine.ne == Engine.pe) = false from rfl,
            show (Engine.pe == Engine.pe) = true from rfl, show (Engine.pe == Engine.ne) = false from rfl,
            Bool.false_eq_true, ↓reduceIte]
    exact ih (i + 1) _ _ (neArr.push lastNe) (peArr.push lastPe)
      (sub_succ_eq hrem) hlt (by rw [Array.size_push, hneSz]) (by rw [Array.size_push, hpeSz])
      (congrArg Prod.fst hnextEq) (congrArg Prod.snd hnextEq)
      (hpush hneSz hlastNe hnePre) (hpush hpeSz hlastPe hpePre)

private theorem vLatestEngArrays_eq (fps : Array VerifiedTaskFootprint) :
    (vLatestEngArrays fps).1.size = fps.size ∧
    (vLatestEngArrays fps).2.size = fps.size ∧
    (∀ i < fps.size, (vLatestEngArrays fps).1[i]! = vLatestEngBefore fps .ne i) ∧
    (∀ i < fps.size, (vLatestEngArrays fps).2[i]! = vLatestEngBefore fps .pe i) :=
  vLatestEngArraysAux_spec fps fps.size fps.size 0 none none
    (Array.mkEmpty fps.size) (Array.mkEmpty fps.size)
    (Nat.sub_zero fps.size).symm (Nat.zero_le _) rfl rfl rfl rfl
    (fun _ hj => absurd hj (Nat.not_lt_zero _))
    (fun _ hj => absurd hj (Nat.not_lt_zero _))

/-- Soundness and completeness of the production HB reachability table in `buildHBReachTables`:
    for every `i < fps.size`, `reachB (buildHBReachTables fps).1 k i = true` iff `HappensBefore fps k i`. -/
theorem buildHBReachTables_hb_iff (fps : Array VerifiedTaskFootprint) (k i : Nat) (hi : i < fps.size) :
    reachB (buildHBReachTables fps).1 k i = true ↔ HappensBefore fps k i := by
  obtain ⟨_, _, _, hpeArr⟩ := vLatestEngArrays_eq fps
  unfold buildHBReachTables; dsimp only
  refine (Eq.to_iff (congrArg (fun s => reachB (reachTable s fps.size) k i = true) ?_)).trans
    (reachB_iff (stepHB fps) (stepHB_fwd fps) fps.size k i hi)
  funext a b; unfold stepHB
  by_cases hab : a < b ∧ b < fps.size
  · simp only [decide_eq_true hab.1, decide_eq_true hab.2, Bool.and_true, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    rw [ofFn_getElem! _ hab.2, ofFn_getElem! _ hab.1, hpeArr b hab.2]
  · simp only [and_decide_lt_false hab, Bool.not_false, Bool.false_eq_true, ↓reduceIte]

/-- Soundness and completeness of the production L2 HBL reachability table in `buildHBReachTables`:
    for every `i < fps.size`, `reachB (buildHBReachTables fps).2 k i = true` iff `HappensBeforeL2 fps k i`. -/
theorem buildHBReachTables_hbl_iff (fps : Array VerifiedTaskFootprint) (k i : Nat) (hi : i < fps.size) :
    reachB (buildHBReachTables fps).2 k i = true ↔ HappensBeforeL2 fps k i := by
  obtain ⟨_, _, _, hpeArr⟩ := vLatestEngArrays_eq fps
  unfold buildHBReachTables; dsimp only
  refine (Eq.to_iff (congrArg (fun s => reachB (reachTable s fps.size) k i = true) ?_)).trans
    (reachB_iff (stepHBL fps) (stepHBL_fwd fps) fps.size k i hi)
  funext a b; unfold stepHBL stepHB
  by_cases hab : a < b ∧ b < fps.size
  · simp only [decide_eq_true hab.1, decide_eq_true hab.2, Bool.and_true, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    rw [ofFn_getElem! _ hab.2, ofFn_getElem! _ hab.1, ofFn_getElem! _ hab.2, ofFn_getElem! _ hab.1,
      hpeArr b hab.2]
  · simp only [and_decide_lt_false hab, Bool.not_false, Bool.false_eq_true, ↓reduceIte]

theorem checkRange_ok {lo hi : Nat} {f : Nat → Except String Unit}
    (h : checkRange lo hi f = .ok ()) :
    ∀ i, lo ≤ i → i < hi → f i = .ok () := by
  intro i hlo hhi
  have haux : ∀ d lo, d = hi - lo → checkRange lo hi f = .ok () → lo ≤ i → i < hi → f i = .ok () := by
    intro d; induction d with
    | zero => intro lo hd _ h1 h2; exact absurd (Nat.lt_of_le_of_lt h1 h2) (not_lt_of_sub_eq_zero hd)
    | succ r ih =>
      intro lo hd hchk hlo' hhi'
      unfold checkRange at hchk; simp only [lt_of_sub_eq_succ hd, ↓reduceDIte] at hchk
      cases hflo : f lo with
      | error _ => rw [hflo] at hchk; cases hchk
      | ok u =>
        cases u; simp only [hflo] at hchk
        by_cases hEq : i = lo
        · subst hEq; exact hflo
        · exact ih (lo + 1) (sub_succ_eq hd) hchk (succ_le_of_le_ne hlo' hEq) hhi'
  exact haux (hi - lo) lo rfl h hlo hhi

theorem barResource_beq_eq {a b : BarResource} (h : (a == b) = true) : a = b := by
  cases a with
  | surface i1 s1 =>
    cases b with
    | surface i2 s2 =>
      change ((i1 == i2) && (s1 == s2)) = true at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, h.2]
    | scratch | kernel => cases h
  | scratch | kernel => cases b <;> first | rfl | cases h

theorem dramAccessPort_beq_eq {a b : DramAccessPort} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h
theorem dramAccessPort_beq_iff (a b : DramAccessPort) : (a == b) = true ↔ a = b :=
  ⟨dramAccessPort_beq_eq, fun h => h ▸ by cases a <;> rfl⟩

private theorem l2AccessRole_beq_eq {a b : L2AccessRole} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h
private theorem l2AccessRole_beq_iff (a b : L2AccessRole) : (a == b) = true ↔ a = b :=
  ⟨l2AccessRole_beq_eq, fun h => h ▸ by cases a <;> rfl⟩

private theorem engine_beq_eq {a b : Engine} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h
private theorem engine_beq_iff (a b : Engine) : (a == b) = true ↔ a = b :=
  ⟨engine_beq_eq, fun h => h ▸ by cases a <;> rfl⟩

private theorem barResource_beq_self (a : BarResource) : (a == a) = true := by
  cases a with
  | surface i s => change ((i == i) && (s == s)) = true; rw [beq_self_eq_true, beq_self_eq_true]; rfl
  | scratch | kernel => rfl

private theorem reachB_lt_size (tbl : Array (Array Bool)) (k p : Nat)
    (h : reachB tbl k p = true) : p < tbl.size := by
  unfold reachB at h
  cases hget : tbl[p]? with
  | none => rw [hget] at h; cases h
  | some _ =>
    cases Nat.lt_or_ge p tbl.size with
    | inl hlt => exact hlt
    | inr hge => rw [Array.getElem?_eq_none hge] at hget; cases hget

private theorem except_ite_not_err_ok {c1 c2 : Bool} {e : String} {k : Except String Unit}
    (h : (if c1 = true then if (!c2) = true then Except.error e else k else .ok ()) = .ok ())
    (h1 : c1 = true) : c2 = true := by
  rw [h1] at h; cases c2 with | true => rfl | false => cases h

private theorem except_ite_err_false {c : Bool} {e : String}
    (h : (if c = true then Except.error e else .ok ()) = .ok ()) : c = false := by
  cases c with | false => rfl | true => cases h

theorem verifyProgramHazards_phases {fps : Array VerifiedTaskFootprint}
    (hok : verifyProgramHazards fps = .ok ()) :
    verifyPairwiseHazards fps (buildHBReachTables fps).1 (buildHBReachTables fps).2
      (vLatestEngArrays fps).1 (vLatestEngArrays fps).2 = .ok () ∧
    verifyScratchReadIntegrity fps = .ok () ∧
    verifyIntraTaskScratch fps = .ok () := by
  unfold verifyProgramHazards at hok; dsimp only at hok
  obtain ⟨⟨⟩, _, hok⟩ := except_bind_ok hok
  obtain ⟨⟨⟩, h2, hok⟩ := except_bind_ok hok
  obtain ⟨⟨⟩, h3, hok⟩ := except_bind_ok hok
  obtain ⟨⟨⟩, h4, _⟩ := except_bind_ok hok
  exact ⟨h2, h3, h4⟩

/-- Intra-task BAR 3 scratch non-overlap soundness: whenever production `verifyProgramHazards`
    accepts a program `fps`, no two distinct BAR 3 scratch accesses in the same task (where at
    least one is a write) share any byte address `x`. -/
theorem verifyProgramHazards_intraTask_scratch_disjoint
    (fps : Array VerifiedTaskFootprint)
    (hok : verifyProgramHazards fps = .ok ())
    (i : Nat) (hi : i < fps.size)
    (idx1 idx2 : Nat) (h1 : idx1 < fps[i]!.dramAccesses.size)
    (h2 : idx2 < fps[i]!.dramAccesses.size) (hne : idx1 ≠ idx2) :
    let a := fps[i]!.dramAccesses[idx1]!
    let b := fps[i]!.dramAccesses[idx2]!
    a.resource = .scratch → b.resource = .scratch → (a.isWrite = true ∨ b.isWrite = true) →
    ∀ x, ¬ (a.lo ≤ x ∧ x < a.hi ∧ b.lo ≤ x ∧ x < b.hi) := by
  have h4 := (verifyProgramHazards_phases hok).2.2; unfold verifyIntraTaskScratch at h4
  intro a b haRes hbRes hwr x hx
  have checkPair : ∀ p q, p < q → q < fps[i]!.dramAccesses.size →
      let ap := fps[i]!.dramAccesses[p]!; let bq := fps[i]!.dramAccesses[q]!
      ap.resource = .scratch → bq.resource = .scratch → (ap.isWrite = true ∨ bq.isWrite = true) →
      vIntervalsOverlap ap.lo ap.hi bq.lo bq.hi = false := by
    intro p q hpq hq ap bq hpRes hqRes hpWr
    have hqOk := except_ite_err_false (checkRange_ok
      (checkRange_ok (checkRange_ok h4 i (Nat.zero_le i) hi) p (Nat.zero_le p) (Nat.lt_trans hpq hq)) q hpq hq)
    have hprB : (ap.resource == .scratch) = true := by rw [hpRes]; rfl
    have hqrB : (bq.resource == .scratch) = true := by rw [hqRes]; rfl
    simpa only [ap, bq, hprB, hqrB, or_eq_true_of_or hpWr, Bool.true_and] using hqOk
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact no_shared_byte_of_not_vIntervalsOverlap _ _ _ _ (checkPair idx1 idx2 hlt h2 haRes hbRes hwr) x hx
  · exact no_shared_byte_of_not_vIntervalsOverlap _ _ _ _
      (checkPair idx2 idx1 hgt h1 hbRes haRes hwr.symm) x ⟨hx.2.2.1, hx.2.2.2, hx.1, hx.2.1⟩

/-- Formal access-level NE `src1Dma` whole-task `0x4d00 depKind = 1, depDist = 0` barrier
    predicate (in terms of `HappensBeforeEq`). -/
@[expose] def NeSrc1Barrier (fps : Array VerifiedTaskFootprint) (k i : Nat) : Prop :=
  let ti := fps[i]!
  ti.engine = .ne ∧
  ti.sync.hasSrc1Dma = true ∧
  ti.sync.src1DepKind = 1 ∧
  ti.sync.src1DepDist = 0 ∧
  HappensBeforeEq fps k (i - 1)

/-- Formal access-level `src1Dma` `depKind` RAW barrier predicate for PE tasks
    (in terms of `HappensBeforeEq`). -/
@[expose] def DramRawBarrier (fps : Array VerifiedTaskFootprint) (k i : Nat) : Prop :=
  let ti := fps[i]!
  ti.engine ≠ .ne ∧
  ti.sync.hasSrc1Dma = true ∧
  (ti.sync.src1DepKind = 1 ∨ ti.sync.src1DepKind = 2) ∧
  ti.sync.src1DepDist = 0 ∧
  vSrc1DramReadsFromWrite fps[i - 1]! ti = true ∧
  HappensBeforeEq fps k (i - 1)

/-- Formal access-level PE `src2Dma` `depKind` barrier predicate (in terms of `HappensBeforeEq`). -/
@[expose] def Src2KindBarrier (fps : Array VerifiedTaskFootprint) (k i : Nat) : Prop :=
  let ti := fps[i]!
  fps[i - 1]!.engine = .pe ∧
  ti.sync.hasSrc2Dma = true ∧
  (ti.sync.src2DepKind = 1 ∨ ti.sync.src2DepKind = 2) ∧
  ti.sync.src2DepDist = 0 ∧
  HappensBeforeEq fps k (i - 1)

/-- Formal `0x4104` (`src1`) PE wait-bit-22 barrier predicate (in terms of `HappensBeforeEq`). -/
@[expose] def Src1WaitPe22Barrier (fps : Array VerifiedTaskFootprint) (k i : Nat) : Prop :=
  fps[i]!.sync.src1WaitPe22 = true ∧
  ∃ j, vLatestEngBefore fps .pe i = some j ∧ HappensBeforeEq fps k j

/-- Formal `0x4104` (`src1`) NE wait-bit-5 barrier predicate (in terms of `HappensBeforeEq`). -/
@[expose] def Src1WaitNe5Barrier (fps : Array VerifiedTaskFootprint) (k i : Nat) : Prop :=
  fps[i]!.sync.src1WaitNe5 = true ∧
  (fps[k]!.engine = .ne ∨ ∃ j < i, fps[j]!.engine = .ne ∧ HappensBeforeEq fps k j)

/-- Formal `0x4108` (`src2`) PE wait-bit-22 barrier predicate (in terms of `HappensBeforeEq`). -/
@[expose] def Src2WaitPe22Barrier (fps : Array VerifiedTaskFootprint) (k i : Nat) : Prop :=
  fps[i]!.sync.src2WaitPe22 = true ∧
  ∃ j, vLatestEngBefore fps .pe i = some j ∧ HappensBeforeEq fps k j

/-- Formal `0x4108` (`src2`) NE wait-bit-5 barrier predicate (in terms of `HappensBeforeEq`). -/
@[expose] def Src2WaitNe5Barrier (fps : Array VerifiedTaskFootprint) (k i : Nat) : Prop :=
  fps[i]!.sync.src2WaitNe5 = true ∧
  (fps[k]!.engine = .ne ∨ ∃ j < i, fps[j]!.engine = .ne ∧ HappensBeforeEq fps k j)

/-- Formal DRAM ordering relation established by the S5 hazard verifier for conflicting accesses
    `(a, b)` on tasks `(k, i)` (`k < i`). Every branch strictly orders `k` before `i` via
    whole-task `HappensBefore` or a hardware DMA/sync/extended-header barrier anchored in
    `HappensBeforeEq`. -/
@[expose] def DramOrdered (fps : Array VerifiedTaskFootprint) (k i : Nat)
    (a b : VerifiedDramAccess) : Prop :=
  let ti := fps[i]!
  if b.port = .kernel then
    a.isWrite = true ∧ ∃ p, ti.extProducerTask = some p ∧ HappensBeforeEq fps k p
  else if ti.engine = .ne ∧ b.port = .src1Dma then
    a.isWrite = true ∧ NeSrc1Barrier fps k i
  else if ti.engine = .pe ∧ b.port = .src2Dma then
    Src2KindBarrier fps k i ∨ Src2WaitPe22Barrier fps k i ∨ Src2WaitNe5Barrier fps k i
  else if ti.engine = .ne ∧ ti.sync.hasSrc1Dma = true ∧ b.port ≠ .resDma then
    NeSrc1Barrier fps k i
  else if a.isWrite = true ∧ b.isWrite = false then
    HappensBefore fps k i ∨ DramRawBarrier fps k i
  else
    HappensBefore fps k i

/-- Formal L2 ordering relation established by the S5 hazard verifier for conflicting L2 accesses
    `(a, b)` on tasks `(k, i)` (`k < i`). -/
@[expose] def L2Ordered (fps : Array VerifiedTaskFootprint) (k i : Nat)
    (a b : VerifiedL2Access) : Prop :=
  let ti := fps[i]!
  let resNeedsR : Prop := a.role = .resStage ∨ (a.role = .resL2 ∧ fps[k]!.isMultiBatch = true)
  let handoff3 : Prop :=
    a.isWrite = true ∧ a.role = .resL2 ∧ ¬ resNeedsR ∧
    b.role = .src1L2 ∧
    ti.sync.src1HandoffPe = true ∧
    ∃ j, vLatestEngBefore fps .pe i = some j ∧ HappensBeforeL2Eq fps k j
  if ti.engine = .pe ∧ (b.role = .src2Stage ∨ b.role = .src2L2) then
    Src2WaitPe22Barrier fps k i ∨ Src2WaitNe5Barrier fps k i ∨ Src2KindBarrier fps k i
  else if ti.engine = .ne ∧ ti.sync.hasSrc1Dma = true ∧
          b.role ≠ .resStage ∧ b.role ≠ .resL2 then
    if b.role = .src1Stage ∧ resNeedsR then
      (Src1WaitNe5Barrier fps k i ∨ Src1WaitPe22Barrier fps k i) ∧ NeSrc1Barrier fps k i
    else
      NeSrc1Barrier fps k i
  else if b.role = .src1Stage ∧ resNeedsR then
    Src1WaitNe5Barrier fps k i ∨ Src1WaitPe22Barrier fps k i
  else if resNeedsR then
    HappensBefore fps k i
  else
    HappensBeforeL2 fps k i ∨ handoff3

private theorem vLatestEngBefore_lt (fps : Array VerifiedTaskFootprint) (eng : Engine) :
    ∀ n j, vLatestEngBefore fps eng n = some j → j < n := by
  intro n; induction n with
  | zero => intro j h; cases h
  | succ m ih =>
    intro j h; unfold vLatestEngBefore at h
    cases hget : fps[m]? with
    | none => rw [hget] at h; exact Nat.lt_trans (ih j h) (Nat.lt_succ_self m)
    | some fp =>
      simp only [hget] at h
      by_cases he : (fp.engine == eng) = true
      · simp only [he, ↓reduceIte, Option.some.injEq] at h; rw [← h]; exact Nat.lt_succ_self m
      · simp only [he, Bool.false_eq_true, ↓reduceIte] at h; exact Nat.lt_trans (ih j h) (Nat.lt_succ_self m)

private theorem hbEq_of_bool (fps : Array VerifiedTaskFootprint) (k j : Nat) (hj : j < fps.size)
    (h : (k == j || reachB (buildHBReachTables fps).1 k j) = true) :
    HappensBeforeEq fps k j := by
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  exact h.imp id (buildHBReachTables_hb_iff fps k j hj).mp

private theorem hblEq_of_bool (fps : Array VerifiedTaskFootprint) (k j : Nat) (hj : j < fps.size)
    (h : (k == j || reachB (buildHBReachTables fps).2 k j) = true) :
    HappensBeforeL2Eq fps k j := by
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  exact h.imp id (buildHBReachTables_hbl_iff fps k j hj).mp

private theorem vWait22_match_sound (fps : Array VerifiedTaskFootprint) (k i : Nat) (hi : i < fps.size)
    (h : (match vLatestEngBefore fps .pe i with
          | some j => k == j || reachB (buildHBReachTables fps).1 k j
          | none => false) = true) :
    ∃ j, vLatestEngBefore fps .pe i = some j ∧ HappensBeforeEq fps k j := by
  cases hlat : vLatestEngBefore fps .pe i with
  | none => rw [hlat] at h; cases h
  | some j =>
    simp only [hlat] at h
    exact ⟨j, rfl, hbEq_of_bool fps k j (Nat.lt_trans (vLatestEngBefore_lt fps .pe i j hlat) hi) h⟩

private theorem vWait5_match_sound (fps : Array VerifiedTaskFootprint) (k i : Nat) (hi : i < fps.size)
    (h : (fps[k]!.engine == .ne ||
          anyLt (fun j => fps[j]!.engine == .ne && (k == j || reachB (buildHBReachTables fps).1 k j)) i) = true) :
    fps[k]!.engine = .ne ∨ ∃ j < i, fps[j]!.engine = .ne ∧ HappensBeforeEq fps k j := by
  simp only [Bool.or_eq_true] at h
  rcases h with heng | hany
  · exact Or.inl (engine_beq_eq heng)
  · obtain ⟨j, hjLt, hcond⟩ := (anyLt_iff _ _).mp hany
    simp only [Bool.and_eq_true] at hcond
    exact Or.inr ⟨j, hjLt, engine_beq_eq hcond.1, hbEq_of_bool fps k j (Nat.lt_trans hjLt hi) hcond.2⟩

private theorem vNeSrc1Barrier_sound (fps : Array VerifiedTaskFootprint) (k i : Nat) (hi : i < fps.size)
    (h : vNeSrc1Barrier fps (fun x y => x == y || reachB (buildHBReachTables fps).1 x y) k i = true) :
    NeSrc1Barrier fps k i := by
  unfold vNeSrc1Barrier at h; simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨heng, hhas⟩, hkind⟩, hdist⟩, hhb⟩
  exact ⟨engine_beq_eq heng, hhas, beq_iff_eq.mp hkind, beq_iff_eq.mp hdist,
    hbEq_of_bool fps k (i - 1) (Nat.lt_of_le_of_lt (Nat.sub_le i 1) hi) hhb⟩

private theorem vDramRawKind_sound (fps : Array VerifiedTaskFootprint) (k i : Nat) (hi : i < fps.size)
    (h : vDramRawKind fps (fun x y => x == y || reachB (buildHBReachTables fps).1 x y) k i = true) :
    DramRawBarrier fps k i := by
  unfold vDramRawKind at h; simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hnotNe, hhas⟩, hkind⟩, hdist⟩, hraw⟩, hhb⟩
  simp only [Bool.or_eq_true, beq_iff_eq, bne, Bool.not_eq_true'] at hnotNe hkind hdist
  have hNot : fps[i]!.engine ≠ .ne := fun he => by rw [he] at hnotNe; cases hnotNe
  exact ⟨hNot, hhas, hkind, hdist, hraw, hbEq_of_bool fps k (i - 1) (Nat.lt_of_le_of_lt (Nat.sub_le i 1) hi) hhb⟩

private theorem vSrc2Kind_sound (fps : Array VerifiedTaskFootprint) (k i : Nat) (hi : i < fps.size)
    (h : vSrc2Kind fps (fun x y => x == y || reachB (buildHBReachTables fps).1 x y) k i = true) :
    Src2KindBarrier fps k i := by
  unfold vSrc2Kind at h; simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨heng, hhas⟩, hkind⟩, hdist⟩, hhb⟩
  simp only [Bool.or_eq_true, beq_iff_eq] at hkind hdist
  exact ⟨engine_beq_eq heng, hhas, hkind, hdist,
    hbEq_of_bool fps k (i - 1) (Nat.lt_of_le_of_lt (Nat.sub_le i 1) hi) hhb⟩

private theorem vDramPairOrdered_sound (fps : Array VerifiedTaskFootprint)
    (k i : Nat) (hi : i < fps.size) (a b : VerifiedDramAccess)
    (h : vDramPairOrdered fps (buildHBReachTables fps).1 (vLatestEngBefore fps .pe i) k i a b = true) :
    DramOrdered fps k i a b := by
  unfold vDramPairOrdered at h; unfold DramOrdered; dsimp only at h ⊢
  refine ite_prop_of_bool (dramAccessPort_beq_iff b.port .kernel) (fun hc => ?_) (fun hc => ?_)
  · simp only [hc, ↓reduceIte, Bool.and_eq_true] at h; rcases h with ⟨haw, hmatch⟩
    cases hp : fps[i]!.extProducerTask with
    | none => rw [hp] at hmatch; cases hmatch
    | some p =>
      simp only [hp, Bool.or_eq_true, beq_iff_eq] at hmatch
      rcases hmatch with hkp | hhb
      · exact ⟨haw, p, rfl, Or.inl hkp⟩
      · have hsz : (buildHBReachTables fps).1.size = fps.size := by
          unfold buildHBReachTables reachTable; exact reachTableAux_size _ _ _
        exact ⟨haw, p, rfl, Or.inr ((buildHBReachTables_hb_iff fps k p
          (hsz ▸ reachB_lt_size (buildHBReachTables fps).1 k p hhb)).mp hhb)⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    have hne1Iff : (fps[i]!.engine == .ne && b.port == .src1Dma) = true ↔
        (fps[i]!.engine = .ne ∧ b.port = .src1Dma) := by
      simp only [Bool.and_eq_true, engine_beq_iff, dramAccessPort_beq_iff]
    refine ite_prop_of_bool hne1Iff (fun hc => ?_) (fun hc => ?_)
    · simp only [hc, ↓reduceIte, Bool.and_eq_true] at h
      exact ⟨h.1, vNeSrc1Barrier_sound fps k i hi h.2⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      have hpe2Iff : (fps[i]!.engine == .pe && b.port == .src2Dma) = true ↔
          (fps[i]!.engine = .pe ∧ b.port = .src2Dma) := by
        simp only [Bool.and_eq_true, engine_beq_iff, dramAccessPort_beq_iff]
      refine ite_prop_of_bool hpe2Iff (fun hc => ?_) (fun hc => ?_)
      · simp only [hc, ↓reduceIte, Bool.or_eq_true] at h
        rcases h with (hs2k | hw22) | hw5
        · exact Or.inl (vSrc2Kind_sound fps k i hi hs2k)
        · unfold vSrc2Wait22 at hw22; rw [Bool.and_eq_true] at hw22
          exact Or.inr (Or.inl ⟨hw22.1, vWait22_match_sound fps k i hi hw22.2⟩)
        · unfold vSrc2Wait5 at hw5; rw [Bool.and_eq_true] at hw5
          exact Or.inr (Or.inr ⟨hw5.1, vWait5_match_sound fps k i hi hw5.2⟩)
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
        have hneNonResIff :
            (fps[i]!.engine == .ne && fps[i]!.sync.hasSrc1Dma && b.port != .resDma) = true ↔
            (fps[i]!.engine = .ne ∧ fps[i]!.sync.hasSrc1Dma = true ∧ b.port ≠ .resDma) := by
          simp only [Bool.and_eq_true, engine_beq_iff, bne, Bool.not_eq_true', and_assoc]
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun h => by rw [h] at h3; cases h3⟩,
                 fun ⟨h1, h2, h3⟩ => ⟨h1, h2, Bool.eq_false_iff.mpr fun ht => h3 ((dramAccessPort_beq_iff _ _).mp ht)⟩⟩
        refine ite_prop_of_bool hneNonResIff (fun hc => ?_) (fun hc => ?_)
        · simp only [hc, ↓reduceIte] at h
          exact vNeSrc1Barrier_sound fps k i hi h
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
          have hrawIff : (a.isWrite && !b.isWrite) = true ↔ (a.isWrite = true ∧ b.isWrite = false) := by
            simp only [Bool.and_eq_true, Bool.not_eq_true']
          refine ite_prop_of_bool hrawIff (fun hc => ?_) (fun hc => ?_)
          · simp only [hc, ↓reduceIte, Bool.or_eq_true] at h
            exact h.imp (buildHBReachTables_hb_iff fps k i hi).mp (vDramRawKind_sound fps k i hi)
          · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
            exact (buildHBReachTables_hb_iff fps k i hi).mp h

private theorem vL2PairOrdered_sound (fps : Array VerifiedTaskFootprint)
    (k i : Nat) (hi : i < fps.size) (a b : VerifiedL2Access)
    (h : vL2PairOrdered fps (buildHBReachTables fps).1 (buildHBReachTables fps).2
          (vLatestEngBefore fps .ne i) (vLatestEngBefore fps .pe i) k i a b = true) :
    L2Ordered fps k i a b := by
  unfold vL2PairOrdered at h; unfold L2Ordered; dsimp only at h ⊢
  have hResNeedsR_iff :
      (a.role == .resStage || (a.role == .resL2 && fps[k]!.isMultiBatch)) = true ↔
      (a.role = .resStage ∨ (a.role = .resL2 ∧ fps[k]!.isMultiBatch = true)) := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, l2AccessRole_beq_iff]
  have hEngLatest : ∀ (eng : Engine),
      (match vLatestEngBefore fps eng i with
       | some j => k == j || reachB (buildHBReachTables fps).2 k j
       | none => false) = true →
      ∃ j, vLatestEngBefore fps eng i = some j ∧ HappensBeforeL2Eq fps k j := by
    intro eng hm
    cases hlat : vLatestEngBefore fps eng i with
    | none => rw [hlat] at hm; cases hm
    | some j =>
      simp only [hlat] at hm
      exact ⟨j, rfl, hblEq_of_bool fps k j (Nat.lt_trans (vLatestEngBefore_lt fps eng i j hlat) hi) hm⟩
  have hNotRes : (a.role == .resStage || (a.role == .resL2 && fps[k]!.isMultiBatch)) = false →
      ¬ (a.role = .resStage ∨ (a.role = .resL2 ∧ fps[k]!.isMultiBatch = true)) := fun hnotr h' => by
    rw [hResNeedsR_iff.mpr h'] at hnotr; cases hnotr
  have hHO3 :
      (a.isWrite && (a.role == .resL2) &&
       !(a.role == .resStage || (a.role == .resL2 && fps[k]!.isMultiBatch)) &&
       (b.role == .src1L2) && fps[i]!.sync.src1HandoffPe &&
       match vLatestEngBefore fps .pe i with
       | some j => k == j || reachB (buildHBReachTables fps).2 k j
       | none => false) = true →
      a.isWrite = true ∧ a.role = .resL2 ∧
      ¬ (a.role = .resStage ∨ (a.role = .resL2 ∧ fps[k]!.isMultiBatch = true)) ∧
      b.role = .src1L2 ∧ fps[i]!.sync.src1HandoffPe = true ∧
      ∃ j, vLatestEngBefore fps .pe i = some j ∧ HappensBeforeL2Eq fps k j := by
    intro h3; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h3
    rcases h3 with ⟨⟨⟨⟨⟨haw, har⟩, hnotr⟩, hrole⟩, hpe⟩, hmatch⟩
    exact ⟨haw, l2AccessRole_beq_eq har, hNotRes hnotr, l2AccessRole_beq_eq hrole, hpe, hEngLatest .pe hmatch⟩
  have hs2Iff : (fps[i]!.engine == .pe && (b.role == .src2Stage || b.role == .src2L2)) = true ↔
      (fps[i]!.engine = .pe ∧ (b.role = .src2Stage ∨ b.role = .src2L2)) := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, engine_beq_iff, l2AccessRole_beq_iff]
  refine ite_prop_of_bool hs2Iff (fun hc => ?_) (fun hc => ?_)
  · simp only [hc, ↓reduceIte, Bool.or_eq_true] at h
    rcases h with (hw22 | hw5) | hs2k
    · unfold vSrc2Wait22 at hw22; rw [Bool.and_eq_true] at hw22
      exact Or.inl ⟨hw22.1, vWait22_match_sound fps k i hi hw22.2⟩
    · unfold vSrc2Wait5 at hw5; rw [Bool.and_eq_true] at hw5
      exact Or.inr (Or.inl ⟨hw5.1, vWait5_match_sound fps k i hi hw5.2⟩)
    · exact Or.inr (Or.inr (vSrc2Kind_sound fps k i hi hs2k))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    have hneL2Iff :
        (fps[i]!.engine == .ne && fps[i]!.sync.hasSrc1Dma &&
         b.role != .resStage && b.role != .resL2) = true ↔
        (fps[i]!.engine = .ne ∧ fps[i]!.sync.hasSrc1Dma = true ∧
         b.role ≠ .resStage ∧ b.role ≠ .resL2) := by
      simp only [Bool.and_eq_true, engine_beq_iff, bne, Bool.not_eq_true', and_assoc]
      exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, (fun h => by rw [h] at h3; cases h3), (fun h => by rw [h] at h4; cases h4)⟩,
             fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2,
               Bool.eq_false_iff.mpr fun ht => h3 ((l2AccessRole_beq_iff _ _).mp ht),
               Bool.eq_false_iff.mpr fun ht => h4 ((l2AccessRole_beq_iff _ _).mp ht)⟩⟩
    have hstIff : (b.role == .src1Stage && (a.role == .resStage || (a.role == .resL2 && fps[k]!.isMultiBatch))) = true ↔
        (b.role = .src1Stage ∧ (a.role = .resStage ∨ (a.role = .resL2 ∧ fps[k]!.isMultiBatch = true))) := by
      simp only [Bool.and_eq_true, l2AccessRole_beq_iff, hResNeedsR_iff]
    refine ite_prop_of_bool hneL2Iff (fun hc => ?_) (fun hc => ?_)
    · simp only [hc, ↓reduceIte] at h
      refine ite_prop_of_bool hstIff (fun hst => ?_) (fun hst => ?_)
      · simp only [hst, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true] at h
        refine ⟨?_, vNeSrc1Barrier_sound fps k i hi h.2⟩
        rcases h.1 with hw5 | hw22
        · unfold vSrc1Wait5 at hw5; rw [Bool.and_eq_true] at hw5
          exact Or.inl ⟨hw5.1, vWait5_match_sound fps k i hi hw5.2⟩
        · unfold vSrc1Wait22 at hw22; rw [Bool.and_eq_true] at hw22
          exact Or.inr ⟨hw22.1, vWait22_match_sound fps k i hi hw22.2⟩
      · simp only [hst, Bool.false_eq_true, ↓reduceIte] at h
        exact vNeSrc1Barrier_sound fps k i hi h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      refine ite_prop_of_bool hstIff (fun hc => ?_) (fun hc => ?_)
      · simp only [hc, ↓reduceIte, Bool.or_eq_true] at h
        rcases h with hw5 | hw22
        · unfold vSrc1Wait5 at hw5; rw [Bool.and_eq_true] at hw5
          exact Or.inl ⟨hw5.1, vWait5_match_sound fps k i hi hw5.2⟩
        · unfold vSrc1Wait22 at hw22; rw [Bool.and_eq_true] at hw22
          exact Or.inr ⟨hw22.1, vWait22_match_sound fps k i hi hw22.2⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
        refine ite_prop_of_bool hResNeedsR_iff (fun hc => ?_) (fun hc => ?_)
        · simp only [hc, ↓reduceIte] at h; exact (buildHBReachTables_hb_iff fps k i hi).mp h
        · rw [ite_eq_right (by rw [hc]; exact Bool.false_ne_true)] at h
          simp only [Bool.or_eq_true] at h
          rcases h with hhbl | ho3
          · exact Or.inl ((buildHBReachTables_hbl_iff fps k i hi).mp hhbl)
          · exact Or.inr (hHO3 ho3)

/-- Overlap-based variant of `verifyProgramHazards_dram_ordered` (directly from `vIntervalsOverlap = true`). -/
theorem verifyProgramHazards_dram_ordered_of_overlap
    (fps : Array VerifiedTaskFootprint)
    (hok : verifyProgramHazards fps = .ok ())
    (k i : Nat) (hki : k < i) (hi : i < fps.size)
    (ia ib : Nat) (hia : ia < fps[k]!.dramAccesses.size) (hib : ib < fps[i]!.dramAccesses.size) :
    let a := fps[k]!.dramAccesses[ia]!
    let b := fps[i]!.dramAccesses[ib]!
    a.resource = b.resource → (a.isWrite = true ∨ b.isWrite = true) →
    vIntervalsOverlap a.lo a.hi b.lo b.hi = true →
    DramOrdered fps k i a b := by
  have h2 := (verifyProgramHazards_phases hok).1; unfold verifyPairwiseHazards at h2
  intro a b hres hwr hov
  have hkOk := checkRange_ok (checkRange_ok h2 i (Nat.lt_of_le_of_lt (Nat.zero_le k) hki) hi) k (Nat.zero_le k) hki
  obtain ⟨⟨⟩, _, hdramOk⟩ := except_bind_ok hkOk
  have hibOk := checkRange_ok (checkRange_ok hdramOk ia (Nat.zero_le ia) hia) ib (Nat.zero_le ib) hib
  have hcond : (a.resource == b.resource && (a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi) = true := by
    rw [hres, barResource_beq_self, or_eq_true_of_or hwr, hov]; rfl
  have hord := except_ite_not_err_ok hibOk hcond
  obtain ⟨_, _, _, hpeArr⟩ := vLatestEngArrays_eq fps; rw [hpeArr i hi] at hord
  exact vDramPairOrdered_sound fps k i hi a b hord

/-- Inter-task DRAM race-freedom soundness: whenever production `verifyProgramHazards` accepts
    a program `fps`, every pair of tasks `k < i < fps.size` with conflicting DRAM accesses
    `(a, b)` on the same resource (at least one write) sharing any byte `x` is strictly ordered
    by `DramOrdered fps k i a b`. -/
theorem verifyProgramHazards_dram_ordered
    (fps : Array VerifiedTaskFootprint)
    (hok : verifyProgramHazards fps = .ok ())
    (k i : Nat) (hki : k < i) (hi : i < fps.size)
    (ia ib : Nat) (hia : ia < fps[k]!.dramAccesses.size) (hib : ib < fps[i]!.dramAccesses.size) :
    let a := fps[k]!.dramAccesses[ia]!
    let b := fps[i]!.dramAccesses[ib]!
    a.resource = b.resource → (a.isWrite = true ∨ b.isWrite = true) →
    (∃ x, a.lo ≤ x ∧ x < a.hi ∧ b.lo ≤ x ∧ x < b.hi) →
    DramOrdered fps k i a b := fun hres hwr hwit =>
  verifyProgramHazards_dram_ordered_of_overlap fps hok k i hki hi ia ib hia hib hres hwr
    (vIntervalsOverlap_of_witness _ _ _ _ hwit)

/-- Inter-task DRAM WAR & WAW strict `HappensBefore` soundness: whenever `verifyProgramHazards`
    accepts `fps` and task `k < i` has any DRAM access `a` conflicting with a `resDma` write `b`
    in task `i` on the same resource (sharing any byte `x`), strict whole-task `HappensBefore fps k i`
    holds. -/
theorem verifyProgramHazards_dram_war_waw_hb
    (fps : Array VerifiedTaskFootprint)
    (hok : verifyProgramHazards fps = .ok ())
    (k i : Nat) (hki : k < i) (hi : i < fps.size)
    (ia ib : Nat) (hia : ia < fps[k]!.dramAccesses.size) (hib : ib < fps[i]!.dramAccesses.size) :
    let a := fps[k]!.dramAccesses[ia]!
    let b := fps[i]!.dramAccesses[ib]!
    a.resource = b.resource → b.port = .resDma → b.isWrite = true →
    (∃ x, a.lo ≤ x ∧ x < a.hi ∧ b.lo ≤ x ∧ x < b.hi) →
    HappensBefore fps k i := by
  intro a b hres hbPort hbWr hwit
  have hord := verifyProgramHazards_dram_ordered fps hok k i hki hi ia ib hia hib hres (Or.inr hbWr) hwit
  unfold DramOrdered at hord; dsimp only at hord
  have h1 : ¬ (fps[i]!.dramAccesses[ib]!.port = .kernel) := fun h => by rw [hbPort] at h; cases h
  have h2 : ¬ (fps[i]!.engine = .ne ∧ fps[i]!.dramAccesses[ib]!.port = .src1Dma) := fun h => by rw [hbPort] at h; cases h.2
  have h3 : ¬ (fps[i]!.engine = .pe ∧ fps[i]!.dramAccesses[ib]!.port = .src2Dma) := fun h => by rw [hbPort] at h; cases h.2
  have h3b : ¬ (fps[i]!.engine = .ne ∧ fps[i]!.sync.hasSrc1Dma = true ∧ fps[i]!.dramAccesses[ib]!.port ≠ .resDma) := fun h => h.2.2 hbPort
  have h4 : ¬ (fps[k]!.dramAccesses[ia]!.isWrite = true ∧ fps[i]!.dramAccesses[ib]!.isWrite = false) := fun h => by rw [hbWr] at h; cases h.2
  simp only [h1, h2, h3, h3b, h4, ↓reduceIte] at hord; exact hord

/-- Overlap-based variant of `verifyProgramHazards_l2_ordered` (directly from `vIntervalsOverlap = true`). -/
theorem verifyProgramHazards_l2_ordered_of_overlap
    (fps : Array VerifiedTaskFootprint)
    (hok : verifyProgramHazards fps = .ok ())
    (k i : Nat) (hki : k < i) (hi : i < fps.size)
    (ia ib : Nat) (hia : ia < fps[k]!.l2Accesses.size) (hib : ib < fps[i]!.l2Accesses.size) :
    let a := fps[k]!.l2Accesses[ia]!
    let b := fps[i]!.l2Accesses[ib]!
    (a.isWrite = true ∨ b.isWrite = true) →
    vIntervalsOverlap a.lo a.hi b.lo b.hi = true →
    L2Ordered fps k i a b := by
  have h2 := (verifyProgramHazards_phases hok).1; unfold verifyPairwiseHazards at h2
  intro a b hwr hov
  have hkOk := checkRange_ok (checkRange_ok h2 i (Nat.lt_of_le_of_lt (Nat.zero_le k) hki) hi) k (Nat.zero_le k) hki
  obtain ⟨⟨⟩, hl2Ok, _⟩ := except_bind_ok hkOk
  have hibOk := checkRange_ok (checkRange_ok hl2Ok ia (Nat.zero_le ia) hia) ib (Nat.zero_le ib) hib
  have hcond : ((a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi) = true := by
    rw [or_eq_true_of_or hwr, hov]; rfl
  have hord := except_ite_not_err_ok hibOk hcond
  obtain ⟨_, _, hneArr, hpeArr⟩ := vLatestEngArrays_eq fps; rw [hneArr i hi, hpeArr i hi] at hord
  exact vL2PairOrdered_sound fps k i hi a b hord

/-- Inter-task L2 race-freedom soundness: whenever production `verifyProgramHazards` accepts
    a program `fps`, every pair of tasks `k < i < fps.size` with conflicting L2 accesses `(a, b)`
    (at least one write) sharing any byte `x` is strictly ordered by `L2Ordered fps k i a b`. -/
theorem verifyProgramHazards_l2_ordered
    (fps : Array VerifiedTaskFootprint)
    (hok : verifyProgramHazards fps = .ok ())
    (k i : Nat) (hki : k < i) (hi : i < fps.size)
    (ia ib : Nat) (hia : ia < fps[k]!.l2Accesses.size) (hib : ib < fps[i]!.l2Accesses.size) :
    let a := fps[k]!.l2Accesses[ia]!
    let b := fps[i]!.l2Accesses[ib]!
    (a.isWrite = true ∨ b.isWrite = true) →
    (∃ x, a.lo ≤ x ∧ x < a.hi ∧ b.lo ≤ x ∧ x < b.hi) →
    L2Ordered fps k i a b := fun hwr hwit =>
  verifyProgramHazards_l2_ordered_of_overlap fps hok k i hki hi ia ib hia hib hwr
    (vIntervalsOverlap_of_witness _ _ _ _ hwit)

/-- Formal byte-level semantics of `WriteCoverage`: byte offset `x` is guaranteed written by `c`. -/
@[expose] def coversByte : WriteCoverage → Nat → Prop
  | .dense lo hi, x => lo ≤ x ∧ x < hi
  | .periodic start innerLen outerCount outerStride, x =>
    ∃ j < outerCount, start + j * outerStride ≤ x ∧ x < start + j * outerStride + innerLen
  | .sparse, _ => False
end Vane.Proofs
