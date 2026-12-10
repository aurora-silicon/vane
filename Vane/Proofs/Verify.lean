module

public import Vane.Verify
import all Vane.Verify
import Vane.Proofs.Alloc
import Vane.Proofs.DmaView
import Vane.Proofs.ProofHelpers
import Vane.Proofs.WordLayout
public import Vane.Reach

public section

namespace Vane.Proofs

open Vane.Binary
open Vane.TaskStream
open Vane.Register
open Vane.Reach
open Vane.Verify
open Vane.View

-- ============================================================================
-- 19. Whole-Program S1–S5 Hazard Verifier Soundness (Vane.Verify + Vane.Reach)
-- ============================================================================

private theorem not_lt_of_sub_eq_zero {a b : Nat} (h : 0 = b - a) : ¬ a < b :=
  Nat.not_lt.mpr (Nat.sub_eq_zero_iff_le.mp h.symm)

private theorem lt_of_sub_eq_succ {a b r : Nat} (h : r + 1 = b - a) : a < b :=
  Nat.lt_of_not_le fun hle => Nat.succ_ne_zero r (h.trans (Nat.sub_eq_zero_of_le hle))

private theorem sub_succ_eq {a b r : Nat} (h : r + 1 = b - a) : r = b - (a + 1) := by
  rw [Nat.sub_add_eq, ← h]; rfl

private theorem succ_le_of_le_ne {a b : Nat} (hle : a ≤ b) (hne : b ≠ a) : a + 1 ≤ b :=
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

private theorem array_mem_toList_getElem! {α : Type} [Inhabited α] {arr : Array α} {x : α}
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

theorem vLatestEngArrays_eq (fps : Array VerifiedTaskFootprint) :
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
  obtain ⟨_, _, hneArr, hpeArr⟩ := vLatestEngArrays_eq fps
  unfold buildHBReachTables; dsimp only
  refine (Eq.to_iff (congrArg (fun s => reachB (reachTable s fps.size) k i = true) ?_)).trans
    (reachB_iff (stepHBL fps) (stepHBL_fwd fps) fps.size k i hi)
  funext a b; unfold stepHBL stepHB
  by_cases hab : a < b ∧ b < fps.size
  · simp only [decide_eq_true hab.1, decide_eq_true hab.2, Bool.and_true, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    rw [ofFn_getElem! _ hab.2, ofFn_getElem! _ hab.1, ofFn_getElem! _ hab.2, ofFn_getElem! _ hab.1,
      hneArr b hab.2, hpeArr b hab.2]
  · simp only [and_decide_lt_false hab, Bool.not_false, Bool.false_eq_true, ↓reduceIte]

private theorem checkRange_ok {lo hi : Nat} {f : Nat → Except String Unit}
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

private theorem barResource_beq_eq {a b : BarResource} (h : (a == b) = true) : a = b := by
  cases a with
  | surface i1 s1 =>
    cases b with
    | surface i2 s2 =>
      change ((i1 == i2) && (s1 == s2)) = true at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, h.2]
    | scratch | kernel => cases h
  | scratch | kernel => cases b <;> first | rfl | cases h

private theorem dramAccessPort_beq_eq {a b : DramAccessPort} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h
private theorem dramAccessPort_beq_iff (a b : DramAccessPort) : (a == b) = true ↔ a = b :=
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

private theorem verifyProgramHazards_phases {fps : Array VerifiedTaskFootprint}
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

/-- Formal access-level `src1Dma` `depKind` RAW barrier predicate (in terms of `HappensBeforeEq`). -/
@[expose] def DramRawBarrier (fps : Array VerifiedTaskFootprint) (k i : Nat) : Prop :=
  let ti := fps[i]!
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
    a.isWrite = true ∧ (HappensBefore fps k i ∨ DramRawBarrier fps k i)
  else if ti.engine = .pe ∧ b.port = .src2Dma then
    Src2KindBarrier fps k i ∨ Src2WaitPe22Barrier fps k i ∨ Src2WaitNe5Barrier fps k i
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
  let handoff2 : Prop :=
    a.isWrite = true ∧ a.role = .resL2 ∧ ¬ resNeedsR ∧
    ((b.role = .src1L2 ∧ ti.sync.src1HandoffNe = true) ∨
     (b.role = .src2L2 ∧ ti.sync.src2HandoffNe = true)) ∧
    ∃ j, vLatestEngBefore fps .ne i = some j ∧ HappensBeforeL2Eq fps k j
  let handoff3 : Prop :=
    a.isWrite = true ∧ a.role = .resL2 ∧ ¬ resNeedsR ∧
    b.role = .src1L2 ∧
    ti.sync.src1HandoffPe = true ∧
    ∃ j, vLatestEngBefore fps .pe i = some j ∧ HappensBeforeL2Eq fps k j
  if ti.engine = .pe ∧ (b.role = .src2Stage ∨ b.role = .src2L2) then
    Src2WaitPe22Barrier fps k i ∨ Src2WaitNe5Barrier fps k i ∨ Src2KindBarrier fps k i ∨
      (b.role = .src2L2 ∧ handoff2)
  else if b.role = .src1Stage ∧ resNeedsR then
    Src1WaitNe5Barrier fps k i ∨ Src1WaitPe22Barrier fps k i
  else if resNeedsR then
    HappensBefore fps k i
  else
    HappensBeforeL2 fps k i ∨ handoff2 ∨ handoff3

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

private theorem vDramRawKind_sound (fps : Array VerifiedTaskFootprint) (k i : Nat) (hi : i < fps.size)
    (h : vDramRawKind fps (fun x y => x == y || reachB (buildHBReachTables fps).1 x y) k i = true) :
    DramRawBarrier fps k i := by
  unfold vDramRawKind at h; simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨hhas, hkind⟩, hdist⟩, hraw⟩, hhb⟩
  simp only [Bool.or_eq_true, beq_iff_eq] at hkind hdist
  exact ⟨hhas, hkind, hdist, hraw, hbEq_of_bool fps k (i - 1) (Nat.lt_of_le_of_lt (Nat.sub_le i 1) hi) hhb⟩

private theorem vSrc2Kind_sound (target : Target) (fps : Array VerifiedTaskFootprint)
    (k i : Nat) (hi : i < fps.size)
    (h : vSrc2Kind target fps (fun x y => x == y || reachB (buildHBReachTables fps).1 x y) k i = true) :
    Src2KindBarrier fps k i := by
  unfold vSrc2Kind at h; simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨_, heng⟩, hhas⟩, hkind⟩, hdist⟩, hhb⟩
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
    · simp only [hc, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true] at h
      exact ⟨h.1, h.2.imp (buildHBReachTables_hb_iff fps k i hi).mp (vDramRawKind_sound fps k i hi)⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      have hpe2Iff : (fps[i]!.engine == .pe && b.port == .src2Dma) = true ↔
          (fps[i]!.engine = .pe ∧ b.port = .src2Dma) := by
        simp only [Bool.and_eq_true, engine_beq_iff, dramAccessPort_beq_iff]
      refine ite_prop_of_bool hpe2Iff (fun hc => ?_) (fun hc => ?_)
      · simp only [hc, ↓reduceIte, Bool.or_eq_true] at h
        rcases h with (hs2k | hw22) | hw5
        · exact Or.inl (vSrc2Kind_sound .h17 fps k i hi hs2k)
        · unfold vSrc2Wait22 at hw22; rw [Bool.and_eq_true] at hw22
          exact Or.inr (Or.inl ⟨hw22.1, vWait22_match_sound fps k i hi hw22.2⟩)
        · unfold vSrc2Wait5 at hw5; rw [Bool.and_eq_true] at hw5
          exact Or.inr (Or.inr ⟨hw5.1, vWait5_match_sound fps k i hi hw5.2⟩)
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
  have hHO2 :
      (a.isWrite && (a.role == .resL2) &&
       !(a.role == .resStage || (a.role == .resL2 && fps[k]!.isMultiBatch)) &&
       ((b.role == .src1L2 && fps[i]!.sync.src1HandoffNe) ||
        (b.role == .src2L2 && fps[i]!.sync.src2HandoffNe)) &&
       match vLatestEngBefore fps .ne i with
       | some j => k == j || reachB (buildHBReachTables fps).2 k j
       | none => false) = true →
      a.isWrite = true ∧ a.role = .resL2 ∧
      ¬ (a.role = .resStage ∨ (a.role = .resL2 ∧ fps[k]!.isMultiBatch = true)) ∧
      ((b.role = .src1L2 ∧ fps[i]!.sync.src1HandoffNe = true) ∨
       (b.role = .src2L2 ∧ fps[i]!.sync.src2HandoffNe = true)) ∧
      ∃ j, vLatestEngBefore fps .ne i = some j ∧ HappensBeforeL2Eq fps k j := by
    intro h2; simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h2
    rcases h2 with ⟨⟨⟨⟨haw, har⟩, hnotr⟩, hsrc⟩, hmatch⟩
    exact ⟨haw, l2AccessRole_beq_eq har, hNotRes hnotr,
      hsrc.imp (fun hx => ⟨l2AccessRole_beq_eq hx.1, hx.2⟩) (fun hx => ⟨l2AccessRole_beq_eq hx.1, hx.2⟩),
      hEngLatest .ne hmatch⟩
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
    rcases h with ((hw22 | hw5) | hs2k) | hbo2
    · unfold vSrc2Wait22 at hw22; rw [Bool.and_eq_true] at hw22
      exact Or.inl ⟨hw22.1, vWait22_match_sound fps k i hi hw22.2⟩
    · unfold vSrc2Wait5 at hw5; rw [Bool.and_eq_true] at hw5
      exact Or.inr (Or.inl ⟨hw5.1, vWait5_match_sound fps k i hi hw5.2⟩)
    · exact Or.inr (Or.inr (Or.inl (vSrc2Kind_sound .h17 fps k i hi hs2k)))
    · rw [Bool.and_eq_true] at hbo2
      exact Or.inr (Or.inr (Or.inr ⟨l2AccessRole_beq_eq hbo2.1, hHO2 hbo2.2⟩))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    have hstIff : (b.role == .src1Stage && (a.role == .resStage || (a.role == .resL2 && fps[k]!.isMultiBatch))) = true ↔
        (b.role = .src1Stage ∧ (a.role = .resStage ∨ (a.role = .resL2 ∧ fps[k]!.isMultiBatch = true))) := by
      simp only [Bool.and_eq_true, l2AccessRole_beq_iff, hResNeedsR_iff]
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
        rcases h with (hhbl | ho2) | ho3
        · exact Or.inl ((buildHBReachTables_hbl_iff fps k i hi).mp hhbl)
        · exact Or.inr (Or.inl (hHO2 ho2))
        · exact Or.inr (Or.inr (hHO3 ho3))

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
  have h4 : ¬ (fps[k]!.dramAccesses[ia]!.isWrite = true ∧ fps[i]!.dramAccesses[ib]!.isWrite = false) := fun h => by rw [hbWr] at h; cases h.2
  simp only [h1, h2, h3, h4, ↓reduceIte] at hord; exact hord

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

private theorem collectDenseCoverages_sound (allCovs covs : List WriteCoverage) (acc : List (Nat × Nat))
    (hsub : ∀ c ∈ covs, c ∈ allCovs)
    (hacc : ∀ iv ∈ acc, ∀ x, iv.1 ≤ x → x < iv.2 → ∃ c ∈ allCovs, coversByte c x) :
    ∀ iv ∈ collectDenseCoverages covs acc, ∀ x, iv.1 ≤ x → x < iv.2 →
      ∃ c ∈ allCovs, coversByte c x := by
  induction covs generalizing acc with
  | nil => exact hacc
  | cons c rest ih =>
    cases c with
    | dense lo hi =>
      unfold collectDenseCoverages
      apply ih _ (fun d hd => hsub d (List.mem_cons_of_mem _ hd))
      intro iv hiv x hx1 hx2
      by_cases hlt : lo < hi
      · simp only [hlt, ↓reduceIte] at hiv
        cases hiv with
        | head => exact ⟨.dense lo hi, hsub _ List.mem_cons_self, hx1, hx2⟩
        | tail _ hm => exact hacc iv hm x hx1 hx2
      · simp only [hlt, ↓reduceIte] at hiv; exact hacc iv hiv x hx1 hx2
    | periodic _ _ _ _ | sparse => exact ih acc (fun d hd => hsub d (List.mem_cons_of_mem _ hd)) hacc

private theorem insertInterval_pairwise (iv : Nat × Nat) (xs : List (Nat × Nat))
    (hpw : xs.Pairwise (fun a b => a.1 ≤ b.1)) :
    (insertInterval iv xs).Pairwise (fun a b => a.1 ≤ b.1) := by
  induction xs with
  | nil => exact List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil
  | cons hd tl ih =>
    unfold insertInterval; rcases List.pairwise_cons.mp hpw with ⟨hhd, htlPw⟩
    by_cases hle : iv.1 ≤ hd.1
    · simp only [hle, ↓reduceIte]
      exact List.Pairwise.cons (fun y hy => by
        cases hy with | head => exact hle | tail _ htl => exact Nat.le_trans hle (hhd y htl)) hpw
    · simp only [hle, ↓reduceIte]
      exact List.Pairwise.cons (fun y hy => by
        rcases (mem_insertInterval iv y tl).mp hy with rfl | hmem
        · exact Nat.le_of_not_ge hle
        · exact hhd y hmem) (ih htlPw)

private theorem filterSortPeriodicGroup_spec (outerCount outerStride : Nat)
    (allCovs covs : List WriteCoverage) (acc : List (Nat × Nat))
    (hsub : ∀ c ∈ covs, c ∈ allCovs)
    (haccPw : acc.Pairwise (fun a b => a.1 ≤ b.1))
    (haccMem : ∀ p ∈ acc, WriteCoverage.periodic p.1 p.2 outerCount outerStride ∈ allCovs) :
    let res := filterSortPeriodicGroup outerCount outerStride covs acc
    res.Pairwise (fun a b => a.1 ≤ b.1) ∧
    (∀ p ∈ res, WriteCoverage.periodic p.1 p.2 outerCount outerStride ∈ allCovs) := by
  induction covs generalizing acc with
  | nil => exact ⟨haccPw, haccMem⟩
  | cons c rest ih =>
    cases c with
    | dense _ _ | sparse => exact ih acc (fun d hd => hsub d (List.mem_cons_of_mem _ hd)) haccPw haccMem
    | periodic st len oc os =>
      unfold filterSortPeriodicGroup
      by_cases hcond : (len > 0 && oc > 0 && os > 0 && oc == outerCount && os == outerStride) = true
      · simp only [hcond, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        rcases hcond with ⟨⟨⟨⟨_, _⟩, _⟩, rfl⟩, rfl⟩
        refine ih _ (fun d hd => hsub d (List.mem_cons_of_mem _ hd))
          (insertInterval_pairwise (st, len) acc haccPw) (fun p hp => ?_)
        rcases (mem_insertInterval (st, len) p acc).mp hp with rfl | hm
        · exact hsub _ List.mem_cons_self
        · exact haccMem p hm
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        exact ih acc (fun d hd => hsub d (List.mem_cons_of_mem _ hd)) haccPw haccMem

private theorem clusterPeriodicSorted_sound
    (outerCount outerStride : Nat) (allCovs : List WriteCoverage)
    (group : List (Nat × Nat)) (curBase? : Option Nat)
    (curInner acc : List (Nat × Nat))
    (hpw : group.Pairwise (fun a b => a.1 ≤ b.1))
    (hgrp : ∀ p ∈ group, WriteCoverage.periodic p.1 p.2 outerCount outerStride ∈ allCovs)
    (hbase : ∀ base, curBase? = some base →
      (∀ p ∈ group, base ≤ p.1) ∧
      (∀ iv ∈ curInner, ∃ len, iv.2 = iv.1 + len ∧
        WriteCoverage.periodic (base + iv.1) len outerCount outerStride ∈ allCovs))
    (hacc : ∀ iv ∈ acc, ∀ x, iv.1 ≤ x → x < iv.2 → ∃ c ∈ allCovs, coversByte c x) :
    ∀ iv ∈ clusterPeriodicSorted outerCount outerStride group curBase? curInner acc,
      ∀ x, iv.1 ≤ x → x < iv.2 → ∃ c ∈ allCovs, coversByte c x := by
  have hflushAcc : ∀ base curInner' acc',
      (∀ ivIn ∈ curInner', ∃ len, ivIn.2 = ivIn.1 + len ∧
        WriteCoverage.periodic (base + ivIn.1) len outerCount outerStride ∈ allCovs) →
      (∀ iv ∈ acc', ∀ x, iv.1 ≤ x → x < iv.2 → ∃ c ∈ allCovs, coversByte c x) →
      ∀ iv ∈ (match periodicGroupCovered base outerCount outerStride curInner' with
              | some iv => iv :: acc' | none => acc'),
        ∀ x, iv.1 ≤ x → x < iv.2 → ∃ c ∈ allCovs, coversByte c x := by
    intro base curInner' acc' hcur hacc'
    cases hpg : periodicGroupCovered base outerCount outerStride curInner' with
    | none => exact hacc'
    | some iv =>
      intro iv' hiv' x hx1 hx2
      cases hiv' with
      | head =>
        obtain ⟨j, hjLt, ivIn, hivMem, hlo, hhi⟩ :=
          periodicGroupCovered_sound base outerCount outerStride curInner' iv.1 iv.2 x hpg hx1 hx2
        obtain ⟨len, hlenEq, hcMem⟩ := hcur ivIn hivMem
        refine ⟨.periodic (base + ivIn.1) len outerCount outerStride, hcMem, j, hjLt, ?_, ?_⟩
        · rwa [Nat.add_right_comm]
        · rw [Nat.add_right_comm base ivIn.1 (j * outerStride), Nat.add_assoc, ← hlenEq]; exact hhi
      | tail _ hm => exact hacc' iv' hm x hx1 hx2
  induction group generalizing curBase? curInner acc with
  | nil =>
    cases curBase? with
    | none => exact hacc
    | some base => unfold clusterPeriodicSorted; exact hflushAcc base curInner acc (hbase base rfl).2 hacc
  | cons p rest ih =>
    rcases p with ⟨st, len⟩
    rcases List.pairwise_cons.mp hpw with ⟨hpRest, hrestPw⟩
    have hpMem : WriteCoverage.periodic st len outerCount outerStride ∈ allCovs := hgrp (st, len) List.mem_cons_self
    have hrestGrp : ∀ q ∈ rest, WriteCoverage.periodic q.1 q.2 outerCount outerStride ∈ allCovs :=
      fun q hq => hgrp q (List.mem_cons_of_mem _ hq)
    have hfreshBase : ∀ base, some st = some base →
        (∀ q ∈ rest, base ≤ q.1) ∧
        (∀ iv ∈ [(0, len)], ∃ l, iv.2 = iv.1 + l ∧
          WriteCoverage.periodic (base + iv.1) l outerCount outerStride ∈ allCovs) := by
      intro b hb; cases hb
      exact ⟨fun q hq => hpRest q hq, fun iv hiv => by
        rw [List.mem_singleton.mp hiv]; exact ⟨len, (Nat.zero_add len).symm, (Nat.add_zero st).symm ▸ hpMem⟩⟩
    cases curBase? with
    | none =>
      unfold clusterPeriodicSorted
      by_cases hlen : len ≤ outerStride
      · simp only [hlen, ↓reduceIte]; exact ih (some st) [(0, len)] acc hrestPw hrestGrp hfreshBase hacc
      · simp only [hlen, ↓reduceIte]; exact ih none [] acc hrestPw hrestGrp (fun _ h => by cases h) hacc
    | some base =>
      rcases hbase base rfl with ⟨hgeAll, hcurInv⟩
      have hbaseLeSt : base ≤ st := hgeAll (st, len) List.mem_cons_self
      unfold clusterPeriodicSorted
      by_cases hge : st ≥ base + outerStride
      · simp only [hge, ↓reduceIte]
        have hacc' := hflushAcc base curInner acc hcurInv hacc
        by_cases hlen : len ≤ outerStride
        · simp only [hlen, ↓reduceIte]; exact ih (some st) [(0, len)] _ hrestPw hrestGrp hfreshBase hacc'
        · simp only [hlen, ↓reduceIte]; exact ih none [] _ hrestPw hrestGrp (fun _ h => by cases h) hacc'
      · simp only [hge, ↓reduceIte]
        by_cases hfit : st - base + len ≤ outerStride
        · simp only [hfit, ↓reduceIte]
          refine ih (some base) ((st - base, st - base + len) :: curInner) acc hrestPw hrestGrp ?_ hacc
          intro b hb; cases hb
          refine ⟨fun q hq => hgeAll q (List.mem_cons_of_mem _ hq), fun iv hiv => ?_⟩
          cases hiv with
          | head => exact ⟨len, rfl, by rw [Nat.add_sub_of_le hbaseLeSt]; exact hpMem⟩
          | tail _ hm => exact hcurInv iv hm
        · simp only [hfit, ↓reduceIte]
          exact ih (some base) curInner acc hrestPw hrestGrp
            (fun b hb => by cases hb; exact ⟨fun q hq => hgeAll q (List.mem_cons_of_mem _ hq), hcurInv⟩) hacc

private theorem collectPeriodicCoverages_sound
    (allCovs : List WriteCoverage) (keys acc : List (Nat × Nat))
    (hacc : ∀ iv ∈ acc, ∀ x, iv.1 ≤ x → x < iv.2 → ∃ c ∈ allCovs, coversByte c x) :
    ∀ iv ∈ collectPeriodicCoverages allCovs keys acc,
      ∀ x, iv.1 ≤ x → x < iv.2 → ∃ c ∈ allCovs, coversByte c x := by
  induction keys generalizing acc with
  | nil => exact hacc
  | cons key rest ih =>
    rcases key with ⟨oc, os⟩; unfold collectPeriodicCoverages
    rcases filterSortPeriodicGroup_spec oc os allCovs allCovs []
      (fun _ h => h) List.Pairwise.nil (fun _ h => by cases h) with ⟨hpw, hgrp⟩
    exact ih _ (clusterPeriodicSorted_sound oc os allCovs _ none [] acc hpw hgrp
      (fun _ h => by cases h) hacc)

/-- Soundness of `Vane.Verify.effectiveCoveredIntervals`: every byte offset `x` inside any
    interval emitted by `effectiveCoveredIntervals covs` is guaranteed written (`coversByte`)
    by at least one descriptor `c ∈ covs` (dense or periodic). -/
theorem effectiveCoveredIntervals_sound (covs : List WriteCoverage) (iv : Nat × Nat) (x : Nat)
    (hiv : iv ∈ effectiveCoveredIntervals covs) (hx1 : iv.1 ≤ x) (hx2 : x < iv.2) :
    ∃ c ∈ covs, coversByte c x := by
  unfold effectiveCoveredIntervals at hiv
  exact collectPeriodicCoverages_sound covs (collectPeriodicKeys covs [])
    (collectDenseCoverages covs [])
    (collectDenseCoverages_sound covs covs [] (fun _ h => h) (fun _ h => by cases h)) iv hiv x hx1 hx2

private theorem collectTaskScratchWriters_mem
    (k : Nat) (b : VerifiedDramAccess) (accs : Array VerifiedDramAccess) :
    ∀ rem j acc,
      rem = accs.size - j →
      (∀ p ∈ acc.toList, p.1 = k → ∃ ia < accs.size, accs[ia]! = p.2 ∧
        p.2.resource = .scratch ∧ p.2.port = .resDma ∧ p.2.isWrite = true ∧
        vIntervalsOverlap p.2.lo p.2.hi b.lo b.hi = true) →
      (∀ p ∈ (collectTaskScratchWriters k b accs j acc).toList,
        p ∈ acc.toList ∨
        (p.1 = k ∧ ∃ ia < accs.size, accs[ia]! = p.2 ∧
          p.2.resource = .scratch ∧ p.2.port = .resDma ∧ p.2.isWrite = true ∧
          vIntervalsOverlap p.2.lo p.2.hi b.lo b.hi = true)) := by
  intro rem; induction rem with
  | zero =>
    intro j acc hrem _; unfold collectTaskScratchWriters
    simp only [not_lt_of_sub_eq_zero hrem, ↓reduceDIte]; exact fun _ hp => Or.inl hp
  | succ r ih =>
    intro j acc hrem hacc
    have hj : j < accs.size := lt_of_sub_eq_succ hrem
    unfold collectTaskScratchWriters; simp only [hj, ↓reduceDIte]
    by_cases hcond : (accs[j].resource == .scratch && accs[j].port == .resDma &&
                      accs[j].isWrite && vIntervalsOverlap accs[j].lo accs[j].hi b.lo b.hi) = true
    · simp only [hcond, ↓reduceIte]; simp only [Bool.and_eq_true] at hcond
      rcases hcond with ⟨⟨⟨hresB, hportB⟩, hwr⟩, hov⟩
      have hres := barResource_beq_eq hresB; have hport := dramAccessPort_beq_eq hportB
      have hacc' : ∀ p ∈ (acc.push (k, accs[j])).toList, p.1 = k →
          ∃ ia < accs.size, accs[ia]! = p.2 ∧ p.2.resource = .scratch ∧ p.2.port = .resDma ∧
          p.2.isWrite = true ∧ vIntervalsOverlap p.2.lo p.2.hi b.lo b.hi = true := by
        intro p hp hpk; simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hp
        rcases hp with hm | rfl
        · exact hacc p hm hpk
        · exact ⟨j, hj, getElem!_pos accs j hj, hres, hport, hwr, hov⟩
      intro p hp
      rcases ih (j + 1) (acc.push (k, accs[j])) (sub_succ_eq hrem) hacc' p hp with hm | hnew
      · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hm
        rcases hm with hold | rfl
        · exact Or.inl hold
        · exact Or.inr ⟨rfl, j, hj, getElem!_pos accs j hj, hres, hport, hwr, hov⟩
      · exact Or.inr hnew
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]; exact ih (j + 1) acc (sub_succ_eq hrem) hacc

private theorem collectPriorScratchWriters_mem
    (fps : Array VerifiedTaskFootprint) (b : VerifiedDramAccess) (hi : Nat) :
    ∀ rem k acc,
      rem = hi - k →
      (∀ p ∈ acc.toList, p.1 < hi ∧
        ∃ ia < fps[p.1]!.dramAccesses.size, fps[p.1]!.dramAccesses[ia]! = p.2 ∧
        p.2.resource = .scratch ∧ p.2.port = .resDma ∧ p.2.isWrite = true ∧
        vIntervalsOverlap p.2.lo p.2.hi b.lo b.hi = true) →
      ∀ p ∈ (collectPriorScratchWriters fps b k hi acc).toList,
        p.1 < hi ∧
        ∃ ia < fps[p.1]!.dramAccesses.size, fps[p.1]!.dramAccesses[ia]! = p.2 ∧
        p.2.resource = .scratch ∧ p.2.port = .resDma ∧ p.2.isWrite = true ∧
        vIntervalsOverlap p.2.lo p.2.hi b.lo b.hi = true := by
  intro rem; induction rem with
  | zero =>
    intro k acc hrem hacc; unfold collectPriorScratchWriters
    simp only [not_lt_of_sub_eq_zero hrem, ↓reduceDIte]; exact hacc
  | succ r ih =>
    intro k acc hrem hacc
    have hk : k < hi := lt_of_sub_eq_succ hrem
    unfold collectPriorScratchWriters; simp only [hk, ↓reduceDIte]
    refine ih (k + 1) _ (sub_succ_eq hrem) (fun p hp => ?_)
    rcases collectTaskScratchWriters_mem k b fps[k]!.dramAccesses fps[k]!.dramAccesses.size 0 acc
      (Nat.sub_zero _).symm (fun q hq hqk => hqk ▸ (hacc q hq).2) p hp with hold | ⟨hpk, hex⟩
    · exact hacc p hold
    · subst hpk; exact ⟨hk, hex⟩

private theorem verifyScratchReadIntegrity_at
    (fps : Array VerifiedTaskFootprint)
    (hok : verifyScratchReadIntegrity fps = .ok ())
    (i : Nat) (hi : i < fps.size)
    (ib : Nat) (hib : ib < fps[i]!.dramAccesses.size)
    (hbRes : fps[i]!.dramAccesses[ib]!.resource = .scratch)
    (hbRd : fps[i]!.dramAccesses[ib]!.isWrite = false) :
    let b := fps[i]!.dramAccesses[ib]!
    let pw := collectPriorScratchWriters fps b 0 i #[]
    (b.port = .src1Dma → fps[i]!.sync.src1DepKind = 1 ∨ fps[i]!.sync.src1DepKind = 2) ∧
    (b.port = .src2Dma → fps[i]!.sync.src2DepKind = 1 ∨ fps[i]!.sync.src2DepKind = 2) ∧
    (b.port = .kernel → fps[i]!.extProducerTask.isSome = true) ∧
    intervalsCover (effectiveCoveredIntervals (pw.toList.map (fun (_, a) => a.coverage))) b.lo b.hi = true ∧
    (fps[i]!.isMultiBatch = true →
      (b.port = .src1Dma → fps[i]!.sync.src1DepKind = 1) ∧
      (b.port = .src2Dma → fps[i]!.sync.src2DepKind = 1)) ∧
    (∀ idx < pw.size,
      (b.port = .src1Dma → fps[i]!.sync.src1DepDist < i ∧ (pw[idx]!).1 ≤ i - 1 - fps[i]!.sync.src1DepDist) ∧
      (b.port = .src2Dma → fps[i]!.sync.src2DepDist < i ∧ (pw[idx]!).1 ≤ i - 1 - fps[i]!.sync.src2DepDist)) := by
  unfold verifyScratchReadIntegrity at hok; dsimp only
  have hibOk := checkRange_ok (checkRange_ok hok i (Nat.zero_le i) hi) ib (Nat.zero_le ib) hib
  rw [ite_eq_left (show (fps[i]!.dramAccesses[ib]!.resource == .scratch && !fps[i]!.dramAccesses[ib]!.isWrite) = true by
    rw [hbRes, hbRd]; rfl)] at hibOk
  rcases ProofHelpers.except_ite_throw_3 hibOk with ⟨hNot1, hNot2, hNotK, hibOk⟩
  rcases ProofHelpers.except_ite_throw_2 hibOk with ⟨_, hCovNotF, hibOk⟩
  have hDepKind : ∀ {port : DramAccessPort} {dk : Nat},
      (fps[i]!.dramAccesses[ib]!.port == port && !(dk == 1 || dk == 2)) = false →
      fps[i]!.dramAccesses[ib]!.port = port → dk = 1 ∨ dk = 2 := fun hNot hp => by
    rwa [(dramAccessPort_beq_iff _ _).mpr hp, Bool.true_and, Bool.not_eq_false', Bool.or_eq_true,
      beq_iff_eq, beq_iff_eq] at hNot
  have hDepKind1 : ∀ {port : DramAccessPort} {dk : Nat},
      (fps[i]!.dramAccesses[ib]!.port == port && dk != 1) = false →
      fps[i]!.dramAccesses[ib]!.port = port → dk = 1 := fun hNot hp => by
    rwa [(dramAccessPort_beq_iff _ _).mpr hp, Bool.true_and, bne_eq_false_iff_eq] at hNot
  have hDist : ∀ {port : DramAccessPort} {dist p : Nat},
      (fps[i]!.dramAccesses[ib]!.port == port && !(decide (dist < i) && decide (p ≤ i - 1 - dist))) = false →
      fps[i]!.dramAccesses[ib]!.port = port → dist < i ∧ p ≤ i - 1 - dist := fun hNot hp => by
    rwa [(dramAccessPort_beq_iff _ _).mpr hp, Bool.true_and, Bool.not_eq_false',
      Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hNot
  have hMb : fps[i]!.isMultiBatch = true →
      (fps[i]!.dramAccesses[ib]!.port = .src1Dma → fps[i]!.sync.src1DepKind = 1) ∧
      (fps[i]!.dramAccesses[ib]!.port = .src2Dma → fps[i]!.sync.src2DepKind = 1) := fun hmb => by
    have hibMb := hibOk; rw [ite_eq_left hmb] at hibMb
    obtain ⟨hMb1, hibMb⟩ := ProofHelpers.except_ite_throw_ok hibMb
    obtain ⟨hMb2, _⟩ := ProofHelpers.except_ite_throw_ok hibMb
    exact ⟨hDepKind1 hMb1, hDepKind1 hMb2⟩
  obtain ⟨⟨⟩, hFreshChk, _⟩ := except_bind_ok (ProofHelpers.except_ite_throw2_guard_ok hibOk)
  rw [Bool.not_eq_false'] at hCovNotF
  refine ⟨hDepKind hNot1, hDepKind hNot2, ?_, hCovNotF, hMb, ?_⟩
  · intro hp; rw [(dramAccessPort_beq_iff _ _).mpr hp, Bool.true_and] at hNotK
    cases hExt : fps[i]!.extProducerTask with | some _ => rfl | none => rw [hExt] at hNotK; cases hNotK
  · intro idx hidx
    obtain ⟨hF1, hIdxOk⟩ := ProofHelpers.except_ite_throw_ok (checkRange_ok hFreshChk idx (Nat.zero_le idx) hidx)
    exact ⟨hDist hF1, hDist (ProofHelpers.except_ite_throw_ok (k := fun _ => .ok ()) hIdxOk).1⟩

/-- End-to-end S5 BAR 3 scratch read-before-write coverage & ordering soundness:
    whenever production `verifyProgramHazards` accepts a program `fps`, for every task
    `i < fps.size`, every BAR 3 scratch read `b` of task `i`, and every byte offset
    `x ∈ [b.lo, b.hi)`, there exists an earlier producer task `p < i` and a BAR 3 scratch
    `resDma` write `a` in task `p` such that:
    1. `coversByte a.coverage x` (byte `x` is guaranteed written by `a`),
    2. `vIntervalsOverlap a.lo a.hi b.lo b.hi = true`, and
    3. `DramOrdered fps p i a b` (ordered before consumer `i` via `HappensBefore` / hardware barrier). -/
theorem verifyProgramHazards_scratch_read_covered
    (fps : Array VerifiedTaskFootprint)
    (hok : verifyProgramHazards fps = .ok ())
    (i : Nat) (hi : i < fps.size)
    (ib : Nat) (hib : ib < fps[i]!.dramAccesses.size)
    (x : Nat) :
    let b := fps[i]!.dramAccesses[ib]!
    b.resource = .scratch → b.isWrite = false → b.lo ≤ x → x < b.hi →
    ∃ p < i, ∃ ia < fps[p]!.dramAccesses.size,
      let a := fps[p]!.dramAccesses[ia]!
      a.resource = .scratch ∧ a.port = .resDma ∧ a.isWrite = true ∧
      coversByte a.coverage x ∧
      vIntervalsOverlap a.lo a.hi b.lo b.hi = true ∧
      DramOrdered fps p i a b := by
  intro b hbRes hbRd hxLo hxHi
  have hCov := (verifyScratchReadIntegrity_at fps (verifyProgramHazards_phases hok).2.1 i hi ib hib hbRes hbRd).2.2.2.1
  obtain ⟨iv, hivMem, hivLo, hivHi⟩ := intervalsCover_sound _ b.lo b.hi x hCov hxLo hxHi
  obtain ⟨cov, hcovMem, hcovX⟩ := effectiveCoveredIntervals_sound _ iv x hivMem hivLo hivHi
  obtain ⟨⟨p, a⟩, hpaMem, rfl⟩ := List.mem_map.mp hcovMem
  rcases collectPriorScratchWriters_mem fps b i i 0 #[] (Nat.sub_zero i).symm (fun _ h => by cases h) (p, a) hpaMem with
    ⟨hpLt, ia, hia, haEq, haRes, haPort, haWr, hov⟩
  have hord : DramOrdered fps p i fps[p]!.dramAccesses[ia]! b :=
    verifyProgramHazards_dram_ordered_of_overlap fps hok p i hpLt hi ia ib hia hib
      (by rw [haEq, haRes, hbRes]) (Or.inl (haEq ▸ haWr)) (haEq ▸ hov)
  exact ⟨p, hpLt, ia, hia, haEq ▸ haRes, haEq ▸ haPort, haEq ▸ haWr, haEq ▸ hcovX, haEq ▸ hov, hord⟩

/-- Coherence fields guaranteed by `verifyProgramHazards` (`verifyScratchReadIntegrity`) on every
    BAR 3 scratch read `b` of task `i`. -/
theorem verifyProgramHazards_scratch_coherence
    (fps : Array VerifiedTaskFootprint)
    (hok : verifyProgramHazards fps = .ok ())
    (i : Nat) (hi : i < fps.size)
    (ib : Nat) (hib : ib < fps[i]!.dramAccesses.size) :
    let b := fps[i]!.dramAccesses[ib]!
    b.resource = .scratch → b.isWrite = false →
    (b.port = .src1Dma → fps[i]!.sync.src1DepKind = 1 ∨ fps[i]!.sync.src1DepKind = 2) ∧
    (b.port = .src2Dma → fps[i]!.sync.src2DepKind = 1 ∨ fps[i]!.sync.src2DepKind = 2) ∧
    (b.port = .kernel → fps[i]!.extProducerTask.isSome = true) ∧
    (fps[i]!.isMultiBatch = true →
      (b.port = .src1Dma → fps[i]!.sync.src1DepKind = 1) ∧
      (b.port = .src2Dma → fps[i]!.sync.src2DepKind = 1)) := fun hbRes hbRd => by
  obtain ⟨h1, h2, h3, _, h4, _⟩ :=
    verifyScratchReadIntegrity_at fps (verifyProgramHazards_phases hok).2.1 i hi ib hib hbRes hbRd
  exact ⟨h1, h2, h3, h4⟩

private theorem collectTaskScratchWriters_complete
    (k : Nat) (b : VerifiedDramAccess) (accs : Array VerifiedDramAccess) :
    ∀ rem j acc, rem = accs.size - j →
      (∀ x ∈ acc.toList, x ∈ (collectTaskScratchWriters k b accs j acc).toList) ∧
      (∀ ia, j ≤ ia → ia < accs.size →
        let a := accs[ia]!
        a.resource = .scratch → a.port = .resDma → a.isWrite = true →
        vIntervalsOverlap a.lo a.hi b.lo b.hi = true →
        (k, a) ∈ (collectTaskScratchWriters k b accs j acc).toList) := by
  intro rem; induction rem with
  | zero =>
    intro j acc hrem; have hnot := not_lt_of_sub_eq_zero hrem
    unfold collectTaskScratchWriters; simp only [hnot, ↓reduceDIte]
    exact ⟨fun _ hx => hx, fun ia hle hlt => absurd (Nat.lt_of_le_of_lt hle hlt) hnot⟩
  | succ r ih =>
    intro j acc hrem; have hj : j < accs.size := lt_of_sub_eq_succ hrem
    unfold collectTaskScratchWriters; simp only [hj, ↓reduceDIte]
    let acc' :=
      if accs[j].resource == .scratch && accs[j].port == .resDma &&
         accs[j].isWrite && vIntervalsOverlap accs[j].lo accs[j].hi b.lo b.hi then
        acc.push (k, accs[j])
      else acc
    rcases ih (j + 1) acc' (sub_succ_eq hrem) with ⟨hMono, hComp⟩
    constructor
    · intro x hx; apply hMono
      by_cases hc : (accs[j].resource == .scratch && accs[j].port == .resDma &&
          accs[j].isWrite && vIntervalsOverlap accs[j].lo accs[j].hi b.lo b.hi) = true
      · simp only [acc', hc, ↓reduceIte, Array.toList_push, List.mem_append]; exact Or.inl hx
      · simp only [acc', hc, Bool.false_eq_true, ↓reduceIte]; exact hx
    · intro ia hle hlt hRes hPort hWr hOv
      by_cases hEq : ia = j
      · subst hEq; have haEq : accs[ia]! = accs[ia] := getElem!_pos accs ia hj
        have hc : (accs[ia].resource == .scratch && accs[ia].port == .resDma &&
            accs[ia].isWrite && vIntervalsOverlap accs[ia].lo accs[ia].hi b.lo b.hi) = true := by
          rw [← haEq, hRes, hPort, hWr, hOv]; rfl
        apply hMono
        simp only [acc', hc, ↓reduceIte, Array.toList_push, List.mem_append, List.mem_singleton]
        exact Or.inr (by rw [haEq])
      · exact hComp ia (succ_le_of_le_ne hle hEq) hlt hRes hPort hWr hOv

private theorem collectPriorScratchWriters_complete
    (fps : Array VerifiedTaskFootprint) (b : VerifiedDramAccess) (hi : Nat) :
    ∀ rem k acc, rem = hi - k →
      (∀ x ∈ acc.toList, x ∈ (collectPriorScratchWriters fps b k hi acc).toList) ∧
      (∀ p, k ≤ p → p < hi → ∀ a ∈ fps[p]!.dramAccesses.toList,
        a.resource = .scratch → a.port = .resDma → a.isWrite = true →
        vIntervalsOverlap a.lo a.hi b.lo b.hi = true →
        (p, a) ∈ (collectPriorScratchWriters fps b k hi acc).toList) := by
  intro rem; induction rem with
  | zero =>
    intro k acc hrem; have hnot := not_lt_of_sub_eq_zero hrem
    unfold collectPriorScratchWriters; simp only [hnot, ↓reduceDIte]
    exact ⟨fun _ hx => hx, fun p hle hlt => absurd (Nat.lt_of_le_of_lt hle hlt) hnot⟩
  | succ r ih =>
    intro k acc hrem; have hk : k < hi := lt_of_sub_eq_succ hrem
    unfold collectPriorScratchWriters; simp only [hk, ↓reduceDIte]
    rcases collectTaskScratchWriters_complete k b fps[k]!.dramAccesses
      fps[k]!.dramAccesses.size 0 acc (Nat.sub_zero _).symm with ⟨hTMono, hTComp⟩
    rcases ih (k + 1) (collectTaskScratchWriters k b fps[k]!.dramAccesses 0 acc) (sub_succ_eq hrem) with ⟨hPMono, hPComp⟩
    refine ⟨fun x hx => hPMono x (hTMono x hx), fun p hle hlt a ha hRes hPort hWr hOv => ?_⟩
    by_cases hEq : p = k
    · subst hEq; obtain ⟨ia, hia', haBang⟩ := array_mem_toList_getElem! ha
      exact hPMono _ (haBang ▸ hTComp ia (Nat.zero_le ia) hia'
        (haBang.symm ▸ hRes) (haBang.symm ▸ hPort) (haBang.symm ▸ hWr) (haBang.symm ▸ hOv))
    · exact hPComp p (succ_le_of_le_ne hle hEq) hlt a ha hRes hPort hWr hOv

/-- BAR 3 scratch `depDist` freshness guaranteed directly by `verifyScratchReadIntegrity`:
    for every BAR 3 scratch read `b` of task `i` and every earlier overlapping BAR 3 scratch
    `resDma` writer `(p, a)` (`p < i`), `src1Dma` and `src2Dma` satisfy `depDist < i` and
    `p ≤ i - 1 - depDist`. -/
theorem verifyScratchReadIntegrity_depDist_fresh
    (fps : Array VerifiedTaskFootprint)
    (hok : verifyScratchReadIntegrity fps = .ok ())
    (i : Nat) (hi : i < fps.size)
    (b : VerifiedDramAccess) (hb : b ∈ fps[i]!.dramAccesses.toList)
    (hbRes : b.resource = .scratch) (hbRd : b.isWrite = false)
    (p : Nat) (hp : p < i)
    (a : VerifiedDramAccess) (ha : a ∈ fps[p]!.dramAccesses.toList)
    (haRes : a.resource = .scratch) (haPort : a.port = .resDma) (haWr : a.isWrite = true)
    (hOv : vIntervalsOverlap a.lo a.hi b.lo b.hi = true) :
    (b.port = .src1Dma → fps[i]!.sync.src1DepDist < i ∧ p ≤ i - 1 - fps[i]!.sync.src1DepDist) ∧
    (b.port = .src2Dma → fps[i]!.sync.src2DepDist < i ∧ p ≤ i - 1 - fps[i]!.sync.src2DepDist) := by
  obtain ⟨ib, hib', hbBang⟩ := array_mem_toList_getElem! hb
  have hFresh := (verifyScratchReadIntegrity_at fps hok i hi ib hib' (hbBang ▸ hbRes) (hbBang ▸ hbRd)).2.2.2.2.2
  rw [hbBang] at hFresh
  obtain ⟨idx, hidx', hIdxBang⟩ := array_mem_toList_getElem!
    ((collectPriorScratchWriters_complete fps b i i 0 #[] (Nat.sub_zero i).symm).2 p (Nat.zero_le p) hp a ha haRes haPort haWr hOv)
  have hRes := hFresh idx hidx'; rwa [hIdxBang] at hRes

/-- BAR 3 scratch `depDist` freshness guaranteed directly by `verifyProgramHazards`. -/
theorem verifyProgramHazards_scratch_depDist_fresh
    (fps : Array VerifiedTaskFootprint)
    (hok : verifyProgramHazards fps = .ok ())
    (i : Nat) (hi : i < fps.size)
    (b : VerifiedDramAccess) (hb : b ∈ fps[i]!.dramAccesses.toList)
    (hbRes : b.resource = .scratch) (hbRd : b.isWrite = false)
    (p : Nat) (hp : p < i)
    (a : VerifiedDramAccess) (ha : a ∈ fps[p]!.dramAccesses.toList)
    (haRes : a.resource = .scratch) (haPort : a.port = .resDma) (haWr : a.isWrite = true)
    (hOv : vIntervalsOverlap a.lo a.hi b.lo b.hi = true) :
    (b.port = .src1Dma → fps[i]!.sync.src1DepDist < i ∧ p ≤ i - 1 - fps[i]!.sync.src1DepDist) ∧
    (b.port = .src2Dma → fps[i]!.sync.src2DepDist < i ∧ p ≤ i - 1 - fps[i]!.sync.src2DepDist) :=
  verifyScratchReadIntegrity_depDist_fresh fps (verifyProgramHazards_phases hok).2.1 i hi b hb hbRes hbRd p hp a ha haRes haPort haWr hOv

private theorem checkRange_mono {lo hi : Nat} {f g : Nat → Except String Unit}
    (hf : checkRange lo hi f = .ok ())
    (himp : ∀ i, lo ≤ i → i < hi → f i = .ok () → g i = .ok ()) :
    checkRange lo hi g = .ok () := by
  have haux : ∀ r lo, r = hi - lo → checkRange lo hi f = .ok () →
      (∀ i, lo ≤ i → i < hi → f i = .ok () → g i = .ok ()) →
      checkRange lo hi g = .ok () := by
    intro r
    induction r with
    | zero =>
      intro lo hd _ _
      unfold checkRange
      rw [dite_eq_right (not_lt_of_sub_eq_zero hd)]
    | succ r ih =>
      intro lo hd hchk hi'
      have hlt : lo < hi := lt_of_sub_eq_succ hd
      unfold checkRange at hchk ⊢
      rw [dite_eq_left hlt] at hchk ⊢
      cases hflo : f lo with
      | error _ => rw [hflo] at hchk; cases hchk
      | ok u =>
        cases u; rw [hflo] at hchk
        rw [hi' lo (Nat.le_refl lo) hlt hflo]
        exact ih (lo + 1) (sub_succ_eq hd) hchk fun i hlo hhi =>
          hi' i (Nat.le_trans (Nat.le_succ lo) hlo) hhi
  exact haux (hi - lo) lo rfl hf himp

/-- `vSrc2Kind` on any target implies `vSrc2Kind .h17` (H16 is strictly stricter). -/
theorem vSrc2Kind_imp_h17 (target : Target) (fps : Array VerifiedTaskFootprint)
    (hbEq : Nat → Nat → Bool) (k i : Nat)
    (h : vSrc2Kind target fps hbEq k i = true) :
    vSrc2Kind .h17 fps hbEq k i = true := by
  cases target with
  | h17 => exact h
  | h16 =>
    unfold vSrc2Kind at h
    have hF : (Target.h16 == Target.h17) = false := rfl
    rw [hF] at h; simp at h

/-- `vL2PairOrdered` on any target implies `vL2PairOrdered` on `.h17`. -/
theorem vL2PairOrdered_imp_h17
    (fps : Array VerifiedTaskFootprint) (hbTbl hblTbl : Array (Array Bool))
    (latestNe latestPe : Option Nat) (k i : Nat) (a b : VerifiedL2Access)
    (target : Target)
    (h : vL2PairOrdered fps hbTbl hblTbl latestNe latestPe k i a b target = true) :
    vL2PairOrdered fps hbTbl hblTbl latestNe latestPe k i a b .h17 = true := by
  cases target with
  | h17 => exact h
  | h16 =>
    unfold vL2PairOrdered at h ⊢; dsimp only at h ⊢
    cases hC : (fps[i]!.engine == .pe && (b.role == .src2Stage || b.role == .src2L2)) with
    | false =>
      rw [hC] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h
    | true =>
      rw [hC] at h; simp only [↓reduceIte, Bool.or_eq_true] at h ⊢
      rcases h with ((h1 | h2) | h3) | h4
      · exact Or.inl (Or.inl (Or.inl h1))
      · exact Or.inl (Or.inl (Or.inr h2))
      · exact Or.inl (Or.inr (vSrc2Kind_imp_h17 .h16 fps _ k i h3))
      · exact Or.inr h4

/-- `vDramPairOrdered` on any target implies `vDramPairOrdered` on `.h17`. -/
theorem vDramPairOrdered_imp_h17
    (fps : Array VerifiedTaskFootprint) (hbTbl : Array (Array Bool))
    (latestPe : Option Nat) (k i : Nat) (a b : VerifiedDramAccess)
    (target : Target)
    (h : vDramPairOrdered fps hbTbl latestPe k i a b target = true) :
    vDramPairOrdered fps hbTbl latestPe k i a b .h17 = true := by
  cases target with
  | h17 => exact h
  | h16 =>
    unfold vDramPairOrdered at h ⊢; dsimp only at h ⊢
    cases h1 : (b.port == .kernel) with
    | true => rw [h1] at h; simp only [↓reduceIte] at h ⊢; exact h
    | false =>
      rw [h1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases h2 : (fps[i]!.engine == .ne && b.port == .src1Dma) with
      | true => rw [h2] at h; simp only [↓reduceIte] at h ⊢; exact h
      | false =>
        rw [h2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases h3 : (fps[i]!.engine == .pe && b.port == .src2Dma) with
        | false => rw [h3] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h
        | true =>
          rw [h3] at h; simp only [↓reduceIte, Bool.or_eq_true] at h ⊢
          rcases h with (ha | hb) | hc
          · exact Or.inl (Or.inl (vSrc2Kind_imp_h17 .h16 fps _ k i ha))
          · exact Or.inl (Or.inr hb)
          · exact Or.inr hc

/-- Monotonicity of `verifyPairwiseHazards`: acceptance on any target implies acceptance on `.h17`. -/
theorem verifyPairwiseHazards_imp_h17
    (fps : Array VerifiedTaskFootprint)
    (hbTbl hblTbl : Array (Array Bool))
    (latestNeArr latestPeArr : Array (Option Nat))
    (target : Target)
    (hok : verifyPairwiseHazards fps hbTbl hblTbl latestNeArr latestPeArr target = .ok ()) :
    verifyPairwiseHazards fps hbTbl hblTbl latestNeArr latestPeArr .h17 = .ok () := by
  unfold verifyPairwiseHazards at hok ⊢
  refine checkRange_mono hok fun i _ _ hiOk => ?_
  refine checkRange_mono hiOk fun k _ _ hkOk => ?_
  obtain ⟨⟨⟩, hL2, hDram⟩ := except_bind_ok hkOk
  have hL2' : checkRange 0 fps[k]!.l2Accesses.size (fun ia =>
      let a := fps[k]!.l2Accesses[ia]!
      checkRange 0 fps[i]!.l2Accesses.size fun ib =>
        let b := fps[i]!.l2Accesses[ib]!
        if (a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi then
          if !vL2PairOrdered fps hbTbl hblTbl latestNeArr[i]! latestPeArr[i]! k i a b .h17 then
            let xeTag := if fps[k]!.engine != fps[i]!.engine then " [XE cross-engine]" else ""
            let src2Tag := if fps[i]!.engine == .pe && (b.role == .src2Stage || b.role == .src2L2) then " [src2AheadPE]" else ""
            let stageAheadTag := if b.role == .src1Stage && a.role == .resStage then " [srcStageAhead]" else ""
            let mbL2Tag := if fps[k]!.isMultiBatch && a.role == .resL2 then " [multiBatchL2]" else ""
            .error s!"S5 L2 hazard{xeTag}{src2Tag}{stageAheadTag}{mbL2Tag}: unordered conflict between task {k} ({a.role.name} [{toHex a.lo}, {toHex a.hi})) and task {i} ({b.role.name} [{toHex b.lo}, {toHex b.hi}))"
          else .ok ()
        else .ok ()) = .ok () := by
    refine checkRange_mono hL2 fun ia _ _ hiaOk => checkRange_mono hiaOk fun ib _ _ hibOk => ?_
    dsimp only at hibOk ⊢
    split at hibOk
    · rename_i hOv
      rw [ite_eq_left hOv]
      have hOrd : vL2PairOrdered fps hbTbl hblTbl latestNeArr[i]! latestPeArr[i]! k i
          fps[k]!.l2Accesses[ia]! fps[i]!.l2Accesses[ib]! target = true := by
        cases h : vL2PairOrdered fps hbTbl hblTbl latestNeArr[i]! latestPeArr[i]! k i
            fps[k]!.l2Accesses[ia]! fps[i]!.l2Accesses[ib]! target with
        | true => rfl
        | false => rw [h] at hibOk; cases hibOk
      rw [vL2PairOrdered_imp_h17 _ _ _ _ _ _ _ _ _ target hOrd]; rfl
    · rename_i hOv
      rw [ite_eq_right hOv]
  have hDram' : checkRange 0 fps[k]!.dramAccesses.size (fun ia =>
      let a := fps[k]!.dramAccesses[ia]!
      checkRange 0 fps[i]!.dramAccesses.size fun ib =>
        let b := fps[i]!.dramAccesses[ib]!
        if a.resource == b.resource && (a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi then
          if !vDramPairOrdered fps hbTbl latestPeArr[i]! k i a b .h17 then
            let kindTag :=
              if b.port == .kernel then " [kernelRaw]"
              else if fps[i]!.engine == .ne && b.port == .src1Dma then " [srcReadNE]"
              else if fps[i]!.engine == .pe && b.port == .src2Dma then " [src2AheadPE]"
              else if !a.isWrite && b.isWrite then " [DRAM WAR]"
              else if a.isWrite && b.isWrite then " [DRAM WAW]"
              else " [DRAM RAW]"
            .error s!"S5 DRAM hazard{kindTag}: unordered conflict on {a.resource.name} between task {k} ({a.port.name} [{toHex a.lo}, {toHex a.hi})) and task {i} ({b.port.name} [{toHex b.lo}, {toHex b.hi}))"
          else if a.resource == .scratch && a.isWrite && !b.isWrite then
            if b.port == .src1Dma && !(fps[i]!.sync.src1DepKind == 1 || fps[i]!.sync.src1DepKind == 2) then
              .error s!"S5 DRAM scratch coherence: task {i} src1Dma reading scratch [{toHex b.lo}, {toHex b.hi}) written by task {k} must set 0x4d00 depKind to 1 or 2 (got {fps[i]!.sync.src1DepKind})"
            else if b.port == .src2Dma && !(fps[i]!.sync.src2DepKind == 1 || fps[i]!.sync.src2DepKind == 2) then
              .error s!"S5 DRAM scratch coherence: task {i} src2Dma reading scratch [{toHex b.lo}, {toHex b.hi}) written by task {k} must set 0x4d04 depKind to 1 or 2 (got {fps[i]!.sync.src2DepKind})"
            else .ok ()
          else .ok ()
        else .ok ()) = .ok () := by
    refine checkRange_mono hDram fun ia _ _ hiaOk => checkRange_mono hiaOk fun ib _ _ hibOk => ?_
    dsimp only at hibOk ⊢
    split at hibOk
    · rename_i hOv
      rw [ite_eq_left hOv]
      have hOrd : vDramPairOrdered fps hbTbl latestPeArr[i]! k i
          fps[k]!.dramAccesses[ia]! fps[i]!.dramAccesses[ib]! target = true := by
        cases h : vDramPairOrdered fps hbTbl latestPeArr[i]! k i
            fps[k]!.dramAccesses[ia]! fps[i]!.dramAccesses[ib]! target with
        | true => rfl
        | false => rw [h] at hibOk; cases hibOk
      rw [hOrd] at hibOk
      rw [vDramPairOrdered_imp_h17 _ _ _ _ _ _ _ target hOrd]
      exact hibOk
    · rename_i hOv
      rw [ite_eq_right hOv]
  exact ProofHelpers.except_bind_eq_ok hL2' hDram'

/-- Monotonicity of `verifyProgramHazards`: acceptance on any target implies acceptance on `.h17`. -/
theorem verifyProgramHazards_weaken_h17
    (fps : Array VerifiedTaskFootprint) (target : Target)
    (hok : verifyProgramHazards fps target = .ok ()) :
    verifyProgramHazards fps .h17 = .ok () := by
  unfold verifyProgramHazards at hok ⊢; dsimp only at hok ⊢
  obtain ⟨⟨⟩, h1, hok⟩ := except_bind_ok hok
  obtain ⟨⟨⟩, h2, hok⟩ := except_bind_ok hok
  rw [h1]; dsimp only [Bind.bind, Except.bind]
  rw [verifyPairwiseHazards_imp_h17 _ _ _ _ _ target h2]
  exact hok

end Vane.Proofs
