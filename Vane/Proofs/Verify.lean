module

public import Vane.Verify
import all Vane.Verify
import Vane.Proofs.Alloc
import Vane.Proofs.DmaView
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

/-- `vIntervalsOverlap` is symmetric. -/
theorem vIntervalsOverlap_symm (lo1 hi1 lo2 hi2 : Nat) :
    vIntervalsOverlap lo1 hi1 lo2 hi2 = vIntervalsOverlap lo2 hi2 lo1 hi1 := by
  unfold vIntervalsOverlap
  exact Bool.and_comm _ _

/-- `vIntervalsOverlap` is irreflexive on empty intervals (`hi ≤ lo`). -/
theorem vIntervalsOverlap_irrefl_empty (lo hi : Nat) (hempty : hi ≤ lo) :
    vIntervalsOverlap lo hi lo hi = false := by
  unfold vIntervalsOverlap
  have h : ¬ (lo < hi) := by omega
  simp [h]

/-- Whenever two half-open intervals `[lo1, hi1)` and `[lo2, hi2)` share any byte address `a`,
    `vIntervalsOverlap lo1 hi1 lo2 hi2 = true` unconditionally. -/
theorem vIntervalsOverlap_of_witness (lo1 hi1 lo2 hi2 : Nat)
    (hw : ∃ a, lo1 ≤ a ∧ a < hi1 ∧ lo2 ≤ a ∧ a < hi2) :
    vIntervalsOverlap lo1 hi1 lo2 hi2 = true := by
  rcases hw with ⟨a, h1, h2, h3, h4⟩
  unfold vIntervalsOverlap
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- Exact witness characterization for non-empty intervals: `vIntervalsOverlap lo1 hi1 lo2 hi2 = true`
    iff there exists a byte address `a` belonging to both `[lo1, hi1)` and `[lo2, hi2)`. -/
theorem vIntervalsOverlap_iff_witness (lo1 hi1 lo2 hi2 : Nat)
    (hne1 : lo1 < hi1) (hne2 : lo2 < hi2) :
    vIntervalsOverlap lo1 hi1 lo2 hi2 = true ↔
      ∃ a, lo1 ≤ a ∧ a < hi1 ∧ lo2 ≤ a ∧ a < hi2 := by
  constructor
  · intro h
    unfold vIntervalsOverlap at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨max lo1 lo2, by omega, by omega, by omega, by omega⟩
  · exact vIntervalsOverlap_of_witness lo1 hi1 lo2 hi2

/-- Contrapositive soundness: if `vIntervalsOverlap` returns `false`, no byte address `a`
    lies inside both `[lo1, hi1)` and `[lo2, hi2)`. -/
theorem no_shared_byte_of_not_vIntervalsOverlap (lo1 hi1 lo2 hi2 : Nat)
    (h : vIntervalsOverlap lo1 hi1 lo2 hi2 = false) :
    ∀ a, ¬ (lo1 ≤ a ∧ a < hi1 ∧ lo2 ≤ a ∧ a < hi2) := by
  intro a ha
  have ht := vIntervalsOverlap_of_witness lo1 hi1 lo2 hi2 ⟨a, ha⟩
  rw [h] at ht
  cases ht

/-- Every direct whole-task happens-before edge `stepHB fps j i` is strictly forward (`j < i`). -/
theorem stepHB_fwd (fps : Array VerifiedTaskFootprint) (j i : Nat)
    (h : stepHB fps j i = true) : j < i := by
  unfold stepHB at h
  split at h
  · cases h
  · rename_i hc
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or,
               Classical.not_not] at hc
    exact hc.1

/-- Every direct L2 happens-before edge `stepHBL fps j i` is strictly forward (`j < i`). -/
theorem stepHBL_fwd (fps : Array VerifiedTaskFootprint) (j i : Nat)
    (h : stepHBL fps j i = true) : j < i := by
  unfold stepHBL at h
  split at h
  · cases h
  · rename_i hc
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or,
               Classical.not_not] at hc
    exact hc.1

/-- Every direct whole-task HB edge implies an L2 HBL edge. -/
theorem stepHB_imp_stepHBL (fps : Array VerifiedTaskFootprint) (j i : Nat)
    (h : stepHB fps j i = true) : stepHBL fps j i = true := by
  have hlt : j < i ∧ i < fps.size := by
    unfold stepHB at h
    split at h
    · cases h
    · rename_i hc
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or,
                 Classical.not_not] at hc
      exact hc
  unfold stepHBL
  have hnot : (!(decide (j < i) && decide (i < fps.size))) = false := by simp [hlt.1, hlt.2]
  rw [hnot]
  simp [h]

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
    ¬ HappensBefore fps i i := fun h =>
  Nat.lt_irrefl i (happensBefore_lt fps h)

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
      rem = n - i →
      i ≤ n →
      neArr.size = i →
      peArr.size = i →
      lastNe = vLatestEngBefore fps .ne i →
      lastPe = vLatestEngBefore fps .pe i →
      (∀ j < i, neArr[j]! = vLatestEngBefore fps .ne j) →
      (∀ j < i, peArr[j]! = vLatestEngBefore fps .pe j) →
      let res := vLatestEngArraysAux fps n i lastNe lastPe neArr peArr
      res.1.size = n ∧ res.2.size = n ∧
      (∀ j < n, res.1[j]! = vLatestEngBefore fps .ne j) ∧
      (∀ j < n, res.2[j]! = vLatestEngBefore fps .pe j) := by
  intro rem
  induction rem with
  | zero =>
    intro i lastNe lastPe neArr peArr hrem hiLe hneSz hpeSz _ _ hnePre hpePre
    have hiEq : i = n := by omega
    subst hiEq
    unfold vLatestEngArraysAux
    simp only [Nat.lt_irrefl, ↓reduceDIte]
    exact ⟨hneSz, hpeSz, hnePre, hpePre⟩
  | succ r ih =>
    intro i lastNe lastPe neArr peArr hrem hiLe hneSz hpeSz hlastNe hlastPe hnePre hpePre
    have hlt : i < n := by omega
    unfold vLatestEngArraysAux
    simp only [hlt, ↓reduceDIte]
    have hnePre' : ∀ j < i + 1, (neArr.push lastNe)[j]! = vLatestEngBefore fps .ne j := by
      intro j hj
      by_cases hji : j < i
      · have h1 : j < (neArr.push lastNe).size := by rw [Array.size_push]; omega
        have h2 : j < neArr.size := by omega
        rw [getElem!_pos (neArr.push lastNe) j h1, Array.getElem_push_lt h2,
            ← getElem!_pos neArr j h2]
        exact hnePre j hji
      · have hjEq : j = i := by omega
        subst j
        have h1 : i < (neArr.push lastNe).size := by rw [Array.size_push]; omega
        rw [getElem!_pos (neArr.push lastNe) i h1]
        have hgetPush : (neArr.push lastNe)[i] = lastNe := by
          simp [Array.getElem_push, hneSz]
        rw [hgetPush, hlastNe]
    have hpePre' : ∀ j < i + 1, (peArr.push lastPe)[j]! = vLatestEngBefore fps .pe j := by
      intro j hj
      by_cases hji : j < i
      · have h1 : j < (peArr.push lastPe).size := by rw [Array.size_push]; omega
        have h2 : j < peArr.size := by omega
        rw [getElem!_pos (peArr.push lastPe) j h1, Array.getElem_push_lt h2,
            ← getElem!_pos peArr j h2]
        exact hpePre j hji
      · have hjEq : j = i := by omega
        subst j
        have h1 : i < (peArr.push lastPe).size := by rw [Array.size_push]; omega
        rw [getElem!_pos (peArr.push lastPe) i h1]
        have hgetPush : (peArr.push lastPe)[i] = lastPe := by
          simp [Array.getElem_push, hpeSz]
        rw [hgetPush, hlastPe]
    have hnextEq :
        (match fps[i]? with
         | some fp => match fp.engine with | .ne => (some i, lastPe) | .pe => (lastNe, some i)
         | none => (lastNe, lastPe)) =
        (vLatestEngBefore fps .ne (i + 1), vLatestEngBefore fps .pe (i + 1)) := by
      unfold vLatestEngBefore
      cases hget : fps[i]? with
      | none => simp [hlastNe, hlastPe]
      | some fp =>
        cases heng : fp.engine with
        | ne =>
          simp [heng, hlastPe, show (Engine.ne == Engine.ne) = true from rfl,
                show (Engine.ne == Engine.pe) = false from rfl]
        | pe =>
          simp [heng, hlastNe, show (Engine.pe == Engine.pe) = true from rfl,
                show (Engine.pe == Engine.ne) = false from rfl]
    have hneNext :
        (match fps[i]? with
         | some fp => match fp.engine with | .ne => (some i, lastPe) | .pe => (lastNe, some i)
         | none => (lastNe, lastPe)).1 = vLatestEngBefore fps .ne (i + 1) :=
      congrArg Prod.fst hnextEq
    have hpeNext :
        (match fps[i]? with
         | some fp => match fp.engine with | .ne => (some i, lastPe) | .pe => (lastNe, some i)
         | none => (lastNe, lastPe)).2 = vLatestEngBefore fps .pe (i + 1) :=
      congrArg Prod.snd hnextEq
    exact ih (i + 1) _ _ (neArr.push lastNe) (peArr.push lastPe)
      (by omega) (by omega) (by rw [Array.size_push]; omega) (by rw [Array.size_push]; omega)
      hneNext hpeNext hnePre' hpePre'

private theorem vLatestEngArrays_eq (fps : Array VerifiedTaskFootprint) :
    (vLatestEngArrays fps).1.size = fps.size ∧
    (vLatestEngArrays fps).2.size = fps.size ∧
    (∀ i < fps.size, (vLatestEngArrays fps).1[i]! = vLatestEngBefore fps .ne i) ∧
    (∀ i < fps.size, (vLatestEngArrays fps).2[i]! = vLatestEngBefore fps .pe i) := by
  unfold vLatestEngArrays
  exact vLatestEngArraysAux_spec fps fps.size fps.size 0 none none
    (Array.mkEmpty fps.size) (Array.mkEmpty fps.size)
    (by omega) (by omega) (by simp) (by simp) rfl rfl
    (fun j hj => by omega) (fun j hj => by omega)

/-- Soundness and completeness of the production HB reachability table in `buildHBReachTables`:
    for every `i < fps.size`, `reachB (buildHBReachTables fps).1 k i = true` iff `HappensBefore fps k i`. -/
theorem buildHBReachTables_hb_iff (fps : Array VerifiedTaskFootprint) (k i : Nat) (hi : i < fps.size) :
    reachB (buildHBReachTables fps).1 k i = true ↔ HappensBefore fps k i := by
  obtain ⟨_, _, _, hpeArr⟩ := vLatestEngArrays_eq fps
  unfold buildHBReachTables
  dsimp only
  have hstepEq :
      (fun j i =>
        if j < i && i < fps.size then
          ((Array.ofFn (n := fps.size) fun iFin =>
            let i := iFin.val
            let ti := fps[i]!
            let latestPe := (vLatestEngArrays fps).2[i]!
            Array.ofFn (n := i) fun jFin =>
              let j := jFin.val
              let tj := fps[j]!
              let w5 := tj.engine == .ne && ti.sync.src1WaitNe5
              let wPe := tj.engine == .pe && latestPe == some j && ti.sync.src1WaitPe22
              w5 || wPe)[i]!)[j]!
        else false) = stepHB fps := by
    funext a b
    unfold stepHB
    by_cases hab : a < b ∧ b < fps.size
    · have hcond : (decide (a < b) && decide (b < fps.size)) = true := by simp [hab.1, hab.2]
      simp only [hcond, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
      have hbSz : b < (Array.ofFn (n := fps.size) fun iFin : Fin fps.size =>
          let i := iFin.val
          let ti := fps[i]!
          let latestPe := (vLatestEngArrays fps).2[i]!
          Array.ofFn (n := i) fun jFin : Fin i =>
            let j := jFin.val
            let tj := fps[j]!
            let w5 := tj.engine == .ne && ti.sync.src1WaitNe5
            let wPe := tj.engine == .pe && latestPe == some j && ti.sync.src1WaitPe22
            w5 || wPe).size := by
        rw [Array.size_ofFn]; exact hab.2
      rw [getElem!_pos _ b hbSz, Array.getElem_ofFn]
      have haSz : a < (Array.ofFn (n := b) fun jFin : Fin b =>
          let j := jFin.val
          let tj := fps[j]!
          let w5 := tj.engine == .ne && fps[b]!.sync.src1WaitNe5
          let wPe := tj.engine == .pe && (vLatestEngArrays fps).2[b]! == some j && fps[b]!.sync.src1WaitPe22
          w5 || wPe).size := by
        rw [Array.size_ofFn]; exact hab.1
      rw [getElem!_pos _ a haSz, Array.getElem_ofFn]
      simp only [hpeArr b hab.2]
    · have hcond : (decide (a < b) && decide (b < fps.size)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        by_cases h1 : a < b
        · right; intro h2; exact hab ⟨h1, h2⟩
        · left; exact h1
      simp [hcond]
  rw [hstepEq]
  exact reachB_iff (stepHB fps) (stepHB_fwd fps) fps.size k i hi

/-- Soundness and completeness of the production L2 HBL reachability table in `buildHBReachTables`:
    for every `i < fps.size`, `reachB (buildHBReachTables fps).2 k i = true` iff `HappensBeforeL2 fps k i`. -/
theorem buildHBReachTables_hbl_iff (fps : Array VerifiedTaskFootprint) (k i : Nat) (hi : i < fps.size) :
    reachB (buildHBReachTables fps).2 k i = true ↔ HappensBeforeL2 fps k i := by
  obtain ⟨_, _, hneArr, hpeArr⟩ := vLatestEngArrays_eq fps
  unfold buildHBReachTables
  dsimp only
  have hstepEq :
      (fun j i =>
        if j < i && i < fps.size then
          ((Array.ofFn (n := fps.size) fun iFin =>
            let i := iFin.val
            let ti := fps[i]!
            let latestNe := (vLatestEngArrays fps).1[i]!
            let latestPe := (vLatestEngArrays fps).2[i]!
            let hbRow := (Array.ofFn (n := fps.size) fun iFin =>
              let i := iFin.val
              let ti := fps[i]!
              let latestPe := (vLatestEngArrays fps).2[i]!
              Array.ofFn (n := i) fun jFin =>
                let j := jFin.val
                let tj := fps[j]!
                let w5 := tj.engine == .ne && ti.sync.src1WaitNe5
                let wPe := tj.engine == .pe && latestPe == some j && ti.sync.src1WaitPe22
                w5 || wPe)[i]!
            Array.ofFn (n := i) fun jFin =>
              let j := jFin.val
              hbRow[j]! || (ti.engine == .ne && latestNe == some j) || (ti.engine == .pe && latestPe == some j))[i]!)[j]!
        else false) = stepHBL fps := by
    funext a b
    unfold stepHBL stepHB
    by_cases hab : a < b ∧ b < fps.size
    · have hcond : (decide (a < b) && decide (b < fps.size)) = true := by simp [hab.1, hab.2]
      simp only [hcond, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
      rw [getElem!_pos _ b (by rw [Array.size_ofFn]; exact hab.2), Array.getElem_ofFn,
          getElem!_pos _ a (by rw [Array.size_ofFn]; exact hab.1), Array.getElem_ofFn,
          getElem!_pos _ b (by rw [Array.size_ofFn]; exact hab.2), Array.getElem_ofFn,
          getElem!_pos _ a (by rw [Array.size_ofFn]; exact hab.1), Array.getElem_ofFn]
      simp only [hneArr b hab.2, hpeArr b hab.2]
    · have hcond : (decide (a < b) && decide (b < fps.size)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        by_cases h1 : a < b
        · right; intro h2; exact hab ⟨h1, h2⟩
        · left; exact h1
      simp [hcond]
  rw [hstepEq]
  exact reachB_iff (stepHBL fps) (stepHBL_fwd fps) fps.size k i hi

private theorem checkRange_ok {lo hi : Nat} {f : Nat → Except String Unit}
    (h : checkRange lo hi f = .ok ()) :
    ∀ i, lo ≤ i → i < hi → f i = .ok () := by
  intro i hlo hhi
  have haux : ∀ d lo, d = hi - lo → checkRange lo hi f = .ok () → lo ≤ i → i < hi → f i = .ok () := by
    intro d
    induction d with
    | zero => intro lo hd _ _ _; omega
    | succ r ih =>
      intro lo hd hchk hlo' hhi'
      have hlt : lo < hi := by omega
      unfold checkRange at hchk
      simp only [hlt, ↓reduceDIte] at hchk
      cases hflo : f lo with
      | error e => simp [hflo] at hchk
      | ok u =>
        cases u
        simp only [hflo] at hchk
        by_cases hEq : i = lo
        · subst hEq; exact hflo
        · exact ih (lo + 1) (by omega) hchk (by omega) hhi'
  exact haux (hi - lo) lo rfl h hlo hhi

private theorem barResource_beq_eq {a b : BarResource} (h : (a == b) = true) : a = b := by
  cases a with
  | surface i1 s1 =>
    cases b with
    | surface i2 s2 =>
      change ((i1 == i2) && (s1 == s2)) = true at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, h.2]
    | scratch => cases h
    | kernel => cases h
  | scratch => cases b <;> first | rfl | cases h
  | kernel => cases b <;> first | rfl | cases h

private theorem dramAccessPort_beq_eq {a b : DramAccessPort} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem l2AccessRole_beq_eq {a b : L2AccessRole} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem engine_beq_eq {a b : Engine} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem barResource_beq_self (a : BarResource) : (a == a) = true := by
  cases a with
  | surface i s => change ((i == i) && (s == s)) = true; simp
  | scratch => rfl
  | kernel => rfl

private theorem dramAccessPort_beq_self (a : DramAccessPort) : (a == a) = true := by
  cases a <;> rfl

private theorem l2AccessRole_beq_self (a : L2AccessRole) : (a == a) = true := by
  cases a <;> rfl

private theorem engine_beq_self (a : Engine) : (a == a) = true := by
  cases a <;> rfl

private theorem reachB_lt_size (tbl : Array (Array Bool)) (k p : Nat)
    (h : reachB tbl k p = true) : p < tbl.size := by
  unfold reachB at h
  cases hget : tbl[p]? with
  | none => simp [hget] at h
  | some _ =>
    cases Nat.lt_or_ge p tbl.size with
    | inl hlt => exact hlt
    | inr hge =>
      have hnone : tbl[p]? = none := Array.getElem?_eq_none hge
      rw [hnone] at hget
      cases hget

private theorem except_if_throw_bind_ok {α : Type} {c : Prop} [Decidable c] {e : String}
    {k : Unit → Except String α} {v : α}
    (h : ((if c then throw e else pure ()) >>= k) = .ok v) : ¬ c ∧ k () = .ok v := by
  by_cases hc : c
  · simp [hc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp [hc, pure, Except.pure, bind, Except.bind] at h
    exact ⟨hc, h⟩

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
  unfold verifyProgramHazards at hok
  dsimp only at hok
  obtain ⟨⟨⟩, _, hok⟩ := except_bind_ok hok
  obtain ⟨⟨⟩, _, hok⟩ := except_bind_ok hok
  obtain ⟨⟨⟩, _, h4⟩ := except_bind_ok hok
  unfold verifyIntraTaskScratch at h4
  intro a b haRes hbRes hwr x hx
  have checkPair : ∀ p q, p < q → q < fps[i]!.dramAccesses.size →
      let ap := fps[i]!.dramAccesses[p]!
      let bq := fps[i]!.dramAccesses[q]!
      ap.resource = .scratch → bq.resource = .scratch → (ap.isWrite = true ∨ bq.isWrite = true) →
      vIntervalsOverlap ap.lo ap.hi bq.lo bq.hi = false := by
    intro p q hpq hq ap bq hpRes hqRes hpWr
    have hiOk := checkRange_ok h4 i (Nat.zero_le i) hi
    have hpOk := checkRange_ok hiOk p (Nat.zero_le p) (by omega)
    have hqOk := checkRange_ok hpOk q (by omega) hq
    cases hov : vIntervalsOverlap ap.lo ap.hi bq.lo bq.hi with
    | false => rfl
    | true =>
      have hwrB : (ap.isWrite || bq.isWrite) = true := by
        rcases hpWr with h | h <;> simp [h]
      have hprB : (ap.resource == .scratch) = true := by rw [hpRes]; rfl
      have hqrB : (bq.resource == .scratch) = true := by rw [hqRes]; rfl
      dsimp only at hqOk
      change (if (ap.resource == .scratch && bq.resource == .scratch && (ap.isWrite || bq.isWrite) &&
          vIntervalsOverlap ap.lo ap.hi bq.lo bq.hi) = true then _ else _) = Except.ok () at hqOk
      rw [hprB, hqrB, hwrB, hov] at hqOk
      cases hqOk
  by_cases hlt : idx1 < idx2
  · have hno := checkPair idx1 idx2 hlt h2 haRes hbRes hwr
    exact no_shared_byte_of_not_vIntervalsOverlap _ _ _ _ hno x hx
  · have hgt : idx2 < idx1 := by omega
    have hno := checkPair idx2 idx1 hgt h1 hbRes haRes hwr.symm
    exact no_shared_byte_of_not_vIntervalsOverlap _ _ _ _ hno x ⟨hx.2.2.1, hx.2.2.2, hx.1, hx.2.1⟩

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
  let handoff2 : Prop :=
    a.isWrite = true ∧ a.role = .resL2 ∧
    ((b.role = .src1L2 ∧ ti.sync.src1HandoffNe = true) ∨
     (b.role = .src2L2 ∧ ti.sync.src2HandoffNe = true)) ∧
    ∃ j, vLatestEngBefore fps .ne i = some j ∧ HappensBeforeL2Eq fps k j
  let handoff3 : Prop :=
    a.isWrite = true ∧ a.role = .resL2 ∧
    b.role = .src1L2 ∧
    ti.sync.src1HandoffPe = true ∧
    ∃ j, vLatestEngBefore fps .pe i = some j ∧ HappensBeforeL2Eq fps k j
  if ti.engine = .pe ∧ (b.role = .src2Stage ∨ b.role = .src2L2) then
    Src2WaitPe22Barrier fps k i ∨ Src2WaitNe5Barrier fps k i ∨ Src2KindBarrier fps k i ∨
      (b.role = .src2L2 ∧ handoff2)
  else if b.role = .src1Stage ∧ a.role = .resStage then
    Src1WaitNe5Barrier fps k i ∨ Src1WaitPe22Barrier fps k i
  else if a.role = .resStage then
    HappensBefore fps k i
  else
    HappensBeforeL2 fps k i ∨ handoff2 ∨ handoff3

private theorem vLatestEngBefore_lt (fps : Array VerifiedTaskFootprint) (eng : Engine) :
    ∀ n j, vLatestEngBefore fps eng n = some j → j < n := by
  intro n
  induction n with
  | zero => intro j h; simp [vLatestEngBefore] at h
  | succ m ih =>
    intro j h
    unfold vLatestEngBefore at h
    cases hget : fps[m]? with
    | none => simp [hget] at h; have := ih j h; omega
    | some fp =>
      simp only [hget] at h
      split at h
      · simp at h; omega
      · have := ih j h; omega

private theorem hbEq_of_bool (fps : Array VerifiedTaskFootprint) (k j : Nat) (hj : j < fps.size)
    (h : (k == j || reachB (buildHBReachTables fps).1 k j) = true) :
    HappensBeforeEq fps k j := by
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | hhb
  · exact Or.inl rfl
  · exact Or.inr ((buildHBReachTables_hb_iff fps k j hj).mp hhb)

private theorem hblEq_of_bool (fps : Array VerifiedTaskFootprint) (k j : Nat) (hj : j < fps.size)
    (h : (k == j || reachB (buildHBReachTables fps).2 k j) = true) :
    HappensBeforeL2Eq fps k j := by
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | hhbl
  · exact Or.inl rfl
  · exact Or.inr ((buildHBReachTables_hbl_iff fps k j hj).mp hhbl)

private theorem vDramRawKind_sound (fps : Array VerifiedTaskFootprint) (k i : Nat) (hi : i < fps.size)
    (h : vDramRawKind fps (fun x y => x == y || reachB (buildHBReachTables fps).1 x y) k i = true) :
    DramRawBarrier fps k i := by
  unfold vDramRawKind at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨hhas, hkind⟩, hdist⟩, hraw⟩, hhb⟩
  refine ⟨hhas, hkind, hdist, hraw, ?_⟩
  rcases hhb with rfl | hhb
  · exact Or.inl rfl
  · exact Or.inr ((buildHBReachTables_hb_iff fps k (i - 1) (by omega)).mp hhb)

private theorem vSrc2Kind_sound (fps : Array VerifiedTaskFootprint) (k i : Nat) (hi : i < fps.size)
    (h : vSrc2Kind fps (fun x y => x == y || reachB (buildHBReachTables fps).1 x y) k i = true) :
    Src2KindBarrier fps k i := by
  unfold vSrc2Kind at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨heng, hhas⟩, hkind⟩, hdist⟩, hhb⟩
  refine ⟨engine_beq_eq heng, hhas, hkind, hdist, ?_⟩
  rcases hhb with rfl | hhb
  · exact Or.inl rfl
  · exact Or.inr ((buildHBReachTables_hb_iff fps k (i - 1) (by omega)).mp hhb)

private theorem vSrc1Wait22_sound (fps : Array VerifiedTaskFootprint) (k i : Nat) (hi : i < fps.size)
    (h : vSrc1Wait22 fps[i]! (fun x y => x == y || reachB (buildHBReachTables fps).1 x y)
          (vLatestEngBefore fps .pe i) k = true) :
    Src1WaitPe22Barrier fps k i := by
  unfold vSrc1Wait22 at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨hw, hmatch⟩
  cases hlat : vLatestEngBefore fps .pe i with
  | none => simp [hlat] at hmatch
  | some j =>
    simp only [hlat] at hmatch
    have hjLt : j < i := vLatestEngBefore_lt fps .pe i j hlat
    exact ⟨hw, j, hlat, hbEq_of_bool fps k j (by omega) hmatch⟩

private theorem vSrc1Wait5_sound (fps : Array VerifiedTaskFootprint) (k i : Nat) (hi : i < fps.size)
    (h : vSrc1Wait5 fps (fun x y => x == y || reachB (buildHBReachTables fps).1 x y) k i = true) :
    Src1WaitNe5Barrier fps k i := by
  unfold vSrc1Wait5 at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h with ⟨hw, heng | hany⟩
  · exact ⟨hw, Or.inl (engine_beq_eq heng)⟩
  · rw [anyLt_iff] at hany
    obtain ⟨j, hjLt, hcond⟩ := hany
    simp only [Bool.and_eq_true] at hcond
    exact ⟨hw, Or.inr ⟨j, hjLt, engine_beq_eq hcond.1, hbEq_of_bool fps k j (by omega) hcond.2⟩⟩

private theorem vSrc2Wait22_sound (fps : Array VerifiedTaskFootprint) (k i : Nat) (hi : i < fps.size)
    (h : vSrc2Wait22 fps[i]! (fun x y => x == y || reachB (buildHBReachTables fps).1 x y)
          (vLatestEngBefore fps .pe i) k = true) :
    Src2WaitPe22Barrier fps k i := by
  unfold vSrc2Wait22 at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨hw, hmatch⟩
  cases hlat : vLatestEngBefore fps .pe i with
  | none => simp [hlat] at hmatch
  | some j =>
    simp only [hlat] at hmatch
    have hjLt : j < i := vLatestEngBefore_lt fps .pe i j hlat
    exact ⟨hw, j, hlat, hbEq_of_bool fps k j (by omega) hmatch⟩

private theorem vSrc2Wait5_sound (fps : Array VerifiedTaskFootprint) (k i : Nat) (hi : i < fps.size)
    (h : vSrc2Wait5 fps (fun x y => x == y || reachB (buildHBReachTables fps).1 x y) k i = true) :
    Src2WaitNe5Barrier fps k i := by
  unfold vSrc2Wait5 at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h with ⟨hw, heng | hany⟩
  · exact ⟨hw, Or.inl (engine_beq_eq heng)⟩
  · rw [anyLt_iff] at hany
    obtain ⟨j, hjLt, hcond⟩ := hany
    simp only [Bool.and_eq_true] at hcond
    exact ⟨hw, Or.inr ⟨j, hjLt, engine_beq_eq hcond.1, hbEq_of_bool fps k j (by omega) hcond.2⟩⟩

private theorem vDramPairOrdered_sound (fps : Array VerifiedTaskFootprint)
    (k i : Nat) (hi : i < fps.size) (a b : VerifiedDramAccess)
    (h : vDramPairOrdered fps (buildHBReachTables fps).1 (vLatestEngBefore fps .pe i) k i a b = true) :
    DramOrdered fps k i a b := by
  unfold vDramPairOrdered at h
  unfold DramOrdered
  dsimp only at h ⊢
  by_cases hkern : b.port = .kernel
  · have hkernB : (b.port == .kernel) = true := by rw [hkern]; rfl
    simp only [hkern, ↓reduceIte]
    simp only [hkernB, ↓reduceIte] at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨haw, hmatch⟩
    cases hp : fps[i]!.extProducerTask with
    | none => simp [hp] at hmatch
    | some p =>
      simp only [hp, Bool.or_eq_true, beq_iff_eq] at hmatch
      rcases hmatch with hkp | hhb
      · exact ⟨haw, p, rfl, Or.inl hkp⟩
      · have hsz : (buildHBReachTables fps).1.size = fps.size := by
          unfold buildHBReachTables reachTable; exact reachTableAux_size _ _ _
        have hpLt : p < fps.size := hsz ▸ reachB_lt_size (buildHBReachTables fps).1 k p hhb
        exact ⟨haw, p, rfl, Or.inr ((buildHBReachTables_hb_iff fps k p hpLt).mp hhb)⟩
  · have hkernB : (b.port == .kernel) = false := by
      cases hc : (b.port == .kernel) with
      | false => rfl
      | true => exact absurd (dramAccessPort_beq_eq hc) hkern
    simp only [hkern, ↓reduceIte]
    simp only [hkernB, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hne1 : fps[i]!.engine = .ne ∧ b.port = .src1Dma
    · have hne1B : (fps[i]!.engine == .ne && b.port == .src1Dma) = true := by
        rw [hne1.1, hne1.2]; rfl
      simp only [hne1]
      simp only [hne1B, ↓reduceIte] at h
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      rcases h with ⟨haw, hhb | hdr⟩
      · exact ⟨haw, Or.inl ((buildHBReachTables_hb_iff fps k i hi).mp hhb)⟩
      · exact ⟨haw, Or.inr (vDramRawKind_sound fps k i hi hdr)⟩
    · have hne1B : (fps[i]!.engine == .ne && b.port == .src1Dma) = false := by
        cases hc : (fps[i]!.engine == .ne && b.port == .src1Dma) with
        | false => rfl
        | true =>
          simp only [Bool.and_eq_true] at hc
          exact absurd ⟨engine_beq_eq hc.1, dramAccessPort_beq_eq hc.2⟩ hne1
      simp only [hne1]
      simp only [hne1B, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hpe2 : fps[i]!.engine = .pe ∧ b.port = .src2Dma
      · have hpe2B : (fps[i]!.engine == .pe && b.port == .src2Dma) = true := by
          rw [hpe2.1, hpe2.2]; rfl
        simp only [hpe2, ↓reduceIte]
        simp only [hpe2B, ↓reduceIte] at h
        simp only [Bool.or_eq_true] at h
        rcases h with (hs2k | hw22) | hw5
        · exact Or.inl (vSrc2Kind_sound fps k i hi hs2k)
        · exact Or.inr (Or.inl (vSrc2Wait22_sound fps k i hi hw22))
        · exact Or.inr (Or.inr (vSrc2Wait5_sound fps k i hi hw5))
      · have hpe2B : (fps[i]!.engine == .pe && b.port == .src2Dma) = false := by
          cases hc : (fps[i]!.engine == .pe && b.port == .src2Dma) with
          | false => rfl
          | true =>
            simp only [Bool.and_eq_true] at hc
            exact absurd ⟨engine_beq_eq hc.1, dramAccessPort_beq_eq hc.2⟩ hpe2
        simp only [hpe2]
        simp only [hpe2B, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hraw : a.isWrite = true ∧ b.isWrite = false
        · have hrawB : (a.isWrite && !b.isWrite) = true := by rw [hraw.1, hraw.2]; rfl
          simp only [hraw, ↓reduceIte]
          simp only [hrawB, ↓reduceIte] at h
          simp only [Bool.or_eq_true] at h
          rcases h with hhb | hdr
          · exact Or.inl ((buildHBReachTables_hb_iff fps k i hi).mp hhb)
          · exact Or.inr (vDramRawKind_sound fps k i hi hdr)
        · have hrawB : (a.isWrite && !b.isWrite) = false := by
            cases ha : a.isWrite <;> cases hb : b.isWrite <;> simp_all
          simp only [hraw]
          simp only [hrawB, Bool.false_eq_true, ↓reduceIte] at h
          exact (buildHBReachTables_hb_iff fps k i hi).mp h

private theorem vL2PairOrdered_sound (fps : Array VerifiedTaskFootprint)
    (k i : Nat) (hi : i < fps.size) (a b : VerifiedL2Access)
    (h : vL2PairOrdered fps (buildHBReachTables fps).1 (buildHBReachTables fps).2
          (vLatestEngBefore fps .ne i) (vLatestEngBefore fps .pe i) k i a b = true) :
    L2Ordered fps k i a b := by
  unfold vL2PairOrdered at h
  unfold L2Ordered
  dsimp only at h ⊢
  have hHO2 :
      (a.isWrite && (a.role == .resL2) &&
       ((b.role == .src1L2 && fps[i]!.sync.src1HandoffNe) ||
        (b.role == .src2L2 && fps[i]!.sync.src2HandoffNe)) &&
       match vLatestEngBefore fps .ne i with
       | some j => k == j || reachB (buildHBReachTables fps).2 k j
       | none => false) = true →
      a.isWrite = true ∧ a.role = .resL2 ∧
      ((b.role = .src1L2 ∧ fps[i]!.sync.src1HandoffNe = true) ∨
       (b.role = .src2L2 ∧ fps[i]!.sync.src2HandoffNe = true)) ∧
      ∃ j, vLatestEngBefore fps .ne i = some j ∧ HappensBeforeL2Eq fps k j := by
    intro h2
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h2
    rcases h2 with ⟨⟨⟨haw, har⟩, ⟨hr1, h1⟩ | ⟨hr2, h2'⟩⟩, hmatch⟩
    · cases hlat : vLatestEngBefore fps .ne i with
      | none => simp [hlat] at hmatch
      | some j =>
        simp only [hlat] at hmatch
        have hjLt := vLatestEngBefore_lt fps .ne i j hlat
        exact ⟨haw, l2AccessRole_beq_eq har, Or.inl ⟨l2AccessRole_beq_eq hr1, h1⟩, j, rfl, hblEq_of_bool fps k j (by omega) hmatch⟩
    · cases hlat : vLatestEngBefore fps .ne i with
      | none => simp [hlat] at hmatch
      | some j =>
        simp only [hlat] at hmatch
        have hjLt := vLatestEngBefore_lt fps .ne i j hlat
        exact ⟨haw, l2AccessRole_beq_eq har, Or.inr ⟨l2AccessRole_beq_eq hr2, h2'⟩, j, rfl, hblEq_of_bool fps k j (by omega) hmatch⟩
  have hHO3 :
      (a.isWrite && (a.role == .resL2) && (b.role == .src1L2) && fps[i]!.sync.src1HandoffPe &&
       match vLatestEngBefore fps .pe i with
       | some j => k == j || reachB (buildHBReachTables fps).2 k j
       | none => false) = true →
      a.isWrite = true ∧ a.role = .resL2 ∧ b.role = .src1L2 ∧ fps[i]!.sync.src1HandoffPe = true ∧
      ∃ j, vLatestEngBefore fps .pe i = some j ∧ HappensBeforeL2Eq fps k j := by
    intro h3
    simp only [Bool.and_eq_true] at h3
    rcases h3 with ⟨⟨⟨⟨haw, har⟩, hrole⟩, hpe⟩, hmatch⟩
    cases hlat : vLatestEngBefore fps .pe i with
    | none => simp [hlat] at hmatch
    | some j =>
      simp only [hlat] at hmatch
      have hjLt := vLatestEngBefore_lt fps .pe i j hlat
      exact ⟨haw, l2AccessRole_beq_eq har, l2AccessRole_beq_eq hrole, hpe, j, rfl, hblEq_of_bool fps k j (by omega) hmatch⟩
  by_cases hs2 : fps[i]!.engine = .pe ∧ (b.role = .src2Stage ∨ b.role = .src2L2)
  · have hs2B : (fps[i]!.engine == .pe && (b.role == .src2Stage || b.role == .src2L2)) = true := by
      rcases hs2 with ⟨he, hr | hr⟩ <;> rw [he, hr] <;> rfl
    simp only [hs2]
    simp only [hs2B, ↓reduceIte] at h
    simp only [Bool.or_eq_true] at h
    rcases h with ((hw22 | hw5) | hs2k) | hbo2
    · exact Or.inl (vSrc2Wait22_sound fps k i hi hw22)
    · exact Or.inr (Or.inl (vSrc2Wait5_sound fps k i hi hw5))
    · exact Or.inr (Or.inr (Or.inl (vSrc2Kind_sound fps k i hi hs2k)))
    · rw [Bool.and_eq_true] at hbo2
      exact Or.inr (Or.inr (Or.inr ⟨l2AccessRole_beq_eq hbo2.1, hHO2 hbo2.2⟩))
  · have hs2B : (fps[i]!.engine == .pe && (b.role == .src2Stage || b.role == .src2L2)) = false := by
      cases hc : (fps[i]!.engine == .pe && (b.role == .src2Stage || b.role == .src2L2)) with
      | false => rfl
      | true =>
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
        rcases hc with ⟨he, h1 | h2⟩
        · exact absurd ⟨engine_beq_eq he, Or.inl (l2AccessRole_beq_eq h1)⟩ hs2
        · exact absurd ⟨engine_beq_eq he, Or.inr (l2AccessRole_beq_eq h2)⟩ hs2
    simp only [hs2]
    simp only [hs2B, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hst : b.role = .src1Stage ∧ a.role = .resStage
    · have hstB : (b.role == .src1Stage && a.role == .resStage) = true := by
        rw [hst.1, hst.2]; rfl
      simp only [hst, ↓reduceIte]
      simp only [hstB, ↓reduceIte] at h
      simp only [Bool.or_eq_true] at h
      rcases h with hw5 | hw22
      · exact Or.inl (vSrc1Wait5_sound fps k i hi hw5)
      · exact Or.inr (vSrc1Wait22_sound fps k i hi hw22)
    · have hstB : (b.role == .src1Stage && a.role == .resStage) = false := by
        cases hc : (b.role == .src1Stage && a.role == .resStage) with
        | false => rfl
        | true =>
          simp only [Bool.and_eq_true] at hc
          exact absurd ⟨l2AccessRole_beq_eq hc.1, l2AccessRole_beq_eq hc.2⟩ hst
      simp only [hst]
      simp only [hstB, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hres : a.role = .resStage
      · have hresB : (a.role == .resStage) = true := by rw [hres]; rfl
        simp only [hres, ↓reduceIte]
        simp only [hresB, ↓reduceIte] at h
        exact (buildHBReachTables_hb_iff fps k i hi).mp h
      · have hresB : (a.role == .resStage) = false := by
          cases hc : (a.role == .resStage) with
          | false => rfl
          | true => exact absurd (l2AccessRole_beq_eq hc) hres
        simp only [hres, ↓reduceIte]
        simp only [hresB, Bool.false_eq_true, ↓reduceIte] at h
        simp only [Bool.or_eq_true] at h
        rcases h with (hhbl | ho2) | ho3
        · exact Or.inl ((buildHBReachTables_hbl_iff fps k i hi).mp hhbl)
        · exact Or.inr (Or.inl (hHO2 ho2))
        · exact Or.inr (Or.inr (hHO3 ho3))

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
    DramOrdered fps k i a b := by
  unfold verifyProgramHazards at hok
  dsimp only at hok
  obtain ⟨⟨⟩, _, hok⟩ := except_bind_ok hok
  obtain ⟨⟨⟩, h2, _⟩ := except_bind_ok hok
  unfold verifyPairwiseHazards at h2
  intro a b hres hwr hwit
  have hiOk := checkRange_ok h2 i (by omega) hi
  have hkOk := checkRange_ok hiOk k (Nat.zero_le k) hki
  obtain ⟨⟨⟩, _, hdramOk⟩ := except_bind_ok hkOk
  have hiaOk := checkRange_ok hdramOk ia (Nat.zero_le ia) hia
  have hibOk := checkRange_ok hiaOk ib (Nat.zero_le ib) hib
  have hov : vIntervalsOverlap a.lo a.hi b.lo b.hi = true :=
    vIntervalsOverlap_of_witness a.lo a.hi b.lo b.hi hwit
  have hwrB : (a.isWrite || b.isWrite) = true := by
    rcases hwr with h | h <;> simp [h]
  have hresB : (a.resource == b.resource) = true := by rw [hres]; exact barResource_beq_self _
  obtain ⟨_, _, _, hpeArr⟩ := vLatestEngArrays_eq fps
  have hord : vDramPairOrdered fps (buildHBReachTables fps).1 (vLatestEngBefore fps .pe i) k i a b = true := by
    cases hbo : vDramPairOrdered fps (buildHBReachTables fps).1 (vLatestEngBefore fps .pe i) k i a b with
    | true => rfl
    | false =>
      dsimp only at hibOk
      rw [hpeArr i hi] at hibOk
      change (if (a.resource == b.resource && (a.isWrite || b.isWrite) &&
          vIntervalsOverlap a.lo a.hi b.lo b.hi) = true then
        if (!vDramPairOrdered fps (buildHBReachTables fps).1 (vLatestEngBefore fps .pe i) k i a b) = true then _
        else _ else _) = Except.ok () at hibOk
      rw [hresB, hwrB, hov, hbo] at hibOk
      cases hibOk
  exact vDramPairOrdered_sound fps k i hi a b hord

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
  unfold DramOrdered at hord
  dsimp only at hord
  have h1 : ¬ (fps[i]!.dramAccesses[ib]!.port = .kernel) := by rw [hbPort]; decide
  have h2 : ¬ (fps[i]!.engine = .ne ∧ fps[i]!.dramAccesses[ib]!.port = .src1Dma) := fun h => by rw [hbPort] at h; cases h.2
  have h3 : ¬ (fps[i]!.engine = .pe ∧ fps[i]!.dramAccesses[ib]!.port = .src2Dma) := fun h => by rw [hbPort] at h; cases h.2
  have h4 : ¬ (fps[k]!.dramAccesses[ia]!.isWrite = true ∧ fps[i]!.dramAccesses[ib]!.isWrite = false) := fun h => by rw [hbWr] at h; cases h.2
  simp only [h1, h2, h3, h4, ↓reduceIte] at hord
  exact hord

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
    L2Ordered fps k i a b := by
  unfold verifyProgramHazards at hok
  dsimp only at hok
  obtain ⟨⟨⟩, _, hok⟩ := except_bind_ok hok
  obtain ⟨⟨⟩, h2, _⟩ := except_bind_ok hok
  unfold verifyPairwiseHazards at h2
  intro a b hwr hwit
  have hiOk := checkRange_ok h2 i (by omega) hi
  have hkOk := checkRange_ok hiOk k (Nat.zero_le k) hki
  obtain ⟨⟨⟩, hl2Ok, _⟩ := except_bind_ok hkOk
  have hiaOk := checkRange_ok hl2Ok ia (Nat.zero_le ia) hia
  have hibOk := checkRange_ok hiaOk ib (Nat.zero_le ib) hib
  have hov : vIntervalsOverlap a.lo a.hi b.lo b.hi = true :=
    vIntervalsOverlap_of_witness a.lo a.hi b.lo b.hi hwit
  have hwrB : (a.isWrite || b.isWrite) = true := by
    rcases hwr with h | h <;> simp [h]
  obtain ⟨_, _, hneArr, hpeArr⟩ := vLatestEngArrays_eq fps
  have hord : vL2PairOrdered fps (buildHBReachTables fps).1 (buildHBReachTables fps).2
      (vLatestEngBefore fps .ne i) (vLatestEngBefore fps .pe i) k i a b = true := by
    cases hbo : vL2PairOrdered fps (buildHBReachTables fps).1 (buildHBReachTables fps).2
        (vLatestEngBefore fps .ne i) (vLatestEngBefore fps .pe i) k i a b with
    | true => rfl
    | false =>
      dsimp only at hibOk
      rw [hneArr i hi, hpeArr i hi] at hibOk
      change (if ((a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi) = true then
        if (!vL2PairOrdered fps (buildHBReachTables fps).1 (buildHBReachTables fps).2
          (vLatestEngBefore fps .ne i) (vLatestEngBefore fps .pe i) k i a b) = true then _
        else _ else _) = Except.ok () at hibOk
      rw [hwrB, hov, hbo] at hibOk
      cases hibOk
  exact vL2PairOrdered_sound fps k i hi a b hord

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
      simp only [collectDenseCoverages]
      apply ih _ (fun d hd => hsub d (List.mem_cons_of_mem _ hd))
      intro iv hiv x hx1 hx2
      split at hiv
      · cases hiv with
        | head => exact ⟨.dense lo hi, hsub _ List.mem_cons_self, hx1, hx2⟩
        | tail _ hm => exact hacc iv hm x hx1 hx2
      · exact hacc iv hiv x hx1 hx2
    | periodic _ _ _ _ =>
      exact ih acc (fun d hd => hsub d (List.mem_cons_of_mem _ hd)) hacc
    | sparse =>
      exact ih acc (fun d hd => hsub d (List.mem_cons_of_mem _ hd)) hacc

private theorem insertInterval_pairwise (iv : Nat × Nat) (xs : List (Nat × Nat))
    (hpw : xs.Pairwise (fun a b => a.1 ≤ b.1)) :
    (insertInterval iv xs).Pairwise (fun a b => a.1 ≤ b.1) := by
  induction xs with
  | nil => exact List.Pairwise.cons (by simp) List.Pairwise.nil
  | cons hd tl ih =>
    unfold insertInterval
    split
    · rename_i hle
      have ⟨hhd, _⟩ := List.pairwise_cons.mp hpw
      apply List.Pairwise.cons _ hpw
      intro y hy
      cases hy with
      | head => exact hle
      | tail _ htl => exact Nat.le_trans hle (hhd y htl)
    · rename_i hgt
      have ⟨hhd, htlPw⟩ := List.pairwise_cons.mp hpw
      apply List.Pairwise.cons _ (ih htlPw)
      intro y hy
      rw [mem_insertInterval] at hy
      rcases hy with rfl | hmem
      · omega
      · exact hhd y hmem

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
    | dense _ _ =>
      exact ih acc (fun d hd => hsub d (List.mem_cons_of_mem _ hd)) haccPw haccMem
    | sparse =>
      exact ih acc (fun d hd => hsub d (List.mem_cons_of_mem _ hd)) haccPw haccMem
    | periodic st len oc os =>
      simp only [filterSortPeriodicGroup]
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        rcases hcond with ⟨⟨⟨⟨_, _⟩, _⟩, rfl⟩, rfl⟩
        apply ih _ (fun d hd => hsub d (List.mem_cons_of_mem _ hd))
          (insertInterval_pairwise (st, len) acc haccPw)
        intro p hp
        rw [mem_insertInterval] at hp
        rcases hp with rfl | hm
        · exact hsub _ List.mem_cons_self
        · exact haccMem p hm
      · exact ih acc (fun d hd => hsub d (List.mem_cons_of_mem _ hd)) haccPw haccMem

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
  have hflush : ∀ base curInner' iv,
      (∀ ivIn ∈ curInner', ∃ len, ivIn.2 = ivIn.1 + len ∧
        WriteCoverage.periodic (base + ivIn.1) len outerCount outerStride ∈ allCovs) →
      periodicGroupCovered base outerCount outerStride curInner' = some iv →
      ∀ x, iv.1 ≤ x → x < iv.2 → ∃ c ∈ allCovs, coversByte c x := by
    intro base curInner' iv hcur hpg x hx1 hx2
    obtain ⟨j, hjLt, ivIn, hivMem, hlo, hhi⟩ :=
      periodicGroupCovered_sound base outerCount outerStride curInner' iv.1 iv.2 x hpg hx1 hx2
    obtain ⟨len, hlenEq, hcMem⟩ := hcur ivIn hivMem
    refine ⟨.periodic (base + ivIn.1) len outerCount outerStride, hcMem, j, hjLt, ?_, ?_⟩ <;> omega
  induction group generalizing curBase? curInner acc with
  | nil =>
    cases curBase? with
    | none => exact hacc
    | some base =>
      simp only [clusterPeriodicSorted]
      cases hpg : periodicGroupCovered base outerCount outerStride curInner with
      | none => exact hacc
      | some iv =>
        intro iv' hiv' x hx1 hx2
        cases hiv' with
        | head => exact hflush base curInner iv (hbase base rfl).2 hpg x hx1 hx2
        | tail _ hm => exact hacc iv' hm x hx1 hx2
  | cons p rest ih =>
    rcases p with ⟨st, len⟩
    have ⟨hpRest, hrestPw⟩ := List.pairwise_cons.mp hpw
    have hpMem : WriteCoverage.periodic st len outerCount outerStride ∈ allCovs :=
      hgrp (st, len) List.mem_cons_self
    have hrestGrp : ∀ q ∈ rest, WriteCoverage.periodic q.1 q.2 outerCount outerStride ∈ allCovs :=
      fun q hq => hgrp q (List.mem_cons_of_mem _ hq)
    cases curBase? with
    | none =>
      simp only [clusterPeriodicSorted]
      split
      · apply ih (some st) [(0, len)] acc hrestPw hrestGrp _ hacc
        intro b hb; cases hb
        refine ⟨fun q hq => hpRest q hq, ?_⟩
        intro iv hiv
        simp only [List.mem_singleton] at hiv
        subst hiv
        exact ⟨len, by simp, by simpa using hpMem⟩
      · exact ih none [] acc hrestPw hrestGrp (fun _ h => by cases h) hacc
    | some base =>
      have ⟨hgeAll, hcurInv⟩ := hbase base rfl
      have hbaseLeSt : base ≤ st := hgeAll (st, len) List.mem_cons_self
      simp only [clusterPeriodicSorted]
      split
      · have hacc' : ∀ iv ∈ (match periodicGroupCovered base outerCount outerStride curInner with
            | some iv => iv :: acc | none => acc),
            ∀ x, iv.1 ≤ x → x < iv.2 → ∃ c ∈ allCovs, coversByte c x := by
          cases hpg : periodicGroupCovered base outerCount outerStride curInner with
          | none => exact hacc
          | some iv =>
            intro iv' hiv' x hx1 hx2
            cases hiv' with
            | head => exact hflush base curInner iv hcurInv hpg x hx1 hx2
            | tail _ hm => exact hacc iv' hm x hx1 hx2
        split
        · apply ih (some st) [(0, len)] _ hrestPw hrestGrp _ hacc'
          intro b hb; cases hb
          refine ⟨fun q hq => hpRest q hq, ?_⟩
          intro iv hiv
          simp only [List.mem_singleton] at hiv
          subst hiv
          exact ⟨len, by simp, by simpa using hpMem⟩
        · exact ih none [] _ hrestPw hrestGrp (fun _ h => by cases h) hacc'
      · split
        · apply ih (some base) ((st - base, st - base + len) :: curInner) acc hrestPw hrestGrp _ hacc
          intro b hb; cases hb
          refine ⟨fun q hq => hgeAll q (List.mem_cons_of_mem _ hq), ?_⟩
          intro iv hiv
          cases hiv with
          | head =>
            have hadd : base + (st - base) = st := by omega
            exact ⟨len, rfl, by rw [hadd]; exact hpMem⟩
          | tail _ hm => exact hcurInv iv hm
        · apply ih (some base) curInner acc hrestPw hrestGrp _ hacc
          intro b hb; cases hb
          exact ⟨fun q hq => hgeAll q (List.mem_cons_of_mem _ hq), hcurInv⟩

private theorem collectPeriodicCoverages_sound
    (allCovs : List WriteCoverage) (keys acc : List (Nat × Nat))
    (hacc : ∀ iv ∈ acc, ∀ x, iv.1 ≤ x → x < iv.2 → ∃ c ∈ allCovs, coversByte c x) :
    ∀ iv ∈ collectPeriodicCoverages allCovs keys acc,
      ∀ x, iv.1 ≤ x → x < iv.2 → ∃ c ∈ allCovs, coversByte c x := by
  induction keys generalizing acc with
  | nil => exact hacc
  | cons key rest ih =>
    rcases key with ⟨oc, os⟩
    simp only [collectPeriodicCoverages]
    have ⟨hpw, hgrp⟩ := filterSortPeriodicGroup_spec oc os allCovs allCovs []
      (fun _ h => h) List.Pairwise.nil (fun _ h => by cases h)
    have hacc' := clusterPeriodicSorted_sound oc os allCovs _ none [] acc hpw hgrp
      (fun _ h => by cases h) hacc
    exact ih _ hacc'

/-- Soundness of `Vane.Verify.effectiveCoveredIntervals`: every byte offset `x` inside any
    interval emitted by `effectiveCoveredIntervals covs` is guaranteed written (`coversByte`)
    by at least one descriptor `c ∈ covs` (dense or periodic). -/
theorem effectiveCoveredIntervals_sound (covs : List WriteCoverage) (iv : Nat × Nat) (x : Nat)
    (hiv : iv ∈ effectiveCoveredIntervals covs) (hx1 : iv.1 ≤ x) (hx2 : x < iv.2) :
    ∃ c ∈ covs, coversByte c x := by
  unfold effectiveCoveredIntervals at hiv
  have hdense := collectDenseCoverages_sound covs covs [] (fun _ h => h) (fun _ h => by cases h)
  exact collectPeriodicCoverages_sound covs (collectPeriodicKeys covs [])
    (collectDenseCoverages covs []) hdense iv hiv x hx1 hx2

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
  intro rem
  induction rem with
  | zero =>
    intro j acc hrem _
    have hnot : ¬ j < accs.size := by omega
    unfold collectTaskScratchWriters
    simp only [hnot, ↓reduceDIte]
    intro p hp; exact Or.inl hp
  | succ r ih =>
    intro j acc hrem hacc
    have hj : j < accs.size := by omega
    unfold collectTaskScratchWriters
    simp only [hj, ↓reduceDIte]
    by_cases hcond : (accs[j].resource == .scratch && accs[j].port == .resDma &&
                      accs[j].isWrite && vIntervalsOverlap accs[j].lo accs[j].hi b.lo b.hi) = true
    · simp only [hcond, ↓reduceIte]
      simp only [Bool.and_eq_true] at hcond
      rcases hcond with ⟨⟨⟨hresB, hportB⟩, hwr⟩, hov⟩
      have hres : accs[j].resource = .scratch := barResource_beq_eq hresB
      have hport : accs[j].port = .resDma := dramAccessPort_beq_eq hportB
      have hacc' : ∀ p ∈ (acc.push (k, accs[j])).toList, p.1 = k →
          ∃ ia < accs.size, accs[ia]! = p.2 ∧
          p.2.resource = .scratch ∧ p.2.port = .resDma ∧ p.2.isWrite = true ∧
          vIntervalsOverlap p.2.lo p.2.hi b.lo b.hi = true := by
        intro p hp hpk
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hp
        rcases hp with hm | rfl
        · exact hacc p hm hpk
        · exact ⟨j, hj, getElem!_pos accs j hj, hres, hport, hwr, hov⟩
      intro p hp
      rcases ih (j + 1) (acc.push (k, accs[j])) (by omega) hacc' p hp with hm | hnew
      · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hm
        rcases hm with hold | rfl
        · exact Or.inl hold
        · exact Or.inr ⟨rfl, j, hj, getElem!_pos accs j hj, hres, hport, hwr, hov⟩
      · exact Or.inr hnew
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      exact ih (j + 1) acc (by omega) hacc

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
  intro rem
  induction rem with
  | zero =>
    intro k acc hrem hacc
    have hnot : ¬ k < hi := by omega
    unfold collectPriorScratchWriters
    simp only [hnot, ↓reduceDIte]
    exact hacc
  | succ r ih =>
    intro k acc hrem hacc
    have hk : k < hi := by omega
    unfold collectPriorScratchWriters
    simp only [hk, ↓reduceDIte]
    have hacc' : ∀ p ∈ (collectTaskScratchWriters k b fps[k]!.dramAccesses 0 acc).toList,
        p.1 < hi ∧
        ∃ ia < fps[p.1]!.dramAccesses.size, fps[p.1]!.dramAccesses[ia]! = p.2 ∧
        p.2.resource = .scratch ∧ p.2.port = .resDma ∧ p.2.isWrite = true ∧
        vIntervalsOverlap p.2.lo p.2.hi b.lo b.hi = true := by
      intro p hp
      have hstep := collectTaskScratchWriters_mem k b fps[k]!.dramAccesses
        fps[k]!.dramAccesses.size 0 acc (by omega)
        (fun q hq hqk => by
          have ⟨_, hex⟩ := hacc q hq
          rw [hqk] at hex
          exact hex) p hp
      rcases hstep with hold | ⟨hpk, hex⟩
      · exact hacc p hold
      · subst hpk
        exact ⟨hk, hex⟩
    exact ih (k + 1) _ (by omega) hacc'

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
  unfold verifyProgramHazards at hok
  dsimp only at hok
  obtain ⟨⟨⟩, _, hok⟩ := except_bind_ok hok
  obtain ⟨⟨⟩, h2, hok⟩ := except_bind_ok hok
  obtain ⟨⟨⟩, h3, _⟩ := except_bind_ok hok
  unfold verifyScratchReadIntegrity at h3
  unfold verifyPairwiseHazards at h2
  intro b hbRes hbRd hxLo hxHi
  have hiOk := checkRange_ok h3 i (Nat.zero_le i) hi
  have hibOk := checkRange_ok hiOk ib (Nat.zero_le ib) hib
  have hbCond : (b.resource == .scratch && !b.isWrite) = true := by
    rw [hbRes, hbRd]; rfl
  dsimp only at hibOk
  change (if (b.resource == .scratch && !b.isWrite) = true then _ else _) = Except.ok () at hibOk
  simp only [hbCond, ↓reduceIte] at hibOk
  obtain ⟨_, hibOk⟩ := except_if_do_throw_ok hibOk
  obtain ⟨_, hibOk⟩ := except_if_do_throw_ok hibOk
  obtain ⟨_, hibOk⟩ := except_if_do_throw_ok hibOk
  obtain ⟨_, hibOk⟩ := except_if_do_throw_ok hibOk
  obtain ⟨hcovNotFalse, _⟩ := except_if_do_throw_ok hibOk
  have hcovTrue : intervalsCover
      (effectiveCoveredIntervals ((collectPriorScratchWriters fps b 0 i #[]).toList.map (fun (_, a) => a.coverage)))
      b.lo b.hi = true := by
    cases hc : intervalsCover
        (effectiveCoveredIntervals ((collectPriorScratchWriters fps b 0 i #[]).toList.map (fun (_, a) => a.coverage)))
        b.lo b.hi with
    | true => rfl
    | false =>
      exact False.elim (hcovNotFalse (by
        show (!intervalsCover
          (effectiveCoveredIntervals ((collectPriorScratchWriters fps b 0 i #[]).toList.map (fun (_, a) => a.coverage)))
          b.lo b.hi) = true
        rw [hc]; rfl))
  obtain ⟨iv, hivMem, hivLo, hivHi⟩ := intervalsCover_sound _ b.lo b.hi x hcovTrue hxLo hxHi
  obtain ⟨cov, hcovMem, hcovX⟩ := effectiveCoveredIntervals_sound _ iv x hivMem hivLo hivHi
  rw [List.mem_map] at hcovMem
  obtain ⟨⟨p, a⟩, hpaMem, rfl⟩ := hcovMem
  have hpaSpec := collectPriorScratchWriters_mem fps b i i 0 #[] (by omega)
    (fun _ h => by simp at h) (p, a) hpaMem
  rcases hpaSpec with ⟨hpLt, ia, hia, haEq, haRes, haPort, haWr, hov⟩
  have hord : DramOrdered fps p i fps[p]!.dramAccesses[ia]! b := by
    have hi2Ok := checkRange_ok h2 i (by omega) hi
    have hp2Ok := checkRange_ok hi2Ok p (Nat.zero_le p) hpLt
    obtain ⟨⟨⟩, _, hdramOk⟩ := except_bind_ok hp2Ok
    have hia2Ok := checkRange_ok hdramOk ia (Nat.zero_le ia) hia
    have hib2Ok := checkRange_ok hia2Ok ib (Nat.zero_le ib) hib
    obtain ⟨_, _, _, hpeArr⟩ := vLatestEngArrays_eq fps
    have hboTrue : vDramPairOrdered fps (buildHBReachTables fps).1
        (vLatestEngBefore fps .pe i) p i fps[p]!.dramAccesses[ia]! b = true := by
      cases hbo : vDramPairOrdered fps (buildHBReachTables fps).1
          (vLatestEngBefore fps .pe i) p i fps[p]!.dramAccesses[ia]! b with
      | true => rfl
      | false =>
        have hresB : (fps[p]!.dramAccesses[ia]!.resource == b.resource) = true := by
          rw [haEq, haRes, hbRes]; rfl
        have hwrB : (fps[p]!.dramAccesses[ia]!.isWrite || b.isWrite) = true := by
          rw [haEq, haWr]; rfl
        have hov' : vIntervalsOverlap fps[p]!.dramAccesses[ia]!.lo fps[p]!.dramAccesses[ia]!.hi b.lo b.hi = true := by
          rw [haEq]; exact hov
        dsimp only at hib2Ok
        rw [hpeArr i hi] at hib2Ok
        change (if (fps[p]!.dramAccesses[ia]!.resource == b.resource &&
            (fps[p]!.dramAccesses[ia]!.isWrite || b.isWrite) &&
            vIntervalsOverlap fps[p]!.dramAccesses[ia]!.lo fps[p]!.dramAccesses[ia]!.hi b.lo b.hi) = true then
          if (!vDramPairOrdered fps (buildHBReachTables fps).1
            (vLatestEngBefore fps .pe i) p i fps[p]!.dramAccesses[ia]! b) = true then _
          else _ else _) = Except.ok () at hib2Ok
        rw [hresB, hwrB, hov', hbo] at hib2Ok
        cases hib2Ok
    exact vDramPairOrdered_sound fps p i hi fps[p]!.dramAccesses[ia]! b hboTrue
  refine ⟨p, hpLt, ia, hia, ?_, ?_, ?_, ?_, ?_, hord⟩
  · rw [haEq]; exact haRes
  · rw [haEq]; exact haPort
  · rw [haEq]; exact haWr
  · rw [haEq]; exact hcovX
  · rw [haEq]; exact hov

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
  unfold verifyProgramHazards at hok
  dsimp only at hok
  obtain ⟨⟨⟩, _, hok⟩ := except_bind_ok hok
  obtain ⟨⟨⟩, h2, _⟩ := except_bind_ok hok
  unfold verifyPairwiseHazards at h2
  intro a b hres hwr hov
  have hiOk := checkRange_ok h2 i (by omega) hi
  have hkOk := checkRange_ok hiOk k (Nat.zero_le k) hki
  obtain ⟨⟨⟩, _, hdramOk⟩ := except_bind_ok hkOk
  have hiaOk := checkRange_ok hdramOk ia (Nat.zero_le ia) hia
  have hibOk := checkRange_ok hiaOk ib (Nat.zero_le ib) hib
  have hwrB : (a.isWrite || b.isWrite) = true := by
    rcases hwr with h | h <;> simp [h]
  have hresB : (a.resource == b.resource) = true := by rw [hres]; exact barResource_beq_self _
  obtain ⟨_, _, _, hpeArr⟩ := vLatestEngArrays_eq fps
  have hord : vDramPairOrdered fps (buildHBReachTables fps).1 (vLatestEngBefore fps .pe i) k i a b = true := by
    cases hbo : vDramPairOrdered fps (buildHBReachTables fps).1 (vLatestEngBefore fps .pe i) k i a b with
    | true => rfl
    | false =>
      dsimp only at hibOk
      rw [hpeArr i hi] at hibOk
      change (if (a.resource == b.resource && (a.isWrite || b.isWrite) &&
          vIntervalsOverlap a.lo a.hi b.lo b.hi) = true then
        if (!vDramPairOrdered fps (buildHBReachTables fps).1 (vLatestEngBefore fps .pe i) k i a b) = true then _
        else _ else _) = Except.ok () at hibOk
      rw [hresB, hwrB, hov, hbo] at hibOk
      cases hibOk
  exact vDramPairOrdered_sound fps k i hi a b hord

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
  unfold verifyProgramHazards at hok
  dsimp only at hok
  obtain ⟨⟨⟩, _, hok⟩ := except_bind_ok hok
  obtain ⟨⟨⟩, h2, _⟩ := except_bind_ok hok
  unfold verifyPairwiseHazards at h2
  intro a b hwr hov
  have hiOk := checkRange_ok h2 i (by omega) hi
  have hkOk := checkRange_ok hiOk k (Nat.zero_le k) hki
  obtain ⟨⟨⟩, hl2Ok, _⟩ := except_bind_ok hkOk
  have hiaOk := checkRange_ok hl2Ok ia (Nat.zero_le ia) hia
  have hibOk := checkRange_ok hiaOk ib (Nat.zero_le ib) hib
  have hwrB : (a.isWrite || b.isWrite) = true := by
    rcases hwr with h | h <;> simp [h]
  obtain ⟨_, _, hneArr, hpeArr⟩ := vLatestEngArrays_eq fps
  have hord : vL2PairOrdered fps (buildHBReachTables fps).1 (buildHBReachTables fps).2
      (vLatestEngBefore fps .ne i) (vLatestEngBefore fps .pe i) k i a b = true := by
    cases hbo : vL2PairOrdered fps (buildHBReachTables fps).1 (buildHBReachTables fps).2
        (vLatestEngBefore fps .ne i) (vLatestEngBefore fps .pe i) k i a b with
    | true => rfl
    | false =>
      dsimp only at hibOk
      rw [hneArr i hi, hpeArr i hi] at hibOk
      change (if ((a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi) = true then
        if (!vL2PairOrdered fps (buildHBReachTables fps).1 (buildHBReachTables fps).2
          (vLatestEngBefore fps .ne i) (vLatestEngBefore fps .pe i) k i a b) = true then _
        else _ else _) = Except.ok () at hibOk
      rw [hwrB, hov, hbo] at hibOk
      cases hibOk
  exact vL2PairOrdered_sound fps k i hi a b hord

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
      (b.port = .src2Dma → fps[i]!.sync.src2DepKind = 1)) := by
  unfold verifyProgramHazards at hok
  dsimp only at hok
  obtain ⟨⟨⟩, _, hok⟩ := except_bind_ok hok
  obtain ⟨⟨⟩, _, hok⟩ := except_bind_ok hok
  obtain ⟨⟨⟩, h3, _⟩ := except_bind_ok hok
  unfold verifyScratchReadIntegrity at h3
  dsimp only
  intro hbRes hbRd
  have hiOk := checkRange_ok h3 i (Nat.zero_le i) hi
  have hibOk := checkRange_ok hiOk ib (Nat.zero_le ib) hib
  have hbCond : (fps[i]!.dramAccesses[ib]!.resource == .scratch && !fps[i]!.dramAccesses[ib]!.isWrite) = true := by
    rw [hbRes, hbRd]; rfl
  dsimp only at hibOk
  change (if (fps[i]!.dramAccesses[ib]!.resource == .scratch && !fps[i]!.dramAccesses[ib]!.isWrite) = true then _ else _) = Except.ok () at hibOk
  simp only [hbCond, ↓reduceIte] at hibOk
  obtain ⟨hNot1, hibOk⟩ := except_if_do_throw_ok hibOk
  obtain ⟨hNot2, hibOk⟩ := except_if_do_throw_ok hibOk
  obtain ⟨hNotK, hibOk⟩ := except_if_do_throw_ok hibOk
  obtain ⟨_, hibOk⟩ := except_if_do_throw_ok hibOk
  obtain ⟨_, hibOk⟩ := except_if_do_throw_ok hibOk
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hp
    apply Classical.byContradiction
    intro hcon
    apply hNot1
    have h1 : (fps[i]!.sync.src1DepKind == 1) = false := by
      cases h : (fps[i]!.sync.src1DepKind == 1) with
      | false => rfl
      | true => exact absurd (Or.inl (beq_iff_eq.mp h)) hcon
    have h2 : (fps[i]!.sync.src1DepKind == 2) = false := by
      cases h : (fps[i]!.sync.src1DepKind == 2) with
      | false => rfl
      | true => exact absurd (Or.inr (beq_iff_eq.mp h)) hcon
    simp [hp, h1, h2]; rfl
  · intro hp
    apply Classical.byContradiction
    intro hcon
    apply hNot2
    have h1 : (fps[i]!.sync.src2DepKind == 1) = false := by
      cases h : (fps[i]!.sync.src2DepKind == 1) with
      | false => rfl
      | true => exact absurd (Or.inl (beq_iff_eq.mp h)) hcon
    have h2 : (fps[i]!.sync.src2DepKind == 2) = false := by
      cases h : (fps[i]!.sync.src2DepKind == 2) with
      | false => rfl
      | true => exact absurd (Or.inr (beq_iff_eq.mp h)) hcon
    simp [hp, h1, h2]; rfl
  · intro hp
    cases hExt : fps[i]!.extProducerTask with
    | some _ => rfl
    | none =>
      exfalso; apply hNotK
      simp [hp, hExt]; rfl
  · intro hmb
    simp only [hmb, ↓reduceIte] at hibOk
    obtain ⟨hMb1, hibOk⟩ := except_if_do_throw_ok hibOk
    obtain ⟨hMb2, _⟩ := except_if_do_throw_ok hibOk
    refine ⟨?_, ?_⟩
    · intro hp
      apply Classical.byContradiction
      intro hne
      apply hMb1
      simp [hp, bne, hne]; rfl
    · intro hp
      apply Classical.byContradiction
      intro hne
      apply hMb2
      simp [hp, bne, hne]; rfl

end Vane.Proofs
