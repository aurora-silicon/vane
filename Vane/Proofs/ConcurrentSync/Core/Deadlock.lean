module

public import Vane.Spec.ConcurrentMachine
import all Vane.Verify
import Vane.Proofs.ConcurrentSync.Core.Invariants

public section

/-!
# Concurrent ANE Deadlock Freedom (`Vane.Proofs.ConcurrentSync.Core.Deadlock`)

Deadlock freedom and complete trace structure. Split from `Vane.Proofs.ConcurrentSync.Core`.
-/

namespace Vane.Proofs

open Vane.Binary
open Vane.Hwx
open Vane.Verify
open Vane.Spec
open Vane.Spec.ConcurrentMachine
open Vane.Proofs

-- ============================================================================
-- 4. Deadlock Freedom & Complete Trace Structure
-- ============================================================================

private theorem vLatestEngBefore_lt_local (fps : Array VerifiedTaskFootprint) (eng : Engine) :
    ∀ n j, vLatestEngBefore fps eng n = some j → j < n := by
  intro n
  induction n with
  | zero => intro j h; cases h
  | succ m ih =>
    intro j h
    unfold vLatestEngBefore at h
    cases hget : fps[m]? with
    | none => rw [hget] at h; exact Nat.lt_succ_of_lt (ih j h)
    | some fp =>
      rw [hget] at h; dsimp only at h
      cases hEng : (fp.engine == eng) with
      | true => rw [hEng] at h; cases h; exact Nat.lt_succ_self m
      | false => rw [hEng] at h; exact Nat.lt_succ_of_lt (ih j h)

private theorem exists_min_incomplete (P : Nat → Prop) :
    ∀ n, (∃ i < n, ¬ P i) → ∃ i < n, ¬ P i ∧ ∀ j < i, P j := by
  intro n
  induction n with
  | zero => intro h; obtain ⟨_, hi, _⟩ := h; exact absurd hi (Nat.not_lt_zero _)
  | succ m ih =>
    intro h
    obtain ⟨i, hi, hni⟩ := h
    by_cases hprev : ∃ j < m, ¬ P j
    · obtain ⟨j, hjm, hnj, hmin⟩ := ih hprev
      exact ⟨j, Nat.lt_succ_of_lt hjm, hnj, hmin⟩
    · have hall : ∀ j < m, P j := fun j hjm =>
        Classical.byContradiction fun hnj => hprev ⟨j, hjm, hnj⟩
      have hiEq : i = m :=
        (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim
          (fun hlt => absurd ⟨i, hlt, hni⟩ hprev) id
      subst hiEq
      exact ⟨i, Nat.lt_succ_self i, hni, hall⟩

private theorem latestEng_done_of_prior {fps : Array VerifiedTaskFootprint} {eng : Engine} {i : Nat}
    {P : Nat → Prop} (hPrior : ∀ j < i, P j) :
    match vLatestEngBefore fps eng i with | some j => P j | none => True := by
  cases hlat : vLatestEngBefore fps eng i with
  | none => trivial
  | some j => exact hPrior j (vLatestEngBefore_lt_local fps eng i j hlat)

/-- Deadlock freedom: for any task list `fps` with valid forward extended-header producers
    (`ExtProducersValid fps`), every reachable state `st` either has all tasks completed or
    has an enabled micro-op `m`. -/
theorem concurrent_deadlock_free
    (fps : Array VerifiedTaskFootprint)
    (_hExt : ExtProducersValid fps)
    (tr : List MicroOp) (st : ConcState)
    (_hTr : ConcTrace fps initConcState tr st) :
    DeadlockFree fps st := by
  unfold DeadlockFree
  by_cases hall : allDone fps.size st
  · exact Or.inl hall
  · right
    have hEx : ∃ i < fps.size,
        ¬ (st.s1Done i = true ∧ st.s2Done i = true ∧ st.cDone i = true ∧ st.rDone i = true) :=
      Classical.byContradiction fun hnone =>
        hall fun i hi => Classical.byContradiction fun hni => hnone ⟨i, hi, hni⟩
    obtain ⟨i, hiSz, hNotDone, hPriorDone⟩ := exists_min_incomplete
      (fun t => st.s1Done t = true ∧ st.s2Done t = true ∧ st.cDone t = true ∧ st.rDone t = true)
      fps.size hEx
    have hAllNeR : allPriorNeRDone fps st i := fun j hj _ => (hPriorDone j hj).2.2.2
    have hLatPeR : latestPeRDone fps st i := latestEng_done_of_prior (fun j hj => (hPriorDone j hj).2.2.2)
    have hLatPeC : latestPeCDone fps st i := latestEng_done_of_prior (fun j hj => (hPriorDone j hj).2.2.1)
    have hW1 : src1WaitOk fps st i := ⟨fun _ => hAllNeR, fun _ => hLatPeR⟩
    have hW2 : src2WaitOk fps st i := ⟨fun _ => hAllNeR, fun _ => hLatPeR⟩
    cases hs1 : st.s1Done i with
    | false =>
      exact ⟨.s1 i, hiSz, hs1, (fun _ => hW1), (fun _ => hLatPeC),
        (fun hnc => (hPriorDone (i - 1) (Nat.sub_lt hnc.2.2.2.2 Nat.zero_lt_one)).2.2.2),
        (fun hraw => (hPriorDone (i - 1) (Nat.sub_lt hraw.2.2.2.2.1 Nat.zero_lt_one)).2.2.2),
        (fun _ => hLatPeC), fun p _ hpi => (hPriorDone p hpi).2.2.2⟩
    | true =>
      cases hs2 : st.s2Done i with
      | false =>
        exact ⟨.s2 i, hiSz, hs2, hW2,
          (fun hraw => (hPriorDone (i - 1) (Nat.sub_lt hraw.2.2.2.2.1 Nat.zero_lt_one)).2.2.2),
          (fun _ => hs1)⟩
      | true =>
        cases hc : st.cDone i with
        | false => exact ⟨.c i, hiSz, hc, hs1, hs2, (fun _ => hLatPeC), hW1⟩
        | true =>
          cases hr : st.rDone i with
          | false => exact ⟨.r i, hiSz, hr, hc⟩
          | true => exact False.elim (hNotDone ⟨hs1, hs2, hc, hr⟩)

/-- Any complete concurrent trace (`allDone fps.size stEnd`) is duplicate-free, contains
    exactly all `4 * fps.size` micro-ops for tasks `< fps.size`, and has length `4 * fps.size`. -/
theorem concurrent_complete_trace_structure
    (fps : Array VerifiedTaskFootprint)
    (tr : List MicroOp) (stEnd : ConcState)
    (hTr : ConcTrace fps initConcState tr stEnd)
    (hDone : allDone fps.size stEnd) :
    tr.Nodup ∧ (∀ m, m ∈ tr ↔ m.task < fps.size) ∧ tr.length = 4 * fps.size := by
  have hInvEnd := concInv_trace (concInv_init fps) hTr
  obtain ⟨hNd, hMemDone, hDoneMem⟩ := concTrace_nodup_and_mem hTr
  have hMemIff : ∀ m, m ∈ tr ↔ m.task < fps.size := by
    intro m
    constructor
    · intro hm; exact hInvEnd.bound m (hMemDone m hm).2
    · intro hlt
      have hmDone : microOpDone stEnd m = true := by
        have hd := hDone m.task hlt
        cases m with
        | s1 _ => exact hd.1
        | s2 _ => exact hd.2.1
        | c _ => exact hd.2.2.1
        | r _ => exact hd.2.2.2
      rcases hDoneMem m hmDone with hInit | hm
      · cases m <;> cases hInit
      · exact hm
  have hPerm : tr.Perm (seqTrace fps.size) := by
    rw [List.perm_ext_iff_of_nodup hNd
      ((seqTrace_pairwise_lt fps.size).imp (fun hlt heq => by rw [heq] at hlt; exact Nat.lt_irrefl _ hlt))]
    intro m; rw [hMemIff, seqTrace_mem_iff]
  exact ⟨hNd, hMemIff, hPerm.length_eq.trans (seqTrace_length fps.size)⟩


end Vane.Proofs
