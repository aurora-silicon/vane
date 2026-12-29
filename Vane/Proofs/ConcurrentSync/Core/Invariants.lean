module

public import Vane.Spec.ConcurrentMachine
import all Vane.Verify
import Vane.Proofs.ProofHelpers
public import Vane.Proofs.Verify.Basic

public section

/-!
# Concurrent ANE Invariants (`Vane.Proofs.ConcurrentSync.Core.Invariants`)

MicroOp / canonical sequential trace properties, reachable-state invariants & monotonicity, and HappensBefore / HappensBeforeL2 realization in `ConcState`. Split from `Vane.Proofs.ConcurrentSync.Core`.
-/

namespace Vane.Proofs

open Vane.Binary
open Vane.Hwx
open Vane.Verify
open Vane.Spec
open Vane.Spec.ConcurrentMachine
open Vane.Proofs
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 1. MicroOp & Canonical Sequential Trace Properties
-- ============================================================================

private theorem microOp_phase_lt_4 (m : MicroOp) : m.phase < 4 := by
  cases m <;> first | exact Nat.zero_lt_succ 3 | exact Nat.succ_lt_succ (Nat.zero_lt_succ 2) | exact Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)) | exact Nat.lt_succ_self 3

private theorem microOp_seqIdx_div4 (m : MicroOp) : m.seqIdx / 4 = m.task := by
  rw [MicroOp.seqIdx, Nat.mul_comm 4]
  exact mul_add_div (microOp_phase_lt_4 m)

private theorem microOp_seqIdx_mod4 (m : MicroOp) : m.seqIdx % 4 = m.phase := by
  rw [MicroOp.seqIdx, Nat.mul_comm 4]
  exact mul_add_mod (microOp_phase_lt_4 m)

theorem microOp_seqIdx_inj {m1 m2 : MicroOp} (h : m1.seqIdx = m2.seqIdx) : m1 = m2 := by
  have ht : m1.task = m2.task := by rw [← microOp_seqIdx_div4 m1, ← microOp_seqIdx_div4 m2, h]
  have hp : m1.phase = m2.phase := by rw [← microOp_seqIdx_mod4 m1, ← microOp_seqIdx_mod4 m2, h]
  cases m1 <;> cases m2 <;> simp only [MicroOp.task, MicroOp.phase] at ht hp <;>
    first | exact congrArg _ ht | cases hp

theorem microOp_task_lt_of_seqIdx_lt {m1 m2 : MicroOp}
    (hne : m1.task ≠ m2.task) (hlt : m1.seqIdx < m2.seqIdx) : m1.task < m2.task :=
  Nat.lt_of_le_of_ne
    (by rw [← microOp_seqIdx_div4 m1, ← microOp_seqIdx_div4 m2]
        exact Nat.div_le_div_right (Nat.le_of_lt hlt))
    hne

theorem seqTrace_mem_iff (n : Nat) (m : MicroOp) :
    m ∈ seqTrace n ↔ m.task < n := by
  unfold seqTrace
  induction n with
  | zero => exact ⟨fun h => (by cases h), fun h => absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
    simp only [seqTraceAux, List.mem_append, ih, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro h
      rcases h with hlt | rfl | rfl | rfl | rfl <;> first | exact Nat.lt_succ_of_lt hlt | exact Nat.lt_succ_self k
    · intro hlt
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hk | hEq
      · exact Or.inl hk
      · right; cases m <;> cases hEq <;>
          first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl))

theorem seqTrace_length (n : Nat) : (seqTrace n).length = 4 * n := by
  unfold seqTrace
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [seqTraceAux, List.length_append, ih, List.length_cons, List.length_nil]
    rw [Nat.mul_succ]

private theorem pairwise_4_lt {a b c d : MicroOp}
    (h1 : a.seqIdx < b.seqIdx) (h2 : b.seqIdx < c.seqIdx) (h3 : c.seqIdx < d.seqIdx) :
    [a, b, c, d].Pairwise (fun x y => x.seqIdx < y.seqIdx) :=
  List.Pairwise.cons
    (fun _ h => (List.mem_cons.mp h).elim (· ▸ h1) fun h =>
      (List.mem_cons.mp h).elim (· ▸ Nat.lt_trans h1 h2) fun h =>
        (List.mem_singleton.mp h) ▸ Nat.lt_trans h1 (Nat.lt_trans h2 h3))
    (List.Pairwise.cons
      (fun _ h => (List.mem_cons.mp h).elim (· ▸ h2) fun h =>
        (List.mem_singleton.mp h) ▸ Nat.lt_trans h2 h3)
      (List.Pairwise.cons (fun _ h => (List.mem_singleton.mp h) ▸ h3)
        (List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil)))

theorem seqTrace_pairwise_lt (n : Nat) :
    (seqTrace n).Pairwise (fun a b => a.seqIdx < b.seqIdx) := by
  unfold seqTrace
  induction n with
  | zero => exact List.Pairwise.nil
  | succ k ih =>
    unfold seqTraceAux
    rw [List.pairwise_append]
    refine ⟨ih, pairwise_4_lt (Nat.add_lt_add_left (Nat.zero_lt_succ 0) _)
      (Nat.add_lt_add_left (Nat.lt_succ_self 1) _) (Nat.add_lt_add_left (Nat.lt_succ_self 2) _), ?_⟩
    intro a ha b hb
    have haLt : a.task < k := (seqTrace_mem_iff k a).mp ha
    have hbTask : b.task = k := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl <;> rfl
    have h1 : a.seqIdx < 4 * k := by
      rw [MicroOp.seqIdx, Nat.mul_comm 4 a.task, Nat.mul_comm 4 k]
      exact mul_add_lt_mul haLt (microOp_phase_lt_4 a)
    exact Nat.lt_of_lt_of_le h1 (by rw [MicroOp.seqIdx, hbTask]; exact Nat.le_add_right _ _)


-- ============================================================================
-- 2. Reachable-State Invariants & Monotonicity
-- ============================================================================

private theorem microOpDone_set_self (st : ConcState) (m : MicroOp) :
    microOpDone (setMicroOpDone st m) m = true := by
  cases m <;> simp only [microOpDone, setMicroOpDone, beq_self_eq_true, ↓reduceIte]

private theorem microOpDone_set_ne (st : ConcState) {m m' : MicroOp} (hne : m' ≠ m) :
    microOpDone (setMicroOpDone st m) m' = microOpDone st m' := by
  cases m <;> cases m' <;> simp only [microOpDone, setMicroOpDone] <;>
    first
    | rfl
    | exact ite_eq_right (fun h => hne (congrArg _ (beq_iff_eq.mp h)))

theorem setMicroOpDone_mono (st : ConcState) (m m' : MicroOp)
    (h : microOpDone st m' = true) :
    microOpDone (setMicroOpDone st m) m' = true := by
  by_cases heq : m' = m
  · subst heq; exact microOpDone_set_self st m'
  · rw [microOpDone_set_ne st heq]; exact h

private theorem latestEngDone_mono {fps : Array VerifiedTaskFootprint} {st : ConcState} {m : MicroOp}
    {eng : Engine} {i : Nat} {op : Nat → MicroOp}
    (h : match vLatestEngBefore fps eng i with | some j => microOpDone st (op j) = true | none => True) :
    match vLatestEngBefore fps eng i with | some j => microOpDone (setMicroOpDone st m) (op j) = true | none => True := by
  cases hlat : vLatestEngBefore fps eng i with
  | none => trivial
  | some j => rw [hlat] at h; exact setMicroOpDone_mono st m (op j) h

private theorem src1WaitOk_mono {fps : Array VerifiedTaskFootprint} {st : ConcState} {m : MicroOp} {i : Nat}
    (h : src1WaitOk fps st i) : src1WaitOk fps (setMicroOpDone st m) i :=
  ⟨fun hw5 j hj heng => setMicroOpDone_mono st m (.r j) (h.1 hw5 j hj heng),
   fun hw22 => latestEngDone_mono (op := MicroOp.r) (h.2 hw22)⟩

private theorem ite_beq_true_elim {t t0 : Nat} {b : Bool}
    (h : (if (t == t0) = true then true else b) = true) : t = t0 ∨ b = true := by
  cases hEq : (t == t0) with
  | true => exact Or.inl (beq_iff_eq.mp hEq)
  | false => rw [hEq] at h; exact Or.inr h

/-- Structural invariant preserved by every `ConcStep` from `initConcState`. -/
structure ConcInv (fps : Array VerifiedTaskFootprint) (st : ConcState) : Prop where
  bound : ∀ m, microOpDone st m = true → m.task < fps.size
  rImpC : ∀ t, st.rDone t = true → st.cDone t = true
  cImpS1 : ∀ t, st.cDone t = true → st.s1Done t = true
  cImpS2 : ∀ t, st.cDone t = true → st.s2Done t = true
  cWait : ∀ i, st.cDone i = true → src1WaitOk fps st i
  s1Wait : ∀ i, st.s1Done i = true →
    ¬ (fps[i]!.engine = .ne ∧ fps[i]!.sync.hasSrc1Dma = true) →
    src1WaitOk fps st i
  s1NeSrc1 : ∀ i, st.s1Done i = true →
    (fps[i]!.engine = .ne ∧
     fps[i]!.sync.hasSrc1Dma = true ∧
     fps[i]!.sync.src1DepKind = 1 ∧
     fps[i]!.sync.src1DepDist = 0 ∧ 0 < i) → st.rDone (i - 1) = true
  s1Raw : ∀ i, st.s1Done i = true →
    (fps[i]!.engine ≠ .ne ∧
     fps[i]!.sync.hasSrc1Dma = true ∧
     (fps[i]!.sync.src1DepKind = 1 ∨ fps[i]!.sync.src1DepKind = 2) ∧
     fps[i]!.sync.src1DepDist = 0 ∧ 0 < i ∧
     vSrc1DramReadsFromWrite fps[i - 1]! fps[i]! = true) → st.rDone (i - 1) = true
  s1EngPe : ∀ i, st.s1Done i = true → fps[i]!.engine = .pe → latestPeCDone fps st i

theorem concInv_init (fps : Array VerifiedTaskFootprint) : ConcInv fps initConcState :=
  ⟨(fun m hm => by cases m <;> cases hm),
   (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
   (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
   (fun _ h => by cases h), (fun _ h => by cases h)⟩

private theorem canStartOp_task_lt {fps : Array VerifiedTaskFootprint} {st : ConcState} {m : MicroOp}
    (h : canStartOp fps st m) : m.task < fps.size := by
  cases m <;> exact h.1

theorem canStartOp_not_done {fps : Array VerifiedTaskFootprint} {st : ConcState} {m : MicroOp}
    (h : canStartOp fps st m) : microOpDone st m = false := by
  cases m <;> exact h.2.1

private theorem s1_inv_step {fps : Array VerifiedTaskFootprint} {st : ConcState} {m : MicroOp}
    (P : ConcState → Nat → Prop)
    (hCan : canStartOp fps st m)
    (hPrev : ∀ i, st.s1Done i = true → P st i)
    (hMono : ∀ i, P st i → P (setMicroOpDone st m) i)
    (hNew : ∀ i, canStartS1 fps st i → P st i) :
    ∀ i, (setMicroOpDone st m).s1Done i = true → P (setMicroOpDone st m) i := by
  intro i hs1
  cases m with
  | s1 t0 =>
    rcases ite_beq_true_elim hs1 with rfl | hs1'
    · exact hMono i (hNew i hCan)
    · exact hMono i (hPrev i hs1')
  | s2 _ | c _ | r _ => exact hMono i (hPrev i hs1)

private theorem concInv_step {fps : Array VerifiedTaskFootprint} {st st' : ConcState} {m : MicroOp}
    (hInv : ConcInv fps st) (hStep : ConcStep fps st m st') : ConcInv fps st' := by
  cases hStep with
  | step hCan =>
    refine ⟨?_, ?_, ?_, ?_, ?_,
      s1_inv_step (fun s i => ¬ (fps[i]!.engine = .ne ∧ fps[i]!.sync.hasSrc1Dma = true) →
          src1WaitOk fps s i)
        hCan hInv.s1Wait (fun _ h hn => src1WaitOk_mono (h hn)) (fun _ h => h.2.2.1),
      s1_inv_step (fun s i => (fps[i]!.engine = .ne ∧
          fps[i]!.sync.hasSrc1Dma = true ∧ fps[i]!.sync.src1DepKind = 1 ∧
          fps[i]!.sync.src1DepDist = 0 ∧ 0 < i) → s.rDone (i - 1) = true)
        hCan hInv.s1NeSrc1 (fun _ h hnc => setMicroOpDone_mono st m (.r _) (h hnc)) (fun _ h => h.2.2.2.2.1),
      s1_inv_step (fun s i => (fps[i]!.engine ≠ .ne ∧
          fps[i]!.sync.hasSrc1Dma = true ∧ (fps[i]!.sync.src1DepKind = 1 ∨ fps[i]!.sync.src1DepKind = 2) ∧
          fps[i]!.sync.src1DepDist = 0 ∧ 0 < i ∧ vSrc1DramReadsFromWrite fps[i - 1]! fps[i]! = true) → s.rDone (i - 1) = true)
        hCan hInv.s1Raw (fun _ h hraw => setMicroOpDone_mono st m (.r _) (h hraw)) (fun _ h => h.2.2.2.2.2.1),
      s1_inv_step (fun s i => fps[i]!.engine = .pe → latestPeCDone fps s i) hCan hInv.s1EngPe
        (fun _ h hpe => latestEngDone_mono (op := MicroOp.c) (h hpe)) (fun _ h => h.2.2.2.2.2.2.1)⟩
    · intro m' hm'
      by_cases heq : m' = m
      · subst heq; exact canStartOp_task_lt hCan
      · rw [microOpDone_set_ne st heq] at hm'; exact hInv.bound m' hm'
    · intro t hr
      cases m with
      | r t0 => rcases ite_beq_true_elim hr with rfl | hr'; exact hCan.2.2; exact hInv.rImpC t hr'
      | s1 _ | s2 _ | c _ => exact setMicroOpDone_mono st _ (.c t) (hInv.rImpC t hr)
    · intro t hc
      cases m with
      | c t0 => rcases ite_beq_true_elim hc with rfl | hc'; exact hCan.2.2.1; exact hInv.cImpS1 t hc'
      | s1 _ | s2 _ | r _ => exact setMicroOpDone_mono st _ (.s1 t) (hInv.cImpS1 t hc)
    · intro t hc
      cases m with
      | c t0 => rcases ite_beq_true_elim hc with rfl | hc'; exact hCan.2.2.2.1; exact hInv.cImpS2 t hc'
      | s1 _ | s2 _ | r _ => exact setMicroOpDone_mono st _ (.s2 t) (hInv.cImpS2 t hc)
    · intro i hc
      cases m with
      | c t0 =>
        rcases ite_beq_true_elim hc with rfl | hc'
        · exact src1WaitOk_mono hCan.2.2.2.2.2
        · exact src1WaitOk_mono (hInv.cWait i hc')
      | s1 _ | s2 _ | r _ => exact src1WaitOk_mono (hInv.cWait i hc)

theorem concInv_trace {fps : Array VerifiedTaskFootprint} {st0 st1 : ConcState} {tr : List MicroOp}
    (hInv : ConcInv fps st0) (hTr : ConcTrace fps st0 tr st1) : ConcInv fps st1 := by
  induction hTr with
  | nil _ => exact hInv
  | cons hStep _ ih => exact ih (concInv_step hInv hStep)

private theorem concTrace_done_mono {fps : Array VerifiedTaskFootprint} {st0 st1 : ConcState}
    {tr : List MicroOp} (hTr : ConcTrace fps st0 tr st1) {m : MicroOp}
    (hm : microOpDone st0 m = true) : microOpDone st1 m = true := by
  induction hTr with
  | nil _ => exact hm
  | cons hStep _ ih =>
    cases hStep with
    | step _ => exact ih (setMicroOpDone_mono _ _ m hm)

theorem concTrace_nodup_and_mem {fps : Array VerifiedTaskFootprint}
    {st0 st1 : ConcState} {tr : List MicroOp} (hTr : ConcTrace fps st0 tr st1) :
    tr.Nodup ∧
    (∀ m, m ∈ tr → microOpDone st0 m = false ∧ microOpDone st1 m = true) ∧
    (∀ m, microOpDone st1 m = true → microOpDone st0 m = true ∨ m ∈ tr) := by
  induction hTr with
  | nil st =>
    exact ⟨List.nodup_nil, (fun _ hm => by cases hm), (fun _ hd => Or.inl hd)⟩
  | cons hStep hRest ih =>
    rename_i stA stB stC m0 rest
    cases hStep with
    | step hCan =>
      obtain ⟨hNd, hMem, hDone⟩ := ih
      have hNotDone0 : microOpDone stA m0 = false := canStartOp_not_done hCan
      have hDoneB : microOpDone (setMicroOpDone stA m0) m0 = true := microOpDone_set_self stA m0
      have hNotMemRest : m0 ∉ rest := by
        intro hm
        have hF := (hMem m0 hm).1
        rw [hDoneB] at hF; cases hF
      refine ⟨List.nodup_cons.mpr ⟨hNotMemRest, hNd⟩, ?_, ?_⟩
      · intro m hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ⟨hNotDone0, concTrace_done_mono hRest hDoneB⟩
        · obtain ⟨hF, hT⟩ := hMem m hm'
          rw [microOpDone_set_ne stA (fun hEq => hNotMemRest (by rw [← hEq]; exact hm'))] at hF
          exact ⟨hF, hT⟩
      · intro m hm
        rcases hDone m hm with hB | hm'
        · by_cases heq : m = m0
          · subst heq; exact Or.inr List.mem_cons_self
          · rw [microOpDone_set_ne stA heq] at hB; exact Or.inl hB
        · exact Or.inr (List.mem_cons_of_mem m0 hm')


-- ============================================================================
-- 3. HappensBefore / HappensBeforeL2 Realization in `ConcState`
-- ============================================================================

private theorem engine_beq_eq {e1 e2 : Engine} (h : (e1 == e2) = true) : e1 = e2 := by
  cases e1 <;> cases e2 <;> first | rfl | cases h

private theorem optNat_beq_eq {o1 o2 : Option Nat} (h : (o1 == o2) = true) : o1 = o2 := by
  cases o1 <;> cases o2 with
  | none => first | rfl | cases h
  | some _ => first | cases h | exact congrArg some (beq_iff_eq.mp h)

private theorem not_and_if_false_elim {c1 c2 b : Bool}
    (h : (if (!(c1 && c2)) = true then false else b) = true) :
    c1 = true ∧ c2 = true ∧ b = true := by
  cases c1 with
  | false => cases h
  | true => cases c2 with | false => cases h | true => exact ⟨rfl, rfl, h⟩

private theorem stepHB_elim {fps : Array VerifiedTaskFootprint} {j i : Nat}
    (h : stepHB fps j i = true) :
    j < i ∧ i < fps.size ∧
    ((fps[j]!.engine = .ne ∧ fps[i]!.sync.src1WaitNe5 = true) ∨
     (fps[j]!.engine = .pe ∧ vLatestEngBefore fps .pe i = some j ∧ fps[i]!.sync.src1WaitPe22 = true)) := by
  obtain ⟨hji, hiSz, hBody⟩ := not_and_if_false_elim h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hBody
  refine ⟨of_decide_eq_true hji, of_decide_eq_true hiSz, ?_⟩
  rcases hBody with ⟨hNe, hw5⟩ | ⟨⟨hPe, hLp⟩, hw22⟩
  · exact Or.inl ⟨engine_beq_eq hNe, hw5⟩
  · exact Or.inr ⟨engine_beq_eq hPe, optNat_beq_eq hLp, hw22⟩

private theorem stepHBL_elim {fps : Array VerifiedTaskFootprint} {j i : Nat}
    (h : stepHBL fps j i = true) :
    j < i ∧ i < fps.size ∧
    (stepHB fps j i = true ∨
     (fps[i]!.engine = .pe ∧ vLatestEngBefore fps .pe i = some j)) := by
  obtain ⟨hji, hiSz, hBody⟩ := not_and_if_false_elim h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hBody
  refine ⟨of_decide_eq_true hji, of_decide_eq_true hiSz, ?_⟩
  rcases hBody with hHb | ⟨hPe, hLp⟩
  · exact Or.inl hHb
  · exact Or.inr ⟨engine_beq_eq hPe, optNat_beq_eq hLp⟩

private theorem stepHB_imp_rDone_of_src1WaitOk {fps : Array VerifiedTaskFootprint} {st : ConcState}
    {j i : Nat} (hStep : stepHB fps j i = true) (hWait : src1WaitOk fps st i) :
    st.rDone j = true := by
  obtain ⟨hji, _, hDisj⟩ := stepHB_elim hStep
  rcases hDisj with ⟨hNe, hw5⟩ | ⟨_, hLp, hw22⟩
  · exact hWait.1 hw5 j hji hNe
  · have hLat := hWait.2 hw22
    unfold latestPeRDone at hLat; rw [hLp] at hLat; exact hLat

theorem concInv_hb_of_src1WaitOk {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k i : Nat} (hHB : HappensBefore fps k i)
    (hWait : src1WaitOk fps st i) : st.rDone k = true := by
  induction hHB with
  | single hStep => exact stepHB_imp_rDone_of_src1WaitOk hStep hWait
  | tail _ hStep ih =>
    exact ih (hInv.cWait _ (hInv.rImpC _ (stepHB_imp_rDone_of_src1WaitOk hStep hWait)))

theorem concInv_hb_of_cDone {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k i : Nat} (hHB : HappensBefore fps k i)
    (hc : st.cDone i = true) : st.rDone k = true :=
  concInv_hb_of_src1WaitOk hInv hHB (hInv.cWait i hc)

theorem concInv_hbEq_of_rDone {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k j : Nat} (hEq : HappensBeforeEq fps k j)
    (hr : st.rDone j = true) : st.rDone k = true :=
  hEq.elim (fun h => h ▸ hr) (fun hHB => concInv_hb_of_cDone hInv hHB (hInv.rImpC j hr))

private theorem stepHBL_imp_cDone {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {j i : Nat} (hStep : stepHBL fps j i = true)
    (hWait : src1WaitOk fps st i)
    (hPe : fps[i]!.engine = .pe → latestPeCDone fps st i) :
    st.cDone j = true := by
  obtain ⟨_, _, hDisj⟩ := stepHBL_elim hStep
  rcases hDisj with hHb | ⟨hePe, hLp⟩
  · exact hInv.rImpC j (stepHB_imp_rDone_of_src1WaitOk hHb hWait)
  · have h := hPe hePe; unfold latestPeCDone at h; rw [hLp] at h; exact h

theorem concInv_hbl_of_ready {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k i : Nat} (hHBL : HappensBeforeL2 fps k i)
    (hWait : src1WaitOk fps st i)
    (hPe : fps[i]!.engine = .pe → latestPeCDone fps st i) :
    st.cDone k = true := by
  induction hHBL with
  | single hStep => exact stepHBL_imp_cDone hInv hStep hWait hPe
  | tail _ hStep ih =>
    have hc := stepHBL_imp_cDone hInv hStep hWait hPe
    exact ih (hInv.cWait _ hc) (hInv.s1EngPe _ (hInv.cImpS1 _ hc))

theorem concInv_hblEq_of_cDone {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k j : Nat} (hEq : HappensBeforeL2Eq fps k j)
    (hc : st.cDone j = true) : st.cDone k = true :=
  hEq.elim (fun h => h ▸ hc) (fun hHBL => concInv_hbl_of_ready hInv hHBL (hInv.cWait j hc) (hInv.s1EngPe j (hInv.cImpS1 j hc)))


end Vane.Proofs
