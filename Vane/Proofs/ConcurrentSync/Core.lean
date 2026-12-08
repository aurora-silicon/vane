module

public import Vane.Spec.ConcurrentMachine
import all Vane.Verify
import all Vane.Backend.SyncAndEmit
import Vane.Proofs.ProofHelpers
public import Vane.Proofs.Verify

public section

/-!
# Phase 4 Formalization: Concurrent ANE Multi-Task Synchronization & End-to-End Composition

Proves over the unbounded-`N` 4-micro-op concurrent ANE hardware model
(`Vane.Spec.ConcurrentMachine`):

1. `concurrent_deadlock_free`: every reachable state satisfies `DeadlockFree fps st`
   (and every complete trace has length `4 * fps.size` with every task micro-op occurring once).
2. `concurrent_race_free`: whenever `verifyProgramHazards fps = .ok ()` and
   `ExtProducersValid fps`, every reachable state satisfies
   `NoL2DataRace fps st ∧ NoDramDataRace fps st ∧ NoStaleScratchRead fps`.
3. `concurrent_trace_serializable`: every complete concurrent trace of a verified program is
   Mazurkiewicz trace-equivalent to the canonical sequential trace `seqTrace fps.size`, and
   evaluates identically under every `FootprintRespecting` semantics.
4. `byteMemSem_footprintRespecting`: non-vacuity proof that any concrete byte-level
   `ByteMicroOpSem` satisfies `FootprintRespecting fps`.
5. `compileAneProgram_verifyFootprints`: every `.ok (aneOut, cm)` emitted by
   `compileAneProgram` yields verified footprints passing `verifyProgramHazards` and
   `ExtProducersValid`.
6. `e2e_core_to_hwx_concurrent_sound` and `s_e2e_core_to_hwx_concurrent_unfolded`:
   unbroken end-to-end CoreIR → HWX functional + concurrent safety & serializability theorem.
-/

namespace Vane.Proofs

open Vane.Binary
open Vane.Hwx
open Vane.Verify
open Vane.IR
open Vane.Ane
open Vane.Backend.LayoutSelect
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine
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

private theorem microOp_seqIdx_inj {m1 m2 : MicroOp} (h : m1.seqIdx = m2.seqIdx) : m1 = m2 := by
  have ht : m1.task = m2.task := by rw [← microOp_seqIdx_div4 m1, ← microOp_seqIdx_div4 m2, h]
  have hp : m1.phase = m2.phase := by rw [← microOp_seqIdx_mod4 m1, ← microOp_seqIdx_mod4 m2, h]
  cases m1 <;> cases m2 <;> simp only [MicroOp.task, MicroOp.phase] at ht hp <;>
    first | exact congrArg _ ht | cases hp

private theorem microOp_task_lt_of_seqIdx_lt {m1 m2 : MicroOp}
    (hne : m1.task ≠ m2.task) (hlt : m1.seqIdx < m2.seqIdx) : m1.task < m2.task :=
  Nat.lt_of_le_of_ne
    (by rw [← microOp_seqIdx_div4 m1, ← microOp_seqIdx_div4 m2]
        exact Nat.div_le_div_right (Nat.le_of_lt hlt))
    hne

private theorem seqTrace_mem_iff (n : Nat) (m : MicroOp) :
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

private theorem seqTrace_length (n : Nat) : (seqTrace n).length = 4 * n := by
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

private theorem seqTrace_pairwise_lt (n : Nat) :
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

private theorem setMicroOpDone_mono (st : ConcState) (m m' : MicroOp)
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
private structure ConcInv (fps : Array VerifiedTaskFootprint) (st : ConcState) : Prop where
  bound : ∀ m, microOpDone st m = true → m.task < fps.size
  rImpC : ∀ t, st.rDone t = true → st.cDone t = true
  cImpS1 : ∀ t, st.cDone t = true → st.s1Done t = true
  cImpS2 : ∀ t, st.cDone t = true → st.s2Done t = true
  s1Wait : ∀ i, st.s1Done i = true → src1WaitOk fps st i
  s1Raw : ∀ i, st.s1Done i = true →
    (fps[i]!.sync.hasSrc1Dma = true ∧
     (fps[i]!.sync.src1DepKind = 1 ∨ fps[i]!.sync.src1DepKind = 2) ∧
     fps[i]!.sync.src1DepDist = 0 ∧ 0 < i ∧
     vSrc1DramReadsFromWrite fps[i - 1]! fps[i]! = true) → st.rDone (i - 1) = true
  s1EngNe : ∀ i, st.s1Done i = true → fps[i]!.engine = .ne → latestNeCDone fps st i
  s1EngPe : ∀ i, st.s1Done i = true → fps[i]!.engine = .pe → latestPeCDone fps st i

private theorem concInv_init (fps : Array VerifiedTaskFootprint) : ConcInv fps initConcState :=
  ⟨(fun m hm => by cases m <;> cases hm),
   (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
   (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
   (fun _ h => by cases h)⟩

private theorem canStartOp_task_lt {fps : Array VerifiedTaskFootprint} {st : ConcState} {m : MicroOp}
    (h : canStartOp fps st m) : m.task < fps.size := by
  cases m <;> exact h.1

private theorem canStartOp_not_done {fps : Array VerifiedTaskFootprint} {st : ConcState} {m : MicroOp}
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
    refine ⟨?_, ?_, ?_, ?_,
      s1_inv_step (fun s i => src1WaitOk fps s i) hCan hInv.s1Wait (fun _ => src1WaitOk_mono) (fun _ h => h.2.2.1),
      s1_inv_step (fun s i => (fps[i]!.sync.hasSrc1Dma = true ∧ (fps[i]!.sync.src1DepKind = 1 ∨ fps[i]!.sync.src1DepKind = 2) ∧
          fps[i]!.sync.src1DepDist = 0 ∧ 0 < i ∧ vSrc1DramReadsFromWrite fps[i - 1]! fps[i]! = true) → s.rDone (i - 1) = true)
        hCan hInv.s1Raw (fun _ h hraw => setMicroOpDone_mono st m (.r _) (h hraw)) (fun _ h => h.2.2.2.2.2.1),
      s1_inv_step (fun s i => fps[i]!.engine = .ne → latestNeCDone fps s i) hCan hInv.s1EngNe
        (fun _ h hne => latestEngDone_mono (op := MicroOp.c) (h hne)) (fun _ h => h.2.2.2.2.2.2.1),
      s1_inv_step (fun s i => fps[i]!.engine = .pe → latestPeCDone fps s i) hCan hInv.s1EngPe
        (fun _ h hpe => latestEngDone_mono (op := MicroOp.c) (h hpe)) (fun _ h => h.2.2.2.2.2.2.2.1)⟩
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

private theorem concInv_trace {fps : Array VerifiedTaskFootprint} {st0 st1 : ConcState} {tr : List MicroOp}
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

private theorem concTrace_nodup_and_mem {fps : Array VerifiedTaskFootprint}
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
     (fps[i]!.engine = .ne ∧ vLatestEngBefore fps .ne i = some j) ∨
     (fps[i]!.engine = .pe ∧ vLatestEngBefore fps .pe i = some j)) := by
  obtain ⟨hji, hiSz, hBody⟩ := not_and_if_false_elim h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hBody
  refine ⟨of_decide_eq_true hji, of_decide_eq_true hiSz, ?_⟩
  rcases hBody with (hHb | ⟨hNe, hLn⟩) | ⟨hPe, hLp⟩
  · exact Or.inl hHb
  · exact Or.inr (Or.inl ⟨engine_beq_eq hNe, optNat_beq_eq hLn⟩)
  · exact Or.inr (Or.inr ⟨engine_beq_eq hPe, optNat_beq_eq hLp⟩)

private theorem stepHB_imp_rDone_of_src1WaitOk {fps : Array VerifiedTaskFootprint} {st : ConcState}
    {j i : Nat} (hStep : stepHB fps j i = true) (hWait : src1WaitOk fps st i) :
    st.rDone j = true := by
  obtain ⟨hji, _, hDisj⟩ := stepHB_elim hStep
  rcases hDisj with ⟨hNe, hw5⟩ | ⟨_, hLp, hw22⟩
  · exact hWait.1 hw5 j hji hNe
  · have hLat := hWait.2 hw22
    unfold latestPeRDone at hLat; rw [hLp] at hLat; exact hLat

private theorem concInv_hb_of_src1WaitOk {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k i : Nat} (hHB : HappensBefore fps k i)
    (hWait : src1WaitOk fps st i) : st.rDone k = true := by
  induction hHB with
  | single hStep => exact stepHB_imp_rDone_of_src1WaitOk hStep hWait
  | tail _ hStep ih =>
    exact ih (hInv.s1Wait _ (hInv.cImpS1 _ (hInv.rImpC _ (stepHB_imp_rDone_of_src1WaitOk hStep hWait))))

private theorem concInv_hb_of_s1Done {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k i : Nat} (hHB : HappensBefore fps k i)
    (hs1 : st.s1Done i = true) : st.rDone k = true :=
  concInv_hb_of_src1WaitOk hInv hHB (hInv.s1Wait i hs1)

private theorem concInv_hbEq_of_rDone {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k j : Nat} (hEq : HappensBeforeEq fps k j)
    (hr : st.rDone j = true) : st.rDone k = true :=
  hEq.elim (fun h => h ▸ hr) (fun hHB => concInv_hb_of_s1Done hInv hHB (hInv.cImpS1 j (hInv.rImpC j hr)))

private theorem stepHBL_imp_cDone {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {j i : Nat} (hStep : stepHBL fps j i = true)
    (hWait : src1WaitOk fps st i)
    (hNe : fps[i]!.engine = .ne → latestNeCDone fps st i)
    (hPe : fps[i]!.engine = .pe → latestPeCDone fps st i) :
    st.cDone j = true := by
  obtain ⟨_, _, hDisj⟩ := stepHBL_elim hStep
  rcases hDisj with hHb | ⟨heNe, hLn⟩ | ⟨hePe, hLp⟩
  · exact hInv.rImpC j (stepHB_imp_rDone_of_src1WaitOk hHb hWait)
  · have h := hNe heNe; unfold latestNeCDone at h; rw [hLn] at h; exact h
  · have h := hPe hePe; unfold latestPeCDone at h; rw [hLp] at h; exact h

private theorem concInv_hbl_of_ready {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k i : Nat} (hHBL : HappensBeforeL2 fps k i)
    (hWait : src1WaitOk fps st i)
    (hNe : fps[i]!.engine = .ne → latestNeCDone fps st i)
    (hPe : fps[i]!.engine = .pe → latestPeCDone fps st i) :
    st.cDone k = true := by
  induction hHBL with
  | single hStep => exact stepHBL_imp_cDone hInv hStep hWait hNe hPe
  | tail _ hStep ih =>
    have hs1 := hInv.cImpS1 _ (stepHBL_imp_cDone hInv hStep hWait hNe hPe)
    exact ih (hInv.s1Wait _ hs1) (hInv.s1EngNe _ hs1) (hInv.s1EngPe _ hs1)

private theorem concInv_hbl_of_s1Done {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k i : Nat} (hHBL : HappensBeforeL2 fps k i)
    (hs1 : st.s1Done i = true) : st.cDone k = true :=
  concInv_hbl_of_ready hInv hHBL (hInv.s1Wait i hs1) (hInv.s1EngNe i hs1) (hInv.s1EngPe i hs1)

private theorem concInv_hblEq_of_cDone {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k j : Nat} (hEq : HappensBeforeL2Eq fps k j)
    (hc : st.cDone j = true) : st.cDone k = true :=
  hEq.elim (fun h => h ▸ hc) (fun hHBL => concInv_hbl_of_s1Done hInv hHBL (hInv.cImpS1 j hc))

-- ============================================================================
-- 4. Deliverable 3.1: Deadlock Freedom & Complete Trace Structure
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
    have hLatNeC : latestNeCDone fps st i := latestEng_done_of_prior (fun j hj => (hPriorDone j hj).2.2.1)
    have hLatPeC : latestPeCDone fps st i := latestEng_done_of_prior (fun j hj => (hPriorDone j hj).2.2.1)
    have hW1 : src1WaitOk fps st i := ⟨fun _ => hAllNeR, fun _ => hLatPeR⟩
    have hW2 : src2WaitOk fps st i := ⟨fun _ => hAllNeR, fun _ => hLatPeR⟩
    cases hs1 : st.s1Done i with
    | false =>
      exact ⟨.s1 i, hiSz, hs1, hW1, (fun _ => hLatNeC), (fun _ => hLatPeC),
        (fun hraw => (hPriorDone (i - 1) (Nat.sub_lt hraw.2.2.2.1 Nat.zero_lt_one)).2.2.2),
        (fun _ => hLatNeC), (fun _ => hLatPeC), fun p _ hpi => (hPriorDone p hpi).2.2.2⟩
    | true =>
      cases hs2 : st.s2Done i with
      | false =>
        exact ⟨.s2 i, hiSz, hs2, hW2, (fun _ => hLatNeC),
          (fun hraw => (hPriorDone (i - 1) (Nat.sub_lt hraw.2.2.2.2.1 Nat.zero_lt_one)).2.2.2),
          (fun _ => hs1)⟩
      | true =>
        cases hc : st.cDone i with
        | false => exact ⟨.c i, hiSz, hc, hs1, hs2, (fun _ => hLatNeC), (fun _ => hLatPeC), hW1⟩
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

-- ============================================================================
-- 5. Deliverable 3.2: Concurrent Race Freedom & BAR 3 Coherence
-- ============================================================================

private theorem rDone_imp_all_microOps_done {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k : Nat} (hr : st.rDone k = true) (m : MicroOp) (hm : m.task = k) :
    microOpDone st m = true := by
  cases m with
  | s1 t => cases hm; exact hInv.cImpS1 t (hInv.rImpC t hr)
  | s2 t => cases hm; exact hInv.cImpS2 t (hInv.rImpC t hr)
  | c t => cases hm; exact hInv.rImpC t hr
  | r t => cases hm; exact hr

private theorem concTrace_split {fps : Array VerifiedTaskFootprint}
    {st0 st2 : ConcState} {l1 l2 : List MicroOp}
    (h : ConcTrace fps st0 (l1 ++ l2) st2) :
    ∃ st1, ConcTrace fps st0 l1 st1 ∧ ConcTrace fps st1 l2 st2 := by
  induction l1 generalizing st0 with
  | nil => exact ⟨st0, ConcTrace.nil _, h⟩
  | cons _ _ ih =>
    cases h with
    | cons hStep hRest =>
      obtain ⟨stMid, h1, h2⟩ := ih hRest
      exact ⟨stMid, ConcTrace.cons hStep h1, h2⟩

/-- In any concurrent trace from `initConcState`, if `HappensBefore fps k i`, then whenever `.r i`
    executes at any split `tr = trPre ++ .r i :: trSuf`, every micro-op `m` of task `k` has
    already completed before `.r i` and therefore cannot appear in `trSuf`. -/
theorem concTrace_hb_all_before_r
    {fps : Array VerifiedTaskFootprint} {tr : List MicroOp} {stEnd : ConcState}
    (hTr : ConcTrace fps initConcState tr stEnd)
    {k i : Nat} (hHB : HappensBefore fps k i)
    (m : MicroOp) (hm : m.task = k) :
    ∀ (trPre trSuf : List MicroOp), tr = trPre ++ .r i :: trSuf → m ∉ trSuf := by
  intro trPre trSuf hEq
  subst hEq
  obtain ⟨stA, hPre, hTail⟩ := concTrace_split hTr
  cases hTail with
  | cons hStep hSuf =>
    cases hStep with
    | step hCanR =>
      have hInvA := concInv_trace (concInv_init fps) hPre
      have hRK := concInv_hb_of_s1Done hInvA hHB (hInvA.cImpS1 i hCanR.2.2)
      have hMDoneB := setMicroOpDone_mono stA (.r i) m (rDone_imp_all_microOps_done hInvA hRK m hm)
      intro hInSuf
      have hMFalse := ((concTrace_nodup_and_mem hSuf).2.1 m hInSuf).1
      rw [hMDoneB] at hMFalse; cases hMFalse

private theorem rDone_imp_l2AccessDone {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k : Nat} (hr : st.rDone k = true) (a : VerifiedL2Access) :
    l2AccessDone fps st k a := by
  unfold l2AccessDone
  cases (a.role == .resStage || (a.role == .resL2 && fps[k]!.isMultiBatch)) with
  | false => exact hInv.rImpC k hr
  | true => exact hr

private theorem rDone_imp_dramAccessDone {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k : Nat} (hr : st.rDone k = true) (a : VerifiedDramAccess) :
    dramAccessDone st k a :=
  rDone_imp_all_microOps_done hInv hr (dramAccessOp k a) (by unfold dramAccessOp; cases a.port <;> rfl)

private theorem waitPe22_imp_rDone {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k i : Nat} {flag : Bool}
    (hBar : flag = true ∧ ∃ j, vLatestEngBefore fps .pe i = some j ∧ HappensBeforeEq fps k j)
    (hWait : flag = true → latestPeRDone fps st i) :
    st.rDone k = true := by
  rcases hBar with ⟨hw22, j, hlat, hEq⟩
  have hLat := hWait hw22
  unfold latestPeRDone at hLat; rw [hlat] at hLat
  exact concInv_hbEq_of_rDone hInv hEq hLat

private theorem waitNe5_imp_rDone {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k i : Nat} {flag : Bool} (hki : k < i)
    (hBar : flag = true ∧ (fps[k]!.engine = .ne ∨ ∃ j < i, fps[j]!.engine = .ne ∧ HappensBeforeEq fps k j))
    (hWait : flag = true → allPriorNeRDone fps st i) :
    st.rDone k = true := by
  rcases hBar with ⟨hw5, hNe | ⟨j, hji, hjNe, hEq⟩⟩
  · exact hWait hw5 k hki hNe
  · exact concInv_hbEq_of_rDone hInv hEq (hWait hw5 j hji hjNe)

private theorem dramRaw_imp_rDone_of_s1 {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k i : Nat} (hki : k < i)
    (hBar : DramRawBarrier fps k i)
    (hS1 : canStartS1 fps st i ∨ st.s1Done i = true) :
    st.rDone k = true := by
  rcases hBar with ⟨hhas, hkind, hdist, hraw, hEq⟩
  have hiPos : 0 < i := Nat.lt_of_le_of_lt (Nat.zero_le k) hki
  have hrPrev : st.rDone (i - 1) = true :=
    hS1.elim (fun hCan => hCan.2.2.2.2.2.1 ⟨hhas, hkind, hdist, hiPos, hraw⟩)
             (fun hDone => hInv.s1Raw i hDone ⟨hhas, hkind, hdist, hiPos, hraw⟩)
  exact concInv_hbEq_of_rDone hInv hEq hrPrev

private theorem hb_imp_rDone_of_s1_or_c {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k i : Nat} (hHB : HappensBefore fps k i)
    (hReady : canStartS1 fps st i ∨ canStartC fps st i ∨ st.s1Done i = true) :
    st.rDone k = true := by
  rcases hReady with hS1 | hC | hDone
  · exact concInv_hb_of_src1WaitOk hInv hHB hS1.2.2.1
  · exact concInv_hb_of_src1WaitOk hInv hHB hC.2.2.2.2.2.2
  · exact concInv_hb_of_s1Done hInv hHB hDone

private theorem hbl_imp_cDone_of_s1_or_c {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k i : Nat} (hHBL : HappensBeforeL2 fps k i)
    (hReady : canStartS1 fps st i ∨ canStartC fps st i ∨ st.s1Done i = true) :
    st.cDone k = true := by
  rcases hReady with hS1 | hC | hDone
  · exact concInv_hbl_of_ready hInv hHBL hS1.2.2.1 hS1.2.2.2.2.2.2.1 hS1.2.2.2.2.2.2.2.1
  · exact concInv_hbl_of_ready hInv hHBL hC.2.2.2.2.2.2 hC.2.2.2.2.1 hC.2.2.2.2.2.1
  · exact concInv_hbl_of_s1Done hInv hHBL hDone

private theorem l2AccessStartOp_ready {fps : Array VerifiedTaskFootprint} {st : ConcState}
    {i : Nat} {b : VerifiedL2Access}
    (hCan : canStartOp fps st (l2AccessStartOp i b))
    (hNotPeS2 : ¬ (fps[i]!.engine = .pe ∧ (b.role = .src2Stage ∨ b.role = .src2L2))) :
    canStartS1 fps st i ∨ canStartC fps st i ∨ st.s1Done i = true := by
  unfold l2AccessStartOp at hCan
  cases hb : b.role with
  | src1Stage | src1L2 => rw [hb] at hCan; exact Or.inl hCan
  | resStage | resL2 => rw [hb] at hCan; exact Or.inr (Or.inl hCan)
  | src2Stage =>
    rw [hb] at hCan
    cases heng : fps[i]!.engine with
    | pe => exact absurd ⟨heng, Or.inl hb⟩ hNotPeS2
    | ne => exact Or.inr (Or.inr (hCan.2.2.2.2.2 heng))
  | src2L2 =>
    rw [hb] at hCan
    cases heng : fps[i]!.engine with
    | pe => exact absurd ⟨heng, Or.inr hb⟩ hNotPeS2
    | ne => exact Or.inr (Or.inr (hCan.2.2.2.2.2 heng))

private theorem dramAccessOp_ready {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {i : Nat} {b : VerifiedDramAccess}
    (hCan : canStartOp fps st (dramAccessOp i b))
    (hNotPeS2 : ¬ (fps[i]!.engine = .pe ∧ b.port = .src2Dma)) :
    canStartS1 fps st i ∨ st.s1Done i = true := by
  unfold dramAccessOp at hCan
  cases hp : b.port with
  | src1Dma | kernel | lut => rw [hp] at hCan; exact Or.inl hCan
  | resDma => rw [hp] at hCan; exact Or.inr (hInv.cImpS1 i hCan.2.2)
  | src2Dma =>
    rw [hp] at hCan
    cases heng : fps[i]!.engine with
    | pe => exact absurd ⟨heng, hp⟩ hNotPeS2
    | ne => exact Or.inr (hCan.2.2.2.2.2 heng)

private theorem ite_prop_elim {p : Prop} [Decidable p] {A B C : Prop}
    (h : if p then A else B) (hT : p → A → C) (hF : ¬ p → B → C) : C := by
  by_cases hp : p
  · rw [ite_eq_left hp] at h; exact hT hp h
  · rw [ite_eq_right hp] at h; exact hF hp h

private theorem except_ite_branch_ok {ε α : Type} {c : Bool} {t e : Except ε α} {r : α} {P : Prop}
    (h : (if c = true then t else e) = .ok r)
    (ht : t = .ok r → P) (he : e = .ok r → P) : P := by
  cases c with | true => exact ht h | false => exact he h

private theorem except_ite_prop_branch_ok {ε α : Type} {p : Prop} [Decidable p]
    {t e : Except ε α} {r : α} {P : Prop}
    (h : (if p then t else e) = .ok r)
    (ht : t = .ok r → P) (he : e = .ok r → P) : P := by
  by_cases hp : p
  · rw [ite_eq_left hp] at h; exact ht h
  · rw [ite_eq_right hp] at h; exact he h

private theorem mem_toList_getElem! {α : Type} [Inhabited α] {arr : Array α} {x : α}
    (h : x ∈ arr.toList) : ∃ idx, idx < arr.size ∧ arr[idx]! = x := by
  obtain ⟨idx, hidx, hx⟩ := List.mem_iff_getElem.mp h
  have hsz : idx < arr.size := Array.length_toList ▸ hidx
  exact ⟨idx, hsz, by rw [getElem!_pos _ idx hsz]; exact hx⟩

private theorem latestEngCDone_imp_cDone {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {eng : Engine} {k i j : Nat}
    (hLatC : match vLatestEngBefore fps eng i with | some t => st.cDone t = true | none => True)
    (hLat : vLatestEngBefore fps eng i = some j)
    (hEq : HappensBeforeL2Eq fps k j) : st.cDone k = true := by
  rw [hLat] at hLatC; exact concInv_hblEq_of_cDone hInv hEq hLatC

private theorem peS2_barriers_imp_rDone {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k i : Nat} (hki : k < i) (hPe : fps[i]!.engine = .pe)
    (hCanS2 : canStartS2 fps st i)
    (hBar : Src2WaitPe22Barrier fps k i ∨ Src2WaitNe5Barrier fps k i ∨ Src2KindBarrier fps k i) :
    st.rDone k = true := by
  rcases hBar with hW22 | hW5 | ⟨hPrevPe, hhas, hkind, hdist, hEq⟩
  · exact waitPe22_imp_rDone hInv hW22 hCanS2.2.2.1.2
  · exact waitNe5_imp_rDone hInv hki hW5 hCanS2.2.2.1.1
  · exact concInv_hbEq_of_rDone hInv hEq
      (hCanS2.2.2.2.2.1 ⟨hPe, hhas, hkind, hdist, Nat.lt_of_le_of_lt (Nat.zero_le k) hki, hPrevPe⟩)

/-- Concurrent race-freedom and BAR 3 scratch coherence: whenever `verifyProgramHazards fps = .ok ()`
    and `ExtProducersValid fps`, every reachable concurrent state satisfies `NoL2DataRace`,
    `NoDramDataRace`, and `NoStaleScratchRead`. -/
theorem concurrent_race_free
    (fps : Array VerifiedTaskFootprint)
    (hHaz : verifyProgramHazards fps = .ok ())
    (hExt : ExtProducersValid fps)
    (tr : List MicroOp) (st : ConcState)
    (hTr : ConcTrace fps initConcState tr st) :
    NoL2DataRace fps st ∧ NoDramDataRace fps st ∧ NoStaleScratchRead fps := by
  have hInv : ConcInv fps st := concInv_trace (concInv_init fps) hTr
  refine ⟨?_, ?_, ?_⟩
  -- 1. NoL2DataRace
  · intro k i hki hiSz a ha b hb hWr hOv hCan
    obtain ⟨ia, hia', ha'⟩ := mem_toList_getElem! ha
    obtain ⟨ib, hib', hb'⟩ := mem_toList_getElem! hb
    have hOrd := verifyProgramHazards_l2_ordered_of_overlap fps hHaz k i hki hiSz ia ib hia' hib'
      (ha' ▸ hb' ▸ hWr) (ha' ▸ hb' ▸ hOv)
    rw [ha', hb'] at hOrd
    clear ha hb hWr hOv ia hia' ha' ib hib' hb' hHaz hExt tr hTr
    unfold L2Ordered at hOrd; dsimp only at hOrd
    refine ite_prop_elim hOrd (fun hs2 hOrd => ?_) (fun hs2 hOrd => ?_)
    · have hCanS2 : canStartS2 fps st i := by
        unfold l2AccessStartOp at hCan; rcases hs2.2 with hr | hr <;> (rw [hr] at hCan; exact hCan)
      rcases hOrd with hW22 | hW5 | hS2k | ⟨_, _, har, hNotRes, hHoDisj, j, hLat, hEq⟩
      · exact rDone_imp_l2AccessDone hInv (peS2_barriers_imp_rDone hInv hki hs2.1 hCanS2 (Or.inl hW22)) a
      · exact rDone_imp_l2AccessDone hInv (peS2_barriers_imp_rDone hInv hki hs2.1 hCanS2 (Or.inr (Or.inl hW5))) a
      · exact rDone_imp_l2AccessDone hInv (peS2_barriers_imp_rDone hInv hki hs2.1 hCanS2 (Or.inr (Or.inr hS2k))) a
      · have hNotMb : fps[k]!.isMultiBatch = false := by
          cases hmb : fps[k]!.isMultiBatch with | false => rfl | true => exact absurd (Or.inr ⟨har, hmb⟩) hNotRes
        unfold l2AccessDone; rw [har, hNotMb]
        rcases hHoDisj with ⟨hb1, _⟩ | ⟨_, h2⟩
        · rcases hs2.2 with h | h <;> (rw [hb1] at h; cases h)
        · exact latestEngCDone_imp_cDone hInv (hCanS2.2.2.2.1 h2) hLat hEq
    · refine ite_prop_elim hOrd (fun hst hOrd => ?_) (fun _ hOrd => ?_)
      · have hCanS1 : canStartS1 fps st i := by unfold l2AccessStartOp at hCan; rw [hst.1] at hCan; exact hCan
        exact rDone_imp_l2AccessDone hInv
          (hOrd.elim (fun hW5 => waitNe5_imp_rDone hInv hki hW5 hCanS1.2.2.1.1)
                     (fun hW22 => waitPe22_imp_rDone hInv hW22 hCanS1.2.2.1.2)) a
      · refine ite_prop_elim hOrd
          (fun _ hOrd => rDone_imp_l2AccessDone hInv (hb_imp_rDone_of_s1_or_c hInv hOrd (l2AccessStartOp_ready hCan hs2)) a)
          (fun haRes hOrd => ?_)
        have hNotRes : (a.role == .resStage || (a.role == .resL2 && fps[k]!.isMultiBatch)) = false := by
          cases har : a.role with
          | resStage => exact absurd (Or.inl har) haRes
          | resL2 => cases hmb : fps[k]!.isMultiBatch with | false => rfl | true => exact absurd (Or.inr ⟨har, hmb⟩) haRes
          | src1Stage | src1L2 | src2Stage | src2L2 => rfl
        unfold l2AccessDone; simp only [hNotRes, Bool.false_eq_true, ↓reduceIte]
        rcases hOrd with hHbl | ⟨_, _, _, hHo2Disj, j, hLat, hEq⟩ | ⟨_, _, _, hbS1L2, hHoPe, j, hLat, hEq⟩
        · exact hbl_imp_cDone_of_s1_or_c hInv hHbl (l2AccessStartOp_ready hCan hs2)
        · rcases hHo2Disj with ⟨hb1, hHo1⟩ | ⟨hb2, hHo2⟩
          · have hCanS1 : canStartS1 fps st i := by unfold l2AccessStartOp at hCan; rw [hb1] at hCan; exact hCan
            exact latestEngCDone_imp_cDone hInv (hCanS1.2.2.2.1 hHo1) hLat hEq
          · have hCanS2 : canStartS2 fps st i := by unfold l2AccessStartOp at hCan; rw [hb2] at hCan; exact hCan
            exact latestEngCDone_imp_cDone hInv (hCanS2.2.2.2.1 hHo2) hLat hEq
        · have hCanS1 : canStartS1 fps st i := by unfold l2AccessStartOp at hCan; rw [hbS1L2] at hCan; exact hCan
          exact latestEngCDone_imp_cDone hInv (hCanS1.2.2.2.2.1 hHoPe) hLat hEq
  -- 2. NoDramDataRace
  · intro k i hki hiSz a ha b hb hRes hWr hOv hCan
    obtain ⟨ia, hia', ha'⟩ := mem_toList_getElem! ha
    obtain ⟨ib, hib', hb'⟩ := mem_toList_getElem! hb
    have hOrd := verifyProgramHazards_dram_ordered_of_overlap fps hHaz k i hki hiSz ia ib hia' hib'
      (ha' ▸ hb' ▸ hRes) (ha' ▸ hb' ▸ hWr) (ha' ▸ hb' ▸ hOv)
    rw [ha', hb'] at hOrd
    clear ha hb hRes hWr hOv ia hia' ha' ib hib' hb' hHaz tr hTr
    unfold DramOrdered at hOrd; dsimp only at hOrd
    refine rDone_imp_dramAccessDone hInv ?_ a
    refine ite_prop_elim hOrd (fun hkern hOrd => ?_) (fun _ hOrd => ?_)
    · obtain ⟨_, p, hp, hEq⟩ := hOrd
      have hCanS1 : canStartS1 fps st i := by unfold dramAccessOp at hCan; rw [hkern] at hCan; exact hCan
      exact concInv_hbEq_of_rDone hInv hEq (hCanS1.2.2.2.2.2.2.2.2 p hp (hExt i hiSz p hp))
    · refine ite_prop_elim hOrd (fun hne1 hOrd => ?_) (fun _ hOrd => ?_)
      · have hCanS1 : canStartS1 fps st i := by unfold dramAccessOp at hCan; rw [hne1.2] at hCan; exact hCan
        exact hOrd.2.elim (fun hHb => concInv_hb_of_src1WaitOk hInv hHb hCanS1.2.2.1)
                          (fun hRaw => dramRaw_imp_rDone_of_s1 hInv hki hRaw (Or.inl hCanS1))
      · refine ite_prop_elim hOrd (fun hpe2 hOrd => ?_) (fun hpe2 hOrd => ?_)
        · have hCanS2 : canStartS2 fps st i := by unfold dramAccessOp at hCan; rw [hpe2.2] at hCan; exact hCan
          exact peS2_barriers_imp_rDone hInv hki hpe2.1 hCanS2
            (hOrd.elim (Or.inr ∘ Or.inr) (fun h => h.elim Or.inl (Or.inr ∘ Or.inl)))
        · have hS1Ready := dramAccessOp_ready hInv hCan hpe2
          have hR : canStartS1 fps st i ∨ canStartC fps st i ∨ st.s1Done i = true :=
            hS1Ready.elim Or.inl (fun h => Or.inr (Or.inr h))
          exact ite_prop_elim hOrd
            (fun _ hOrd => hOrd.elim (fun hHb => hb_imp_rDone_of_s1_or_c hInv hHb hR)
                                     (fun hRaw => dramRaw_imp_rDone_of_s1 hInv hki hRaw hS1Ready))
            (fun _ hOrd => hb_imp_rDone_of_s1_or_c hInv hOrd hR)
  -- 3. NoStaleScratchRead
  · intro i hiSz b hb hSc hRd
    obtain ⟨ib, hib', hb'⟩ := mem_toList_getElem! hb
    have hCoh := verifyProgramHazards_scratch_coherence fps hHaz i hiSz ib hib'
      (hb' ▸ hSc) (hb' ▸ hRd)
    rw [hb'] at hCoh
    refine ⟨?_, hCoh⟩
    intro x hxLo hxHi
    obtain ⟨p, hpLt, ia, hia, haRes, haPort, haWr, hCov, hOv, _⟩ :=
      verifyProgramHazards_scratch_read_covered fps hHaz i hiSz ib hib' x
        (hb' ▸ hSc) (hb' ▸ hRd) (hb' ▸ hxLo) (hb' ▸ hxHi)
    exact ⟨p, hpLt, fps[p]!.dramAccesses[ia]!, getElem!_pos fps[p]!.dramAccesses ia hia ▸ Array.getElem_mem_toList hia,
      haRes, haPort, haWr, hCov, hb' ▸ hOv⟩

-- ============================================================================
-- 6. Deliverable 3.3: Mazurkiewicz Trace Serializability
-- ============================================================================

private def countInv : List MicroOp → Nat
  | [] => 0
  | x :: xs => (xs.filter (fun y => y.seqIdx.blt x.seqIdx)).length + countInv xs

private theorem countInv_eq_zero_iff_pairwise (l : List MicroOp) :
    countInv l = 0 ↔ l.Pairwise (fun a b => a.seqIdx ≤ b.seqIdx) := by
  induction l with
  | nil => exact ⟨fun _ => List.Pairwise.nil, fun _ => rfl⟩
  | cons x xs ih =>
    simp only [countInv, Nat.add_eq_zero_iff, List.length_eq_zero_iff, List.filter_eq_nil_iff,
               Nat.blt_eq, Nat.not_lt, List.pairwise_cons, ih]

private theorem exists_adj_inversion (l : List MicroOp) :
    0 < countInv l → ∃ pre a b suf, l = pre ++ a :: b :: suf ∧ b.seqIdx < a.seqIdx := by
  induction l with
  | nil => intro h; exact absurd h (Nat.lt_irrefl 0)
  | cons x rest ih =>
    intro h
    cases rest with
    | nil => exact absurd h (Nat.lt_irrefl 0)
    | cons y tl =>
      by_cases hxy : y.seqIdx < x.seqIdx
      · exact ⟨[], x, y, tl, rfl, hxy⟩
      · have hle : x.seqIdx ≤ y.seqIdx := Nat.le_of_not_lt hxy
        by_cases hrest : 0 < countInv (y :: tl)
        · obtain ⟨pre, a, b, suf, heq, hlt⟩ := ih hrest
          exact ⟨x :: pre, a, b, suf, congrArg (x :: ·) heq, hlt⟩
        · have hpw : (y :: tl).Pairwise (fun a b => a.seqIdx ≤ b.seqIdx) :=
            (countInv_eq_zero_iff_pairwise _).mp (Nat.eq_zero_of_not_pos hrest)
          have hpwFull : (x :: y :: tl).Pairwise (fun a b => a.seqIdx ≤ b.seqIdx) :=
            List.Pairwise.cons (fun z hz =>
              (List.mem_cons.mp hz).elim (· ▸ hle)
                (fun hmem => Nat.le_trans hle ((List.pairwise_cons.mp hpw).1 z hmem))) hpw
          rw [(countInv_eq_zero_iff_pairwise _).mpr hpwFull] at h
          exact absurd h (Nat.lt_irrefl 0)

private theorem countInv_swap (pre suf : List MicroOp) (a b : MicroOp) (hlt : b.seqIdx < a.seqIdx) :
    countInv (pre ++ b :: a :: suf) + 1 = countInv (pre ++ a :: b :: suf) := by
  induction pre with
  | nil =>
    simp only [List.nil_append, countInv]
    have hba : a.seqIdx.blt b.seqIdx = false := by
      cases h : a.seqIdx.blt b.seqIdx
      · rfl
      · exact absurd (Nat.lt_trans hlt (Nat.blt_eq.mp h)) (Nat.lt_irrefl _)
    have hab : b.seqIdx.blt a.seqIdx = true := Nat.blt_eq.mpr hlt
    simp only [List.filter_cons, hba, hab, Bool.false_eq_true, ↓reduceIte, List.length_cons]
    rw [Nat.add_assoc, Nat.add_right_comm _ (countInv suf) 1, Nat.add_left_comm]
  | cons x xs ih =>
    simp only [List.cons_append, countInv]
    have hFiltLen :
        ((xs ++ b :: a :: suf).filter (fun y => y.seqIdx.blt x.seqIdx)).length =
        ((xs ++ a :: b :: suf).filter (fun y => y.seqIdx.blt x.seqIdx)).length :=
      ((List.Perm.append_left xs (List.Perm.swap a b suf)).filter _).length_eq
    rw [hFiltLen, Nat.add_assoc, ih]

private theorem list_eq_of_pairwise_lt_same_mem (l1 l2 : List MicroOp) :
    l1.Pairwise (fun a b => a.seqIdx < b.seqIdx) →
    l2.Pairwise (fun a b => a.seqIdx < b.seqIdx) →
    (∀ m, m ∈ l1 ↔ m ∈ l2) →
    l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    intro _ _ hMem
    cases l2 with
    | nil => rfl
    | cons y _ => exact False.elim (List.not_mem_nil ((hMem y).mpr List.mem_cons_self))
  | cons x xs ih =>
    intro h1 h2 hMem
    cases l2 with
    | nil => exact False.elim (List.not_mem_nil ((hMem x).mp List.mem_cons_self))
    | cons y ys =>
      obtain ⟨hxAll, hxsPw⟩ := List.pairwise_cons.mp h1
      obtain ⟨hyAll, hysPw⟩ := List.pairwise_cons.mp h2
      have hxy : x = y := by
        rcases List.mem_cons.mp ((hMem x).mp List.mem_cons_self) with rfl | hxYs
        · rfl
        · rcases List.mem_cons.mp ((hMem y).mpr List.mem_cons_self) with rfl | hyXs
          · rfl
          · exact absurd (Nat.lt_trans (hxAll y hyXs) (hyAll x hxYs)) (Nat.lt_irrefl _)
      subst hxy
      refine congrArg (x :: ·) (ih ys hxsPw hysPw fun m => ⟨?_, ?_⟩)
      · intro hm
        have hne : m ≠ x := fun hEq => Nat.lt_irrefl _ (hEq ▸ hxAll m hm)
        exact (List.mem_cons.mp ((hMem m).mp (List.mem_cons_of_mem x hm))).elim (absurd · hne) id
      · intro hm
        have hne : m ≠ x := fun hEq => Nat.lt_irrefl _ (hEq ▸ hyAll m hm)
        exact (List.mem_cons.mp ((hMem m).mpr (List.mem_cons_of_mem x hm))).elim (absurd · hne) id

private theorem microOpsConflict_symm {fps : Array VerifiedTaskFootprint} {m1 m2 : MicroOp}
    (h : MicroOpsConflict fps m1 m2) : MicroOpsConflict fps m2 m1 := by
  rcases h with ⟨heq, hnot⟩ | ⟨hne, hL2 | hDram⟩
  · exact Or.inl ⟨heq.symm, fun h12 => hnot (h12.elim (fun h1 => Or.inr ⟨h1.2, h1.1⟩) (fun h1 => Or.inl ⟨h1.2, h1.1⟩))⟩
  · rcases hL2 with ⟨h1, h2, a, ha, b, hb, ht1, ht2, hwr, hov⟩
    exact Or.inr ⟨hne.symm, Or.inl ⟨h2, h1, b, hb, a, ha, ht2, ht1, hwr.symm, vIntervalsOverlap_symm _ _ _ _ ▸ hov⟩⟩
  · rcases hDram with ⟨h1, h2, a, ha, b, hb, hop1, hop2, hres, hwr, hov⟩
    exact Or.inr ⟨hne.symm, Or.inr ⟨h2, h1, b, hb, a, ha, hop2, hop1, hres.symm, hwr.symm, vIntervalsOverlap_symm _ _ _ _ ▸ hov⟩⟩

/-- Strict index-order relation: whenever `a` and `b` appear in `l`, `a` appears before `b`. -/
private def InOrder (l : List MicroOp) (a b : MicroOp) : Prop :=
  ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length), l[i] = a → l[j] = b → i < j

private theorem append_cons2_len_lt {α : Type} (pre suf : List α) (a b : α) :
    pre.length < (pre ++ a :: b :: suf).length ∧ pre.length + 1 < (pre ++ a :: b :: suf).length := by
  have hL : (pre ++ a :: b :: suf).length = pre.length + (suf.length + 2) := by
    rw [List.length_append, List.length_cons, List.length_cons]
  rw [hL]
  exact ⟨Nat.lt_add_of_pos_right (Nat.succ_pos _),
         Nat.add_lt_add_left (Nat.succ_lt_succ (Nat.succ_pos _)) pre.length⟩

private theorem append_cons2_get0 {α : Type} (pre suf : List α) (a b : α)
    (h : pre.length < (pre ++ a :: b :: suf).length) :
    (pre ++ a :: b :: suf)[pre.length]'h = a := by
  rw [List.getElem_append_right (Nat.le_refl _)]; simp only [Nat.sub_self, List.getElem_cons_zero]

private theorem append_cons2_get1 {α : Type} (pre suf : List α) (a b : α)
    (h : pre.length + 1 < (pre ++ a :: b :: suf).length) :
    (pre ++ a :: b :: suf)[pre.length + 1]'h = b := by
  simp only [List.getElem_append_right (Nat.le_add_right pre.length 1), Nat.add_sub_cancel_left]
  rfl

private theorem not_inOrder_adj_rev (pre suf : List MicroOp) (a b : MicroOp)
    (hOrd : InOrder (pre ++ a :: b :: suf) b a) : False := by
  obtain ⟨hi, hj⟩ := append_cons2_len_lt pre suf a b
  exact Nat.not_lt_of_ge (Nat.le_succ _)
    (hOrd (pre.length + 1) pre.length hj hi (append_cons2_get1 pre suf a b hj) (append_cons2_get0 pre suf a b hi))

private theorem getElem_swap_tail {α : Type} (a b : α) (suf : List α) {d : Nat}
    (h2 : 2 ≤ d) (h1 : d < (a :: b :: suf).length) (h2' : d < (b :: a :: suf).length) :
    (a :: b :: suf)[d]'h1 = (b :: a :: suf)[d]'h2' := by
  cases d with
  | zero => cases h2
  | succ d1 => cases d1 with | zero => cases Nat.le_of_succ_le_succ h2 | succ _ => rfl

private def swapIdx (n k : Nat) : Nat :=
  if k = n then n + 1 else if k = n + 1 then n else k

private theorem swapIdx_lt_of_ne {n i j : Nat}
    (hOrd : swapIdx n i < swapIdx n j) (hNe : ¬ (i = n + 1 ∧ j = n)) : i < j := by
  dsimp only [swapIdx] at hOrd
  by_cases hi : i = n
  · rw [hi] at hOrd; simp only [↓reduceIte] at hOrd
    by_cases hj : j = n
    · rw [hj] at hOrd; simp only [↓reduceIte] at hOrd; exact absurd hOrd (Nat.lt_irrefl _)
    · by_cases hj1 : j = n + 1
      · rw [hj1] at hOrd; simp only [hj1 ▸ hj, ↓reduceIte] at hOrd; exact absurd hOrd (Nat.not_lt_of_ge (Nat.le_succ _))
      · simp only [hj, hj1, ↓reduceIte] at hOrd; exact hi ▸ Nat.lt_of_le_of_lt (Nat.le_succ _) hOrd
  · by_cases hi1 : i = n + 1
    · rw [hi1] at hOrd; simp only [hi1 ▸ hi, ↓reduceIte] at hOrd
      by_cases hj : j = n
      · exact absurd ⟨hi1, hj⟩ hNe
      · by_cases hj1 : j = n + 1
        · rw [hj1] at hOrd; simp only [hj1 ▸ hj, ↓reduceIte] at hOrd; exact absurd hOrd (Nat.lt_irrefl _)
        · simp only [hj, hj1, ↓reduceIte] at hOrd; exact hi1 ▸ Nat.lt_of_le_of_ne hOrd (Ne.symm hj1)
    · simp only [hi, hi1, ↓reduceIte] at hOrd
      by_cases hj : j = n
      · rw [hj] at hOrd; simp only [↓reduceIte] at hOrd; exact hj ▸ Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hOrd) hi
      · by_cases hj1 : j = n + 1
        · rw [hj1] at hOrd; simp only [hj1 ▸ hj, ↓reduceIte] at hOrd; exact hj1 ▸ Nat.lt_succ_of_lt hOrd
        · simp only [hj, hj1, ↓reduceIte] at hOrd; exact hOrd

private theorem inOrder_swap_of_ne_pair (pre suf : List MicroOp) (a b x y : MicroOp)
    (hOrd : InOrder (pre ++ a :: b :: suf) x y) (hNe : ¬ (x = a ∧ y = b)) :
    InOrder (pre ++ b :: a :: suf) x y := by
  intro i j hi hj hxi hyj
  let n := pre.length
  have hLen : (pre ++ b :: a :: suf).length = (pre ++ a :: b :: suf).length := by
    rw [List.length_append, List.length_append, List.length_cons, List.length_cons, List.length_cons, List.length_cons]
  obtain ⟨hLt0, hLt1⟩ := append_cons2_len_lt pre suf a b
  have hMapLt : ∀ k, k < (pre ++ b :: a :: suf).length → swapIdx n k < (pre ++ a :: b :: suf).length := by
    intro k hk; dsimp only [swapIdx]
    by_cases h1 : k = n
    · rw [ite_eq_left h1]; exact hLt1
    · rw [ite_eq_right h1]; by_cases h2 : k = n + 1
      · rw [ite_eq_left h2]; exact hLt0
      · rw [ite_eq_right h2]; exact hLen ▸ hk
  have hMapGet : ∀ k (hk : k < (pre ++ b :: a :: suf).length),
      (pre ++ a :: b :: suf)[swapIdx n k]'(hMapLt k hk) = (pre ++ b :: a :: suf)[k]'hk := by
    intro k hk; dsimp only [swapIdx]
    by_cases h1 : k = n
    · subst h1; simp only [↓reduceIte]; exact (append_cons2_get1 pre suf a b _).trans (append_cons2_get0 pre suf b a hk).symm
    · by_cases h2 : k = n + 1
      · subst h2; simp only [Nat.ne_of_gt (Nat.lt_succ_self n), ↓reduceIte]
        exact (append_cons2_get0 pre suf a b _).trans (append_cons2_get1 pre suf b a hk).symm
      · simp only [h1, h2, ↓reduceIte]
        by_cases hlt : k < n
        · rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
        · have hge : n ≤ k := Nat.not_lt.mp hlt
          have hgt : n + 1 < k := Nat.lt_of_le_of_ne (Nat.lt_of_le_of_ne hge (Ne.symm h1)) (Ne.symm h2)
          rw [List.getElem_append_right hge, List.getElem_append_right hge]
          exact getElem_swap_tail a b suf (Nat.le_sub_of_add_le' hgt) _ _
  exact swapIdx_lt_of_ne
    (hOrd (swapIdx n i) (swapIdx n j) (hMapLt i hi) (hMapLt j hj)
      ((hMapGet i hi).trans hxi) ((hMapGet j hj).trans hyj))
    (fun ⟨hi3, hj2⟩ => by
      subst hi3; subst hj2
      exact hNe ⟨hxi.symm.trans (append_cons2_get1 pre suf b a hi), hyj.symm.trans (append_cons2_get0 pre suf b a hj)⟩)

private theorem traceEquiv_of_conflict_ordered
    (fps : Array VerifiedTaskFootprint) :
    ∀ k (tr : List MicroOp),
      countInv tr = k →
      tr.Nodup →
      (∀ m, m ∈ tr ↔ m.task < fps.size) →
      (∀ m1 m2, MicroOpsConflict fps m1 m2 → m1.seqIdx < m2.seqIdx → InOrder tr m1 m2) →
      TraceEquiv fps tr (seqTrace fps.size) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro tr hInvEq hNd hMem hConfOrd
    cases k with
    | zero =>
      have hPwLe := (countInv_eq_zero_iff_pairwise tr).mp hInvEq
      have hPwLt : tr.Pairwise (fun a b => a.seqIdx < b.seqIdx) := by
        have hNe := List.pairwise_iff_getElem.mp hNd
        rw [List.pairwise_iff_getElem] at hPwLe ⊢
        intro i j hi hj hij
        exact Nat.lt_of_le_of_ne (hPwLe i j hi hj hij)
          (fun h => hNe i j hi hj hij (microOp_seqIdx_inj h))
      rw [list_eq_of_pairwise_lt_same_mem tr (seqTrace fps.size) hPwLt (seqTrace_pairwise_lt fps.size)
        (fun m => (hMem m).trans (seqTrace_mem_iff fps.size m).symm)]
      exact TraceEquiv.refl _
    | succ k' =>
      obtain ⟨pre, a, b, suf, hTrEq, hbaLt⟩ := exists_adj_inversion tr (hInvEq ▸ Nat.zero_lt_succ k')
      have hNoConf : ¬ MicroOpsConflict fps a b := fun hConf =>
        not_inOrder_adj_rev pre suf a b (hTrEq ▸ hConfOrd b a (microOpsConflict_symm hConf) hbaLt)
      let tr' := pre ++ b :: a :: suf
      have hStep : TraceSwapStep fps tr tr' := hTrEq ▸ TraceSwapStep.swap pre suf a b hNoConf
      have hCountLt : countInv tr' < k' + 1 := by
        have hSwap := countInv_swap pre suf a b hbaLt
        rw [← hTrEq, hInvEq] at hSwap
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_eq hSwap)
      have hPerm : tr'.Perm tr := hTrEq ▸ List.Perm.append_left pre (List.Perm.swap a b suf)
      have hConfOrd' : ∀ m1 m2, MicroOpsConflict fps m1 m2 → m1.seqIdx < m2.seqIdx → InOrder tr' m1 m2 :=
        fun m1 m2 hC hLt => inOrder_swap_of_ne_pair pre suf a b m1 m2 (hTrEq ▸ hConfOrd m1 m2 hC hLt)
          (fun h12 => hNoConf (h12.1 ▸ h12.2 ▸ hC))
      exact TraceEquiv.head hStep
        (ih (countInv tr') hCountLt tr' rfl (hPerm.nodup_iff.mpr hNd) (fun m => hPerm.mem_iff.trans (hMem m)) hConfOrd')

private theorem evalMicroTrace_append {σ : Type} (sem : MicroOp → σ → Except String σ)
    (l1 l2 : List MicroOp) :
    ∀ s : σ, evalMicroTrace sem (l1 ++ l2) s = (evalMicroTrace sem l1 s >>= evalMicroTrace sem l2) := by
  induction l1 with
  | nil => intro _; rfl
  | cons m ms ih =>
    intro s
    simp only [List.cons_append, evalMicroTrace]
    cases sem m s with
    | error _ => rfl
    | ok s' => exact ih s'

private theorem evalMicroTrace_two {σ : Type} (sem : MicroOp → σ → Except String σ)
    (a b : MicroOp) (s : σ) :
    evalMicroTrace sem [a, b] s = (sem a s >>= sem b) := by
  simp only [evalMicroTrace, bind, Except.bind]
  cases sem a s with
  | error _ => rfl
  | ok s' => dsimp only; cases sem b s' <;> rfl

private theorem evalMicroTrace_swap {σ : Type} {fps : Array VerifiedTaskFootprint}
    {sem : MicroOp → σ → Except String σ} (hFR : FootprintRespecting fps sem)
    {tr1 tr2 : List MicroOp} (hSwap : TraceSwapStep fps tr1 tr2) (s0 : σ) :
    evalMicroTrace sem tr1 s0 = evalMicroTrace sem tr2 s0 := by
  cases hSwap with
  | swap pre suf a b hNoConf =>
    rw [evalMicroTrace_append, evalMicroTrace_append]
    cases evalMicroTrace sem pre s0 with
    | error _ => rfl
    | ok s1 =>
      change evalMicroTrace sem ([a, b] ++ suf) s1 = evalMicroTrace sem ([b, a] ++ suf) s1
      rw [evalMicroTrace_append, evalMicroTrace_append, evalMicroTrace_two, evalMicroTrace_two, hFR a b hNoConf s1]

private theorem evalMicroTrace_of_traceEquiv {σ : Type} {fps : Array VerifiedTaskFootprint}
    {sem : MicroOp → σ → Except String σ} (hFR : FootprintRespecting fps sem)
    {tr1 tr2 : List MicroOp} (hEq : TraceEquiv fps tr1 tr2) (s0 : σ) :
    evalMicroTrace sem tr1 s0 = evalMicroTrace sem tr2 s0 := by
  induction hEq with
  | refl _ => rfl
  | head hStep _ ih => exact (evalMicroTrace_swap hFR hStep s0).trans ih

private theorem concTrace_snoc {fps : Array VerifiedTaskFootprint}
    {st0 st1 st2 : ConcState} {tr : List MicroOp} {m : MicroOp}
    (hPre : ConcTrace fps st0 tr st1) (hStep : ConcStep fps st1 m st2) :
    ConcTrace fps st0 (tr ++ [m]) st2 := by
  induction hPre with
  | nil _ => exact ConcTrace.cons hStep (ConcTrace.nil _)
  | cons hS _ ih => exact ConcTrace.cons hS (ih hStep)

private theorem concTrace_inOrder_of_step_guard {fps : Array VerifiedTaskFootprint}
    {st0 st1 : ConcState} {tr : List MicroOp} (hTr : ConcTrace fps st0 tr st1)
    {m1 m2 : MicroOp}
    (hGuard : ∀ stA stB trPre trSuf,
      ConcTrace fps st0 trPre stA →
      ConcStep fps stA m2 stB →
      ConcTrace fps stB trSuf st1 →
      tr = trPre ++ m2 :: trSuf →
      microOpDone stA m1 = true) :
    InOrder tr m1 m2 := by
  have hAux : ∀ {sA sB : ConcState} {l : List MicroOp} (hSub : ConcTrace fps sA l sB)
      (hEnd : sB = st1)
      (trPre : List MicroOp) (hPre : ConcTrace fps st0 trPre sA) (hEq : tr = trPre ++ l),
      InOrder l m1 m2 := by
    intro sA sB l hSub
    induction hSub with
    | nil _ => intro _ _ _ _ _ _ hi; cases hi
    | @cons s0 s1 s2 m rest hStep hRest ih =>
      intro hEnd trPre hPre hEq i j hi hj hxi hyj
      subst hEnd
      cases i with
      | zero =>
        cases j with
        | zero =>
          simp only [List.getElem_cons_zero] at hxi hyj
          subst hxi; subst hyj
          cases hStep with
          | step hCan =>
            have hD := hGuard s0 _ trPre rest hPre (ConcStep.step hCan) hRest hEq
            rw [canStartOp_not_done hCan] at hD; cases hD
        | succ j' => exact Nat.zero_lt_succ j'
      | succ i' =>
        cases j with
        | zero =>
          exfalso
          simp only [List.getElem_cons_zero] at hyj; subst hyj
          have hDoneS0 := hGuard s0 s1 trPre rest hPre hStep hRest hEq
          cases hStep with
          | step _ =>
            have hDoneS1 := setMicroOpDone_mono s0 m m1 hDoneS0
            have hInRest : m1 ∈ rest := hxi ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi)
            have hFalse := ((concTrace_nodup_and_mem hRest).2.1 m1 hInRest).1
            rw [hDoneS1] at hFalse; cases hFalse
        | succ j' =>
          exact Nat.succ_lt_succ (ih rfl (trPre ++ [m]) (concTrace_snoc hPre hStep)
            (by rw [List.append_assoc]; exact hEq) i' j'
            (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
            (by rw [List.getElem_cons_succ] at hxi; exact hxi)
            (by rw [List.getElem_cons_succ] at hyj; exact hyj))
  exact hAux hTr rfl [] (ConcTrace.nil st0) rfl

private theorem inOrder_trans {l : List MicroOp} {a b c : MicroOp}
    (hbMem : b ∈ l) (h1 : InOrder l a b) (h2 : InOrder l b c) : InOrder l a c := by
  intro i k hi hk hai hck
  obtain ⟨j, hj, hbj⟩ := List.mem_iff_getElem.mp hbMem
  exact Nat.lt_trans (h1 i j hi hj hai hbj) (h2 j k hj hk hbj hck)

private theorem l2OpTouches_done_of_l2AccessDone {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k : Nat} {a : VerifiedL2Access} {m : MicroOp}
    (hmTask : m.task = k) (hT : l2OpTouches fps m a) (hDone : l2AccessDone fps st k a) :
    microOpDone st m = true := by
  unfold l2AccessDone at hDone; unfold l2OpTouches at hT
  cases m with
  | s1 _ =>
    dsimp only [MicroOp.task] at hmTask; cases hmTask
    cases ha : a.role with
    | src1Stage | src1L2 => rw [ha] at hDone; exact hInv.cImpS1 k hDone
    | _ => rw [ha] at hT; exact False.elim hT
  | s2 _ =>
    dsimp only [MicroOp.task] at hmTask; cases hmTask
    cases ha : a.role with
    | src2Stage | src2L2 => rw [ha] at hDone; exact hInv.cImpS2 k hDone
    | _ => rw [ha] at hT; exact False.elim hT
  | c _ =>
    dsimp only [MicroOp.task] at hmTask; cases hmTask
    cases ha : a.role with
    | resStage => rw [ha] at hDone; exact hInv.rImpC k hDone
    | resL2 =>
      rw [ha] at hDone
      cases hmb : fps[k]!.isMultiBatch with
      | false => rw [hmb] at hDone; exact hDone
      | true => rw [hmb] at hDone; exact hInv.rImpC k hDone
    | _ => rw [ha] at hDone; exact hDone
  | r _ =>
    dsimp only [MicroOp.task] at hmTask; cases hmTask
    cases ha : a.role with
    | resStage => rw [ha] at hDone; exact hDone
    | resL2 => rw [ha] at hT hDone; dsimp only at hT; rw [hT] at hDone; exact hDone
    | _ => rw [ha] at hT; exact False.elim hT

private theorem concTrace_inOrder_of_canStart {fps : Array VerifiedTaskFootprint}
    {st0 st1 : ConcState} {tr : List MicroOp} (hTr : ConcTrace fps st0 tr st1)
    {m1 m2 : MicroOp} (h : ∀ stA, canStartOp fps stA m2 → microOpDone stA m1 = true) :
    InOrder tr m1 m2 :=
  concTrace_inOrder_of_step_guard hTr fun _ _ _ _ _ hStep _ _ => by
    cases hStep with | step hc => exact h _ hc

private theorem l2StartOp_le_touched {fps : Array VerifiedTaskFootprint}
    {tr : List MicroOp} {stEnd : ConcState}
    (hTr : ConcTrace fps initConcState tr stEnd)
    {i : Nat} {b : VerifiedL2Access} {m2 : MicroOp}
    (hm2Task : m2.task = i) (hT2 : l2OpTouches fps m2 b) :
    l2AccessStartOp i b = m2 ∨ InOrder tr (l2AccessStartOp i b) m2 := by
  unfold l2AccessStartOp; unfold l2OpTouches at hT2
  cases m2 with
  | s1 _ =>
    dsimp only [MicroOp.task] at hm2Task; cases hm2Task
    cases hb : b.role with | src1Stage | src1L2 => exact Or.inl rfl | _ => rw [hb] at hT2; exact False.elim hT2
  | s2 _ =>
    dsimp only [MicroOp.task] at hm2Task; cases hm2Task
    cases hb : b.role with | src2Stage | src2L2 => exact Or.inl rfl | _ => rw [hb] at hT2; exact False.elim hT2
  | c _ =>
    dsimp only [MicroOp.task] at hm2Task; cases hm2Task
    cases b.role with
    | src1Stage | src1L2 => exact Or.inr (concTrace_inOrder_of_canStart hTr fun _ hc => hc.2.2.1)
    | src2Stage | src2L2 => exact Or.inr (concTrace_inOrder_of_canStart hTr fun _ hc => hc.2.2.2.1)
    | resStage | resL2 => exact Or.inl rfl
  | r _ =>
    dsimp only [MicroOp.task] at hm2Task; cases hm2Task
    cases hb : b.role with
    | resStage | resL2 => exact Or.inr (concTrace_inOrder_of_canStart hTr fun _ hc => hc.2.2)
    | _ => rw [hb] at hT2; exact False.elim hT2

private theorem hazOk_of_two_tasks {fps : Array VerifiedTaskFootprint}
    (hHaz : fps.size ≤ 1 ∨ verifyProgramHazards fps = .ok ())
    {t1 t2 : Nat} (hlt : t1 < t2) (ht2 : t2 < fps.size) :
    verifyProgramHazards fps = .ok () :=
  hHaz.elim (fun hLe =>
    absurd (Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.lt_of_le_of_lt (Nat.zero_le t1) hlt)) ht2)
      (Nat.not_lt_of_ge hLe)) id

/-- Mazurkiewicz trace serializability: every complete concurrent execution trace of a
    verified program (`verifyProgramHazards fps = .ok ()` or `fps.size ≤ 1`, with
    `ExtProducersValid fps`) is Mazurkiewicz trace-equivalent to `seqTrace fps.size`, and
    evaluates identically under every `FootprintRespecting` semantics. -/
theorem concurrent_trace_serializable
    (fps : Array VerifiedTaskFootprint)
    (hHaz : fps.size ≤ 1 ∨ verifyProgramHazards fps = .ok ())
    (hExt : ExtProducersValid fps)
    (tr : List MicroOp) (stEnd : ConcState)
    (hTr : ConcTrace fps initConcState tr stEnd)
    (hDone : allDone fps.size stEnd) :
    TraceEquiv fps tr (seqTrace fps.size) ∧
    ∀ {σ : Type} (sem : MicroOp → σ → Except String σ),
      FootprintRespecting fps sem →
      ∀ (s0 : σ), evalMicroTrace sem tr s0 = evalMicroTrace sem (seqTrace fps.size) s0 := by
  obtain ⟨hNd, hMem, _⟩ := concurrent_complete_trace_structure fps tr stEnd hTr hDone
  have hConfOrd : ∀ m1 m2, MicroOpsConflict fps m1 m2 → m1.seqIdx < m2.seqIdx → InOrder tr m1 m2 := by
    intro m1 m2 hConf hLt
    rcases hConf with ⟨hSameTask, hNotS1S2⟩ | ⟨hDiffTask, hL2 | hDram⟩
    -- Case 1: same task (`m1.task = m2.task`, not `(s1, s2)` or `(s2, s1)`)
    · apply concTrace_inOrder_of_step_guard hTr
      intro sA _ _ _ hPre hStep _ _
      have hInv := concInv_trace (concInv_init fps) hPre
      cases hStep with
      | step hCan =>
        have hPhLt : m1.phase < m2.phase := by
          unfold MicroOp.seqIdx at hLt; rw [hSameTask] at hLt
          exact Nat.lt_of_add_lt_add_left hLt
        cases m1 <;> cases m2 <;> simp only [MicroOp.task, MicroOp.phase] at hSameTask hPhLt
        all_goals subst hSameTask
        all_goals first
          | exact absurd hPhLt (Nat.not_lt_of_ge (Nat.le_refl _))
          | exact absurd hPhLt (Nat.not_lt_of_ge (Nat.zero_le _))
          | exact absurd hPhLt (Nat.not_lt_of_ge (Nat.le_succ _))
          | exact absurd hPhLt (Nat.not_lt_of_ge (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)))
          | exact absurd (Or.inl ⟨rfl, rfl⟩) hNotS1S2
          | exact hCan.2.2.1
          | exact hInv.cImpS1 _ hCan.2.2
          | exact hCan.2.2.2.1
          | exact hInv.cImpS2 _ hCan.2.2
          | exact hCan.2.2
    -- Case 2: distinct tasks, L2 conflict
    · rcases hL2 with ⟨_, hm2Sz, a, ha, b, hb, hT1, hT2, hWr, hOv⟩
      have hTaskLt := microOp_task_lt_of_seqIdx_lt hDiffTask hLt
      have hHazOk := hazOk_of_two_tasks hHaz hTaskLt hm2Sz
      have hOrdStart : InOrder tr m1 (l2AccessStartOp m2.task b) :=
        concTrace_inOrder_of_step_guard hTr fun sA _ _ _ hPre hStep _ _ => by
          cases hStep with
          | step hCan =>
            exact l2OpTouches_done_of_l2AccessDone (concInv_trace (concInv_init fps) hPre) rfl hT1
              ((concurrent_race_free fps hHazOk hExt _ sA hPre).1 m1.task m2.task hTaskLt hm2Sz a ha b hb hWr hOv hCan)
      rcases l2StartOp_le_touched hTr rfl hT2 with hEq | hStartLt
      · rwa [hEq] at hOrdStart
      · exact inOrder_trans (by rw [hMem]; unfold l2AccessStartOp; cases b.role <;> exact hm2Sz) hOrdStart hStartLt
    -- Case 3: distinct tasks, DRAM conflict
    · rcases hDram with ⟨_, hm2Sz, a, ha, b, hb, hOp1, hOp2, hRes, hWr, hOv⟩
      have hTaskLt := microOp_task_lt_of_seqIdx_lt hDiffTask hLt
      have hHazOk := hazOk_of_two_tasks hHaz hTaskLt hm2Sz
      exact concTrace_inOrder_of_step_guard hTr fun sA _ _ _ hPre hStep _ _ => by
        cases hStep with
        | step hCan =>
          have haDone := (concurrent_race_free fps hHazOk hExt _ sA hPre).2.1
            m1.task m2.task hTaskLt hm2Sz a ha b hb hRes hWr hOv (hOp2 ▸ hCan)
          unfold dramAccessDone at haDone; rw [← hOp1] at haDone; exact haDone
  have hEquiv := traceEquiv_of_conflict_ordered fps (countInv tr) tr rfl hNd hMem hConfOrd
  exact ⟨hEquiv, fun sem hFR s0 => evalMicroTrace_of_traceEquiv hFR hEquiv s0⟩

-- ============================================================================
-- 7. Deliverable 3.4: Concrete Byte-Level Memory Model Non-Vacuity
-- ============================================================================

private theorem microOp_s1_s2_of_phase {m1 m2 : MicroOp}
    (hSame : m1.task = m2.task) (hp1 : m1.phase = 0) (hp2 : m2.phase = 1) :
    m1 = .s1 m1.task ∧ m2 = .s2 m1.task := by
  cases m1 with
  | s2 _ | c _ | r _ => cases hp1
  | s1 t1 =>
    cases m2 with
    | s1 _ | c _ | r _ => cases hp2
    | s2 t2 => exact ⟨rfl, congrArg MicroOp.s2 hSame.symm⟩

private theorem either_write_of_flag {w1 w2 a1 a2 : Bool}
    (hAtLeast : w1 = true ∨ w2 = true) (h1 : w1 = false ∨ a1 = true) (h2 : w2 = false ∨ a2 = true) :
    a1 = true ∨ a2 = true :=
  hAtLeast.elim (fun h => Or.inl (h1.elim (fun hc => by rw [h] at hc; cases hc) id))
                (fun h => Or.inr (h2.elim (fun hc => by rw [h] at hc; cases hc) id))

private theorem same_task_s1_s2_of_no_conflict {fps : Array VerifiedTaskFootprint} {m1 m2 : MicroOp}
    (hNoConf : ¬ MicroOpsConflict fps m1 m2) (hSame : m1.task = m2.task) :
    (m1 = .s1 m1.task ∧ m2 = .s2 m1.task) ∨ (m2 = .s1 m2.task ∧ m1 = .s2 m2.task) :=
  (Classical.byContradiction fun hnot => hNoConf (Or.inl ⟨hSame, hnot⟩)).elim
    (fun ⟨hp1, hp2⟩ => Or.inl (microOp_s1_s2_of_phase hSame hp1 hp2))
    (fun ⟨hp1, hp2⟩ => Or.inr (microOp_s1_s2_of_phase hSame.symm hp2 hp1))

private theorem byteInL2_disjoint_of_no_conflict
    {fps : Array VerifiedTaskFootprint} (hIntra : IntraTaskS1S2Disjoint fps)
    {m1 m2 : MicroOp} (hNoConf : ¬ MicroOpsConflict fps m1 m2)
    {addr : Nat} {w1 w2 : Bool} (hAtLeastOneWrite : w1 = true ∨ w2 = true)
    (h1 : ByteInL2Footprint fps m1 w1 addr) (h2 : ByteInL2Footprint fps m2 w2 addr) : False := by
  rcases h1 with ⟨hm1Sz, a, ha, hT1, hW1, haLo, haHi⟩
  rcases h2 with ⟨hm2Sz, b, hb, hT2, hW2, hbLo, hbHi⟩
  have hWr := either_write_of_flag hAtLeastOneWrite hW1 hW2
  have hOv := vIntervalsOverlap_of_witness a.lo a.hi b.lo b.hi ⟨addr, haLo, haHi, hbLo, hbHi⟩
  by_cases hSame : m1.task = m2.task
  · rcases same_task_s1_s2_of_no_conflict hNoConf hSame with ⟨hm1, hm2⟩ | ⟨hm2, hm1⟩
    · rw [hm1] at hT1; rw [hm2] at hT2; rw [← hSame] at hb
      rw [(hIntra _ hm1Sz).1 a ha b hb hT1 hT2 hWr] at hOv; cases hOv
    · rw [hm1] at hT1; rw [hm2] at hT2; rw [hSame] at ha hm1Sz
      rw [vIntervalsOverlap_symm, (hIntra _ hm1Sz).1 b hb a ha hT2 hT1 hWr.symm] at hOv; cases hOv
  · exact hNoConf (Or.inr ⟨hSame, Or.inl ⟨hm1Sz, hm2Sz, a, ha, b, hb, hT1, hT2, hWr, hOv⟩⟩)

private theorem byteInDram_disjoint_of_no_conflict
    {fps : Array VerifiedTaskFootprint} (hIntra : IntraTaskS1S2Disjoint fps)
    {m1 m2 : MicroOp} (hNoConf : ¬ MicroOpsConflict fps m1 m2)
    {res : BarResource} {addr : Nat} {w1 w2 : Bool} (hAtLeastOneWrite : w1 = true ∨ w2 = true)
    (h1 : ByteInDramFootprint fps m1 w1 res addr) (h2 : ByteInDramFootprint fps m2 w2 res addr) : False := by
  rcases h1 with ⟨hm1Sz, a, ha, hOp1, hRes1, hW1, haLo, haHi⟩
  rcases h2 with ⟨hm2Sz, b, hb, hOp2, hRes2, hW2, hbLo, hbHi⟩
  have hWr := either_write_of_flag hAtLeastOneWrite hW1 hW2
  have hOv := vIntervalsOverlap_of_witness a.lo a.hi b.lo b.hi ⟨addr, haLo, haHi, hbLo, hbHi⟩
  by_cases hSame : m1.task = m2.task
  · rcases same_task_s1_s2_of_no_conflict hNoConf hSame with ⟨hm1, hm2⟩ | ⟨hm2, hm1⟩
    · rw [hm1] at hOp1; rw [hm2] at hOp2; rw [← hSame] at hb
      rw [(hIntra _ hm1Sz).2 a ha b hb hOp1 hOp2 (hRes1.trans hRes2.symm) hWr] at hOv; cases hOv
    · rw [hm1] at hOp1; rw [hm2] at hOp2; rw [hSame] at ha hm1Sz
      rw [vIntervalsOverlap_symm, (hIntra _ hm1Sz).2 b hb a ha hOp2 hOp1 (hRes2.trans hRes1.symm) hWr.symm] at hOv; cases hOv
  · exact hNoConf (Or.inr ⟨hSame, Or.inr ⟨hm1Sz, hm2Sz, a, ha, b, hb, hOp1, hOp2,
      hRes1.trans hRes2.symm, hWr, hOv⟩⟩)

/-- Any concrete byte-level `ByteMicroOpSem` over `ByteMemState` satisfies `FootprintRespecting fps`
    (non-vacuity witness for `FootprintRespecting`). -/
theorem byteMemSem_footprintRespecting
    (fps : Array VerifiedTaskFootprint)
    (hIntra : IntraTaskS1S2Disjoint fps)
    (b : ByteMicroOpSem fps) :
    FootprintRespecting fps b.toSem := by
  intro m1 m2 hNoConf s
  simp only [ByteMicroOpSem.toSem, bind, Except.bind, Except.ok.injEq]
  have hRead12 := b.readDeps m1 s (b.step m2 s)
    (fun a ha => (b.l2Frame m2 s a (fun hw2 => byteInL2_disjoint_of_no_conflict hIntra hNoConf (Or.inr rfl) ha hw2)).symm)
    (fun r a ha => (b.dramFrame m2 s r a (fun hw2 => byteInDram_disjoint_of_no_conflict hIntra hNoConf (Or.inr rfl) ha hw2)).symm)
  have hRead21 := b.readDeps m2 s (b.step m1 s)
    (fun a ha => (b.l2Frame m1 s a (fun hw1 => byteInL2_disjoint_of_no_conflict hIntra hNoConf (Or.inl rfl) hw1 ha)).symm)
    (fun r a ha => (b.dramFrame m1 s r a (fun hw1 => byteInDram_disjoint_of_no_conflict hIntra hNoConf (Or.inl rfl) hw1 ha)).symm)
  have hL2Eq : ∀ addr, (b.step m2 (b.step m1 s)).l2 addr = (b.step m1 (b.step m2 s)).l2 addr := by
    intro addr
    by_cases hw1 : ByteInL2Footprint fps m1 true addr
    · rw [b.l2Frame m2 (b.step m1 s) addr (fun hw2 => byteInL2_disjoint_of_no_conflict hIntra hNoConf (Or.inl rfl) hw1 hw2)]
      exact hRead12.1 addr hw1
    · by_cases hw2 : ByteInL2Footprint fps m2 true addr
      · rw [b.l2Frame m1 (b.step m2 s) addr hw1]; exact (hRead21.1 addr hw2).symm
      · rw [b.l2Frame m2 (b.step m1 s) addr hw2, b.l2Frame m1 s addr hw1,
            b.l2Frame m1 (b.step m2 s) addr hw1, b.l2Frame m2 s addr hw2]
  have hDramEq : ∀ res addr,
      (b.step m2 (b.step m1 s)).readDram res addr = (b.step m1 (b.step m2 s)).readDram res addr := by
    intro res addr
    by_cases hw1 : ByteInDramFootprint fps m1 true res addr
    · rw [b.dramFrame m2 (b.step m1 s) res addr (fun hw2 => byteInDram_disjoint_of_no_conflict hIntra hNoConf (Or.inl rfl) hw1 hw2)]
      exact hRead12.2 res addr hw1
    · by_cases hw2 : ByteInDramFootprint fps m2 true res addr
      · rw [b.dramFrame m1 (b.step m2 s) res addr hw1]; exact (hRead21.2 res addr hw2).symm
      · rw [b.dramFrame m2 (b.step m1 s) res addr hw2, b.dramFrame m1 s res addr hw1,
            b.dramFrame m1 (b.step m2 s) res addr hw1, b.dramFrame m2 s res addr hw2]
  cases h1 : b.step m2 (b.step m1 s) with
  | mk l2A scA sfA kA =>
    cases h2 : b.step m1 (b.step m2 s) with
    | mk l2B scB sfB kB =>
      congr 1
      · funext a; have := hL2Eq a; rw [h1, h2] at this; exact this
      · funext a; have := hDramEq .scratch a; rw [h1, h2] at this; exact this
      · funext i a; have := hDramEq (.surface i "") a; rw [h1, h2] at this; exact this
      · funext a; have := hDramEq .kernel a; rw [h1, h2] at this; exact this

-- ============================================================================
-- 8. Deliverable 3.5: `compileAneProgram_verifyFootprints`
-- ============================================================================

private theorem checkRange_ok_cs {lo hi : Nat} {f : Nat → Except String Unit}
    (h : checkRange lo hi f = .ok ()) :
    ∀ i, lo ≤ i → i < hi → f i = .ok () := by
  intro i hlo hhi
  have haux : ∀ d lo, d = hi - lo → checkRange lo hi f = .ok () → lo ≤ i → i < hi → f i = .ok () := by
    intro d
    induction d with
    | zero =>
      intro lo hd _ hlo' hhi'
      exact absurd (Nat.lt_of_le_of_lt hlo' hhi') (Nat.not_lt_of_ge (Nat.le_of_sub_eq_zero hd.symm))
    | succ r ih =>
      intro lo hd hchk hlo' hhi'
      have hlt : lo < hi := Nat.lt_of_le_of_lt hlo' hhi'
      unfold checkRange at hchk
      simp only [hlt, ↓reduceDIte] at hchk
      cases hflo : f lo with
      | error _ => rw [hflo] at hchk; cases hchk
      | ok u =>
        cases u; rw [hflo] at hchk
        rcases Nat.lt_or_eq_of_le hlo' with hgt | hEq
        · have hd' : r = hi - (lo + 1) := by
            rw [Nat.sub_add_eq, ← hd, Nat.add_sub_cancel]
          exact ih (lo + 1) hd' hchk hgt hhi'
        · subst hEq; exact hflo
  exact haux (hi - lo) lo rfl h hlo hhi

/-- Extracting all structural S5 guarantees directly from `verifyHwxTasksWithFootprints`. -/
theorem verifyHwxTasksWithFootprints_props
    (hwx : ByteArray) (info : HwxInfo)
    (summary : TaskVerifySummary) (fps : Array VerifiedTaskFootprint)
    (hOk : verifyHwxTasksWithFootprints hwx info true = .ok (summary, fps)) :
    fps.size = summary.total ∧
    ExtProducersValid fps ∧
    verifyProgramHazards fps = .ok () := by
  unfold verifyHwxTasksWithFootprints at hOk
  obtain ⟨_, tasks, hRead, hDec, h1⟩ := except_bind_2 hOk; clear hOk hRead hDec
  extract_lets -underBinder +onlyGivenNames jpMax at h1
  obtain ⟨hMax, h2⟩ := except_ite_prop_throw_ok h1; clear h1 hMax
  dsimp -zeta only [jpMax] at h2; clear jpMax
  extract_lets -underBinder +onlyGivenNames jpK at h2
  have hKEx : ∃ kb, jpK kb = .ok (summary, fps) := by
    cases hk : info.kernelSection with
    | none => rw [hk] at h2; exact ⟨none, h2⟩
    | some _ => rw [hk] at h2; obtain ⟨kb, _, h⟩ := except_bind_ok h2; exact ⟨kb, h⟩
  obtain ⟨_, h3⟩ := hKEx; clear h2
  dsimp -zeta only [jpK] at h3; clear jpK
  obtain ⟨stLoop, hLoop, h4⟩ := except_bind_ok h3; clear h3 hLoop
  extract_lets -underBinder +onlyGivenNames jpT0 at h4
  obtain ⟨hTotNe0, h5⟩ := except_ite_throw_ok h4; clear h4
  dsimp -zeta only [jpT0] at h5
  extract_lets -underBinder +onlyGivenNames jpSz at h5
  obtain ⟨hSzMatch, h6⟩ := except_ite_throw_ok h5; clear h5
  dsimp -zeta only [jpSz] at h6
  simp only [Bool.true_and, beq_eq_false_iff_ne, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hTotNe0 hSzMatch
  have hCondHaz : (stLoop.2.2.2.2.2.2.2.2.2.2.2.size == tasks.size &&
      stLoop.2.2.2.2.2.2.2.2.2.2.2.size > 0) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨hSzMatch.2, Nat.pos_of_ne_zero (hSzMatch.1 ▸ hTotNe0)⟩
  simp only [hCondHaz, ↓reduceIte] at h6; clear hCondHaz hTotNe0
  obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, hHaz, hExtChk, hRel, hPure⟩ := except_bind_3 h6; clear h6 hRel
  cases hPure
  refine ⟨hSzMatch.1, ?_, hHaz⟩
  intro i hi p hp
  have hiOk := checkRange_ok_cs hExtChk i (Nat.zero_le i) hi
  rw [hp] at hiOk; dsimp only at hiOk
  by_cases hlt : p < i
  · exact hlt
  · rw [ite_eq_right hlt] at hiOk; cases hiOk

private theorem except_bind_pure_snd {ε α β γ : Type} {e : Except ε α} {a b : β} {c d : γ}
    (h : (e >>= fun _ => pure (a, c)) = .ok (b, d)) : d = c := by
  obtain ⟨_, _, h⟩ := except_bind_ok h; cases h; rfl

private theorem syncAndEmit_verified (mp : Vane.Machine.MachineProgram) (cm : CompiledMachineProgram)
    (h : syncAndEmit mp = .ok cm) :
    verifyHwxTasksSummary cm.hwx cm.info true = .ok cm.verifySummary := by
  unfold syncAndEmit at h
  obtain ⟨_, _, hPrep, hLoop, h1⟩ := except_bind_2 h; clear h hPrep hLoop
  extract_lets -underBinder +onlyGivenNames _ _ jpSc at h1
  have hTail : ∀ sc, jpSc sc = .ok cm → verifyHwxTasksSummary cm.hwx cm.info true = .ok cm.verifySummary := by
    intro sc hSc
    dsimp -zeta only [jpSc] at hSc; clear jpSc h1
    obtain ⟨_, _, _, hVer, hSc⟩ := except_bind_2 hSc
    obtain ⟨_, hSc⟩ := except_ite_throw_ok hSc
    cases hSc; exact hVer
  clear_value jpSc
  refine except_ite_branch_ok h1 (hTail none) fun h2 => ?_
  obtain ⟨_, _, _, _, h3⟩ := except_bind_2 h2; exact hTail _ h3

private theorem finalizeAneCompile_cm_eq
    {aneIn a aneOut : AneProgram} {c cm : CompiledMachineProgram}
    (h : finalizeAneCompile aneIn a c = .ok (aneOut, cm)) : cm = c := by
  unfold finalizeAneCompile at h
  extract_lets -underBinder +onlyGivenNames jp1 at h
  have hTail : jp1 () = .ok (aneOut, cm) → cm = c := by
    intro hOk
    dsimp -zeta only [jp1] at hOk; clear jp1 h
    obtain ⟨_, _, _, _, _, _, hOk⟩ := except_bind_3 hOk
    exact except_ite_branch_ok hOk except_bind_pure_snd fun h =>
      except_ite_branch_ok h except_bind_pure_snd fun h =>
        except_ite_branch_ok h except_bind_pure_snd fun h => by cases h
  clear_value jp1
  exact except_ite_branch_ok h (fun h1 => by obtain ⟨_, _, _, _, h2⟩ := except_bind_2 h1; exact hTail h2) hTail

private theorem forIn_list_inv {α β : Type} (P : β → Prop)
    (f : α → β → Except String (ForInStep β))
    (hPres : ∀ x a step, P a → f x a = .ok step →
      match step with | .yield b => P b | .done b => P b)
    (l : List α) :
    ∀ (init res : β), P init → forIn l init f = .ok res → P res := by
  induction l with
  | nil => intro init res hInit h; rw [List.forIn_nil] at h; cases h; exact hInit
  | cons x xs ih =>
    intro init res hInit h
    rw [List.forIn_cons] at h
    obtain ⟨step, hfx, hRest⟩ := except_bind_ok h
    have hP := hPres x init step hInit hfx
    cases step with
    | done _ => cases hRest; exact hP
    | yield b => exact ih b res hP hRest

private theorem forIn_range_inv {β : Type} (P : β → Prop)
    (r : Std.Legacy.Range) (f : Nat → β → Except String (ForInStep β))
    (hPres : ∀ x a step, P a → f x a = .ok step →
      match step with | .yield b => P b | .done b => P b)
    (init res : β) (hInit : P init) (h : forIn r init f = .ok res) : P res := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  exact forIn_list_inv P f hPres _ init res hInit h

private theorem compileAneProgram_verified
    (aneProg : AneProgram) (stripMode : StripMode) (allowW : Bool)
    (aneOut : AneProgram) (cm : CompiledMachineProgram)
    (h : compileAneProgram aneProg stripMode allowW = .ok (aneOut, cm)) :
    verifyHwxTasksSummary cm.hwx cm.info true = .ok cm.verifySummary := by
  unfold compileAneProgram at h
  obtain ⟨aneSplit, _, h⟩ := except_bind_ok h
  cases stripMode with
  | off =>
    obtain ⟨mp, c, _, hSync, hFin⟩ := except_bind_2 h
    rw [finalizeAneCompile_cm_eq hFin]; exact syncAndEmit_verified mp c hSync
  | fixed _ =>
    obtain ⟨_, mp, c, _, _, hSync, hFin⟩ := except_bind_3 h
    rw [finalizeAneCompile_cm_eq hFin]; exact syncAndEmit_verified mp c hSync
  | auto =>
    dsimp -zeta only at h
    extract_lets -underBinder +onlyGivenNames unstrippedMpRes jpAuto at h
    have hAuto : jpAuto () = .ok (aneOut, cm) →
        verifyHwxTasksSummary cm.hwx cm.info true = .ok cm.verifySummary := by
      intro hA
      dsimp -zeta only [jpAuto] at hA; clear jpAuto h
      extract_lets -underBinder +onlyGivenNames jpFallback at hA
      have hFallback : jpFallback () = .ok (aneOut, cm) →
          verifyHwxTasksSummary cm.hwx cm.info true = .ok cm.verifySummary := by
        intro hf
        dsimp -zeta only [jpFallback] at hf; clear jpFallback hA
        obtain ⟨mp, c, _, hSync, hFin⟩ := except_bind_2 hf
        rw [finalizeAneCompile_cm_eq hFin]; exact syncAndEmit_verified mp c hSync
      clear_value jpFallback
      cases hElig : Vane.Backend.Cascade.checkHStripEligible aneSplit with
      | ok tup =>
        rcases tup with ⟨hFull, _, radii, maxTasks⟩
        rw [hElig] at hA; dsimp only at hA; clear hElig
        refine except_ite_prop_branch_ok hA (fun hA => ?_) hFallback
        cases hStart : chooseAutoStripHeightExact aneSplit hFull radii (Vane.Tiling.ceilDiv hFull (maxTasks / aneSplit.graph.nodes.size)) with
        | none => rw [hStart] at hA; exact hFallback hA
        | some startH =>
          rw [hStart] at hA; clear hStart
          obtain ⟨loopRes, hLoop, hAfter⟩ := except_bind_ok hA; clear hA
          have hInvLoop : ∀ res, loopRes.2 = some res →
              verifyHwxTasksSummary res.2.hwx res.2.info true = .ok res.2.verifySummary := by
            clear hAfter hFallback
            exact forIn_range_inv
              (P := fun st : Nat × Option (AneProgram × CompiledMachineProgram) =>
                ∀ res, st.2 = some res →
                  verifyHwxTasksSummary res.2.hwx res.2.info true = .ok res.2.verifySummary)
              _ _
              (fun _ a step hPa hf =>
                except_ite_branch_ok hf (fun hf => by cases hf; exact hPa) fun hf => by
                  cases hAtt : (do
                    let aneCasc ← Vane.Backend.Cascade.unrollHStripCascade aneSplit hFull radii maxTasks a.1
                    let mp ← Vane.Backend.MemoryPlan.planMemory aneCasc
                    let c ← syncAndEmit mp
                    pure (aneCasc, c)) with
                  | ok res =>
                    rw [hAtt] at hf; cases hf; intro r hr; cases hr
                    obtain ⟨_, mp, c, _, _, hSync, hPure⟩ := except_bind_3 hAtt
                    cases hPure; exact syncAndEmit_verified mp c hSync
                  | error msg =>
                    rw [hAtt] at hf; dsimp only at hf
                    exact except_ite_branch_ok hf
                      (fun hf => except_ite_prop_branch_ok hf (fun hf => by cases hf; exact hPa) (fun hf => by cases hf; exact hPa))
                      (fun hf => by cases hf; exact hPa))
              _ _ (fun _ hc => by cases hc) hLoop
          clear hLoop
          cases hSome : loopRes.2 with
          | none => rw [hSome] at hAfter; exact hFallback hAfter
          | some res =>
            rw [hSome] at hAfter; dsimp only at hAfter
            cases hFin : finalizeAneCompile aneProg res.1 res.2 with
            | error _ => rw [hFin] at hAfter; exact hFallback hAfter
            | ok _ => rw [hFin] at hAfter; cases hAfter; rw [finalizeAneCompile_cm_eq hFin]; exact hInvLoop res hSome
      | error _ =>
        rw [hElig] at hA; dsimp only at hA; clear hElig
        refine except_ite_branch_ok hA (fun hA => ?_) hFallback
        cases hW : Vane.Backend.Cascade.cascadePass aneSplit { stripMode := .auto, allowSequenceWStrip := true } with
        | error _ => rw [hW] at hA; exact hFallback hA
        | ok wCasc =>
          rw [hW] at hA; dsimp only at hA; clear hW
          refine except_ite_prop_branch_ok hA (fun hA => ?_) hFallback
          cases hMp : Vane.Backend.MemoryPlan.planMemory wCasc with
          | error _ => rw [hMp] at hA; exact hFallback hA
          | ok mp =>
            rw [hMp] at hA; dsimp only at hA; clear hMp
            cases hSync : syncAndEmit mp with
            | error _ => rw [hSync] at hA; exact hFallback hA
            | ok c =>
              rw [hSync] at hA; dsimp only at hA
              cases hFin : finalizeAneCompile aneProg wCasc c with
              | error _ => rw [hFin] at hA; exact hFallback hA
              | ok _ => rw [hFin] at hA; cases hA; rw [finalizeAneCompile_cm_eq hFin]; exact syncAndEmit_verified mp c hSync
    clear_value unstrippedMpRes jpAuto
    cases unstrippedMpRes with
    | error _ => exact hAuto h
    | ok mp =>
      dsimp only at h
      refine except_ite_branch_ok h (fun h1 => ?_) hAuto
      obtain ⟨c, hSync, hFin⟩ := except_bind_ok h1
      rw [finalizeAneCompile_cm_eq hFin]; exact syncAndEmit_verified mp c hSync

/-- Every `.ok (aneOut, cm)` emitted by `compileAneProgram` passes `verifyHwxTasksWithFootprints`,
    producing footprints `fps` with `fps.size = cm.verifySummary.total`, `ExtProducersValid fps`,
    and `verifyProgramHazards fps = .ok ()`. -/
theorem compileAneProgram_verifyFootprints
    (aneProg : AneProgram) (stripMode : StripMode) (allowW : Bool)
    (aneOut : AneProgram) (cm : CompiledMachineProgram)
    (h : compileAneProgram aneProg stripMode allowW = .ok (aneOut, cm)) :
    ∃ (summary : TaskVerifySummary) (fps : Array VerifiedTaskFootprint),
      verifyHwxTasksWithFootprints cm.hwx cm.info true = .ok (summary, fps) ∧
      fps.size = cm.verifySummary.total ∧
      ExtProducersValid fps ∧
      (fps.size > 1 → verifyProgramHazards fps = .ok ()) ∧
      verifyProgramHazards fps = .ok () := by
  have hSum := compileAneProgram_verified aneProg stripMode allowW aneOut cm h
  unfold verifyHwxTasksSummary at hSum
  cases hFp : verifyHwxTasksWithFootprints cm.hwx cm.info true with
  | error _ => rw [hFp] at hSum; cases hSum
  | ok pair =>
    rcases pair with ⟨summary, fps⟩
    rw [hFp] at hSum
    simp only [Except.map, Except.ok.injEq] at hSum
    obtain ⟨hSz, hExt, hHaz⟩ := verifyHwxTasksWithFootprints_props cm.hwx cm.info summary fps hFp
    exact ⟨summary, fps, rfl, hSz.trans (congrArg TaskVerifySummary.total hSum), hExt, fun _ => hHaz, hHaz⟩

/-- Direct TCB soundness: `verifyScratchReadIntegrity fps = .ok ()` implies `ScratchDepDistFresh fps`. -/
theorem verifyScratchReadIntegrity_implies_ScratchDepDistFresh
    (fps : Array VerifiedTaskFootprint)
    (hOk : verifyScratchReadIntegrity fps = .ok ()) :
    ScratchDepDistFresh fps := by
  intro i hi b hb hbRes hbRd p hp a ha haRes haPort haWr hOv
  obtain ⟨h1, h2⟩ := verifyScratchReadIntegrity_depDist_fresh fps hOk i hi b hb hbRes hbRd p hp a ha haRes haPort haWr hOv
  exact ⟨fun hp1 => (h1 hp1).2, fun hp2 => (h2 hp2).2⟩

/-- Direct TCB soundness: `verifyProgramHazards fps = .ok ()` implies `ScratchDepDistFresh fps`. -/
theorem verifyProgramHazards_implies_ScratchDepDistFresh
    (fps : Array VerifiedTaskFootprint)
    (hOk : verifyProgramHazards fps = .ok ()) :
    ScratchDepDistFresh fps := by
  intro i hi b hb hbRes hbRd p hp a ha haRes haPort haWr hOv
  obtain ⟨h1, h2⟩ := verifyProgramHazards_scratch_depDist_fresh fps hOk i hi b hb hbRes hbRd p hp a ha haRes haPort haWr hOv
  exact ⟨fun hp1 => (h1 hp1).2, fun hp2 => (h2 hp2).2⟩

end Vane.Proofs
