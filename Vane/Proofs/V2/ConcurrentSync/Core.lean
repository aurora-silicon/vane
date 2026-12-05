module

public import Vane.Spec.ConcurrentMachine
import all Vane.Verify
import all Vane.Backend.SyncAndEmit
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

namespace Vane.Proofs.V2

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

-- ============================================================================
-- 1. MicroOp & Canonical Sequential Trace Properties
-- ============================================================================

private theorem microOp_phase_lt_4 (m : MicroOp) : m.phase < 4 := by
  cases m <;> simp [MicroOp.phase]

private theorem microOp_seqIdx_inj {m1 m2 : MicroOp} (h : m1.seqIdx = m2.seqIdx) : m1 = m2 := by
  cases m1 <;> cases m2 <;> simp [MicroOp.seqIdx, MicroOp.task, MicroOp.phase] at h ⊢ <;> omega

private theorem seqTrace_mem_iff (n : Nat) (m : MicroOp) :
    m ∈ seqTrace n ↔ m.task < n := by
  unfold seqTrace
  induction n with
  | zero =>
    simp [seqTraceAux]
  | succ k ih =>
    simp only [seqTraceAux, List.mem_append, ih, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro h
      rcases h with hlt | rfl | rfl | rfl | rfl
      · omega
      · simp [MicroOp.task]
      · simp [MicroOp.task]
      · simp [MicroOp.task]
      · simp [MicroOp.task]
    · intro hlt
      by_cases hk : m.task < k
      · exact Or.inl hk
      · have hEq : m.task = k := by omega
        right
        cases m <;> simp [MicroOp.task] at hEq <;> subst hEq <;> simp

private theorem seqTrace_length (n : Nat) : (seqTrace n).length = 4 * n := by
  unfold seqTrace
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [seqTraceAux, ih]
    omega

private theorem seqTrace_pairwise_lt (n : Nat) :
    (seqTrace n).Pairwise (fun a b => a.seqIdx < b.seqIdx) := by
  unfold seqTrace
  induction n with
  | zero => exact List.Pairwise.nil
  | succ k ih =>
    unfold seqTraceAux
    rw [List.pairwise_append]
    refine ⟨ih, ?_, ?_⟩
    · simp [MicroOp.seqIdx, MicroOp.task, MicroOp.phase]
    · intro a ha b hb
      have haLt : a.task < k := (seqTrace_mem_iff k a).mp ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      cases a <;> rcases hb with rfl | rfl | rfl | rfl <;>
        simp [MicroOp.seqIdx, MicroOp.task, MicroOp.phase] at haLt ⊢ <;> omega

-- ============================================================================
-- 2. Reachable-State Invariants & Monotonicity
-- ============================================================================

private theorem microOpDone_set_self (st : ConcState) (m : MicroOp) :
    microOpDone (setMicroOpDone st m) m = true := by
  cases m <;> simp [microOpDone, setMicroOpDone]

private theorem microOpDone_set_ne (st : ConcState) {m m' : MicroOp} (hne : m' ≠ m) :
    microOpDone (setMicroOpDone st m) m' = microOpDone st m' := by
  cases m <;> cases m' <;> simp [microOpDone, setMicroOpDone] at hne ⊢ <;>
    exact fun h => absurd h hne

private theorem setMicroOpDone_mono (st : ConcState) (m m' : MicroOp)
    (h : microOpDone st m' = true) :
    microOpDone (setMicroOpDone st m) m' = true := by
  by_cases heq : m' = m
  · subst heq; exact microOpDone_set_self st m'
  · rw [microOpDone_set_ne st heq]; exact h

private theorem setMicroOpDone_rDone_mono (st : ConcState) (m : MicroOp) (t : Nat)
    (h : st.rDone t = true) : (setMicroOpDone st m).rDone t = true :=
  setMicroOpDone_mono st m (.r t) h

private theorem setMicroOpDone_cDone_mono (st : ConcState) (m : MicroOp) (t : Nat)
    (h : st.cDone t = true) : (setMicroOpDone st m).cDone t = true :=
  setMicroOpDone_mono st m (.c t) h

private theorem setMicroOpDone_s1Done_mono (st : ConcState) (m : MicroOp) (t : Nat)
    (h : st.s1Done t = true) : (setMicroOpDone st m).s1Done t = true :=
  setMicroOpDone_mono st m (.s1 t) h

private theorem setMicroOpDone_s2Done_mono (st : ConcState) (m : MicroOp) (t : Nat)
    (h : st.s2Done t = true) : (setMicroOpDone st m).s2Done t = true :=
  setMicroOpDone_mono st m (.s2 t) h

private theorem src1WaitOk_mono {fps : Array VerifiedTaskFootprint} {st : ConcState} {m : MicroOp} {i : Nat}
    (h : src1WaitOk fps st i) : src1WaitOk fps (setMicroOpDone st m) i := by
  refine ⟨fun hw5 j hj heng => setMicroOpDone_rDone_mono st m j (h.1 hw5 j hj heng),
    fun hw22 => ?_⟩
  have h2 := h.2 hw22
  unfold latestPeRDone at h2 ⊢
  cases hlat : vLatestEngBefore fps .pe i with
  | none => trivial
  | some j => rw [hlat] at h2; exact setMicroOpDone_rDone_mono st m j h2

private theorem latestNeCDone_mono {fps : Array VerifiedTaskFootprint} {st : ConcState} {m : MicroOp} {i : Nat}
    (h : latestNeCDone fps st i) : latestNeCDone fps (setMicroOpDone st m) i := by
  unfold latestNeCDone at h ⊢
  cases hlat : vLatestEngBefore fps .ne i with
  | none => trivial
  | some j => rw [hlat] at h; exact setMicroOpDone_cDone_mono st m j h

private theorem latestPeCDone_mono {fps : Array VerifiedTaskFootprint} {st : ConcState} {m : MicroOp} {i : Nat}
    (h : latestPeCDone fps st i) : latestPeCDone fps (setMicroOpDone st m) i := by
  unfold latestPeCDone at h ⊢
  cases hlat : vLatestEngBefore fps .pe i with
  | none => trivial
  | some j => rw [hlat] at h; exact setMicroOpDone_cDone_mono st m j h

/-- Structural invariant preserved by every `ConcStep` from `initConcState`. -/
private structure ConcInv (fps : Array VerifiedTaskFootprint) (st : ConcState) : Prop where
  bound : ∀ m, microOpDone st m = true → m.task < fps.size
  rImpC : ∀ t, st.rDone t = true → st.cDone t = true
  cImpS1 : ∀ t, st.cDone t = true → st.s1Done t = true
  cImpS2 : ∀ t, st.cDone t = true → st.s2Done t = true
  neS2ImpS1 : ∀ t, fps[t]!.engine = .ne → st.s2Done t = true → st.s1Done t = true
  s1Wait : ∀ i, st.s1Done i = true → src1WaitOk fps st i
  s1HoNe : ∀ i, st.s1Done i = true → fps[i]!.sync.src1HandoffNe = true → latestNeCDone fps st i
  s1HoPe : ∀ i, st.s1Done i = true → fps[i]!.sync.src1HandoffPe = true → latestPeCDone fps st i
  s1Raw : ∀ i, st.s1Done i = true →
    (fps[i]!.sync.hasSrc1Dma = true ∧
     (fps[i]!.sync.src1DepKind = 1 ∨ fps[i]!.sync.src1DepKind = 2) ∧
     fps[i]!.sync.src1DepDist = 0 ∧ 0 < i ∧
     vSrc1DramReadsFromWrite fps[i - 1]! fps[i]! = true) → st.rDone (i - 1) = true
  s1EngNe : ∀ i, st.s1Done i = true → fps[i]!.engine = .ne → latestNeCDone fps st i
  s1EngPe : ∀ i, st.s1Done i = true → fps[i]!.engine = .pe → latestPeCDone fps st i
  s1Ext : ∀ i, st.s1Done i = true → ∀ p, fps[i]!.extProducerTask = some p → p < i → st.rDone p = true

private theorem concInv_init (fps : Array VerifiedTaskFootprint) : ConcInv fps initConcState := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm; cases m <;> cases hm
  · intro _ h; cases h
  · intro _ h; cases h
  · intro _ h; cases h
  · intro _ _ h; cases h
  · intro _ h; cases h
  · intro _ h; cases h
  · intro _ h; cases h
  · intro _ h; cases h
  · intro _ h; cases h
  · intro _ h; cases h
  · intro _ h; cases h

private theorem canStartOp_task_lt {fps : Array VerifiedTaskFootprint} {st : ConcState} {m : MicroOp}
    (h : canStartOp fps st m) : m.task < fps.size := by
  cases m with
  | s1 t => exact h.1
  | s2 t => exact h.1
  | c t => exact h.1
  | r t => exact h.1

private theorem canStartOp_not_done {fps : Array VerifiedTaskFootprint} {st : ConcState} {m : MicroOp}
    (h : canStartOp fps st m) : microOpDone st m = false := by
  cases m with
  | s1 t => exact h.2.1
  | s2 t => exact h.2.1
  | c t => exact h.2.1
  | r t => exact h.2.1

private theorem concInv_step {fps : Array VerifiedTaskFootprint} {st st' : ConcState} {m : MicroOp}
    (hInv : ConcInv fps st) (hStep : ConcStep fps st m st') : ConcInv fps st' := by
  cases hStep with
  | step hCan =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro m' hm'
      by_cases heq : m' = m
      · subst heq; exact canStartOp_task_lt hCan
      · rw [microOpDone_set_ne st heq] at hm'; exact hInv.bound m' hm'
    · intro t hr
      cases m with
      | r t0 =>
        simp only [setMicroOpDone, beq_iff_eq] at hr ⊢
        split at hr
        · rename_i heq; subst heq; exact hCan.2.2
        · exact hInv.rImpC t hr
      | s1 t0 | s2 t0 | c t0 =>
        exact setMicroOpDone_cDone_mono st _ t (hInv.rImpC t hr)
    · intro t hc
      cases m with
      | c t0 =>
        simp only [setMicroOpDone, beq_iff_eq] at hc ⊢
        split at hc
        · rename_i heq; subst heq; exact hCan.2.2.1
        · exact hInv.cImpS1 t hc
      | s1 t0 | s2 t0 | r t0 =>
        exact setMicroOpDone_s1Done_mono st _ t (hInv.cImpS1 t hc)
    · intro t hc
      cases m with
      | c t0 =>
        simp only [setMicroOpDone, beq_iff_eq] at hc ⊢
        split at hc
        · rename_i heq; subst heq; exact hCan.2.2.2.1
        · exact hInv.cImpS2 t hc
      | s1 t0 | s2 t0 | r t0 =>
        exact setMicroOpDone_s2Done_mono st _ t (hInv.cImpS2 t hc)
    · intro t hNe hs2
      cases m with
      | s2 t0 =>
        simp only [setMicroOpDone, beq_iff_eq] at hs2 ⊢
        split at hs2
        · rename_i heq; subst heq; exact hCan.2.2.2.2.2 hNe
        · exact hInv.neS2ImpS1 t hNe hs2
      | s1 t0 | c t0 | r t0 =>
        exact setMicroOpDone_s1Done_mono st _ t (hInv.neS2ImpS1 t hNe hs2)
    · intro i hs1
      cases m with
      | s1 t0 =>
        simp only [setMicroOpDone, beq_iff_eq] at hs1
        split at hs1
        · rename_i heq; subst heq; exact src1WaitOk_mono hCan.2.2.1
        · exact src1WaitOk_mono (hInv.s1Wait i hs1)
      | s2 t0 | c t0 | r t0 =>
        exact src1WaitOk_mono (hInv.s1Wait i hs1)
    · intro i hs1 hho
      cases m with
      | s1 t0 =>
        simp only [setMicroOpDone, beq_iff_eq] at hs1
        split at hs1
        · rename_i heq; subst heq; exact latestNeCDone_mono (hCan.2.2.2.1 hho)
        · exact latestNeCDone_mono (hInv.s1HoNe i hs1 hho)
      | s2 t0 | c t0 | r t0 =>
        exact latestNeCDone_mono (hInv.s1HoNe i hs1 hho)
    · intro i hs1 hho
      cases m with
      | s1 t0 =>
        simp only [setMicroOpDone, beq_iff_eq] at hs1
        split at hs1
        · rename_i heq; subst heq; exact latestPeCDone_mono (hCan.2.2.2.2.1 hho)
        · exact latestPeCDone_mono (hInv.s1HoPe i hs1 hho)
      | s2 t0 | c t0 | r t0 =>
        exact latestPeCDone_mono (hInv.s1HoPe i hs1 hho)
    · intro i hs1 hraw
      cases m with
      | s1 t0 =>
        simp only [setMicroOpDone, beq_iff_eq] at hs1
        split at hs1
        · rename_i heq; subst heq; exact setMicroOpDone_rDone_mono st _ _ (hCan.2.2.2.2.2.1 hraw)
        · exact setMicroOpDone_rDone_mono st _ _ (hInv.s1Raw i hs1 hraw)
      | s2 t0 | c t0 | r t0 =>
        exact setMicroOpDone_rDone_mono st _ _ (hInv.s1Raw i hs1 hraw)
    · intro i hs1 hne
      cases m with
      | s1 t0 =>
        simp only [setMicroOpDone, beq_iff_eq] at hs1
        split at hs1
        · rename_i heq; subst heq; exact latestNeCDone_mono (hCan.2.2.2.2.2.2.1 hne)
        · exact latestNeCDone_mono (hInv.s1EngNe i hs1 hne)
      | s2 t0 | c t0 | r t0 =>
        exact latestNeCDone_mono (hInv.s1EngNe i hs1 hne)
    · intro i hs1 hpe
      cases m with
      | s1 t0 =>
        simp only [setMicroOpDone, beq_iff_eq] at hs1
        split at hs1
        · rename_i heq; subst heq; exact latestPeCDone_mono (hCan.2.2.2.2.2.2.2.1 hpe)
        · exact latestPeCDone_mono (hInv.s1EngPe i hs1 hpe)
      | s2 t0 | c t0 | r t0 =>
        exact latestPeCDone_mono (hInv.s1EngPe i hs1 hpe)
    · intro i hs1 p hp hpi
      cases m with
      | s1 t0 =>
        simp only [setMicroOpDone, beq_iff_eq] at hs1
        split at hs1
        · rename_i heq; subst heq; exact setMicroOpDone_rDone_mono st _ _ (hCan.2.2.2.2.2.2.2.2 p hp hpi)
        · exact setMicroOpDone_rDone_mono st _ _ (hInv.s1Ext i hs1 p hp hpi)
      | s2 t0 | c t0 | r t0 =>
        exact setMicroOpDone_rDone_mono st _ _ (hInv.s1Ext i hs1 p hp hpi)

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
    refine ⟨List.nodup_nil, (fun _ hm => by cases hm), (fun _ hd => Or.inl hd)⟩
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
        rw [hDoneB] at hF
        cases hF
      refine ⟨List.nodup_cons.mpr ⟨hNotMemRest, hNd⟩, ?_, ?_⟩
      · intro m hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ⟨hNotDone0, concTrace_done_mono hRest hDoneB⟩
        · have ⟨hF, hT⟩ := hMem m hm'
          have hne : m ≠ m0 := fun hEq => hNotMemRest (hEq ▸ hm')
          rw [microOpDone_set_ne stA hne] at hF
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
  cases o1 <;> cases o2 <;> simp_all

private theorem stepHB_elim {fps : Array VerifiedTaskFootprint} {j i : Nat}
    (h : stepHB fps j i = true) :
    j < i ∧ i < fps.size ∧
    ((fps[j]!.engine = .ne ∧ fps[i]!.sync.src1WaitNe5 = true) ∨
     (fps[j]!.engine = .pe ∧ vLatestEngBefore fps .pe i = some j ∧ fps[i]!.sync.src1WaitPe22 = true)) := by
  unfold stepHB at h
  split at h
  · cases h
  · rename_i hc
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or,
               Classical.not_not] at hc
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    refine ⟨hc.1, hc.2, ?_⟩
    rcases h with ⟨hNe, hw5⟩ | ⟨⟨hPe, hLp⟩, hw22⟩
    · exact Or.inl ⟨engine_beq_eq hNe, hw5⟩
    · exact Or.inr ⟨engine_beq_eq hPe, optNat_beq_eq hLp, hw22⟩

private theorem stepHBL_elim {fps : Array VerifiedTaskFootprint} {j i : Nat}
    (h : stepHBL fps j i = true) :
    j < i ∧ i < fps.size ∧
    (stepHB fps j i = true ∨
     (fps[i]!.engine = .ne ∧ vLatestEngBefore fps .ne i = some j) ∨
     (fps[i]!.engine = .pe ∧ vLatestEngBefore fps .pe i = some j)) := by
  unfold stepHBL at h
  split at h
  · cases h
  · rename_i hc
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or,
               Classical.not_not] at hc
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    refine ⟨hc.1, hc.2, ?_⟩
    rcases h with (hHb | ⟨hNe, hLn⟩) | ⟨hPe, hLp⟩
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
    unfold latestPeRDone at hLat
    rw [hLp] at hLat
    exact hLat

private theorem concInv_hb_of_src1WaitOk {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k i : Nat} (hHB : HappensBefore fps k i)
    (hWait : src1WaitOk fps st i) : st.rDone k = true := by
  induction hHB with
  | single hStep => exact stepHB_imp_rDone_of_src1WaitOk hStep hWait
  | tail hPrev hStep ih =>
    have hr := stepHB_imp_rDone_of_src1WaitOk hStep hWait
    exact ih (hInv.s1Wait _ (hInv.cImpS1 _ (hInv.rImpC _ hr)))

private theorem concInv_hb_of_s1Done {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k i : Nat} (hHB : HappensBefore fps k i)
    (hs1 : st.s1Done i = true) : st.rDone k = true :=
  concInv_hb_of_src1WaitOk hInv hHB (hInv.s1Wait i hs1)

private theorem concInv_hbEq_of_rDone {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k j : Nat} (hEq : HappensBeforeEq fps k j)
    (hr : st.rDone j = true) : st.rDone k = true := by
  rcases hEq with rfl | hHB
  · exact hr
  · exact concInv_hb_of_s1Done hInv hHB (hInv.cImpS1 j (hInv.rImpC j hr))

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
  | tail hPrev hStep ih =>
    have hc := stepHBL_imp_cDone hInv hStep hWait hNe hPe
    have hs1 := hInv.cImpS1 _ hc
    exact ih (hInv.s1Wait _ hs1) (hInv.s1EngNe _ hs1) (hInv.s1EngPe _ hs1)

private theorem concInv_hbl_of_s1Done {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k i : Nat} (hHBL : HappensBeforeL2 fps k i)
    (hs1 : st.s1Done i = true) : st.cDone k = true :=
  concInv_hbl_of_ready hInv hHBL (hInv.s1Wait i hs1) (hInv.s1EngNe i hs1) (hInv.s1EngPe i hs1)

private theorem concInv_hblEq_of_cDone {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k j : Nat} (hEq : HappensBeforeL2Eq fps k j)
    (hc : st.cDone j = true) : st.cDone k = true := by
  rcases hEq with rfl | hHBL
  · exact hc
  · exact concInv_hbl_of_s1Done hInv hHBL (hInv.cImpS1 j hc)

-- ============================================================================
-- 4. Deliverable 3.1: Deadlock Freedom & Complete Trace Structure
-- ============================================================================

private theorem vLatestEngBefore_lt_local (fps : Array VerifiedTaskFootprint) (eng : Engine) :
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

private theorem exists_min_incomplete (P : Nat → Prop) :
    ∀ n, (∃ i < n, ¬ P i) → ∃ i < n, ¬ P i ∧ ∀ j < i, P j := by
  intro n
  induction n with
  | zero => intro ⟨i, hi, _⟩; omega
  | succ m ih =>
    intro ⟨i, hi, hni⟩
    by_cases hprev : ∃ j < m, ¬ P j
    · obtain ⟨j, hjm, hnj, hmin⟩ := ih hprev
      exact ⟨j, by omega, hnj, hmin⟩
    · have hall : ∀ j < m, P j := fun j hjm =>
        Classical.byContradiction fun hnj => hprev ⟨j, hjm, hnj⟩
      have hiEq : i = m :=
        Classical.byContradiction fun hne => hprev ⟨i, by omega, hni⟩
      subst hiEq
      exact ⟨i, Nat.lt_succ_self i, hni, hall⟩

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
    have hLatPeR : latestPeRDone fps st i := by
      unfold latestPeRDone
      cases hlat : vLatestEngBefore fps .pe i with
      | none => trivial
      | some j => exact (hPriorDone j (vLatestEngBefore_lt_local fps .pe i j hlat)).2.2.2
    have hLatNeC : latestNeCDone fps st i := by
      unfold latestNeCDone
      cases hlat : vLatestEngBefore fps .ne i with
      | none => trivial
      | some j => exact (hPriorDone j (vLatestEngBefore_lt_local fps .ne i j hlat)).2.2.1
    have hLatPeC : latestPeCDone fps st i := by
      unfold latestPeCDone
      cases hlat : vLatestEngBefore fps .pe i with
      | none => trivial
      | some j => exact (hPriorDone j (vLatestEngBefore_lt_local fps .pe i j hlat)).2.2.1
    have hW1 : src1WaitOk fps st i := ⟨fun _ => hAllNeR, fun _ => hLatPeR⟩
    have hW2 : src2WaitOk fps st i := ⟨fun _ => hAllNeR, fun _ => hLatPeR⟩
    cases hs1 : st.s1Done i with
    | false =>
      refine ⟨.s1 i, hiSz, hs1, hW1, (fun _ => hLatNeC), (fun _ => hLatPeC), ?_,
        (fun _ => hLatNeC), (fun _ => hLatPeC), ?_⟩
      · intro hraw; exact (hPriorDone (i - 1) (by omega)).2.2.2
      · intro p _ hpi; exact (hPriorDone p hpi).2.2.2
    | true =>
      cases hs2 : st.s2Done i with
      | false =>
        refine ⟨.s2 i, hiSz, hs2, hW2, (fun _ => hLatNeC), ?_, (fun _ => hs1)⟩
        intro hraw; exact (hPriorDone (i - 1) (by omega)).2.2.2
      | true =>
        cases hc : st.cDone i with
        | false =>
          exact ⟨.c i, hiSz, hc, hs1, hs2, (fun _ => hLatNeC), (fun _ => hLatPeC), hW1⟩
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
    · intro hm
      exact hInvEnd.bound m (hMemDone m hm).2
    · intro hlt
      have hmDone : microOpDone stEnd m = true := by
        have hd := hDone m.task hlt
        cases m with
        | s1 t => exact hd.1
        | s2 t => exact hd.2.1
        | c t => exact hd.2.2.1
        | r t => exact hd.2.2.2
      rcases hDoneMem m hmDone with hInit | hm
      · cases m <;> cases hInit
      · exact hm
  have hPerm : tr.Perm (seqTrace fps.size) := by
    rw [List.perm_ext_iff_of_nodup hNd
      ((seqTrace_pairwise_lt fps.size).imp (fun hlt heq => by rw [heq] at hlt; exact Nat.lt_irrefl _ hlt))]
    intro m
    rw [hMemIff, seqTrace_mem_iff]
  exact ⟨hNd, hMemIff, hPerm.length_eq.trans (seqTrace_length fps.size)⟩

-- ============================================================================
-- 5. Deliverable 3.2: Concurrent Race Freedom & BAR 3 Coherence
-- ============================================================================

private theorem rDone_imp_all_microOps_done {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k : Nat} (hr : st.rDone k = true) (m : MicroOp) (hm : m.task = k) :
    microOpDone st m = true := by
  cases m with
  | s1 t => simp [MicroOp.task] at hm; subst t; exact hInv.cImpS1 k (hInv.rImpC k hr)
  | s2 t => simp [MicroOp.task] at hm; subst t; exact hInv.cImpS2 k (hInv.rImpC k hr)
  | c t => simp [MicroOp.task] at hm; subst t; exact hInv.rImpC k hr
  | r t => simp [MicroOp.task] at hm; subst t; exact hr

/-- In any concurrent trace from `initConcState`, if `HappensBefore fps k i`, then whenever `.r i`
    executes at any split `tr = trPre ++ .r i :: trSuf`, every micro-op `m` of task `k` has
    already completed before `.r i` and therefore cannot appear in `trSuf`. -/
theorem concTrace_hb_all_before_r
    {fps : Array VerifiedTaskFootprint} {tr : List MicroOp} {stEnd : ConcState}
    (hTr : ConcTrace fps initConcState tr stEnd)
    {k i : Nat} (hHB : HappensBefore fps k i)
    (m : MicroOp) (hm : m.task = k) :
    ∀ (trPre trSuf : List MicroOp), tr = trPre ++ .r i :: trSuf → m ∉ trSuf := by
  have hSplit : ∀ {st0 st2 : ConcState} {l1 l2 : List MicroOp},
      ConcTrace fps st0 (l1 ++ l2) st2 →
      ∃ st1, ConcTrace fps st0 l1 st1 ∧ ConcTrace fps st1 l2 st2 := by
    intro st0 st2 l1
    induction l1 generalizing st0 with
    | nil => intro l2 h; exact ⟨st0, ConcTrace.nil _, h⟩
    | cons x xs ih =>
      intro l2 h
      cases h with
      | cons hStep hRest =>
        obtain ⟨stMid, h1, h2⟩ := ih hRest
        exact ⟨stMid, ConcTrace.cons hStep h1, h2⟩
  intro trPre trSuf hEq
  subst hEq
  obtain ⟨stA, hPre, hTail⟩ := hSplit hTr
  cases hTail with
  | cons hStep hSuf =>
    cases hStep with
    | step hCanR =>
      have hInvA : ConcInv fps stA := concInv_trace (concInv_init fps) hPre
      have hS1I : stA.s1Done i = true := hInvA.cImpS1 i hCanR.2.2
      have hRK : stA.rDone k = true := concInv_hb_of_s1Done hInvA hHB hS1I
      have hMDoneA : microOpDone stA m = true := rDone_imp_all_microOps_done hInvA hRK m hm
      have hMDoneB : microOpDone (setMicroOpDone stA (.r i)) m = true :=
        setMicroOpDone_mono stA (.r i) m hMDoneA
      intro hInSuf
      have hMFalse := ((concTrace_nodup_and_mem hSuf).2.1 m hInSuf).1
      rw [hMDoneB] at hMFalse; cases hMFalse

private theorem rDone_imp_l2AccessDone {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k : Nat} (hr : st.rDone k = true) (a : VerifiedL2Access) :
    l2AccessDone st k a := by
  unfold l2AccessDone
  split
  · exact hr
  · exact hInv.rImpC k hr

private theorem rDone_imp_dramAccessDone {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k : Nat} (hr : st.rDone k = true) (a : VerifiedDramAccess) :
    dramAccessDone st k a := by
  unfold dramAccessDone
  apply rDone_imp_all_microOps_done hInv hr
  unfold dramAccessOp
  cases a.port <;> rfl

private theorem src1WaitPe22_imp_rDone {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k i : Nat}
    (hBar : Src1WaitPe22Barrier fps k i) (hWait : src1WaitOk fps st i) :
    st.rDone k = true := by
  rcases hBar with ⟨hw22, j, hlat, hEq⟩
  have hLat := hWait.2 hw22
  unfold latestPeRDone at hLat
  rw [hlat] at hLat
  exact concInv_hbEq_of_rDone hInv hEq hLat

private theorem src1WaitNe5_imp_rDone {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k i : Nat} (hki : k < i)
    (hBar : Src1WaitNe5Barrier fps k i) (hWait : src1WaitOk fps st i) :
    st.rDone k = true := by
  rcases hBar with ⟨hw5, hNe | ⟨j, hji, hjNe, hEq⟩⟩
  · exact hWait.1 hw5 k hki hNe
  · exact concInv_hbEq_of_rDone hInv hEq (hWait.1 hw5 j hji hjNe)

private theorem src2WaitPe22_imp_rDone {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k i : Nat}
    (hBar : Src2WaitPe22Barrier fps k i) (hWait : src2WaitOk fps st i) :
    st.rDone k = true := by
  rcases hBar with ⟨hw22, j, hlat, hEq⟩
  have hLat := hWait.2 hw22
  unfold latestPeRDone at hLat
  rw [hlat] at hLat
  exact concInv_hbEq_of_rDone hInv hEq hLat

private theorem src2WaitNe5_imp_rDone {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k i : Nat} (hki : k < i)
    (hBar : Src2WaitNe5Barrier fps k i) (hWait : src2WaitOk fps st i) :
    st.rDone k = true := by
  rcases hBar with ⟨hw5, hNe | ⟨j, hji, hjNe, hEq⟩⟩
  · exact hWait.1 hw5 k hki hNe
  · exact concInv_hbEq_of_rDone hInv hEq (hWait.1 hw5 j hji hjNe)

private theorem dramRaw_imp_rDone_of_s1 {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k i : Nat} (hki : k < i)
    (hBar : DramRawBarrier fps k i)
    (hS1 : canStartS1 fps st i ∨ st.s1Done i = true) :
    st.rDone k = true := by
  rcases hBar with ⟨hhas, hkind, hdist, hraw, hEq⟩
  have hrPrev : st.rDone (i - 1) = true := by
    rcases hS1 with hCan | hDone
    · exact hCan.2.2.2.2.2.1 ⟨hhas, hkind, hdist, by omega, hraw⟩
    · exact hInv.s1Raw i hDone ⟨hhas, hkind, hdist, by omega, hraw⟩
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
  | src1Stage | src1L2 =>
    rw [hb] at hCan; exact Or.inl hCan
  | resStage | resL2 =>
    rw [hb] at hCan; exact Or.inr (Or.inl hCan)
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
  | src1Dma | kernel | lut =>
    rw [hp] at hCan; exact Or.inl hCan
  | resDma =>
    rw [hp] at hCan; exact Or.inr (hInv.cImpS1 i hCan.2.2)
  | src2Dma =>
    rw [hp] at hCan
    cases heng : fps[i]!.engine with
    | pe => exact absurd ⟨heng, hp⟩ hNotPeS2
    | ne => exact Or.inr (hCan.2.2.2.2.2 heng)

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
    rw [List.mem_iff_getElem] at ha hb
    obtain ⟨ia, hia, haEq⟩ := ha
    obtain ⟨ib, hib, hbEq⟩ := hb
    have hia' : ia < fps[k]!.l2Accesses.size := by simpa using hia
    have hib' : ib < fps[i]!.l2Accesses.size := by simpa using hib
    have ha' : fps[k]!.l2Accesses[ia]! = a := by
      rw [getElem!_pos _ ia hia']; simpa using haEq
    have hb' : fps[i]!.l2Accesses[ib]! = b := by
      rw [getElem!_pos _ ib hib']; simpa using hbEq
    have hOrd := verifyProgramHazards_l2_ordered_of_overlap fps hHaz k i hki hiSz ia ib hia' hib'
      (by simpa [ha', hb'] using hWr) (by simpa [ha', hb'] using hOv)
    rw [ha', hb'] at hOrd
    unfold L2Ordered at hOrd
    dsimp only at hOrd
    split at hOrd
    · rename_i hs2
      have hCanS2 : canStartS2 fps st i := by
        rcases hs2.2 with hr | hr <;> simpa [l2AccessStartOp, canStartOp, hr] using hCan
      rcases hOrd with hW22 | hW5 | hS2k | ⟨_, _, har, hHoDisj, j, hLat, hEq⟩
      · exact rDone_imp_l2AccessDone hInv (src2WaitPe22_imp_rDone hInv hW22 hCanS2.2.2.1) a
      · exact rDone_imp_l2AccessDone hInv (src2WaitNe5_imp_rDone hInv hki hW5 hCanS2.2.2.1) a
      · rcases hS2k with ⟨hPrevPe, hhas, hkind, hdist, hEq⟩
        have hrPrev := hCanS2.2.2.2.2.1 ⟨hs2.1, hhas, hkind, hdist, by omega, hPrevPe⟩
        exact rDone_imp_l2AccessDone hInv (concInv_hbEq_of_rDone hInv hEq hrPrev) a
      · have hHo := hCanS2.2.2.2.1
        unfold l2AccessDone; rw [har]
        rcases hHoDisj with ⟨hb1, _⟩ | ⟨_, h2⟩
        · rcases hs2.2 with h | h <;> (rw [hb1] at h; cases h)
        · have hLatC := hHo h2
          unfold latestNeCDone at hLatC; rw [hLat] at hLatC
          exact concInv_hblEq_of_cDone hInv hEq hLatC
    · rename_i hs2
      split at hOrd
      · rename_i hst
        have hCanS1 : canStartS1 fps st i := by simpa [l2AccessStartOp, canStartOp, hst.1] using hCan
        rcases hOrd with hW5 | hW22
        · exact rDone_imp_l2AccessDone hInv (src1WaitNe5_imp_rDone hInv hki hW5 hCanS1.2.2.1) a
        · exact rDone_imp_l2AccessDone hInv (src1WaitPe22_imp_rDone hInv hW22 hCanS1.2.2.1) a
      · rename_i hst
        split at hOrd
        · have hReady := l2AccessStartOp_ready hCan hs2
          exact rDone_imp_l2AccessDone hInv (hb_imp_rDone_of_s1_or_c hInv hOrd hReady) a
        · rename_i haRes
          have hNotRes : (a.role == .resStage) = false := by
            cases har : a.role <;> first | exact absurd har haRes | rfl
          unfold l2AccessDone
          simp only [hNotRes, Bool.false_eq_true, ↓reduceIte]
          rcases hOrd with hHbl | ⟨_, _, hHo2Disj, j, hLat, hEq⟩ | ⟨_, _, hbS1L2, hHoPe, j, hLat, hEq⟩
          · exact hbl_imp_cDone_of_s1_or_c hInv hHbl (l2AccessStartOp_ready hCan hs2)
          · rcases hHo2Disj with ⟨hb1, hHo1⟩ | ⟨hb2, hHo2⟩
            · have hCanS1 : canStartS1 fps st i := by simpa [l2AccessStartOp, canStartOp, hb1] using hCan
              have hLatC := hCanS1.2.2.2.1 hHo1
              unfold latestNeCDone at hLatC; rw [hLat] at hLatC
              exact concInv_hblEq_of_cDone hInv hEq hLatC
            · have hCanS2 : canStartS2 fps st i := by simpa [l2AccessStartOp, canStartOp, hb2] using hCan
              have hLatC := hCanS2.2.2.2.1 hHo2
              unfold latestNeCDone at hLatC; rw [hLat] at hLatC
              exact concInv_hblEq_of_cDone hInv hEq hLatC
          · have hCanS1 : canStartS1 fps st i := by simpa [l2AccessStartOp, canStartOp, hbS1L2] using hCan
            have hLatC := hCanS1.2.2.2.2.1 hHoPe
            unfold latestPeCDone at hLatC; rw [hLat] at hLatC
            exact concInv_hblEq_of_cDone hInv hEq hLatC
  -- 2. NoDramDataRace
  · intro k i hki hiSz a ha b hb hRes hWr hOv hCan
    rw [List.mem_iff_getElem] at ha hb
    obtain ⟨ia, hia, haEq⟩ := ha
    obtain ⟨ib, hib, hbEq⟩ := hb
    have hia' : ia < fps[k]!.dramAccesses.size := by simpa using hia
    have hib' : ib < fps[i]!.dramAccesses.size := by simpa using hib
    have ha' : fps[k]!.dramAccesses[ia]! = a := by
      rw [getElem!_pos _ ia hia']; simpa using haEq
    have hb' : fps[i]!.dramAccesses[ib]! = b := by
      rw [getElem!_pos _ ib hib']; simpa using hbEq
    have hOrd := verifyProgramHazards_dram_ordered_of_overlap fps hHaz k i hki hiSz ia ib hia' hib'
      (by simpa [ha', hb'] using hRes) (by simpa [ha', hb'] using hWr) (by simpa [ha', hb'] using hOv)
    rw [ha', hb'] at hOrd
    unfold DramOrdered at hOrd
    dsimp only at hOrd
    split at hOrd
    · rename_i hkern
      obtain ⟨_, p, hp, hEq⟩ := hOrd
      have hCanS1 : canStartS1 fps st i := by simpa [dramAccessOp, canStartOp, hkern] using hCan
      have hpLt : p < i := hExt i hiSz p hp
      have hrP := hCanS1.2.2.2.2.2.2.2.2 p hp hpLt
      exact rDone_imp_dramAccessDone hInv (concInv_hbEq_of_rDone hInv hEq hrP) a
    · split at hOrd
      · rename_i hne1
        have hCanS1 : canStartS1 fps st i := by simpa [dramAccessOp, canStartOp, hne1.2] using hCan
        rcases hOrd.2 with hHb | hRaw
        · exact rDone_imp_dramAccessDone hInv (concInv_hb_of_src1WaitOk hInv hHb hCanS1.2.2.1) a
        · exact rDone_imp_dramAccessDone hInv (dramRaw_imp_rDone_of_s1 hInv hki hRaw (Or.inl hCanS1)) a
      · split at hOrd
        · rename_i hpe2
          have hCanS2 : canStartS2 fps st i := by simpa [dramAccessOp, canStartOp, hpe2.2] using hCan
          rcases hOrd with hS2k | hW22 | hW5
          · rcases hS2k with ⟨hPrevPe, hhas, hkind, hdist, hEq⟩
            have hrPrev := hCanS2.2.2.2.2.1 ⟨hpe2.1, hhas, hkind, hdist, by omega, hPrevPe⟩
            exact rDone_imp_dramAccessDone hInv (concInv_hbEq_of_rDone hInv hEq hrPrev) a
          · exact rDone_imp_dramAccessDone hInv (src2WaitPe22_imp_rDone hInv hW22 hCanS2.2.2.1) a
          · exact rDone_imp_dramAccessDone hInv (src2WaitNe5_imp_rDone hInv hki hW5 hCanS2.2.2.1) a
        · rename_i hpe2
          have hS1Ready := dramAccessOp_ready hInv hCan hpe2
          split at hOrd
          · rcases hOrd with hHb | hRaw
            · have hR : canStartS1 fps st i ∨ canStartC fps st i ∨ st.s1Done i = true :=
                hS1Ready.elim Or.inl (fun h => Or.inr (Or.inr h))
              exact rDone_imp_dramAccessDone hInv (hb_imp_rDone_of_s1_or_c hInv hHb hR) a
            · exact rDone_imp_dramAccessDone hInv (dramRaw_imp_rDone_of_s1 hInv hki hRaw hS1Ready) a
          · have hR : canStartS1 fps st i ∨ canStartC fps st i ∨ st.s1Done i = true :=
              hS1Ready.elim Or.inl (fun h => Or.inr (Or.inr h))
            exact rDone_imp_dramAccessDone hInv (hb_imp_rDone_of_s1_or_c hInv hOrd hR) a
  -- 3. NoStaleScratchRead
  · intro i hiSz b hb hSc hRd
    rw [List.mem_iff_getElem] at hb
    obtain ⟨ib, hib, hbEq⟩ := hb
    have hib' : ib < fps[i]!.dramAccesses.size := by simpa using hib
    have hb' : fps[i]!.dramAccesses[ib]! = b := by
      rw [getElem!_pos _ ib hib']; simpa using hbEq
    have hCoh := verifyProgramHazards_scratch_coherence fps hHaz i hiSz ib hib'
      (by simpa [hb'] using hSc) (by simpa [hb'] using hRd)
    rw [hb'] at hCoh
    refine ⟨?_, hCoh⟩
    intro x hxLo hxHi
    obtain ⟨p, hpLt, ia, hia, haRes, haPort, haWr, hCov, hOv, _⟩ :=
      verifyProgramHazards_scratch_read_covered fps hHaz i hiSz ib hib' x
        (by simpa [hb'] using hSc) (by simpa [hb'] using hRd)
        (by simpa [hb'] using hxLo) (by simpa [hb'] using hxHi)
    have haMem : fps[p]!.dramAccesses[ia]! ∈ fps[p]!.dramAccesses.toList := by
      rw [getElem!_pos _ ia hia, List.mem_iff_getElem]
      exact ⟨ia, by simpa using hia, rfl⟩
    refine ⟨p, hpLt, fps[p]!.dramAccesses[ia]!, haMem, haRes, haPort, haWr, ?_, ?_⟩
    · exact hCov
    · simpa [hb'] using hOv

-- ============================================================================
-- 6. Deliverable 3.3: Mazurkiewicz Trace Serializability
-- ============================================================================

private def countInv : List MicroOp → Nat
  | [] => 0
  | x :: xs => (xs.filter (fun y => decide (y.seqIdx < x.seqIdx))).length + countInv xs

private theorem countInv_eq_zero_iff_pairwise :
    ∀ l : List MicroOp, countInv l = 0 ↔ l.Pairwise (fun a b => a.seqIdx ≤ b.seqIdx)
  | [] => by simp [countInv]
  | x :: xs => by
    simp only [countInv, Nat.add_eq_zero_iff, List.length_eq_zero_iff, List.filter_eq_nil_iff,
               decide_eq_true_eq, Nat.not_lt, List.pairwise_cons, countInv_eq_zero_iff_pairwise]

private theorem exists_adj_inversion :
    ∀ l : List MicroOp, 0 < countInv l →
      ∃ pre a b suf, l = pre ++ a :: b :: suf ∧ b.seqIdx < a.seqIdx
  | [] => fun h => by simp [countInv] at h
  | [x] => fun h => by simp [countInv] at h
  | x :: y :: rest => fun h => by
    by_cases hxy : y.seqIdx < x.seqIdx
    · exact ⟨[], x, y, rest, rfl, hxy⟩
    · have hle : x.seqIdx ≤ y.seqIdx := Nat.le_of_not_lt hxy
      by_cases hrest : 0 < countInv (y :: rest)
      · obtain ⟨pre, a, b, suf, heq, hlt⟩ := exists_adj_inversion (y :: rest) hrest
        exact ⟨x :: pre, a, b, suf, by simp [heq], hlt⟩
      · have h0 : countInv (y :: rest) = 0 := by omega
        have hpw : (y :: rest).Pairwise (fun a b => a.seqIdx ≤ b.seqIdx) :=
          (countInv_eq_zero_iff_pairwise _).mp h0
        have hpwFull : (x :: y :: rest).Pairwise (fun a b => a.seqIdx ≤ b.seqIdx) := by
          apply List.Pairwise.cons _ hpw
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hmem
          · exact hle
          · exact Nat.le_trans hle ((List.pairwise_cons.mp hpw).1 z hmem)
        have hFull0 := (countInv_eq_zero_iff_pairwise _).mpr hpwFull
        omega

private theorem countInv_swap (pre suf : List MicroOp) (a b : MicroOp) (hlt : b.seqIdx < a.seqIdx) :
    countInv (pre ++ b :: a :: suf) + 1 = countInv (pre ++ a :: b :: suf) := by
  induction pre with
  | nil =>
    simp only [List.nil_append, countInv]
    have hba : decide (a.seqIdx < b.seqIdx) = false := decide_eq_false (by omega)
    have hab : decide (b.seqIdx < a.seqIdx) = true := decide_eq_true hlt
    simp only [List.filter_cons, hba, hab, Bool.false_eq_true, ↓reduceIte, List.length_cons]
    omega
  | cons x xs ih =>
    simp only [List.cons_append, countInv]
    have hPerm : (xs ++ b :: a :: suf).Perm (xs ++ a :: b :: suf) :=
      List.Perm.append_left xs (List.Perm.swap a b suf)
    have hFiltLen :
        ((xs ++ b :: a :: suf).filter (fun y => decide (y.seqIdx < x.seqIdx))).length =
        ((xs ++ a :: b :: suf).filter (fun y => decide (y.seqIdx < x.seqIdx))).length :=
      (hPerm.filter _).length_eq
    omega

private theorem list_eq_of_pairwise_lt_same_mem :
    ∀ (l1 l2 : List MicroOp),
      l1.Pairwise (fun a b => a.seqIdx < b.seqIdx) →
      l2.Pairwise (fun a b => a.seqIdx < b.seqIdx) →
      (∀ m, m ∈ l1 ↔ m ∈ l2) →
      l1 = l2
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, hMem => by
    have := (hMem y).mpr List.mem_cons_self; cases this
  | x :: _, [], _, _, hMem => by
    have := (hMem x).mp List.mem_cons_self; cases this
  | x :: xs, y :: ys, h1, h2, hMem => by
    have ⟨hxAll, hxsPw⟩ := List.pairwise_cons.mp h1
    have ⟨hyAll, hysPw⟩ := List.pairwise_cons.mp h2
    have hxy : x = y := by
      have hxIn : x ∈ y :: ys := (hMem x).mp List.mem_cons_self
      have hyIn : y ∈ x :: xs := (hMem y).mpr List.mem_cons_self
      rcases List.mem_cons.mp hxIn with rfl | hxYs
      · rfl
      · rcases List.mem_cons.mp hyIn with rfl | hyXs
        · rfl
        · have hlt1 := hxAll y hyXs
          have hlt2 := hyAll x hxYs
          omega
    subst hxy
    congr 1
    apply list_eq_of_pairwise_lt_same_mem xs ys hxsPw hysPw
    intro m
    constructor
    · intro hm
      have hne : m ≠ x := fun hEq => by subst hEq; exact Nat.lt_irrefl _ (hxAll m hm)
      have hmIn := (hMem m).mp (List.mem_cons_of_mem x hm)
      rcases List.mem_cons.mp hmIn with rfl | hmYs
      · exact absurd rfl hne
      · exact hmYs
    · intro hm
      have hne : m ≠ x := fun hEq => by subst hEq; exact Nat.lt_irrefl _ (hyAll m hm)
      have hmIn := (hMem m).mpr (List.mem_cons_of_mem x hm)
      rcases List.mem_cons.mp hmIn with rfl | hmXs
      · exact absurd rfl hne
      · exact hmXs

private theorem microOpsConflict_symm {fps : Array VerifiedTaskFootprint} {m1 m2 : MicroOp}
    (h : MicroOpsConflict fps m1 m2) : MicroOpsConflict fps m2 m1 := by
  rcases h with ⟨heq, hnot⟩ | ⟨hne, hL2 | hDram⟩
  · left
    refine ⟨heq.symm, fun h12 => hnot ?_⟩
    rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  · right
    refine ⟨hne.symm, Or.inl ?_⟩
    rcases hL2 with ⟨h1, h2, a, ha, b, hb, ht1, ht2, hwr, hov⟩
    exact ⟨h2, h1, b, hb, a, ha, ht2, ht1, hwr.symm, by rwa [vIntervalsOverlap_symm]⟩
  · right
    refine ⟨hne.symm, Or.inr ?_⟩
    rcases hDram with ⟨h1, h2, a, ha, b, hb, hop1, hop2, hres, hwr, hov⟩
    exact ⟨h2, h1, b, hb, a, ha, hop2, hop1, hres.symm, hwr.symm, by rwa [vIntervalsOverlap_symm]⟩

/-- Strict index-order relation: whenever `a` and `b` appear in `l`, `a` appears before `b`. -/
private def InOrder (l : List MicroOp) (a b : MicroOp) : Prop :=
  ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length), l[i] = a → l[j] = b → i < j

private theorem not_inOrder_adj_rev (pre suf : List MicroOp) (a b : MicroOp)
    (hOrd : InOrder (pre ++ a :: b :: suf) b a) : False := by
  have hi : pre.length < (pre ++ a :: b :: suf).length := by simp
  have hj : pre.length + 1 < (pre ++ a :: b :: suf).length := by simp
  have ha : (pre ++ a :: b :: suf)[pre.length]'hi = a := by simp
  have hb : (pre ++ a :: b :: suf)[pre.length + 1]'hj = b := by simp
  have hlt := hOrd (pre.length + 1) pre.length hj hi hb ha
  omega

private theorem inOrder_swap_of_ne_pair (pre suf : List MicroOp) (a b x y : MicroOp)
    (hOrd : InOrder (pre ++ a :: b :: suf) x y)
    (hNe : ¬ (x = a ∧ y = b)) :
    InOrder (pre ++ b :: a :: suf) x y := by
  intro i j hi hj hxi hyj
  have hLen : (pre ++ b :: a :: suf).length = (pre ++ a :: b :: suf).length := by simp
  let mapIdx (k : Nat) : Nat :=
    if k = pre.length then pre.length + 1
    else if k = pre.length + 1 then pre.length
    else k
  have hMapLt : ∀ k, k < (pre ++ b :: a :: suf).length → mapIdx k < (pre ++ a :: b :: suf).length := by
    intro k hk; dsimp only [mapIdx]
    split
    · simp
    · split
      · simp
      · omega
  have hMapGet : ∀ k (hk : k < (pre ++ b :: a :: suf).length),
      (pre ++ a :: b :: suf)[mapIdx k]'(hMapLt k hk) = (pre ++ b :: a :: suf)[k]'hk := by
    intro k hk; dsimp only [mapIdx]
    by_cases h1 : k = pre.length
    · subst h1; simp
    · by_cases h2 : k = pre.length + 1
      · subst h2; simp
      · simp only [h1, h2, ↓reduceIte]
        by_cases hlt : k < pre.length
        · simp [List.getElem_append_left hlt]
        · have hge1 : pre.length ≤ k := by omega
          rw [List.getElem_append_right hge1, List.getElem_append_right hge1]
          have hm : ∃ m, k - pre.length = m + 2 := ⟨k - pre.length - 2, by omega⟩
          obtain ⟨m, hmEq⟩ := hm
          simp only [hmEq]
          rfl
  have hOrdMap : mapIdx i < mapIdx j :=
    hOrd (mapIdx i) (mapIdx j) (hMapLt i hi) (hMapLt j hj)
      ((hMapGet i hi).trans hxi) ((hMapGet j hj).trans hyj)
  dsimp only [mapIdx] at hOrdMap
  split at hOrdMap
  · split at hOrdMap
    · omega
    · split at hOrdMap
      · omega
      · omega
  · split at hOrdMap
    · split at hOrdMap
      · rename_i _ hi2 hj1
        exfalso
        exact hNe ⟨by rw [← hxi]; subst hi2; simp, by rw [← hyj]; subst hj1; simp⟩
      · split at hOrdMap
        · omega
        · omega
    · split at hOrdMap
      · omega
      · split at hOrdMap
        · omega
        · exact hOrdMap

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
    by_cases hk0 : k = 0
    · subst hk0
      have hPwLe := (countInv_eq_zero_iff_pairwise tr).mp hInvEq
      have hPwLt : tr.Pairwise (fun a b => a.seqIdx < b.seqIdx) := by
        have hNe := List.pairwise_iff_getElem.mp hNd
        rw [List.pairwise_iff_getElem] at hPwLe ⊢
        intro i j hi hj hij
        have hle := hPwLe i j hi hj hij
        have hne : tr[i] ≠ tr[j] := hNe i j hi hj hij
        have hneIdx : tr[i].seqIdx ≠ tr[j].seqIdx := fun h => hne (microOp_seqIdx_inj h)
        omega
      have hEq : tr = seqTrace fps.size :=
        list_eq_of_pairwise_lt_same_mem tr (seqTrace fps.size) hPwLt (seqTrace_pairwise_lt fps.size)
          (fun m => (hMem m).trans (seqTrace_mem_iff fps.size m).symm)
      rw [hEq]
      exact TraceEquiv.refl _
    · have hkPos : 0 < countInv tr := by omega
      obtain ⟨pre, a, b, suf, hTrEq, hbaLt⟩ := exists_adj_inversion tr hkPos
      have hNoConf : ¬ MicroOpsConflict fps a b := by
        intro hConf
        have hOrdBA := hConfOrd b a (microOpsConflict_symm hConf) hbaLt
        rw [hTrEq] at hOrdBA
        exact not_inOrder_adj_rev pre suf a b hOrdBA
      let tr' := pre ++ b :: a :: suf
      have hStep : TraceSwapStep fps tr tr' := by
        rw [hTrEq]; exact TraceSwapStep.swap pre suf a b hNoConf
      have hCountLt : countInv tr' < k := by
        have hSwap := countInv_swap pre suf a b hbaLt
        rw [← hTrEq, hInvEq] at hSwap
        dsimp only [tr']
        omega
      have hPerm : tr'.Perm tr := by
        rw [hTrEq]; exact List.Perm.append_left pre (List.Perm.swap a b suf)
      have hNd' : tr'.Nodup := (hPerm.nodup_iff).mpr hNd
      have hMem' : ∀ m, m ∈ tr' ↔ m.task < fps.size := fun m =>
        (hPerm.mem_iff).trans (hMem m)
      have hConfOrd' : ∀ m1 m2, MicroOpsConflict fps m1 m2 → m1.seqIdx < m2.seqIdx → InOrder tr' m1 m2 := by
        intro m1 m2 hC hLt
        have hOrd := hConfOrd m1 m2 hC hLt
        rw [hTrEq] at hOrd
        exact inOrder_swap_of_ne_pair pre suf a b m1 m2 hOrd
          (fun ⟨h1, h2⟩ => hNoConf (h1 ▸ h2 ▸ hC))
      exact TraceEquiv.head hStep (ih (countInv tr') hCountLt tr' rfl hNd' hMem' hConfOrd')

private theorem evalMicroTrace_append {σ : Type} (sem : MicroOp → σ → Except String σ) :
    ∀ (l1 l2 : List MicroOp) (s : σ),
      evalMicroTrace sem (l1 ++ l2) s = (evalMicroTrace sem l1 s >>= evalMicroTrace sem l2)
  | [], l2, s => by simp [evalMicroTrace, bind, Except.bind]
  | m :: ms, l2, s => by
    simp only [List.cons_append, evalMicroTrace]
    cases sem m s with
    | error e => rfl
    | ok s' => exact evalMicroTrace_append sem ms l2 s'

private theorem evalMicroTrace_two {σ : Type} (sem : MicroOp → σ → Except String σ)
    (a b : MicroOp) (s : σ) :
    evalMicroTrace sem [a, b] s = (sem a s >>= sem b) := by
  simp only [evalMicroTrace, bind, Except.bind]
  cases sem a s with
  | error e => rfl
  | ok s' =>
    dsimp only
    cases sem b s' with
    | error e => rfl
    | ok s'' => rfl

private theorem evalMicroTrace_swap {σ : Type} {fps : Array VerifiedTaskFootprint}
    {sem : MicroOp → σ → Except String σ} (hFR : FootprintRespecting fps sem)
    {tr1 tr2 : List MicroOp} (hSwap : TraceSwapStep fps tr1 tr2) (s0 : σ) :
    evalMicroTrace sem tr1 s0 = evalMicroTrace sem tr2 s0 := by
  cases hSwap with
  | swap pre suf a b hNoConf =>
    rw [evalMicroTrace_append, evalMicroTrace_append]
    cases evalMicroTrace sem pre s0 with
    | error e => rfl
    | ok s1 =>
      change evalMicroTrace sem ([a, b] ++ suf) s1 = evalMicroTrace sem ([b, a] ++ suf) s1
      rw [evalMicroTrace_append, evalMicroTrace_append, evalMicroTrace_two, evalMicroTrace_two]
      rw [hFR a b hNoConf s1]

private theorem evalMicroTrace_of_traceEquiv {σ : Type} {fps : Array VerifiedTaskFootprint}
    {sem : MicroOp → σ → Except String σ} (hFR : FootprintRespecting fps sem)
    {tr1 tr2 : List MicroOp} (hEq : TraceEquiv fps tr1 tr2) (s0 : σ) :
    evalMicroTrace sem tr1 s0 = evalMicroTrace sem tr2 s0 := by
  induction hEq with
  | refl _ => rfl
  | head hStep _ ih => exact (evalMicroTrace_swap hFR hStep s0).trans ih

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
    | nil _ => intro _ _ _ _ i _ hi; cases hi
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
            have hD := hGuard s0 (setMicroOpDone s0 m) trPre rest hPre (ConcStep.step hCan) hRest hEq
            have hF := canStartOp_not_done hCan
            rw [hF] at hD; cases hD
        | succ j' => exact Nat.zero_lt_succ j'
      | succ i' =>
        cases j with
        | zero =>
          exfalso
          simp only [List.getElem_cons_zero] at hyj
          subst hyj
          have hDoneS0 := hGuard s0 s1 trPre rest hPre hStep hRest hEq
          cases hStep with
          | step hCan =>
            have hDoneS1 := setMicroOpDone_mono s0 m m1 hDoneS0
            have hInRest : m1 ∈ rest := by
              rw [← hxi]; exact List.getElem_mem (Nat.lt_of_succ_lt_succ hi)
            have hFalse := ((concTrace_nodup_and_mem hRest).2.1 m1 hInRest).1
            rw [hDoneS1] at hFalse; cases hFalse
        | succ j' =>
          have hPre' : ConcTrace fps st0 (trPre ++ [m]) s1 := by
            clear ih hGuard hxi hyj hEq hTr
            induction hPre with
            | nil _ => exact ConcTrace.cons hStep (ConcTrace.nil _)
            | cons hS _ ihP => exact ConcTrace.cons hS (ihP hStep)
          have hEq' : tr = (trPre ++ [m]) ++ rest := by simpa [List.append_assoc] using hEq
          have hlt := ih rfl (trPre ++ [m]) hPre' hEq' i' j'
            (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
            (by simpa using hxi) (by simpa using hyj)
          omega
  exact hAux hTr rfl [] (ConcTrace.nil st0) rfl

private theorem inOrder_trans {l : List MicroOp} {a b c : MicroOp}
    (hbMem : b ∈ l) (h1 : InOrder l a b) (h2 : InOrder l b c) : InOrder l a c := by
  intro i k hi hk hai hck
  rw [List.mem_iff_getElem] at hbMem
  obtain ⟨j, hj, hbj⟩ := hbMem
  exact Nat.lt_trans (h1 i j hi hj hai hbj) (h2 j k hj hk hbj hck)

private theorem l2OpTouches_done_of_l2AccessDone {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k : Nat} {a : VerifiedL2Access} {m : MicroOp}
    (hmTask : m.task = k) (hT : l2OpTouches m a) (hDone : l2AccessDone st k a) :
    microOpDone st m = true := by
  unfold l2AccessDone at hDone
  cases ha : a.role <;> cases m
  all_goals
    simp [l2OpTouches, ha] at hT
  all_goals
    simp [MicroOp.task] at hmTask
    subst hmTask
    simp only [ha, show (L2AccessRole.resStage == L2AccessRole.resStage) = true from rfl,
      ↓reduceIte] at hDone
    first
      | exact hDone
      | exact hInv.rImpC _ hDone
      | exact hInv.cImpS1 _ hDone
      | exact hInv.cImpS2 _ hDone
      | exact hInv.cImpS1 _ (hInv.rImpC _ hDone)
      | exact hInv.cImpS2 _ (hInv.rImpC _ hDone)

private theorem l2StartOp_le_touched {fps : Array VerifiedTaskFootprint}
    {tr : List MicroOp} {stEnd : ConcState}
    (hTr : ConcTrace fps initConcState tr stEnd)
    {i : Nat} {b : VerifiedL2Access} {m2 : MicroOp}
    (hm2Task : m2.task = i) (hT2 : l2OpTouches m2 b) :
    l2AccessStartOp i b = m2 ∨ InOrder tr (l2AccessStartOp i b) m2 := by
  have hS1C : ∀ t, InOrder tr (.s1 t) (.c t) := fun t =>
    concTrace_inOrder_of_step_guard hTr fun _ _ _ _ _ hStep _ _ => by
      cases hStep with | step hCan => exact hCan.2.2.1
  have hS2C : ∀ t, InOrder tr (.s2 t) (.c t) := fun t =>
    concTrace_inOrder_of_step_guard hTr fun _ _ _ _ _ hStep _ _ => by
      cases hStep with | step hCan => exact hCan.2.2.2.1
  have hCR : ∀ t, InOrder tr (.c t) (.r t) := fun t =>
    concTrace_inOrder_of_step_guard hTr fun _ _ _ _ _ hStep _ _ => by
      cases hStep with | step hCan => exact hCan.2.2
  unfold l2AccessStartOp
  cases hb : b.role <;> cases m2 <;> simp [l2OpTouches, hb] at hT2 <;>
    (simp [MicroOp.task] at hm2Task; subst hm2Task)
  · exact Or.inl rfl
  · exact Or.inr (hS1C _)
  · exact Or.inl rfl
  · exact Or.inr (hS2C _)
  · exact Or.inl rfl
  · exact Or.inr (hS1C _)
  · exact Or.inl rfl
  · exact Or.inr (hS2C _)
  · exact Or.inl rfl
  · exact Or.inr (hCR _)
  · exact Or.inl rfl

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
        cases m1 <;> cases m2 <;>
          simp [MicroOp.task, MicroOp.phase, MicroOp.seqIdx] at hSameTask hNotS1S2 hLt
        all_goals subst hSameTask
        all_goals first
          | omega
          | exact hCan.2.2.1
          | exact hInv.cImpS1 _ hCan.2.2
          | exact hCan.2.2.2.1
          | exact hInv.cImpS2 _ hCan.2.2
          | exact hCan.2.2
    -- Case 2: distinct tasks, L2 conflict
    · rcases hL2 with ⟨hm1Sz, hm2Sz, a, ha, b, hb, hT1, hT2, hWr, hOv⟩
      have hTaskLt : m1.task < m2.task := by
        have hp1 := microOp_phase_lt_4 m1
        have hp2 := microOp_phase_lt_4 m2
        unfold MicroOp.seqIdx at hLt; omega
      have hHazOk : verifyProgramHazards fps = .ok () := by
        rcases hHaz with hLe | hOk
        · omega
        · exact hOk
      have hOrdStart : InOrder tr m1 (l2AccessStartOp m2.task b) := by
        apply concTrace_inOrder_of_step_guard hTr
        intro sA _ _ _ hPre hStep _ _
        cases hStep with
        | step hCan =>
          have hInv := concInv_trace (concInv_init fps) hPre
          have hNoL2 := (concurrent_race_free fps hHazOk hExt _ sA hPre).1
          have haDone := hNoL2 m1.task m2.task hTaskLt hm2Sz a ha b hb hWr hOv hCan
          exact l2OpTouches_done_of_l2AccessDone hInv rfl hT1 haDone
      rcases l2StartOp_le_touched hTr rfl hT2 with hEq | hStartLt
      · rwa [hEq] at hOrdStart
      · have hStartMem : l2AccessStartOp m2.task b ∈ tr := by
          rw [hMem]; unfold l2AccessStartOp; cases b.role <;> exact hm2Sz
        exact inOrder_trans hStartMem hOrdStart hStartLt
    -- Case 3: distinct tasks, DRAM conflict
    · rcases hDram with ⟨hm1Sz, hm2Sz, a, ha, b, hb, hOp1, hOp2, hRes, hWr, hOv⟩
      have hTaskLt : m1.task < m2.task := by
        have hp1 := microOp_phase_lt_4 m1
        have hp2 := microOp_phase_lt_4 m2
        unfold MicroOp.seqIdx at hLt; omega
      have hHazOk : verifyProgramHazards fps = .ok () := by
        rcases hHaz with hLe | hOk
        · omega
        · exact hOk
      apply concTrace_inOrder_of_step_guard hTr
      intro sA _ _ _ hPre hStep _ _
      cases hStep with
      | step hCan =>
        have hNoDram := (concurrent_race_free fps hHazOk hExt _ sA hPre).2.1
        have hCan' : canStartOp fps sA (dramAccessOp m2.task b) := hOp2 ▸ hCan
        have haDone := hNoDram m1.task m2.task hTaskLt hm2Sz a ha b hb hRes hWr hOv hCan'
        simpa [dramAccessDone, ← hOp1] using haDone
  have hEquiv : TraceEquiv fps tr (seqTrace fps.size) :=
    traceEquiv_of_conflict_ordered fps (countInv tr) tr rfl hNd hMem hConfOrd
  exact ⟨hEquiv, fun sem hFR s0 => evalMicroTrace_of_traceEquiv hFR hEquiv s0⟩

-- ============================================================================
-- 7. Deliverable 3.4: Concrete Byte-Level Memory Model Non-Vacuity
-- ============================================================================

private theorem byteInL2_disjoint_of_no_conflict
    {fps : Array VerifiedTaskFootprint} (hIntra : IntraTaskS1S2Disjoint fps)
    {m1 m2 : MicroOp} (hNoConf : ¬ MicroOpsConflict fps m1 m2)
    {addr : Nat} {w1 w2 : Bool} (hAtLeastOneWrite : w1 = true ∨ w2 = true)
    (h1 : ByteInL2Footprint fps m1 w1 addr) (h2 : ByteInL2Footprint fps m2 w2 addr) : False := by
  rcases h1 with ⟨hm1Sz, a, ha, hT1, hW1, haLo, haHi⟩
  rcases h2 with ⟨hm2Sz, b, hb, hT2, hW2, hbLo, hbHi⟩
  have hWr : a.isWrite = true ∨ b.isWrite = true := by
    rcases hAtLeastOneWrite with rfl | rfl
    · exact Or.inl (hW1.elim (fun h => by cases h) id)
    · exact Or.inr (hW2.elim (fun h => by cases h) id)
  have hOv : vIntervalsOverlap a.lo a.hi b.lo b.hi = true :=
    vIntervalsOverlap_of_witness a.lo a.hi b.lo b.hi ⟨addr, haLo, haHi, hbLo, hbHi⟩
  by_cases hSame : m1.task = m2.task
  · have hS1S2 : (m1.phase = 0 ∧ m2.phase = 1) ∨ (m1.phase = 1 ∧ m2.phase = 0) :=
      Classical.byContradiction fun hnot => hNoConf (Or.inl ⟨hSame, hnot⟩)
    rcases hS1S2 with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · cases m1 <;> cases m2 <;> simp [MicroOp.phase, MicroOp.task] at hp1 hp2 hSame
      subst hSame
      have hDisj := (hIntra _ hm1Sz).1 a ha b hb hT1 hT2 hWr
      rw [hDisj] at hOv; cases hOv
    · cases m1 <;> cases m2 <;> simp [MicroOp.phase, MicroOp.task] at hp1 hp2 hSame
      subst hSame
      have hDisj := (hIntra _ hm1Sz).1 b hb a ha hT2 hT1 hWr.symm
      rw [vIntervalsOverlap_symm, hDisj] at hOv; cases hOv
  · exact hNoConf (Or.inr ⟨hSame, Or.inl ⟨hm1Sz, hm2Sz, a, ha, b, hb, hT1, hT2, hWr, hOv⟩⟩)

private theorem byteInDram_disjoint_of_no_conflict
    {fps : Array VerifiedTaskFootprint} (hIntra : IntraTaskS1S2Disjoint fps)
    {m1 m2 : MicroOp} (hNoConf : ¬ MicroOpsConflict fps m1 m2)
    {res : BarResource} {addr : Nat} {w1 w2 : Bool} (hAtLeastOneWrite : w1 = true ∨ w2 = true)
    (h1 : ByteInDramFootprint fps m1 w1 res addr) (h2 : ByteInDramFootprint fps m2 w2 res addr) : False := by
  rcases h1 with ⟨hm1Sz, a, ha, hOp1, hRes1, hW1, haLo, haHi⟩
  rcases h2 with ⟨hm2Sz, b, hb, hOp2, hRes2, hW2, hbLo, hbHi⟩
  have hWr : a.isWrite = true ∨ b.isWrite = true := by
    rcases hAtLeastOneWrite with rfl | rfl
    · exact Or.inl (hW1.elim (fun h => by cases h) id)
    · exact Or.inr (hW2.elim (fun h => by cases h) id)
  have hOv : vIntervalsOverlap a.lo a.hi b.lo b.hi = true :=
    vIntervalsOverlap_of_witness a.lo a.hi b.lo b.hi ⟨addr, haLo, haHi, hbLo, hbHi⟩
  by_cases hSame : m1.task = m2.task
  · have hS1S2 : (m1.phase = 0 ∧ m2.phase = 1) ∨ (m1.phase = 1 ∧ m2.phase = 0) :=
      Classical.byContradiction fun hnot => hNoConf (Or.inl ⟨hSame, hnot⟩)
    rcases hS1S2 with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · cases m1 <;> cases m2 <;> simp [MicroOp.phase, MicroOp.task] at hp1 hp2 hSame
      subst hSame
      have hDisj := (hIntra _ hm1Sz).2 a ha b hb hOp1 hOp2 (hRes1.trans hRes2.symm) hWr
      rw [hDisj] at hOv; cases hOv
    · cases m1 <;> cases m2 <;> simp [MicroOp.phase, MicroOp.task] at hp1 hp2 hSame
      subst hSame
      have hDisj := (hIntra _ hm1Sz).2 b hb a ha hOp2 hOp1 (hRes2.trans hRes1.symm) hWr.symm
      rw [vIntervalsOverlap_symm, hDisj] at hOv; cases hOv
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
  have hL2Eq : ∀ addr, (b.step m2 (b.step m1 s)).l2 addr = (b.step m1 (b.step m2 s)).l2 addr := by
    intro addr
    by_cases hw1 : ByteInL2Footprint fps m1 true addr
    · have hnw2 : ¬ ByteInL2Footprint fps m2 true addr := fun hw2 =>
        byteInL2_disjoint_of_no_conflict hIntra hNoConf (Or.inl rfl) hw1 hw2
      rw [b.l2Frame m2 (b.step m1 s) addr hnw2]
      refine (b.readDeps m1 s (b.step m2 s) ?_ ?_).1 addr hw1
      · intro a ha
        have hnw2a : ¬ ByteInL2Footprint fps m2 true a := fun hw2a =>
          byteInL2_disjoint_of_no_conflict hIntra hNoConf (Or.inr rfl) ha hw2a
        exact (b.l2Frame m2 s a hnw2a).symm
      · intro res a ha
        have hnw2a : ¬ ByteInDramFootprint fps m2 true res a := fun hw2a =>
          byteInDram_disjoint_of_no_conflict hIntra hNoConf (Or.inr rfl) ha hw2a
        exact (b.dramFrame m2 s res a hnw2a).symm
    · by_cases hw2 : ByteInL2Footprint fps m2 true addr
      · rw [b.l2Frame m1 (b.step m2 s) addr hw1]
        refine ((b.readDeps m2 s (b.step m1 s) ?_ ?_).1 addr hw2).symm
        · intro a ha
          have hnw1a : ¬ ByteInL2Footprint fps m1 true a := fun hw1a =>
            byteInL2_disjoint_of_no_conflict hIntra hNoConf (Or.inl rfl) hw1a ha
          exact (b.l2Frame m1 s a hnw1a).symm
        · intro res a ha
          have hnw1a : ¬ ByteInDramFootprint fps m1 true res a := fun hw1a =>
            byteInDram_disjoint_of_no_conflict hIntra hNoConf (Or.inl rfl) hw1a ha
          exact (b.dramFrame m1 s res a hnw1a).symm
      · rw [b.l2Frame m2 (b.step m1 s) addr hw2, b.l2Frame m1 s addr hw1,
            b.l2Frame m1 (b.step m2 s) addr hw1, b.l2Frame m2 s addr hw2]
  have hDramEq : ∀ res addr,
      (b.step m2 (b.step m1 s)).readDram res addr = (b.step m1 (b.step m2 s)).readDram res addr := by
    intro res addr
    by_cases hw1 : ByteInDramFootprint fps m1 true res addr
    · have hnw2 : ¬ ByteInDramFootprint fps m2 true res addr := fun hw2 =>
        byteInDram_disjoint_of_no_conflict hIntra hNoConf (Or.inl rfl) hw1 hw2
      rw [b.dramFrame m2 (b.step m1 s) res addr hnw2]
      refine (b.readDeps m1 s (b.step m2 s) ?_ ?_).2 res addr hw1
      · intro a ha
        have hnw2a : ¬ ByteInL2Footprint fps m2 true a := fun hw2a =>
          byteInL2_disjoint_of_no_conflict hIntra hNoConf (Or.inr rfl) ha hw2a
        exact (b.l2Frame m2 s a hnw2a).symm
      · intro r a ha
        have hnw2a : ¬ ByteInDramFootprint fps m2 true r a := fun hw2a =>
          byteInDram_disjoint_of_no_conflict hIntra hNoConf (Or.inr rfl) ha hw2a
        exact (b.dramFrame m2 s r a hnw2a).symm
    · by_cases hw2 : ByteInDramFootprint fps m2 true res addr
      · rw [b.dramFrame m1 (b.step m2 s) res addr hw1]
        refine ((b.readDeps m2 s (b.step m1 s) ?_ ?_).2 res addr hw2).symm
        · intro a ha
          have hnw1a : ¬ ByteInL2Footprint fps m1 true a := fun hw1a =>
            byteInL2_disjoint_of_no_conflict hIntra hNoConf (Or.inl rfl) hw1a ha
          exact (b.l2Frame m1 s a hnw1a).symm
        · intro r a ha
          have hnw1a : ¬ ByteInDramFootprint fps m1 true r a := fun hw1a =>
            byteInDram_disjoint_of_no_conflict hIntra hNoConf (Or.inl rfl) hw1a ha
          exact (b.dramFrame m1 s r a hnw1a).symm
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

private theorem except_bind_ok_cs {α β : Type} {x : Except String α} {f : α → Except String β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

private theorem checkRange_ok_cs {lo hi : Nat} {f : Nat → Except String Unit}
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

/-- Extracting all structural S5 guarantees directly from `verifyHwxTasksWithFootprints`. -/
theorem verifyHwxTasksWithFootprints_props
    (hwx : ByteArray) (info : HwxInfo)
    (summary : TaskVerifySummary) (fps : Array VerifiedTaskFootprint)
    (hOk : verifyHwxTasksWithFootprints hwx info true = .ok (summary, fps)) :
    fps.size = summary.total ∧
    ExtProducersValid fps ∧
    verifyProgramHazards fps = .ok () := by
  unfold verifyHwxTasksWithFootprints at hOk
  obtain ⟨textBytes, _, hOk⟩ := except_bind_ok_cs hOk
  obtain ⟨tasks, _, hOk⟩ := except_bind_ok_cs hOk
  -- Unpack `if tasks.size > vMaxTasks then throw ...`
  dsimp only at hOk
  split at hOk
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hOk
  · -- Unpack `kernelBytes? ← match info.kernelSection with ...`
    have hAfterKernel : ∃ (kBytes : Option ByteArray),
        (do
          let stLoop ← forIn tasks (0, 0, 0, 0, 0, 0, 0, 0, 0, false, false, Array.mkEmpty tasks.size)
            (fun task __s =>
              let nConv := __s.1
              let nAct := __s.2.1
              let nView := __s.2.2.1
              let nMatmul := __s.2.2.2.1
              let nPe := __s.2.2.2.2.1
              let nPePool := __s.2.2.2.2.2.1
              let nPeReduce := __s.2.2.2.2.2.2.1
              let nNePool := __s.2.2.2.2.2.2.2.1
              let nNeChanRed := __s.2.2.2.2.2.2.2.2.1
              let hasPriorNe := __s.2.2.2.2.2.2.2.2.2.1
              let hasPriorPe := __s.2.2.2.2.2.2.2.2.2.2.1
              let footprints := __s.2.2.2.2.2.2.2.2.2.2.2
              match classifyTask task with
              | .neConv => do
                let fp ← verifyConvTaskMulti tasks.size hasPriorNe hasPriorPe info task kBytes
                pure (ForInStep.yield (nConv + 1, nAct, nView, nMatmul, nPe, nPePool, nPeReduce, nNePool, nNeChanRed, true, hasPriorPe, footprints.push fp))
              | .neAct => do
                let fp ← verifyNeActTaskMulti tasks.size hasPriorNe hasPriorPe info task kBytes
                pure (ForInStep.yield (nConv, nAct + 1, nView, nMatmul, nPe, nPePool, nPeReduce, nNePool, nNeChanRed, true, hasPriorPe, footprints.push fp))
              | .neView => do
                let fp ← verifyNeViewTaskMulti tasks.size hasPriorNe hasPriorPe info task
                pure (ForInStep.yield (nConv, nAct, nView + 1, nMatmul, nPe, nPePool, nPeReduce, nNePool, nNeChanRed, true, hasPriorPe, footprints.push fp))
              | .neMatmul => do
                let fp ← verifyNeMatmulTaskMulti tasks.size hasPriorNe hasPriorPe info task
                pure (ForInStep.yield (nConv, nAct, nView, nMatmul + 1, nPe, nPePool, nPeReduce, nNePool, nNeChanRed, true, hasPriorPe, footprints.push fp))
              | .peOp => do
                let fp ← verifyPeTaskMulti tasks.size hasPriorNe hasPriorPe info task
                pure (ForInStep.yield (nConv, nAct, nView, nMatmul, nPe + 1, nPePool, nPeReduce, nNePool, nNeChanRed, hasPriorNe, true, footprints.push fp))
              | .pePool => do
                let fp ← verifyPePoolTaskMulti tasks.size hasPriorNe hasPriorPe info task
                pure (ForInStep.yield (nConv, nAct, nView, nMatmul, nPe, nPePool + 1, nPeReduce, nNePool, nNeChanRed, hasPriorNe, true, footprints.push fp))
              | .peReduce => do
                let fp ← verifyPeReduceTaskMulti tasks.size hasPriorNe hasPriorPe info task
                pure (ForInStep.yield (nConv, nAct, nView, nMatmul, nPe, nPePool, nPeReduce + 1, nNePool, nNeChanRed, hasPriorNe, true, footprints.push fp))
              | .nePool => do
                let fp ← verifyNePoolTaskMulti tasks.size hasPriorNe hasPriorPe info task
                pure (ForInStep.yield (nConv, nAct, nView, nMatmul, nPe, nPePool, nPeReduce, nNePool + 1, nNeChanRed, true, hasPriorPe, footprints.push fp))
              | .neChannelReduce => do
                let fp ← verifyNeChannelReduceTaskMulti tasks.size hasPriorNe hasPriorPe info task
                pure (ForInStep.yield (nConv, nAct, nView, nMatmul, nPe, nPePool, nPeReduce, nNePool, nNeChanRed + 1, true, hasPriorPe, footprints.push fp))
              | .unknown =>
                throw s!"task {task.taskIndex}: unrecognized task kind (missing conv, NE activation, view, matmul, pooling/reduction, and PE configuration registers)")
          let total := stLoop.1 + stLoop.2.1 + stLoop.2.2.1 + stLoop.2.2.2.1 + stLoop.2.2.2.2.1 + stLoop.2.2.2.2.2.1 + stLoop.2.2.2.2.2.2.1 + stLoop.2.2.2.2.2.2.2.1 + stLoop.2.2.2.2.2.2.2.2.1
          let footprints := stLoop.2.2.2.2.2.2.2.2.2.2.2
          if true && total == 0 then
            throw "HWX contains no recognized tasks"
          if true && (footprints.size != total || footprints.size != tasks.size) then
            throw s!"internal error: footprint count {footprints.size} mismatches verified task count {total}/{tasks.size}"
          if footprints.size == tasks.size && footprints.size > 0 then
            verifyProgramHazards footprints
          checkRange 0 footprints.size fun i =>
            match footprints[i]!.extProducerTask with
            | some p =>
              if p < i then .ok ()
              else .error s!"task {i}: extended header producerTaskId={p} must be < {i}"
            | none => .ok ()
          pure (({
            total := total
            neConv := stLoop.1
            neAct := stLoop.2.1
            peOp := stLoop.2.2.2.2.1
            pePool := stLoop.2.2.2.2.2.1
            peReduce := stLoop.2.2.2.2.2.2.1
            nePool := stLoop.2.2.2.2.2.2.2.1
            neChannelReduce := stLoop.2.2.2.2.2.2.2.2.1
            neView := stLoop.2.2.1
            neMatmul := stLoop.2.2.2.1
          } : TaskVerifySummary), footprints)) = .ok (summary, fps) := by
      cases hk : info.kernelSection with
      | none =>
        rw [hk] at hOk
        exact ⟨none, hOk⟩
      | some kSec =>
        rw [hk] at hOk
        obtain ⟨kb, _, hOk⟩ := except_bind_ok_cs hOk
        exact ⟨kb, hOk⟩
    obtain ⟨_, hOk⟩ := hAfterKernel
    obtain ⟨stLoop, _, hOk⟩ := except_bind_ok_cs hOk
    dsimp only at hOk
    split at hOk
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hOk
    · rename_i hTotPos
      split at hOk
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hOk
      · rename_i hSzMatch
        simp only [Bool.true_and, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, not_or,
                   Classical.not_not] at hTotPos hSzMatch
        have hGt0 : 0 < stLoop.2.2.2.2.2.2.2.2.2.2.2.size := by omega
        have hCondHaz : (stLoop.2.2.2.2.2.2.2.2.2.2.2.size == tasks.size &&
            stLoop.2.2.2.2.2.2.2.2.2.2.2.size > 0) = true := by
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
          exact ⟨hSzMatch.2, hGt0⟩
        simp only [hCondHaz, ↓reduceIte] at hOk
        obtain ⟨⟨⟩, hHaz, hOk⟩ := except_bind_ok_cs hOk
        obtain ⟨⟨⟩, hExtChk, hPure⟩ := except_bind_ok_cs hOk
        cases hPure
        refine ⟨hSzMatch.1, ?_, hHaz⟩
        intro i hi p hp
        have hiOk := checkRange_ok_cs hExtChk i (Nat.zero_le i) hi
        rw [hp] at hiOk
        dsimp only at hiOk
        split at hiOk
        · assumption
        · cases hiOk

private theorem syncAndEmit_verified (mp : Vane.Machine.MachineProgram) (cm : CompiledMachineProgram)
    (h : syncAndEmit mp = .ok cm) :
    verifyHwxTasksSummary cm.hwx cm.info true = .ok cm.verifySummary := by
  unfold syncAndEmit at h
  obtain ⟨_, _, h⟩ := except_bind_ok_cs h
  obtain ⟨_, _, h⟩ := except_bind_ok_cs h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := except_bind_ok_cs h
    obtain ⟨emitted, _, h⟩ := except_bind_ok_cs h
    obtain ⟨summary, hVer, h⟩ := except_bind_ok_cs h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    · cases h; exact hVer
  · obtain ⟨_, _, h⟩ := except_bind_ok_cs h
    obtain ⟨_, _, h⟩ := except_bind_ok_cs h
    obtain ⟨_, _, h⟩ := except_bind_ok_cs h
    obtain ⟨emitted, _, h⟩ := except_bind_ok_cs h
    obtain ⟨summary, hVer, h⟩ := except_bind_ok_cs h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    · cases h; exact hVer

private theorem finalizeAneCompile_cm_eq
    {aneIn a aneOut : AneProgram} {c cm : CompiledMachineProgram} {strict : Bool}
    (h : finalizeAneCompile aneIn a c strict = .ok (aneOut, cm)) : cm = c := by
  unfold finalizeAneCompile at h
  have hTail : ∀ (k : Except String (AneProgram × CompiledMachineProgram)),
      (do
        if strict then
          validateDonationsHwx aneIn c
          Vane.Backend.ValidateDag.validateScratchDepDistFresh c.hwx c.info
          Vane.Backend.ValidateDag.validateNeMatmulKeepLive c.hwx c.info
          if a.stripCount == 1 then
            Vane.Backend.ValidateDag.validateMultiDagHwx aneIn c.hwx c.info true
          else if a.stripAxis == 2 && a.stripCount > 1 then
            Vane.Backend.ValidateStripDag.validateMultiStripDagHwx aneIn a c.hwx c.info true
          else if a.stripAxis == 3 && a.stripCount > 1 then
            Vane.Backend.ValidateWStripDag.validateWStripDagHwx aneIn a c.hwx c.info true
          else
            throw s!"strict-verified: unsupported strip/task configuration (stripAxis={a.stripAxis}, stripCount={a.stripCount}, total={c.verifySummary.total}, nodes={aneIn.graph.nodes.size})"
        else
          if c.verifySummary.total == aneIn.graph.nodes.size then
            if aneIn.donations.isEmpty then
              Vane.Backend.ValidateDag.validateDagHwx aneIn c.hwx c.info false
            else
              Vane.Backend.ValidateDag.validateMultiDagHwx aneIn c.hwx c.info false
          else if a.stripAxis == 2 && a.stripCount > 1 &&
                  c.verifySummary.total == a.stripCount * aneIn.graph.nodes.size then
            if aneIn.donations.isEmpty then
              Vane.Backend.ValidateStripDag.validateStripDagHwx aneIn a c.hwx c.info false
            else
              Vane.Backend.ValidateStripDag.validateMultiStripDagHwx aneIn a c.hwx c.info false
        pure (a, c)) = k →
      k = .ok (aneOut, cm) → cm = c := by
    intro _ hEq hOk
    rw [← hEq] at hOk
    cases strict with
    | true =>
      simp only [↓reduceIte] at hOk
      obtain ⟨_, _, hOk⟩ := except_bind_ok_cs hOk
      obtain ⟨_, _, hOk⟩ := except_bind_ok_cs hOk
      obtain ⟨_, _, hOk⟩ := except_bind_ok_cs hOk
      split at hOk
      · obtain ⟨_, _, hOk⟩ := except_bind_ok_cs hOk; cases hOk; rfl
      · split at hOk
        · obtain ⟨_, _, hOk⟩ := except_bind_ok_cs hOk; cases hOk; rfl
        · split at hOk
          · obtain ⟨_, _, hOk⟩ := except_bind_ok_cs hOk; cases hOk; rfl
          · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hOk
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hOk
      split at hOk
      · split at hOk <;> (obtain ⟨_, _, hOk⟩ := except_bind_ok_cs hOk; cases hOk; rfl)
      · split at hOk
        · split at hOk <;> (obtain ⟨_, _, hOk⟩ := except_bind_ok_cs hOk; cases hOk; rfl)
        · cases hOk; rfl
  by_cases h1 : (c.verifySummary.total == 1) = true
  · simp only [h1, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := except_bind_ok_cs h
    obtain ⟨_, _, h⟩ := except_bind_ok_cs h
    exact hTail _ rfl h
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    exact hTail _ rfl h

private theorem forIn_list_inv {α β : Type} (P : β → Prop)
    (f : α → β → Except String (ForInStep β))
    (hStep : ∀ x a b, P a → f x a = .ok (.yield b) → P b)
    (hDone : ∀ x a b, P a → f x a = .ok (.done b) → P b) :
    ∀ (l : List α) (init res : β), P init → forIn l init f = .ok res → P res
  | [], init, res, hInit, h => by rw [List.forIn_nil] at h; cases h; exact hInit
  | x :: xs, init, res, hInit, h => by
    rw [List.forIn_cons] at h
    obtain ⟨step, hfx, hRest⟩ := except_bind_ok_cs h
    cases step with
    | done b => cases hRest; exact hDone x init res hInit hfx
    | yield b => exact forIn_list_inv P f hStep hDone xs b res (hStep x init b hInit hfx) hRest

private theorem forIn_range_inv {β : Type} (P : β → Prop)
    (r : Std.Legacy.Range) (f : Nat → β → Except String (ForInStep β))
    (hStep : ∀ x a b, P a → f x a = .ok (.yield b) → P b)
    (hDone : ∀ x a b, P a → f x a = .ok (.done b) → P b)
    (init res : β) (hInit : P init) (h : forIn r init f = .ok res) : P res := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  exact forIn_list_inv P f hStep hDone _ init res hInit h

private theorem compileAneProgram_verified
    (aneProg : AneProgram) (stripMode : StripMode) (allowW : Bool)
    (aneOut : AneProgram) (cm : CompiledMachineProgram)
    (strictVerified : Bool := false)
    (h : compileAneProgram aneProg stripMode allowW strictVerified = .ok (aneOut, cm)) :
    verifyHwxTasksSummary cm.hwx cm.info true = .ok cm.verifySummary := by
  unfold compileAneProgram at h
  obtain ⟨aneSplit, _, h⟩ := except_bind_ok_cs h
  cases stripMode with
  | off =>
    obtain ⟨mp, _, h⟩ := except_bind_ok_cs h
    obtain ⟨c, hSync, hFin⟩ := except_bind_ok_cs h
    rw [finalizeAneCompile_cm_eq hFin]; exact syncAndEmit_verified mp c hSync
  | fixed hOut =>
    obtain ⟨_, _, h⟩ := except_bind_ok_cs h
    obtain ⟨mp, _, h⟩ := except_bind_ok_cs h
    obtain ⟨c, hSync, hFin⟩ := except_bind_ok_cs h
    rw [finalizeAneCompile_cm_eq hFin]; exact syncAndEmit_verified mp c hSync
  | auto =>
    dsimp only at h
    have hFallback : ∀ {unstrippedMpRes : Except String Vane.Machine.MachineProgram},
        (do
          let mp ← unstrippedMpRes
          let c ← syncAndEmit mp
          finalizeAneCompile aneProg aneSplit c strictVerified) = .ok (aneOut, cm) →
        verifyHwxTasksSummary cm.hwx cm.info true = .ok cm.verifySummary := by
      intro _ hf
      obtain ⟨mp, _, hf⟩ := except_bind_ok_cs hf
      obtain ⟨c, hSync, hFin⟩ := except_bind_ok_cs hf
      rw [finalizeAneCompile_cm_eq hFin]; exact syncAndEmit_verified mp c hSync
    split at h
    · split at h
      · obtain ⟨c, hSync, hFin⟩ := except_bind_ok_cs h
        rw [finalizeAneCompile_cm_eq hFin]; exact syncAndEmit_verified _ c hSync
      · split at h
        · split at h
          · split at h
            · obtain ⟨loopRes, hLoop, hAfter⟩ := except_bind_ok_cs h
              have hInvLoop : ∀ res, loopRes.2 = some res →
                  verifyHwxTasksSummary res.2.hwx res.2.info true = .ok res.2.verifySummary :=
                forIn_range_inv
                  (P := fun st : Nat × Option (AneProgram × CompiledMachineProgram) =>
                    ∀ res, st.2 = some res →
                      verifyHwxTasksSummary res.2.hwx res.2.info true = .ok res.2.verifySummary)
                  _ _
                  (fun _ a b hPa hf => by
                    split at hf
                    · cases hf
                    · split at hf
                      · rename_i res hAtt
                        cases hf
                        intro r hr; cases hr
                        obtain ⟨_, _, hAtt⟩ := except_bind_ok_cs hAtt
                        obtain ⟨mp, _, hAtt⟩ := except_bind_ok_cs hAtt
                        obtain ⟨c, hSync, hPure⟩ := except_bind_ok_cs hAtt
                        cases hPure
                        exact syncAndEmit_verified mp c hSync
                      · split at hf
                        · split at hf
                          · cases hf
                          · cases hf; exact hPa
                        · cases hf)
                  (fun _ a b hPa hf => by
                    split at hf
                    · cases hf; exact hPa
                    · split at hf
                      · cases hf
                      · split at hf
                        · split at hf
                          · cases hf; exact hPa
                          · cases hf
                        · cases hf; exact hPa)
                  _ _ (fun _ hc => by cases hc) hLoop
              split at hAfter
              · rename_i res hSome
                split at hAfter
                · rename_i final hFin
                  cases hAfter
                  rw [finalizeAneCompile_cm_eq hFin]
                  exact hInvLoop res hSome
                · exact hFallback hAfter
              · exact hFallback hAfter
            · exact hFallback h
          · exact hFallback h
        · split at h
          · split at h
            · split at h
              · split at h
                · split at h
                  · rename_i c hSync
                    split at h
                    · rename_i final hFin
                      cases h
                      rw [finalizeAneCompile_cm_eq hFin]
                      exact syncAndEmit_verified _ c hSync
                    · exact hFallback h
                  · exact hFallback h
                · exact hFallback h
              · exact hFallback h
            · exact hFallback h
          · exact hFallback h
    · split at h
      · split at h
        · split at h
          · obtain ⟨loopRes, hLoop, hAfter⟩ := except_bind_ok_cs h
            have hInvLoop : ∀ res, loopRes.2 = some res →
                verifyHwxTasksSummary res.2.hwx res.2.info true = .ok res.2.verifySummary :=
              forIn_range_inv
                (P := fun st : Nat × Option (AneProgram × CompiledMachineProgram) =>
                  ∀ res, st.2 = some res →
                    verifyHwxTasksSummary res.2.hwx res.2.info true = .ok res.2.verifySummary)
                _ _
                (fun _ a b hPa hf => by
                  split at hf
                  · cases hf
                  · split at hf
                    · rename_i res hAtt
                      cases hf
                      intro r hr; cases hr
                      obtain ⟨_, _, hAtt⟩ := except_bind_ok_cs hAtt
                      obtain ⟨mp, _, hAtt⟩ := except_bind_ok_cs hAtt
                      obtain ⟨c, hSync, hPure⟩ := except_bind_ok_cs hAtt
                      cases hPure
                      exact syncAndEmit_verified mp c hSync
                    · split at hf
                      · split at hf
                        · cases hf
                        · cases hf; exact hPa
                      · cases hf)
                (fun _ a b hPa hf => by
                  split at hf
                  · cases hf; exact hPa
                  · split at hf
                    · cases hf
                    · split at hf
                      · split at hf
                        · cases hf; exact hPa
                        · cases hf
                      · cases hf; exact hPa)
                _ _ (fun _ hc => by cases hc) hLoop
            split at hAfter
            · rename_i res hSome
              split at hAfter
              · rename_i final hFin
                cases hAfter
                rw [finalizeAneCompile_cm_eq hFin]
                exact hInvLoop res hSome
              · exact hFallback hAfter
            · exact hFallback hAfter
          · exact hFallback h
        · exact hFallback h
      · split at h
        · split at h
          · split at h
            · split at h
              · split at h
                · rename_i c hSync
                  split at h
                  · rename_i final hFin
                    cases h
                    rw [finalizeAneCompile_cm_eq hFin]
                    exact syncAndEmit_verified _ c hSync
                  · exact hFallback h
                · exact hFallback h
              · exact hFallback h
            · exact hFallback h
          · exact hFallback h
        · exact hFallback h

/-- Every `.ok (aneOut, cm)` emitted by `compileAneProgram` passes `verifyHwxTasksWithFootprints`,
    producing footprints `fps` with `fps.size = cm.verifySummary.total`, `ExtProducersValid fps`,
    and `verifyProgramHazards fps = .ok ()`. -/
theorem compileAneProgram_verifyFootprints
    (aneProg : AneProgram) (stripMode : StripMode) (allowW : Bool)
    (aneOut : AneProgram) (cm : CompiledMachineProgram)
    (strictVerified : Bool := false)
    (h : compileAneProgram aneProg stripMode allowW strictVerified = .ok (aneOut, cm)) :
    ∃ (summary : TaskVerifySummary) (fps : Array VerifiedTaskFootprint),
      verifyHwxTasksWithFootprints cm.hwx cm.info true = .ok (summary, fps) ∧
      fps.size = cm.verifySummary.total ∧
      ExtProducersValid fps ∧
      (fps.size > 1 → verifyProgramHazards fps = .ok ()) ∧
      verifyProgramHazards fps = .ok () := by
  have hSum := compileAneProgram_verified aneProg stripMode allowW aneOut cm strictVerified h
  unfold verifyHwxTasksSummary at hSum
  cases hFp : verifyHwxTasksWithFootprints cm.hwx cm.info true with
  | error e => simp [hFp, Except.map] at hSum
  | ok pair =>
    rcases pair with ⟨summary, fps⟩
    simp only [hFp, Except.map, Except.ok.injEq] at hSum
    obtain ⟨hSz, hExt, hHaz⟩ := verifyHwxTasksWithFootprints_props cm.hwx cm.info summary fps hFp
    exact ⟨summary, fps, rfl, hSz.trans (congrArg TaskVerifySummary.total hSum), hExt, fun _ => hHaz, hHaz⟩


end Vane.Proofs.V2
