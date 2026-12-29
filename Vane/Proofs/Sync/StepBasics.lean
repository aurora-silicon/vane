module

import all Vane.Backend.SyncAndEmit
public import Vane.Backend.SyncAndEmit
public import Vane.Reach
import Vane.Proofs.Sync.Coverage
import Vane.Proofs.Verify.Basic

public section

namespace Vane.Proofs.Sync

open Vane.Binary
open Vane.TaskStream
open Vane.Register
open Vane.Reach
open Vane.Alloc
open Vane.Verify
open Vane.IR
open Vane.Machine
open Vane.Backend.SyncAndEmit

-- ============================================================================
-- 3E. Sync-Pass Completeness (`computeSynchronization` Convergence & S5 Corollary)
-- ============================================================================

-- ----------------------------------------------------------------------------
-- Range, `buildSyncFootprints`, and generic `Id` `forIn` / `List.foldl` lemmas
-- ----------------------------------------------------------------------------

theorem range_0_toList (n : Nat) : List.range' [:n].start [:n].size [:n].step = List.range' 0 n 1 := by
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]

theorem buildSyncFootprints_size (pre : Array PreparedEmitTask) (syncs : Array TaskSyncInfo) :
    (buildSyncFootprints pre syncs).size = pre.size := Array.size_ofFn

theorem buildSyncFootprints_getElem! (pre : Array PreparedEmitTask) (syncs : Array TaskSyncInfo)
    (i : Nat) (hi : i < pre.size) :
    (buildSyncFootprints pre syncs)[i]! = {
      taskIndex := i
      kind := taskKindOf pre[i]!.task
      engine := pre[i]!.task.engine
      isMultiBatch := pre[i]!.task.isMultiBatch
      extProducerTask := pre[i]!.extProducerTask?
      l2Accesses := pre[i]!.l2Accesses
      dramAccesses := pre[i]!.dramAccesses
      sync := syncs[i]!
    } := by
  rw [getElem!_pos (buildSyncFootprints pre syncs) i (by rw [buildSyncFootprints_size]; exact hi)]
  simp only [buildSyncFootprints, Array.getElem_ofFn]

private theorem forIn_id_eq_foldl {α β : Type} {xs : List α} {s1 s2 : β}
    {f : α → β → Id (ForInStep β)} {g : α → β → β}
    (hs : s1 = s2) (hf : ∀ x s, (f x s : ForInStep β) = ForInStep.yield (g x s)) :
    forIn (m := Id) xs s1 f = xs.foldl (fun s x => g x s) s2 := by
  have hAux : ∀ (l : List α) (s : β), forIn (m := Id) l s f = l.foldl (fun s x => g x s) s := fun l => by
    induction l with
    | nil => intro _; rfl
    | cons x l ih => intro s; rw [List.forIn_cons]; dsimp only [bind, pure]; rw [hf]; exact ih (g x s)
  rw [hs]; exact hAux xs s2

theorem forIn_range_id_eq_foldl {β : Type} {start stop : Nat} {s1 s2 : β}
    {f : Nat → β → Id (ForInStep β)} {g : Nat → β → β}
    (hs : s1 = s2) (hf : ∀ i s, (f i s : ForInStep β) = ForInStep.yield (g i s)) :
    forIn (m := Id) [start:stop] s1 f = (List.range' start (stop - start) 1).foldl (fun s i => g i s) s2 := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.add_sub_cancel, Nat.div_one]
  exact forIn_id_eq_foldl hs hf

theorem forIn_range0_id_eq_foldl {β : Type} {stop : Nat} {s1 s2 : β}
    {f : Nat → β → Id (ForInStep β)} {g : Nat → β → β}
    (hs : s1 = s2) (hf : ∀ i s, (f i s : ForInStep β) = ForInStep.yield (g i s)) :
    forIn (m := Id) [:stop] s1 f = (List.range' 0 stop 1).foldl (fun s i => g i s) s2 := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', range_0_toList]
  exact forIn_id_eq_foldl hs hf

theorem forIn_array_id_eq_foldl {α β : Type} {arr : Array α} {s1 s2 : β}
    {f : α → β → Id (ForInStep β)} {g : α → β → β}
    (hs : s1 = s2) (hf : ∀ x s, (f x s : ForInStep β) = ForInStep.yield (g x s)) :
    forIn (m := Id) arr s1 f = arr.toList.foldl (fun s x => g x s) s2 := by
  rw [← Array.forIn_toList]
  exact forIn_id_eq_foldl hs hf

theorem foldl_inv {α β : Type} (P : β → Prop) (g : α → β → β) (xs : List α) :
    ∀ init, P init → (∀ x ∈ xs, ∀ s, P s → P (g x s)) → P (xs.foldl (fun s x => g x s) init) := by
  induction xs with
  | nil => intro init hInit _; exact hInit
  | cons x xs ih =>
    intro init hInit hStep
    exact ih (g x init) (hStep x List.mem_cons_self init hInit) (fun y hy => hStep y (List.mem_cons_of_mem _ hy))

theorem mem_range'_1_sub_1_lt {n i : Nat} (hi : i ∈ List.range' 1 (n - 1) 1) :
    1 ≤ i ∧ i < n := by
  obtain ⟨hi1, hi2⟩ := List.mem_range'_1.mp hi
  refine ⟨hi1, ?_⟩
  cases h : n with
  | zero => rw [h] at hi2; exact absurd hi1 (Nat.not_le.mpr hi2)
  | succ m => rw [h, Nat.add_sub_cancel, Nat.add_comm] at hi2; exact hi2

theorem foldl_range'_succ_snoc {β : Type} (s m : Nat) (f : β → Nat → β) (init : β) :
    (List.range' s (m + 1) 1).foldl f init = f ((List.range' s m 1).foldl f init) (s + m) := by
  rw [show List.range' s (m + 1) 1 = List.range' s m 1 ++ [s + m] by
    simpa only [Nat.one_mul] using List.range'_concat (s := s) (n := m) (step := 1),
    List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem forIn_id_fixpoint_converges {β : Type}
    (P : β → Prop) (M : β → Nat) (bound : Nat)
    (conv : β → Bool) (step : β → β × Bool)
    (hBound : ∀ s, P s → M s ≤ bound)
    (hStep : ∀ s, P s → conv s = false →
      let (s', ch) := step s
      P s' ∧ ch = true ∧ M s + 1 ≤ M s') :
    ∀ (k start : Nat) (s : β),
      P s → bound - M s < k →
      let res := forIn (m := Id) (List.range' start k 1) s (fun _ s =>
        if conv s = true then pure (ForInStep.done s)
        else
          let p := step s
          if (!p.2) = true then pure (ForInStep.done p.1)
          else pure (ForInStep.yield p.1))
      P res ∧ conv res = true := by
  intro k
  induction k with
  | zero => intro _ _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ k' ih =>
    intro start s hPs hlt
    dsimp only
    rw [List.range'_succ, List.forIn_cons]
    cases hConv : conv s with
    | true => exact ⟨hPs, hConv⟩
    | false =>
      obtain ⟨hPs', hCh, hInc⟩ := hStep s hPs hConv
      have hNotCh : (!(step s).2) = false := by rw [hCh]; rfl
      dsimp only [bind, pure]
      simp only [hNotCh, Bool.false_eq_true, ↓reduceIte]
      exact ih (start + 1) (step s).1 hPs'
        (Nat.lt_of_lt_of_le (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hInc (hBound _ hPs')) hInc)
          (Nat.le_of_lt_succ hlt))

-- ----------------------------------------------------------------------------
-- `SyncPreValid`, `SyncLoopInv`, `SyncStepMono`, and `syncProgressMeasure`
-- ----------------------------------------------------------------------------

/-- Clean, minimal, non-vacuous structural preconditions on `(pre, donations)` capturing only
    true structural invariants of `buildPreparedEmitTasks` (no tautological or convergence-assuming
    hypotheses):
    1. `kernelProducerValid`: every overlapping DRAM conflict `(a, b)` on `k < i` with `b.port = .kernel`
       has `a.isWrite = true` and a recorded dynamic producer `pre[i]!.extProducerTask? = some p` with `k ≤ p < i`.
    2. `neSrc1ReadOnly`: on any NE task `i`, every `.src1Dma` access is a read (`b.isWrite = false`) and
       `pre[i]!.hasSrc1Dma = true`.
    3. `src2OnlyOnPe`: every `.src2Dma` access belongs to a PE task (`pre[i]!.task.engine = .pe`). -/
structure SyncPreValid (pre : Array PreparedEmitTask) (_donations : Array BufferDonation) : Prop where
  kernelProducerValid :
    ∀ (i : Nat), i < pre.size →
    ∀ (k : Nat), k < i →
    ∀ (a : VerifiedDramAccess), a ∈ pre[k]!.dramAccesses.toList →
    ∀ (b : VerifiedDramAccess), b ∈ pre[i]!.dramAccesses.toList →
      a.resource = b.resource →
      (a.isWrite = true ∨ b.isWrite = true) →
      vIntervalsOverlap a.lo a.hi b.lo b.hi = true →
      b.port = .kernel →
      a.isWrite = true ∧ ∃ p, pre[i]!.extProducerTask? = some p ∧ k ≤ p ∧ p < i
  neSrc1ReadOnly :
    ∀ (i : Nat), i < pre.size →
      pre[i]!.task.engine = .ne →
      ∀ (b : VerifiedDramAccess), b ∈ pre[i]!.dramAccesses.toList →
        b.port = .src1Dma →
        b.isWrite = false ∧ pre[i]!.hasSrc1Dma = true
  src2OnlyOnPe :
    ∀ (i : Nat), i < pre.size →
      ∀ (b : VerifiedDramAccess), b ∈ pre[i]!.dramAccesses.toList →
        b.port = .src2Dma →
        pre[i]!.task.engine = .pe

/-- Canonical target `src1DepKind` for task `i` (used in the monotone progress measure):
    `1` for NE tasks, `0` otherwise. -/
@[expose] def taskWantDepKind (pre : Array PreparedEmitTask) (i : Nat) : Nat :=
  if pre[i]!.task.engine == .ne then 1 else 0

/-- Per-task `src1DepKind` / `src1DepDist` progress measure in `[0, 2]`:
    `0` when `src1DepKind ≠ wantDk`, `1` when `src1DepKind = wantDk ∧ src1DepDist ≠ 0`,
    and `2` when `src1DepKind = wantDk ∧ src1DepDist = 0`. -/
@[expose] def syncDepMeasure (wantDk : Nat) (s : TaskSyncInfo) : Nat :=
  if s.src1DepKind == wantDk then
    if s.src1DepDist == 0 then 2 else 1
  else 0

/-- Per-task combined progress measure in `[0, 6]` (4 wait bits + up to 2 dep-field points). -/
def syncTaskMeasure (pre : Array PreparedEmitTask) (i : Nat) (s : TaskSyncInfo) : Nat :=
  syncWaitMeasure s + syncDepMeasure (taskWantDepKind pre i) s

/-- Recursive prefix sum of `syncTaskMeasure` over `0 .. k - 1`. -/
def syncProgressMeasureAux (pre : Array PreparedEmitTask) (syncs : Array TaskSyncInfo) : Nat → Nat
  | 0 => 0
  | k + 1 => syncProgressMeasureAux pre syncs k + syncTaskMeasure pre k syncs[k]!

/-- Total monotone progress measure across all tasks `0 .. pre.size - 1`, bounded by `6 * pre.size`. -/
def syncProgressMeasure (pre : Array PreparedEmitTask) (syncs : Array TaskSyncInfo) : Nat :=
  syncProgressMeasureAux pre syncs pre.size

theorem syncDepMeasure_le_2 (wantDk : Nat) (s : TaskSyncInfo) : syncDepMeasure wantDk s ≤ 2 := by
  unfold syncDepMeasure
  cases (s.src1DepKind == wantDk)
  · exact Nat.zero_le _
  · cases (s.src1DepDist == 0)
    · exact Nat.le_succ 1
    · exact Nat.le_refl 2

theorem syncTaskMeasure_le_6 (pre : Array PreparedEmitTask) (i : Nat) (s : TaskSyncInfo) :
    syncTaskMeasure pre i s ≤ 6 :=
  Nat.add_le_add (syncWaitMeasure_le_4 s) (syncDepMeasure_le_2 (taskWantDepKind pre i) s)

/-- Every `syncs` array has total progress measure at most `6 * pre.size`. -/
theorem syncProgressMeasure_le_6n (pre : Array PreparedEmitTask) (syncs : Array TaskSyncInfo) :
    syncProgressMeasure pre syncs ≤ 6 * pre.size := by
  have hAux : ∀ k, syncProgressMeasureAux pre syncs k ≤ 6 * k := by
    intro k
    induction k with
    | zero => exact Nat.le_refl 0
    | succ m ih =>
      rw [syncProgressMeasureAux, Nat.mul_succ]
      exact Nat.add_le_add ih (syncTaskMeasure_le_6 pre m syncs[m]!)
  exact hAux pre.size

private theorem syncProgressMeasureAux_set!_eq
    (pre : Array PreparedEmitTask) (syncs : Array TaskSyncInfo)
    (idx : Nat) (s' : TaskSyncInfo) (hIdxSz : idx < syncs.size) :
    ∀ k,
      (idx < k →
        syncProgressMeasureAux pre (syncs.set! idx s') k + syncTaskMeasure pre idx syncs[idx]! =
        syncProgressMeasureAux pre syncs k + syncTaskMeasure pre idx s') ∧
      (k ≤ idx →
        syncProgressMeasureAux pre (syncs.set! idx s') k =
        syncProgressMeasureAux pre syncs k) := by
  intro k
  induction k with
  | zero => exact ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩
  | succ m ih =>
    simp only [syncProgressMeasureAux]
    constructor
    · intro hlt
      by_cases hEq : idx = m
      · subst hEq
        rw [ih.2 (Nat.le_refl _), Array.getElem!_set!_self syncs idx s' hIdxSz, Nat.add_right_comm]
      · rw [Array.getElem!_set!_ne syncs idx m s' hEq, Nat.add_right_comm,
            ih.1 (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) hEq), Nat.add_right_comm]
    · intro hle
      rw [ih.2 (Nat.le_of_succ_le hle),
          Array.getElem!_set!_ne syncs idx m s' (Nat.ne_of_gt (Nat.lt_of_succ_le hle))]

private theorem syncProgressMeasure_set!_eq
    (pre : Array PreparedEmitTask) (syncs : Array TaskSyncInfo)
    (idx : Nat) (s' : TaskSyncInfo) (hIdxPre : idx < pre.size) (hIdxSz : idx < syncs.size) :
    syncProgressMeasure pre (syncs.set! idx s') + syncTaskMeasure pre idx syncs[idx]! =
    syncProgressMeasure pre syncs + syncTaskMeasure pre idx s' :=
  (syncProgressMeasureAux_set!_eq pre syncs idx s' hIdxSz pre.size).1 hIdxPre

/-- Loop invariant maintained from Phase 2 through every `syncStep` iteration and cleanup
    in `computeSynchronization`. -/
structure SyncLoopInv (pre : Array PreparedEmitTask) (syncs : Array TaskSyncInfo) : Prop where
  sizeEq : syncs.size = pre.size
  hasSrc1 : ∀ i < pre.size, syncs[i]!.hasSrc1Dma = pre[i]!.hasSrc1Dma
  hasSrc2 : ∀ i < pre.size, syncs[i]!.hasSrc2Dma = pre[i]!.hasSrc2Dma
  noSrc2HandoffNe : ∀ i < pre.size, syncs[i]!.src2HandoffNe = false
  peScratchSeeded :
    ∀ i < pre.size, pre[i]!.task.engine = .pe →
    ∀ k < i,
    ∀ a ∈ pre[k]!.dramAccesses.toList,
    ∀ b ∈ pre[i]!.dramAccesses.toList,
      a.resource = .scratch → b.resource = .scratch →
      a.isWrite = true → b.isWrite = false →
      vIntervalsOverlap a.lo a.hi b.lo b.hi = true →
      (b.port = .src1Dma → syncs[i]!.src1DepKind = 1 ∨ syncs[i]!.src1DepKind = 2) ∧
      (b.port = .src2Dma → syncs[i]!.src2DepKind = 1 ∨ syncs[i]!.src2DepKind = 2)

/-- Monotone transition relation preserved by every `syncStep` sub-operation:
    preserves array size, DMA port flags, `src2HandoffNe`, `src2DepKind`, PE `src1DepKind`,
    monotonically grows all 4 wait bits, and monotonically grows NE `syncDepMeasure`. -/
structure SyncStepMono (pre : Array PreparedEmitTask) (s1 s2 : Array TaskSyncInfo) : Prop where
  sizeEq : s2.size = s1.size
  hasSrc1 : ∀ i < pre.size, s2[i]!.hasSrc1Dma = s1[i]!.hasSrc1Dma
  hasSrc2 : ∀ i < pre.size, s2[i]!.hasSrc2Dma = s1[i]!.hasSrc2Dma
  src2HandoffNe : ∀ i < pre.size, s2[i]!.src2HandoffNe = s1[i]!.src2HandoffNe
  src2DepKind : ∀ i < pre.size, s2[i]!.src2DepKind = s1[i]!.src2DepKind
  peSrc1DepKind : ∀ i < pre.size, pre[i]!.task.engine = .pe → s2[i]!.src1DepKind = s1[i]!.src1DepKind
  waitNe5 : ∀ i < pre.size, s1[i]!.src1WaitNe5 = true → s2[i]!.src1WaitNe5 = true
  waitPe22 : ∀ i < pre.size, s1[i]!.src1WaitPe22 = true → s2[i]!.src1WaitPe22 = true
  src2WaitNe5 : ∀ i < pre.size, s1[i]!.src2WaitNe5 = true → s2[i]!.src2WaitNe5 = true
  src2WaitPe22 : ∀ i < pre.size, s1[i]!.src2WaitPe22 = true → s2[i]!.src2WaitPe22 = true
  depMono : ∀ i < pre.size,
    syncDepMeasure (taskWantDepKind pre i) s1[i]! ≤ syncDepMeasure (taskWantDepKind pre i) s2[i]!

private theorem SyncStepMono.refl (pre : Array PreparedEmitTask) (s : Array TaskSyncInfo) :
    SyncStepMono pre s s :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
   fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ => Nat.le_refl _⟩

theorem SyncStepMono.trans {pre : Array PreparedEmitTask} {s1 s2 s3 : Array TaskSyncInfo}
    (h12 : SyncStepMono pre s1 s2) (h23 : SyncStepMono pre s2 s3) :
    SyncStepMono pre s1 s3 :=
  ⟨h23.sizeEq.trans h12.sizeEq,
   fun i hi => (h23.hasSrc1 i hi).trans (h12.hasSrc1 i hi),
   fun i hi => (h23.hasSrc2 i hi).trans (h12.hasSrc2 i hi),
   fun i hi => (h23.src2HandoffNe i hi).trans (h12.src2HandoffNe i hi),
   fun i hi => (h23.src2DepKind i hi).trans (h12.src2DepKind i hi),
   fun i hi hpe => (h23.peSrc1DepKind i hi hpe).trans (h12.peSrc1DepKind i hi hpe),
   fun i hi h => h23.waitNe5 i hi (h12.waitNe5 i hi h),
   fun i hi h => h23.waitPe22 i hi (h12.waitPe22 i hi h),
   fun i hi h => h23.src2WaitNe5 i hi (h12.src2WaitNe5 i hi h),
   fun i hi h => h23.src2WaitPe22 i hi (h12.src2WaitPe22 i hi h),
   fun i hi => Nat.le_trans (h12.depMono i hi) (h23.depMono i hi)⟩

private theorem SyncStepMono.preserves_inv {pre : Array PreparedEmitTask} {s1 s2 : Array TaskSyncInfo}
    (hMono : SyncStepMono pre s1 s2) (hInv : SyncLoopInv pre s1) : SyncLoopInv pre s2 :=
  ⟨hMono.sizeEq.trans hInv.sizeEq,
   fun i hi => (hMono.hasSrc1 i hi).trans (hInv.hasSrc1 i hi),
   fun i hi => (hMono.hasSrc2 i hi).trans (hInv.hasSrc2 i hi),
   fun i hi => (hMono.src2HandoffNe i hi).trans (hInv.noSrc2HandoffNe i hi),
   fun i hi hpe k hk a ha b hb hRa hRb hAW hBW hOv => by
     have h := hInv.peScratchSeeded i hi hpe k hk a ha b hb hRa hRb hAW hBW hOv
     rw [hMono.peSrc1DepKind i hi hpe, hMono.src2DepKind i hi]
     exact h⟩

/-- Structured result for a single `(syncs, changed)` monotone transition step. -/
@[expose] def MonoStepRes (pre : Array PreparedEmitTask)
    (s : Array TaskSyncInfo) (ch : Bool) (res : Array TaskSyncInfo × Bool) : Prop :=
  SyncLoopInv pre res.1 ∧
  SyncStepMono pre s res.1 ∧
  syncProgressMeasure pre s ≤ syncProgressMeasure pre res.1 ∧
  (ch = true → res.2 = true) ∧
  (ch = false → res.2 = true → syncProgressMeasure pre s + 1 ≤ syncProgressMeasure pre res.1) ∧
  (ch = false → res.2 = false → res.1 = s)

/-- Specification for a `(syncs, changed)` transition preserving `SyncLoopInv`, monotone in
    `SyncStepMono` and `syncProgressMeasure`, strictly increasing on `false → true`, and identity otherwise. -/
@[expose] def MonoStep (pre : Array PreparedEmitTask) (g : Array TaskSyncInfo × Bool → Array TaskSyncInfo × Bool) : Prop :=
  ∀ s ch, SyncLoopInv pre s → MonoStepRes pre s ch (g (s, ch))

theorem monoStepRes_refl {pre : Array PreparedEmitTask} {s : Array TaskSyncInfo} {ch : Bool}
    (hInv : SyncLoopInv pre s) : MonoStepRes pre s ch (s, ch) :=
  ⟨hInv, SyncStepMono.refl pre s, Nat.le_refl _, id, (fun hf ht => by rw [hf] at ht; cases ht), (fun _ _ => rfl)⟩

private theorem monoStep_id (pre : Array PreparedEmitTask) : MonoStep pre id :=
  fun _ _ hInv => monoStepRes_refl hInv

private theorem monoStep_if_id {pre : Array PreparedEmitTask} (c : Bool)
    {g : Array TaskSyncInfo × Bool → Array TaskSyncInfo × Bool} (h : c = true → MonoStep pre g) :
    MonoStep pre (fun st => if c = true then g st else st) := by
  cases c with | true => exact h rfl | false => exact monoStep_id pre

private theorem monoStep_ite {pre : Array PreparedEmitTask} (c : Bool)
    {g1 g2 : Array TaskSyncInfo × Bool → Array TaskSyncInfo × Bool}
    (h1 : c = true → MonoStep pre g1) (h2 : c = false → MonoStep pre g2) :
    MonoStep pre (fun st => if c = true then g1 st else g2 st) := by
  cases c with | true => exact h1 rfl | false => exact h2 rfl

/-- Specification for a `SyncStepState` transition preserving `SyncLoopInv`, monotone in
    `SyncStepMono` and `syncProgressMeasure`, strictly increasing on `false → true`, and
    leaving the entire `SyncStepState` (including `fps`/`hbTbl`/`hblTbl`) untouched when
    `changed` remains `false`. -/
@[expose] def MonoStepSt (pre : Array PreparedEmitTask) (g : SyncStepState → SyncStepState) : Prop :=
  ∀ st, SyncLoopInv pre st.syncs →
    MonoStepRes pre st.syncs st.changed ((g st).syncs, (g st).changed) ∧
    (st.changed = false → (g st).changed = false → g st = st)

theorem monoStepSt_id (pre : Array PreparedEmitTask) : MonoStepSt pre id :=
  fun _ hInv => ⟨monoStepRes_refl hInv, fun _ _ => rfl⟩

theorem monoStepSt_if_id {pre : Array PreparedEmitTask} (c : Bool)
    {g : SyncStepState → SyncStepState} (h : c = true → MonoStepSt pre g) :
    MonoStepSt pre (fun st => if c = true then g st else st) := by
  cases c with | true => exact h rfl | false => exact monoStepSt_id pre

theorem monoStepSt_ite {pre : Array PreparedEmitTask} (c : Bool)
    {g1 g2 : SyncStepState → SyncStepState}
    (h1 : c = true → MonoStepSt pre g1) (h2 : c = false → MonoStepSt pre g2) :
    MonoStepSt pre (fun st => if c = true then g1 st else g2 st) := by
  cases c with | true => exact h1 rfl | false => exact h2 rfl

theorem monoStepSt_ite_st {pre : Array PreparedEmitTask}
    (c : SyncStepState → Bool) {g1 g2 : SyncStepState → SyncStepState}
    (h1 : MonoStepSt pre g1) (h2 : MonoStepSt pre g2) :
    MonoStepSt pre (fun st => if c st = true then g1 st else g2 st) := fun st hInv => by
  cases h : c st with
  | true => simp only [h, ↓reduceIte]; exact h1 st hInv
  | false => simp only [h, Bool.false_eq_true, ↓reduceIte]; exact h2 st hInv

theorem monoStepSt_if_st_id {pre : Array PreparedEmitTask}
    (c : SyncStepState → Bool) {g : SyncStepState → SyncStepState}
    (h : MonoStepSt pre g) :
    MonoStepSt pre (fun st => if c st = true then g st else st) :=
  monoStepSt_ite_st c h (monoStepSt_id pre)

theorem syncMonoSt_comp {pre : Array PreparedEmitTask}
    {g1 g2 : SyncStepState → SyncStepState}
    (h1 : MonoStepSt pre g1) (h2 : MonoStepSt pre g2) : MonoStepSt pre (fun st => g2 (g1 st)) := by
  intro st hInv
  obtain ⟨r1, hEq1⟩ := h1 st hInv
  obtain ⟨r2, hEq2⟩ := h2 (g1 st) r1.1
  refine ⟨⟨r2.1, r1.2.1.trans r2.2.1, Nat.le_trans r1.2.2.1 r2.2.2.1,
    fun hT => r2.2.2.2.1 (r1.2.2.2.1 hT), ?_, ?_⟩, ?_⟩
  · intro hF hT2
    cases hC1 : (g1 st).changed with
    | true => exact Nat.le_trans (r1.2.2.2.2.1 hF hC1) r2.2.2.1
    | false => exact Nat.le_trans (Nat.add_le_add_right r1.2.2.1 1) (r2.2.2.2.2.1 hC1 hT2)
  · intro hF hF2
    cases hC1 : (g1 st).changed with
    | true => have hT := r2.2.2.2.1 hC1; rw [hF2] at hT; cases hT
    | false => exact (r2.2.2.2.2.2 hC1 hF2).trans (r1.2.2.2.2.2 hF hC1)
  · intro hF hF2
    cases hC1 : (g1 st).changed with
    | true => have hT := r2.2.2.2.1 hC1; rw [hF2] at hT; cases hT
    | false => exact (hEq2 hC1 hF2).trans (hEq1 hF hC1)

theorem monoStepSt_comp_false_imp {pre : Array PreparedEmitTask}
    {g1 g2 : SyncStepState → SyncStepState}
    (h1 : MonoStepSt pre g1) (h2 : MonoStepSt pre g2) {st : SyncStepState}
    (hInv : SyncLoopInv pre st.syncs) (hStF : st.changed = false)
    (hFalse : (g2 (g1 st)).changed = false) :
    (g1 st).changed = false ∧ (g2 st).changed = false := by
  obtain ⟨r1, hEq1⟩ := h1 st hInv
  obtain ⟨r2, _⟩ := h2 (g1 st) r1.1
  cases hC1 : (g1 st).changed with
  | true => have hT := r2.2.2.2.1 hC1; rw [hFalse] at hT; cases hT
  | false => rw [hEq1 hStF hC1] at hFalse; exact ⟨rfl, hFalse⟩

theorem foldl_syncMonoSt {α : Type} (pre : Array PreparedEmitTask)
    (g : α → SyncStepState → SyncStepState) (xs : List α)
    (hAll : ∀ x ∈ xs, MonoStepSt pre (g x)) :
    MonoStepSt pre (fun st => xs.foldl (fun s x => g x s) st) ∧
    (∀ st, SyncLoopInv pre st.syncs → st.changed = false →
      (xs.foldl (fun s x => g x s) st).changed = false →
      ∀ x ∈ xs, (g x st).changed = false) := by
  induction xs with
  | nil => exact ⟨monoStepSt_id pre, fun _ _ _ _ _ hx => by cases hx⟩
  | cons x rest ih =>
    have hx := hAll x List.mem_cons_self
    obtain ⟨ihMono, ihWit⟩ := ih fun y hy => hAll y (List.mem_cons_of_mem _ hy)
    refine ⟨syncMonoSt_comp hx ihMono, fun st hInv hStF hFalse y hy => ?_⟩
    obtain ⟨hC1, hC2⟩ := monoStepSt_comp_false_imp hx ihMono hInv hStF hFalse
    rcases List.mem_cons.mp hy with rfl | hrest
    · exact hC1
    · exact ihWit st hInv hStF hC2 y hrest

theorem foldl2_syncMonoSt {α₁ α₂ : Type} (pre : Array PreparedEmitTask)
    (xs : List α₁) (ys : List α₂)
    (g : α₁ → α₂ → SyncStepState → SyncStepState)
    (hAll : ∀ a ∈ xs, ∀ b ∈ ys, MonoStepSt pre (g a b)) :
    let gOuter := fun st => xs.foldl (fun s a => ys.foldl (fun s' b => g a b s') s) st
    MonoStepSt pre gOuter ∧
    (∀ st, SyncLoopInv pre st.syncs → st.changed = false → (gOuter st).changed = false →
      ∀ a ∈ xs, ∀ b ∈ ys, (g a b st).changed = false) := by
  have hIn := fun a ha => foldl_syncMonoSt pre (g a) ys (hAll a ha)
  have hOut := foldl_syncMonoSt pre (fun a st => ys.foldl (fun s' b => g a b s') st) xs (fun a ha => (hIn a ha).1)
  exact ⟨hOut.1, fun st hs hStF hF a ha b hb => (hIn a ha).2 st hs hStF (hOut.2 st hs hStF hF a ha) b hb⟩

private theorem syncMono_comp {pre : Array PreparedEmitTask}
    {g1 g2 : Array TaskSyncInfo × Bool → Array TaskSyncInfo × Bool}
    (h1 : MonoStep pre g1) (h2 : MonoStep pre g2) : MonoStep pre (fun st => g2 (g1 st)) := by
  intro s ch hInv
  have r1 := h1 s ch hInv
  rcases hG1 : g1 (s, ch) with ⟨s1, ch1⟩; rw [hG1] at r1
  have r2 := h2 s1 ch1 r1.1
  dsimp only; rw [hG1]
  refine ⟨r2.1, r1.2.1.trans r2.2.1, Nat.le_trans r1.2.2.1 r2.2.2.1,
    fun hT => r2.2.2.2.1 (r1.2.2.2.1 hT), ?_, ?_⟩
  · intro hF hT2
    cases ch1 with
    | true => exact Nat.le_trans (r1.2.2.2.2.1 hF rfl) r2.2.2.1
    | false => exact Nat.le_trans (Nat.add_le_add_right r1.2.2.1 1) (r2.2.2.2.2.1 rfl hT2)
  · intro hF hF2
    cases ch1 with
    | true => have hT := r2.2.2.2.1 rfl; rw [hF2] at hT; cases hT
    | false => exact (r2.2.2.2.2.2 rfl hF2).trans (r1.2.2.2.2.2 hF rfl)

private theorem monoStep_comp_false_imp {pre : Array PreparedEmitTask}
    {g1 g2 : Array TaskSyncInfo × Bool → Array TaskSyncInfo × Bool}
    (h1 : MonoStep pre g1) (h2 : MonoStep pre g2) {s : Array TaskSyncInfo} (hInv : SyncLoopInv pre s)
    (hFalse : (g2 (g1 (s, false))).2 = false) :
    (g1 (s, false)).2 = false ∧ (g2 (s, false)).2 = false := by
  have r1 := h1 s false hInv
  rcases hG1 : g1 (s, false) with ⟨s1, ch1⟩; rw [hG1] at r1 hFalse
  have r2 := h2 s1 ch1 r1.1
  cases ch1 with
  | true => have hT := r2.2.2.2.1 rfl; rw [hFalse] at hT; cases hT
  | false => cases r1.2.2.2.2.2 rfl rfl; exact ⟨rfl, hFalse⟩

private theorem foldl_syncMono {α : Type} (pre : Array PreparedEmitTask)
    (g : α → Array TaskSyncInfo × Bool → Array TaskSyncInfo × Bool) (xs : List α)
    (hAll : ∀ x ∈ xs, MonoStep pre (g x)) :
    MonoStep pre (fun st => xs.foldl (fun s x => g x s) st) ∧
    (∀ s, SyncLoopInv pre s → (xs.foldl (fun s x => g x s) (s, false)).2 = false →
      ∀ x ∈ xs, (g x (s, false)).2 = false) := by
  induction xs with
  | nil => exact ⟨monoStep_id pre, fun _ _ _ _ hx => by cases hx⟩
  | cons x rest ih =>
    have hx := hAll x List.mem_cons_self
    obtain ⟨ihMono, ihWit⟩ := ih fun y hy => hAll y (List.mem_cons_of_mem _ hy)
    refine ⟨syncMono_comp hx ihMono, fun s hInv hFalse y hy => ?_⟩
    obtain ⟨hC1, hC2⟩ := monoStep_comp_false_imp hx ihMono hInv hFalse
    rcases List.mem_cons.mp hy with rfl | hrest
    · exact hC1
    · exact ihWit s hInv hC2 y hrest

private theorem foldl2_syncMono {α₁ α₂ : Type} (pre : Array PreparedEmitTask)
    (xs : List α₁) (ys : List α₂)
    (g : α₁ → α₂ → Array TaskSyncInfo × Bool → Array TaskSyncInfo × Bool)
    (hAll : ∀ a ∈ xs, ∀ b ∈ ys, MonoStep pre (g a b)) :
    let gOuter := fun st => xs.foldl (fun s a => ys.foldl (fun s' b => g a b s') s) st
    MonoStep pre gOuter ∧
    (∀ s, SyncLoopInv pre s → (gOuter (s, false)).2 = false →
      ∀ a ∈ xs, ∀ b ∈ ys, (g a b (s, false)).2 = false) := by
  have hIn := fun a ha => foldl_syncMono pre (g a) ys (hAll a ha)
  have hOut := foldl_syncMono pre (fun a st => ys.foldl (fun s' b => g a b s') st) xs (fun a ha => (hIn a ha).1)
  exact ⟨hOut.1, fun s hs hF a ha b hb => (hIn a ha).2 s hs (hOut.2 s hs hF a ha) b hb⟩

-- ----------------------------------------------------------------------------
-- Atomic update specs for `syncStep`
-- ----------------------------------------------------------------------------

theorem array_set!_lift {α : Type} [Inhabited α] {s : Array α} {idx : Nat} {v : α}
    (hIdx : idx < s.size) {R : Nat → α → α → Prop}
    (hRefl : ∀ i x, R i x x) (hAt : R idx s[idx]! v) :
    ∀ i, R i s[i]! (s.set! idx v)[i]! := fun i => by
  by_cases hEq : i = idx
  · subst hEq; rw [Array.getElem!_set!_self s i v hIdx]; exact hAt
  · rw [Array.getElem!_set!_ne s idx i v (Ne.symm hEq)]; exact hRefl i s[i]!

theorem array_set!_eq {α γ : Type} [Inhabited α] {s : Array α} {idx : Nat} {v : α}
    (hIdx : idx < s.size) (f : α → γ) (hAt : f v = f s[idx]!) :
    ∀ i : Nat, f (s.set! idx v)[i]! = f s[i]! :=
  array_set!_lift hIdx (R := fun _ a b => f b = f a) (fun _ _ => rfl) hAt

theorem array_set!_imp {α : Type} [Inhabited α] {s : Array α} {idx : Nat} {v : α}
    (hIdx : idx < s.size) (f : α → Bool) (hAt : f s[idx]! = true → f v = true) :
    ∀ i : Nat, f s[i]! = true → f (s.set! idx v)[i]! = true :=
  array_set!_lift hIdx (R := fun _ a b => f a = true → f b = true) (fun _ _ h => h) hAt

private theorem syncStepMono_set! {pre : Array PreparedEmitTask} {s : Array TaskSyncInfo}
    {idx : Nat} {sNew : TaskSyncInfo} (hIdxSz : idx < s.size)
    (h1 : sNew.hasSrc1Dma = s[idx]!.hasSrc1Dma)
    (h2 : sNew.hasSrc2Dma = s[idx]!.hasSrc2Dma)
    (h3 : sNew.src2HandoffNe = s[idx]!.src2HandoffNe)
    (h4 : sNew.src2DepKind = s[idx]!.src2DepKind)
    (h5 : pre[idx]!.task.engine = .pe → sNew.src1DepKind = s[idx]!.src1DepKind)
    (h6 : s[idx]!.src1WaitNe5 = true → sNew.src1WaitNe5 = true)
    (h7 : s[idx]!.src1WaitPe22 = true → sNew.src1WaitPe22 = true)
    (h8 : s[idx]!.src2WaitNe5 = true → sNew.src2WaitNe5 = true)
    (h9 : s[idx]!.src2WaitPe22 = true → sNew.src2WaitPe22 = true)
    (h10 : syncDepMeasure (taskWantDepKind pre idx) s[idx]! ≤ syncDepMeasure (taskWantDepKind pre idx) sNew) :
    SyncStepMono pre s (s.set! idx sNew) :=
  ⟨Array.size_set! _ _ _,
   fun i _ => array_set!_eq hIdxSz TaskSyncInfo.hasSrc1Dma h1 i,
   fun i _ => array_set!_eq hIdxSz TaskSyncInfo.hasSrc2Dma h2 i,
   fun i _ => array_set!_eq hIdxSz TaskSyncInfo.src2HandoffNe h3 i,
   fun i _ => array_set!_eq hIdxSz TaskSyncInfo.src2DepKind h4 i,
   fun i _ => array_set!_lift hIdxSz (R := fun j a b => pre[j]!.task.engine = .pe → b.src1DepKind = a.src1DepKind) (fun _ _ _ => rfl) h5 i,
   fun i _ => array_set!_imp hIdxSz TaskSyncInfo.src1WaitNe5 h6 i,
   fun i _ => array_set!_imp hIdxSz TaskSyncInfo.src1WaitPe22 h7 i,
   fun i _ => array_set!_imp hIdxSz TaskSyncInfo.src2WaitNe5 h8 i,
   fun i _ => array_set!_imp hIdxSz TaskSyncInfo.src2WaitPe22 h9 i,
   fun i _ => array_set!_lift hIdxSz (R := fun j a b => syncDepMeasure (taskWantDepKind pre j) a ≤ syncDepMeasure (taskWantDepKind pre j) b) (fun _ _ => Nat.le_refl _) h10 i⟩

private theorem monoStep_set_true {pre : Array PreparedEmitTask} {s : Array TaskSyncInfo} {ch : Bool}
    {idx : Nat} {sNew : TaskSyncInfo} (hIdx : idx < pre.size) (hInv : SyncLoopInv pre s)
    (hMono : SyncStepMono pre s (s.set! idx sNew))
    (hInc : syncTaskMeasure pre idx s[idx]! + 1 ≤ syncTaskMeasure pre idx sNew) :
    MonoStepRes pre s ch (s.set! idx sNew, true) := by
  have hMeasEq := syncProgressMeasure_set!_eq pre s idx sNew hIdx (hInv.sizeEq ▸ hIdx)
  have hStepInc : syncProgressMeasure pre s + 1 ≤ syncProgressMeasure pre (s.set! idx sNew) := by
    refine Nat.le_of_add_le_add_right (b := syncTaskMeasure pre idx s[idx]!) ?_
    rw [Nat.add_assoc, Nat.add_comm 1 (syncTaskMeasure pre idx s[idx]!), hMeasEq]
    exact Nat.add_le_add_left hInc _
  exact ⟨hMono.preserves_inv hInv, hMono, Nat.le_of_succ_le hStepInc,
    fun _ => rfl, fun _ _ => hStepInc, fun _ hf => by cases hf⟩

@[expose] def srcWaitSetter : Bool → TaskSyncInfo → Engine → TaskSyncInfo × Bool
  | false => syncSetSrc1Wait
  | true => syncSetSrc2Wait

@[expose] def srcWait5Field : Bool → TaskSyncInfo → Bool
  | false => TaskSyncInfo.src1WaitNe5
  | true => TaskSyncInfo.src2WaitNe5

@[expose] def srcWait22Field : Bool → TaskSyncInfo → Bool
  | false => TaskSyncInfo.src1WaitPe22
  | true => TaskSyncInfo.src2WaitPe22

theorem setSrcWait_monoStep (isSrc2 : Bool) (pre : Array PreparedEmitTask) (idx : Nat)
    (hIdx : idx < pre.size) (eng : Engine) :
    MonoStep pre (fun st =>
      let p := srcWaitSetter isSrc2 st.1[idx]! eng
      if p.2 = true then (st.1.set! idx p.1, true) else st) := by
  intro s ch hInv
  have hIdxSz : idx < s.size := hInv.sizeEq ▸ hIdx
  have hSpec : let p := srcWaitSetter isSrc2 s[idx]! eng
      SyncWaitLe s[idx]! p.1 ∧ p.1.hasSrc2Dma = s[idx]!.hasSrc2Dma ∧
      p.1.src2HandoffNe = s[idx]!.src2HandoffNe ∧ p.1.src2DepKind = s[idx]!.src2DepKind ∧
      (p.2 = true → syncWaitMeasure p.1 = syncWaitMeasure s[idx]! + 1) := by
    cases isSrc2
    · obtain ⟨hLe, hInc, _⟩ := syncSetSrc1Wait_monotone_progress s[idx]! eng
      have hP : (syncSetSrc1Wait s[idx]! eng).1.hasSrc2Dma = s[idx]!.hasSrc2Dma ∧
          (syncSetSrc1Wait s[idx]! eng).1.src2HandoffNe = s[idx]!.src2HandoffNe ∧
          (syncSetSrc1Wait s[idx]! eng).1.src2DepKind = s[idx]!.src2DepKind := by
        cases eng <;> unfold syncSetSrc1Wait <;> dsimp only <;>
          first | (cases s[idx]!.src1WaitNe5 <;> exact ⟨rfl, rfl, rfl⟩) | (cases s[idx]!.src1WaitPe22 <;> exact ⟨rfl, rfl, rfl⟩)
      exact ⟨hLe, hP.1, hP.2.1, hP.2.2, hInc⟩
    · obtain ⟨hLe, hInc, _⟩ := syncSetSrc2Wait_monotone_progress s[idx]! eng
      have hP : (syncSetSrc2Wait s[idx]! eng).1.hasSrc2Dma = s[idx]!.hasSrc2Dma ∧
          (syncSetSrc2Wait s[idx]! eng).1.src2HandoffNe = s[idx]!.src2HandoffNe ∧
          (syncSetSrc2Wait s[idx]! eng).1.src2DepKind = s[idx]!.src2DepKind := by
        cases eng <;> unfold syncSetSrc2Wait <;> dsimp only <;>
          first | (cases s[idx]!.src2WaitNe5 <;> exact ⟨rfl, rfl, rfl⟩) | (cases s[idx]!.src2WaitPe22 <;> exact ⟨rfl, rfl, rfl⟩)
      exact ⟨hLe, hP.1, hP.2.1, hP.2.2, hInc⟩
  obtain ⟨hLe, hS2, hHo2, hDk2, hWInc⟩ := hSpec
  dsimp only
  cases hCh : (srcWaitSetter isSrc2 s[idx]! eng).2 with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact monoStepRes_refl hInv
  | true =>
    simp only [↓reduceIte]
    have hDepEq : syncDepMeasure (taskWantDepKind pre idx) (srcWaitSetter isSrc2 s[idx]! eng).1 =
        syncDepMeasure (taskWantDepKind pre idx) s[idx]! := by
      unfold syncDepMeasure; rw [← hLe.sameKind1, ← hLe.sameDist1]
    have hMono := syncStepMono_set! (pre := pre) (sNew := (srcWaitSetter isSrc2 s[idx]! eng).1) hIdxSz
      hLe.sameDma1.symm hS2 hHo2 hDk2 (fun _ => hLe.sameKind1.symm)
      hLe.waitNe5 hLe.waitPe22 hLe.src2WaitNe5 hLe.src2WaitPe22 (Nat.le_of_eq hDepEq.symm)
    have hInc : syncTaskMeasure pre idx s[idx]! + 1 ≤ syncTaskMeasure pre idx (srcWaitSetter isSrc2 s[idx]! eng).1 := by
      unfold syncTaskMeasure; rw [hDepEq, hWInc hCh, Nat.add_right_comm]; exact Nat.le_refl _
    exact monoStep_set_true hIdx hInv hMono hInc

theorem setNeDep_monoStep (pre : Array PreparedEmitTask) (i : Nat) (hi : i < pre.size)
    (hNe : pre[i]!.task.engine = .ne) (wantDk dist : Nat) (cond : TaskSyncInfo → Bool)
    (hIncDep : ∀ s : TaskSyncInfo, cond s = true →
      syncDepMeasure (taskWantDepKind pre i) s + 1 ≤
      syncDepMeasure (taskWantDepKind pre i) { s with src1DepKind := wantDk, src1DepDist := dist }) :
    MonoStep pre (fun st =>
        if cond st.1[i]! = true then
          (st.1.set! i { st.1[i]! with src1DepKind := wantDk, src1DepDist := dist }, true)
        else st) := by
  intro s ch hInv
  dsimp only
  cases hCond : cond s[i]! with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact monoStepRes_refl hInv
  | true =>
    simp only [↓reduceIte]
    have hD := hIncDep s[i]! hCond
    have hMono := syncStepMono_set! (pre := pre)
      (sNew := { s[i]! with src1DepKind := wantDk, src1DepDist := dist }) (hInv.sizeEq ▸ hi)
      rfl rfl rfl rfl (fun hpe => by rw [hNe] at hpe; cases hpe) id id id id (Nat.le_of_succ_le hD)
    exact monoStep_set_true hi hInv hMono
      (by unfold syncTaskMeasure; rw [Nat.add_assoc]; exact Nat.add_le_add_left hD _)

-- ----------------------------------------------------------------------------
-- `cascadePeChain` and unified `applyWaitAndCascade` monotonicity & progress
-- ----------------------------------------------------------------------------

/-- Standalone form of the local `cascadePeChain` loop inside `syncStep`. -/
@[expose] def cascadePeChainLoop
    (hbEq : Nat → Nat → Bool) (latestPeArr : Array (Option Nat))
    (k : Nat) (s0 : Array TaskSyncInfo) (ch0 : Bool) (cur0 : Option Nat) (steps : List Nat) :
    Array TaskSyncInfo × Bool × Option Nat :=
  forIn (m := Id) steps (s0, ch0, cur0) fun _ st =>
    match st.2.2 with
    | some cur =>
      if k < cur && !hbEq k cur then
        if (syncSetSrc1Wait st.1[cur]! .pe).2 then
          pure (ForInStep.yield (st.1.set! cur (syncSetSrc1Wait st.1[cur]! .pe).1, true, latestPeArr[cur]!))
        else
          pure (ForInStep.yield (st.1, st.2.1, latestPeArr[cur]!))
      else
        pure (ForInStep.done st)
    | none => pure (ForInStep.done st)

/-- Unified wait-bit + PE cascade transition used at every leaf of `syncStep`. -/
@[expose] def applyWaitAndCascade
    (pre : Array PreparedEmitTask) (hbTbl : Array (Array Bool))
    (latestPeArr : Array (Option Nat))
    (setter : TaskSyncInfo → Engine → TaskSyncInfo × Bool)
    (k target : Nat) (eng : Engine) (st : Array TaskSyncInfo × Bool) :
    Array TaskSyncInfo × Bool :=
  let p1 := setter st.1[target]! eng
  let st1 := if p1.2 then (st.1.set! target p1.1, true) else st
  if eng == .pe then
    let cRes := cascadePeChainLoop (fun a b => a == b || reachB hbTbl a b)
      latestPeArr k st1.1 false latestPeArr[target]! (List.range' 0 pre.size 1)
    if cRes.2.1 then (cRes.1, true) else st1
  else st1

private theorem cascadePeChainLoop_mono
    (pre : Array PreparedEmitTask) (fps : Array VerifiedTaskFootprint)
    (hbEq : Nat → Nat → Bool) (latestPeArr : Array (Option Nat))
    (hLat : ∀ t < pre.size, latestPeArr[t]! = vLatestEngBefore fps .pe t)
    (k : Nat) (steps : List Nat) :
    ∀ (s0 : Array TaskSyncInfo) (ch0 : Bool) (cur0 : Option Nat),
      SyncLoopInv pre s0 →
      (∀ cur, cur0 = some cur → cur < pre.size) →
      let res := cascadePeChainLoop hbEq latestPeArr k s0 ch0 cur0 steps
      MonoStepRes pre s0 ch0 (res.1, res.2.1) := by
  induction steps with
  | nil =>
    intro s0 ch0 cur0 hInv _
    dsimp only [cascadePeChainLoop]; rw [List.forIn_nil]
    exact monoStepRes_refl hInv
  | cons _ rest ih =>
    intro s0 ch0 cur0 hInv hCurLt
    dsimp only [cascadePeChainLoop]; rw [List.forIn_cons]
    cases cur0 with
    | none => exact monoStepRes_refl hInv
    | some cur =>
      have hcurSz : cur < pre.size := hCurLt cur rfl
      cases hCond : (decide (k < cur) && !hbEq k cur) with
      | false =>
        simp only [hCond, Bool.false_eq_true, ↓reduceIte]
        exact monoStepRes_refl hInv
      | true =>
        simp only [hCond, ↓reduceIte]
        have hStep := setSrcWait_monoStep false pre cur hcurSz .pe s0 ch0 hInv
        dsimp only [srcWaitSetter] at hStep
        have hNextCur : ∀ c, latestPeArr[cur]! = some c → c < pre.size := fun c hc => by
          rw [hLat cur hcurSz] at hc
          exact Nat.lt_trans (vLatestEngBefore_spec fps .pe cur c hc).1 hcurSz
        cases hC : (syncSetSrc1Wait s0[cur]! .pe).2 with
        | true =>
          simp only [hC, ↓reduceIte] at hStep ⊢
          dsimp only [bind, pure]
          have h2 := ih (s0.set! cur (syncSetSrc1Wait s0[cur]! .pe).1) true latestPeArr[cur]! hStep.1 hNextCur
          have hT2 := h2.2.2.2.1 rfl
          dsimp only [cascadePeChainLoop, bind, pure] at hT2
          exact ⟨h2.1, hStep.2.1.trans h2.2.1, Nat.le_trans hStep.2.2.1 h2.2.2.1,
            fun _ => hT2, fun hF _ => Nat.le_trans (hStep.2.2.2.2.1 hF rfl) h2.2.2.1,
            fun _ hF2 => by dsimp only at hF2; rw [hF2] at hT2; cases hT2⟩
        | false =>
          simp only [hC, Bool.false_eq_true, ↓reduceIte] at hStep ⊢
          dsimp only [bind, pure]
          exact ih s0 ch0 latestPeArr[cur]! hInv hNextCur

private theorem reachB_of_hbEq_hb (fps : Array VerifiedTaskFootprint) {k p t : Nat}
    (hpSz : p < fps.size) (htSz : t < fps.size)
    (hKp : (k == p || reachB (buildHBReachTables fps).1 k p) = true) (hPt : HB fps p t) :
    reachB (buildHBReachTables fps).1 k t = true :=
  (Vane.Proofs.buildHBReachTables_hb_iff fps k t htSz).mpr <|
    ((Bool.or_eq_true _ _).mp hKp).elim
      (fun hEq => beq_iff_eq.mp hEq ▸ hPt)
      (fun hR => Relation.TransGen.trans ((Vane.Proofs.buildHBReachTables_hb_iff fps k p hpSz).mp hR) hPt)

private theorem cascadePeChainLoop_progress
    (pre : Array PreparedEmitTask) (initSyncs : Array TaskSyncInfo)
    (hInv : SyncLoopInv pre initSyncs)
    (k : Nat) (hkLt : k < pre.size) (hkPe : pre[k]!.task.engine = .pe) :
    let fps := buildSyncFootprints pre initSyncs
    let hbTbl := (buildHBReachTables fps).1
    let latestPeArr := (vLatestEngArrays fps).2
    let hbEq := fun a b => a == b || reachB hbTbl a b
    ∀ (m start cur : Nat),
      k < cur → cur < pre.size → cur ≤ m → hbEq k cur = false →
      (cascadePeChainLoop hbEq latestPeArr k initSyncs false (some cur)
        (List.range' start m 1)).2.1 = true := by
  intro fps hbTbl latestPeArr hbEq m
  have hFpsSz : fps.size = pre.size := buildSyncFootprints_size pre initSyncs
  have hLat := (vLatestEngArrays_spec_local fps).2.2.2
  have hkFpsPe : fps[k]!.engine = .pe := by rw [buildSyncFootprints_getElem! pre initSyncs k hkLt]; exact hkPe
  induction m with
  | zero => intro _ cur hkc _ hcm _; exact absurd (Nat.lt_of_le_of_lt (Nat.zero_le _) hkc) (Nat.not_lt.mpr hcm)
  | succ m' ih =>
    intro start cur hkc hcurLt hcm hNotHb
    dsimp only [cascadePeChainLoop]
    rw [List.range'_succ, List.forIn_cons]
    have hGuard : (decide (k < cur) && !hbEq k cur) = true := by rw [decide_eq_true hkc, hNotHb]; rfl
    simp only [hGuard, ↓reduceIte]
    cases hW : initSyncs[cur]!.src1WaitPe22 with
    | false =>
      have hSet : syncSetSrc1Wait initSyncs[cur]! .pe =
          ({ initSyncs[cur]! with src1WaitPe22 := true, src1HandoffPe := false }, true) := by
        unfold syncSetSrc1Wait; rw [hW]; rfl
      simp only [hSet, ↓reduceIte]
      have hStep := setSrcWait_monoStep false pre cur hcurLt .pe initSyncs false hInv
      dsimp only [srcWaitSetter] at hStep
      simp only [hSet, ↓reduceIte] at hStep
      exact (cascadePeChainLoop_mono pre fps hbEq latestPeArr (fun t ht => hLat t (hFpsSz ▸ ht)) k
        (List.range' (start + 1) m' 1) _ true latestPeArr[cur]! hStep.1
        (fun c hc => by rw [hLat cur (hFpsSz ▸ hcurLt)] at hc; exact Nat.lt_trans (vLatestEngBefore_spec fps .pe cur c hc).1 hcurLt)).2.2.2.1 rfl
    | true =>
      have hSet : syncSetSrc1Wait initSyncs[cur]! .pe = (initSyncs[cur]!, false) := by
        unfold syncSetSrc1Wait; rw [hW]; rfl
      simp only [hSet, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨p, hpEq, hkp, hpCur, hpSz, _⟩ :=
        vLatestEngBefore_ge_of_mem fps .pe cur k hkc (hFpsSz ▸ hkLt) hkFpsPe
      rw [show latestPeArr[cur]! = some p by rw [hLat cur (hFpsSz ▸ hcurLt), hpEq]]
      have hHbStep : HB fps p cur := waitPe22_implies_hb_latest_pe fps p cur (hFpsSz ▸ hcurLt) hpEq
        (by rw [buildSyncFootprints_getElem! pre initSyncs cur hcurLt]; exact hW)
      have hNotHbP : hbEq k p = false := by
        cases hP : hbEq k p with
        | false => rfl
        | true =>
          have hR : reachB hbTbl k cur = true := reachB_of_hbEq_hb fps hpSz (hFpsSz ▸ hcurLt) hP hHbStep
          have hT : hbEq k cur = true := by dsimp only [hbEq]; rw [hR, Bool.or_true]
          rw [hT] at hNotHb; cases hNotHb
      have hkLtP : k < p := by
        by_cases hEq : k = p
        · subst hEq; dsimp only [hbEq] at hNotHbP; rw [beq_self_eq_true, Bool.true_or] at hNotHbP; cases hNotHbP
        · exact Nat.lt_of_le_of_ne hkp hEq
      exact ih (start + 1) p hkLtP (hFpsSz ▸ hpSz) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hpCur hcm)) hNotHbP

private theorem cascade_monoStep
    (pre : Array PreparedEmitTask) (fps : Array VerifiedTaskFootprint)
    (hbEq : Nat → Nat → Bool) (latestPeArr : Array (Option Nat))
    (hLat : ∀ t < pre.size, latestPeArr[t]! = vLatestEngBefore fps .pe t)
    (k target : Nat) (htarget : target < pre.size) :
    MonoStep pre (fun st =>
        let cRes := cascadePeChainLoop hbEq latestPeArr k st.1 false latestPeArr[target]!
          (List.range' 0 pre.size 1)
        if cRes.2.1 = true then (cRes.1, true) else st) := by
  intro s ch hInv
  dsimp only
  have hInitCur : ∀ c, latestPeArr[target]! = some c → c < pre.size := fun c hc => by
    rw [hLat target htarget] at hc
    exact Nat.lt_trans (vLatestEngBefore_spec fps .pe target c hc).1 htarget
  have hC :=
    cascadePeChainLoop_mono pre fps hbEq latestPeArr hLat k
      (List.range' 0 pre.size 1) s false latestPeArr[target]! hInv hInitCur
  cases hB : (cascadePeChainLoop hbEq latestPeArr k s false latestPeArr[target]!
      (List.range' 0 pre.size 1)).2.1 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact monoStepRes_refl hInv
  | true =>
    simp only [↓reduceIte]
    exact ⟨hC.1, hC.2.1, hC.2.2.1, (fun _ => rfl), (fun _ _ => hC.2.2.2.2.1 rfl hB),
      (fun _ hf => by cases hf)⟩

theorem applyWaitAndCascade_snd_true
    (pre : Array PreparedEmitTask) (hbTbl : Array (Array Bool))
    (latestPeArr : Array (Option Nat))
    (setter : TaskSyncInfo → Engine → TaskSyncInfo × Bool)
    (k target : Nat) (eng : Engine) (s : Array TaskSyncInfo) :
    (applyWaitAndCascade pre hbTbl latestPeArr setter k target eng (s, true)).2 = true := by
  unfold applyWaitAndCascade; dsimp only
  cases (setter s[target]! eng).2 <;> cases (eng == .pe) <;>
    simp only [Bool.false_eq_true, ↓reduceIte]
  · cases (cascadePeChainLoop (fun a b => a == b || reachB hbTbl a b) latestPeArr k s false latestPeArr[target]! (List.range' 0 pre.size 1)).2.1 <;> rfl
  · cases (cascadePeChainLoop (fun a b => a == b || reachB hbTbl a b) latestPeArr k (s.set! target (setter s[target]! eng).1) false latestPeArr[target]! (List.range' 0 pre.size 1)).2.1 <;> rfl

theorem applyWaitAndCascade_monoStep
    (pre : Array PreparedEmitTask) (fps : Array VerifiedTaskFootprint)
    (hbTbl : Array (Array Bool)) (latestPeArr : Array (Option Nat))
    (hLat : ∀ t < pre.size, latestPeArr[t]! = vLatestEngBefore fps .pe t)
    (setter : TaskSyncInfo → Engine → TaskSyncInfo × Bool)
    (k target : Nat) (htarget : target < pre.size) (eng : Engine)
    (hSet : MonoStep pre
      (fun st => let p := setter st.1[target]! eng; if p.2 = true then (st.1.set! target p.1, true) else st)) :
    MonoStep pre (applyWaitAndCascade pre hbTbl latestPeArr setter k target eng) := by
  unfold applyWaitAndCascade
  cases eng with
  | ne => exact hSet
  | pe =>
    exact syncMono_comp hSet
      (cascade_monoStep pre fps (fun a b => a == b || reachB hbTbl a b) latestPeArr hLat k target htarget)

private theorem applyWaitAndCascade_progress
    (pre : Array PreparedEmitTask) (initSyncs : Array TaskSyncInfo)
    (hInv : SyncLoopInv pre initSyncs)
    (setter : TaskSyncInfo → Engine → TaskSyncInfo × Bool)
    (k target : Nat) (hkt : k < target) (htLt : target < pre.size) :
    let fps := buildSyncFootprints pre initSyncs
    let hbTbl := (buildHBReachTables fps).1
    let latestPeArr := (vLatestEngArrays fps).2
    let hbEq := fun a b => a == b || reachB hbTbl a b
    (fps[k]!.engine = .ne → (setter initSyncs[target]! .ne).2 = true) →
    (fps[k]!.engine = .pe → (setter initSyncs[target]! .pe).2 = false →
      ∀ p, vLatestEngBefore fps .pe target = some p → k ≤ p → p < target → p < fps.size →
        hbEq k p = false) →
    (applyWaitAndCascade pre hbTbl latestPeArr setter k target fps[k]!.engine (initSyncs, false)).2 = true := by
  intro fps hbTbl latestPeArr hbEq hNeTrue hPeNotHb
  have hFpsSz : fps.size = pre.size := buildSyncFootprints_size pre initSyncs
  have hkLt : k < pre.size := Nat.lt_trans hkt htLt
  have hLat := (vLatestEngArrays_spec_local fps).2.2.2
  unfold applyWaitAndCascade
  dsimp only
  cases hEng : fps[k]!.engine with
  | ne =>
    simp only [show (Engine.ne == Engine.pe) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      hNeTrue hEng]
  | pe =>
    have hkPrePe : pre[k]!.task.engine = .pe := by
      rw [buildSyncFootprints_getElem! pre initSyncs k hkLt] at hEng; exact hEng
    simp only [show (Engine.pe == Engine.pe) = true from rfl, ↓reduceIte]
    cases hP1 : (setter initSyncs[target]! .pe).2 with
    | true =>
      simp only [↓reduceIte]
      cases (cascadePeChainLoop hbEq latestPeArr k (initSyncs.set! target (setter initSyncs[target]! .pe).1) false latestPeArr[target]! (List.range' 0 pre.size 1)).2.1 <;> rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨p, hpEq, hkp, hpT, hpSz, _⟩ :=
        vLatestEngBefore_ge_of_mem fps .pe target k hkt (hFpsSz ▸ hkLt) hEng
      have hNotHbP := hPeNotHb hEng hP1 p hpEq hkp hpT hpSz
      have hkLtP : k < p := by
        by_cases hEq : k = p
        · subst hEq; dsimp only [hbEq] at hNotHbP; rw [beq_self_eq_true, Bool.true_or] at hNotHbP; cases hNotHbP
        · exact Nat.lt_of_le_of_ne hkp hEq
      rw [show latestPeArr[target]! = some p by rw [hLat target (hFpsSz ▸ htLt), hpEq]]
      have hProg := cascadePeChainLoop_progress pre initSyncs hInv k hkLt hkPrePe
        pre.size 0 p hkLtP (hFpsSz ▸ hpSz) (Nat.le_of_lt (hFpsSz ▸ hpSz)) hNotHbP
      rw [hProg]; rfl

theorem src1Wait_or_cascade_progress
    (pre : Array PreparedEmitTask) (initSyncs : Array TaskSyncInfo)
    (hInv : SyncLoopInv pre initSyncs)
    (k target : Nat) (hkt : k < target) (htLt : target < pre.size) :
    let fps := buildSyncFootprints pre initSyncs
    reachB (buildHBReachTables fps).1 k target = false →
    (applyWaitAndCascade pre (buildHBReachTables fps).1 (vLatestEngArrays fps).2 syncSetSrc1Wait k target fps[k]!.engine (initSyncs, false)).2 = true := by
  intro fps hNotReach
  have hFpsSz : fps.size = pre.size := buildSyncFootprints_size pre initSyncs
  refine applyWaitAndCascade_progress pre initSyncs hInv syncSetSrc1Wait k target hkt htLt ?_ ?_
  · intro hEng
    cases hW5 : initSyncs[target]!.src1WaitNe5 with
    | false => unfold syncSetSrc1Wait; rw [hW5]; rfl
    | true =>
      have hR := (Vane.Proofs.buildHBReachTables_hb_iff fps k target (hFpsSz ▸ htLt)).mpr
        (waitNe5_implies_hb_all_prior_ne fps k target hkt (hFpsSz ▸ htLt) hEng
          (by rw [buildSyncFootprints_getElem! pre initSyncs target htLt]; exact hW5))
      rw [hR] at hNotReach; cases hNotReach
  · intro _ hP1 p hpEq _ _ hpSz
    have hW22 : initSyncs[target]!.src1WaitPe22 = true := by
      cases hW : initSyncs[target]!.src1WaitPe22 with
      | true => rfl
      | false => unfold syncSetSrc1Wait at hP1; rw [hW] at hP1; cases hP1
    have hHbStep := waitPe22_implies_hb_latest_pe fps p target (hFpsSz ▸ htLt) hpEq
      (by rw [buildSyncFootprints_getElem! pre initSyncs target htLt]; exact hW22)
    cases hP : (k == p || reachB (buildHBReachTables fps).1 k p) with
    | false => exact hP
    | true => rw [reachB_of_hbEq_hb fps hpSz (hFpsSz ▸ htLt) hP hHbStep] at hNotReach; cases hNotReach

theorem vSrcWait_or_cascade_progress (isSrc2 : Bool)
    (pre : Array PreparedEmitTask) (initSyncs : Array TaskSyncInfo)
    (hInv : SyncLoopInv pre initSyncs) (k i : Nat) (hki : k < i) (hiLt : i < pre.size) :
    let fps := buildSyncFootprints pre initSyncs
    let hbTbl := (buildHBReachTables fps).1
    let latestPeArr := (vLatestEngArrays fps).2
    let hbEq := fun a b => a == b || reachB hbTbl a b
    (srcWait5Field isSrc2 fps[i]!.sync &&
      (fps[k]!.engine == .ne || anyLt (fun j => fps[j]!.engine == .ne && hbEq k j) i)) = false →
    (srcWait22Field isSrc2 fps[i]!.sync && match latestPeArr[i]! with | some lp => hbEq k lp | none => false) = false →
    (applyWaitAndCascade pre hbTbl latestPeArr (srcWaitSetter isSrc2) k i fps[k]!.engine (initSyncs, false)).2 = true := by
  intro fps hbTbl latestPeArr hbEq hNoW5 hNoW22
  have hFpsSz : fps.size = pre.size := buildSyncFootprints_size pre initSyncs
  have hiSync : fps[i]!.sync = initSyncs[i]! := by rw [buildSyncFootprints_getElem! pre initSyncs i hiLt]
  refine applyWaitAndCascade_progress pre initSyncs hInv (srcWaitSetter isSrc2) k i hki hiLt ?_ ?_
  · intro hEng
    cases isSrc2 <;> dsimp only [srcWaitSetter, srcWait5Field] at hNoW5 ⊢
    · cases hW5 : initSyncs[i]!.src1WaitNe5 with
      | false => unfold syncSetSrc1Wait; rw [hW5]; rfl
      | true => rw [hiSync, hW5, hEng, engine_beq_self] at hNoW5; cases hNoW5
    · cases hW5 : initSyncs[i]!.src2WaitNe5 with
      | false => unfold syncSetSrc2Wait; rw [hW5]; rfl
      | true => rw [hiSync, hW5, hEng, engine_beq_self] at hNoW5; cases hNoW5
  · intro _ hP1 p hpEq _ _ _
    have hLatI : latestPeArr[i]! = some p := by
      rw [(vLatestEngArrays_spec_local fps).2.2.2 i (hFpsSz ▸ hiLt), hpEq]
    have hW22 : srcWait22Field isSrc2 initSyncs[i]! = true := by
      cases isSrc2 <;> dsimp only [srcWaitSetter, srcWait22Field] at hP1 ⊢
      · cases hw : initSyncs[i]!.src1WaitPe22 with
        | true => rfl | false => unfold syncSetSrc1Wait at hP1; rw [hw] at hP1; cases hP1
      · cases hw : initSyncs[i]!.src2WaitPe22 with
        | true => rfl | false => unfold syncSetSrc2Wait at hP1; rw [hw] at hP1; cases hP1
    rw [hiSync, hW22, hLatI] at hNoW22
    simpa only [Bool.true_and] using hNoW22

end Vane.Proofs.Sync
