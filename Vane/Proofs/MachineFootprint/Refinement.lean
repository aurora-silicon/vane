module

public import Vane.Proofs.MachineFootprint.Common
public import Vane.Proofs.MachineFootprint.VerifyCommon
import all Vane.Verify
import Vane.Proofs.ConcurrentSync.Core
import Vane.Proofs.MachineFootprint.Concurrency
import Vane.Proofs.MachineFootprint.StepEquiv
import Vane.Proofs.MachineFootprint.VerifyNeAct
import Vane.Proofs.MachineFootprint.VerifyNeChannelReduce
import Vane.Proofs.MachineFootprint.VerifyNeConv
import Vane.Proofs.MachineFootprint.VerifyNeMatmul
import Vane.Proofs.MachineFootprint.VerifyNePool
import Vane.Proofs.MachineFootprint.VerifyNeView
import Vane.Proofs.MachineFootprint.VerifyPe
import Vane.Proofs.MachineFootprint.VerifyPePool
import Vane.Proofs.MachineFootprint.VerifyPeReduce

public section

/-!
# Machine ↔ Verify Footprint Soundness & Concrete Concurrent Refinement

Bridges `Vane.Spec.Machine.runProgram` (actual fp16 HWX semantics),
`Vane.Verify.verifyHwxTasksWithFootprints` (decoded `VerifiedTaskFootprint` L2/DRAM ranges),
and `Vane.Spec.ConcurrentMachine` (unbounded-`N` 4-micro-op concurrent hardware execution):

1. `evalMicroTrace_seqTrace_eq_runProgram`: sequential refinement proving that
   `Machine.runProgram` factors into static `decodeProgramOps` followed by evaluating
   `seqTrace tasks.size` under `machineMicroStep`.
2. `decodeTaskOp_footprint_sound`: per-task footprint containment (`TaskOpWithinFootprint`)
   for all 6 task kinds handled by `Machine.stepTask` (`.peOp`, `.neAct`, `.neView`, `.neConv`, `.pePool`, `.nePool`).
3. `machineMicroStep_footprintRespecting`: concrete `FootprintRespecting fps (machineMicroStep ops)`
   instance over all `MicroProgState`s.
4. `runProgramConcurrent_eq_runProgram : S_machine_footprint_concurrent`,
   `e2e_core_to_hwx_machine_concurrent_sound : S_e2e_core_to_hwx_machine_concurrent`, and
   `s_e2e_core_to_hwx_machine_concurrent_unfolded`.
-/

namespace Vane.Proofs

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Verify
open Vane.IR
open Vane.Ane
open Vane.Backend.LayoutSelect
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Proofs

/-- Per-task verification predicate matching the `classifyTask` dispatch in
    `verifyHwxTasksWithFootprints`. -/
private def TaskVerifiedBy (n : Nat) (info : HwxInfo) (kBytes? : Option ByteArray)
    (task : DecodedTask) (fp : VerifiedTaskFootprint) : Prop :=
  ∃ hpNe hpPe,
    match classifyTask task with
    | .neConv => verifyConvTaskMulti n hpNe hpPe info task kBytes? = .ok fp
    | .neAct => verifyNeActTaskMulti n hpNe hpPe info task kBytes? = .ok fp
    | .neView => verifyNeViewTaskMulti n hpNe hpPe info task = .ok fp
    | .neMatmul => verifyNeMatmulTaskMulti n hpNe hpPe info task = .ok fp
    | .peOp => verifyPeTaskMulti n hpNe hpPe info task = .ok fp
    | .pePool => verifyPePoolTaskMulti n hpNe hpPe info task = .ok fp
    | .nePool => verifyNePoolTaskMulti n hpNe hpPe info task = .ok fp
    | .peReduce => verifyPeReduceTaskMulti n hpNe hpPe info task = .ok fp
    | .neChannelReduce => verifyNeChannelReduceTaskMulti n hpNe hpPe info task = .ok fp
    | _ => True

private theorem ex_ite_unit_jp {α : Type} {c : Bool} {m : Except String Unit}
    {jp : Unit → Except String α} {r : α}
    (h : (if c = true then (m >>= jp) else jp ()) = .ok r) : jp () = .ok r := by
  cases c with
  | false => exact h
  | true => exact (ex_bind_mf h).elim fun _ h' => h'.2

private theorem ex_bind_skip2 {α1 α2 β : Type} {m1 : Except String α1}
    {m2 : α1 → Except String α2} {k : α1 → α2 → Except String β} {r : β} {P : Prop}
    (h : (m1 >>= fun x1 => m2 x1 >>= fun x2 => k x1 x2) = .ok r)
    (hk : ∀ x1 x2, k x1 x2 = .ok r → P) : P :=
  (ex_bind_mf h).elim fun x1 h1 => (ex_bind_mf h1.2).elim fun x2 h2 => hk x1 x2 h2.2

private theorem ex_bind_skip3 {α1 α2 α3 β : Type} {m1 : Except String α1}
    {m2 : α1 → Except String α2} {m3 : α1 → α2 → Except String α3}
    {k : α1 → α2 → α3 → Except String β} {r : β} {P : Prop}
    (h : (m1 >>= fun x1 => m2 x1 >>= fun x2 => m3 x1 x2 >>= fun x3 => k x1 x2 x3) = .ok r)
    (hk : ∀ x1 x2 x3, k x1 x2 x3 = .ok r → P) : P :=
  ex_bind_skip2 h fun x1 x2 h2 => (ex_bind_mf h2).elim fun x3 h3 => hk x1 x2 x3 h3.2

/-- Per-task footprint containment: any task statically decoded by `decodeTaskOp` and verified
    by `verifyHwxTasksWithFootprints` has every L2/DRAM access covered by its `VerifiedTaskFootprint`. -/
private theorem decodeTaskOp_footprint_sound
    {hwx : ByteArray} {info : HwxInfo} {kBytes? : Option ByteArray}
    {totalTasks t : Nat} {task : DecodedTask} {op : DecodedTaskOp} {fp : VerifiedTaskFootprint}
    (hDec : decodeTaskOp hwx info totalTasks t task = .ok op)
    (hVer : TaskVerifiedBy totalTasks info kBytes? task fp) :
    TaskOpWithinFootprint info (mySurfRes info) t op fp := by
  unfold decodeTaskOp at hDec
  have hDec := (ex_ite_err hDec).2
  rcases hVer with ⟨hpNe, hpPe, hVer⟩
  cases hc : classifyTask task with
  | peOp => rw [hc] at hDec hVer; exact verifyPeTaskMulti_footprint hVer hDec
  | neView => rw [hc] at hDec hVer; exact verifyNeViewTaskMulti_footprint hVer hDec
  | neConv => rw [hc] at hDec hVer; exact verifyConvTaskMulti_footprint hVer hDec
  | pePool => rw [hc] at hDec hVer; exact verifyPePoolTaskMulti_footprint hVer hDec
  | nePool => rw [hc] at hDec hVer; exact verifyNePoolTaskMulti_footprint hVer hDec
  | peReduce => rw [hc] at hDec hVer; exact verifyPeReduceTaskMulti_footprint hVer hDec
  | neChannelReduce => rw [hc] at hDec hVer; exact verifyNeChannelReduceTaskMulti_footprint hVer hDec
  | neMatmul => rw [hc] at hDec hVer; exact verifyNeMatmulTaskMulti_footprint hVer hDec
  | unknown => rw [hc] at hDec; cases hDec
  | neAct =>
    rw [hc] at hDec hVer
    refine ex_bind_skip2 hDec fun _ _ hDec =>
      ex_bind_skip3 (ex_ite_err hDec).2 fun _ _ _ hDec =>
      ex_bind_skip2 (ex_ite_err hDec).2 fun _ _ hDec =>
      ex_bind_skip2 (ex_ite_err hDec).2 fun _ noShift hDec =>
      ex_bind_skip2 hDec fun relu lut hDec =>
      ex_bind_skip2 (ex_ite_err hDec).2 fun _ _ hDec => ?_
    cases h00 : (lut == 0 && relu == 0) with
    | true =>
      simp only [h00, ↓reduceIte] at hDec
      exact verifyNeActTaskMulti_footprint hVer (ex_ite_err (ex_ite_err hDec).2).2
    | false =>
      simp only [h00, Bool.false_eq_true, ↓reduceIte] at hDec
      cases h01 : (lut == 0 && relu == 1) with
      | true =>
        simp only [h01, ↓reduceIte] at hDec
        exact verifyNeActTaskMulti_footprint hVer (ex_ite_err (ex_ite_err hDec).2).2
      | false =>
        simp only [h01, Bool.false_eq_true, ↓reduceIte] at hDec
        cases h10 : (lut == 1 && relu == 0) with
        | false => simp only [h10, Bool.false_eq_true, ↓reduceIte] at hDec; cases hDec
        | true =>
          simp only [h10, ↓reduceIte] at hDec
          obtain ⟨_, _, hDec⟩ := ex_bind_mf (ex_ite_err hDec).2
          cases hns : (noShift == 1) with
          | true => simp only [hns, ↓reduceIte] at hDec; exact verifyNeActTaskMulti_footprint hVer hDec
          | false =>
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hDec
            exact ex_bind_skip2 hDec fun _ _ hDec =>
              ex_bind_skip2 (ex_ite_err hDec).2 fun _ _ hDec =>
                verifyNeActTaskMulti_footprint hVer (ex_ite_err hDec).2

private abbrev VerifyLoopState :=
  Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool × Bool × Array VerifiedTaskFootprint

private def verifyLoopFps (s : VerifyLoopState) : Array VerifiedTaskFootprint :=
  s.2.2.2.2.2.2.2.2.2.2.2

private def verifyLoopStep (taskCount : Nat) (info : HwxInfo) (kBytes? : Option ByteArray)
    (task : DecodedTask) (s : VerifyLoopState) : Except String (ForInStep VerifyLoopState) :=
  let nConv := s.1
  let nAct := s.2.1
  let nView := s.2.2.1
  let nMatmul := s.2.2.2.1
  let nPe := s.2.2.2.2.1
  let nPePool := s.2.2.2.2.2.1
  let nPeReduce := s.2.2.2.2.2.2.1
  let nNePool := s.2.2.2.2.2.2.2.1
  let nNeChanRed := s.2.2.2.2.2.2.2.2.1
  let hasPriorNe := s.2.2.2.2.2.2.2.2.2.1
  let hasPriorPe := s.2.2.2.2.2.2.2.2.2.2.1
  let footprints := s.2.2.2.2.2.2.2.2.2.2.2
  match classifyTask task with
  | .neConv => do
    let fp ← verifyConvTaskMulti taskCount hasPriorNe hasPriorPe info task kBytes?
    pure (ForInStep.yield (nConv + 1, nAct, nView, nMatmul, nPe, nPePool, nPeReduce, nNePool, nNeChanRed, true, hasPriorPe, footprints.push fp))
  | .neAct => do
    let fp ← verifyNeActTaskMulti taskCount hasPriorNe hasPriorPe info task kBytes?
    pure (ForInStep.yield (nConv, nAct + 1, nView, nMatmul, nPe, nPePool, nPeReduce, nNePool, nNeChanRed, true, hasPriorPe, footprints.push fp))
  | .neView => do
    let fp ← verifyNeViewTaskMulti taskCount hasPriorNe hasPriorPe info task
    pure (ForInStep.yield (nConv, nAct, nView + 1, nMatmul, nPe, nPePool, nPeReduce, nNePool, nNeChanRed, true, hasPriorPe, footprints.push fp))
  | .neMatmul => do
    let fp ← verifyNeMatmulTaskMulti taskCount hasPriorNe hasPriorPe info task
    pure (ForInStep.yield (nConv, nAct, nView, nMatmul + 1, nPe, nPePool, nPeReduce, nNePool, nNeChanRed, true, hasPriorPe, footprints.push fp))
  | .peOp => do
    let fp ← verifyPeTaskMulti taskCount hasPriorNe hasPriorPe info task
    pure (ForInStep.yield (nConv, nAct, nView, nMatmul, nPe + 1, nPePool, nPeReduce, nNePool, nNeChanRed, hasPriorNe, true, footprints.push fp))
  | .pePool => do
    let fp ← verifyPePoolTaskMulti taskCount hasPriorNe hasPriorPe info task
    pure (ForInStep.yield (nConv, nAct, nView, nMatmul, nPe, nPePool + 1, nPeReduce, nNePool, nNeChanRed, hasPriorNe, true, footprints.push fp))
  | .peReduce => do
    let fp ← verifyPeReduceTaskMulti taskCount hasPriorNe hasPriorPe info task
    pure (ForInStep.yield (nConv, nAct, nView, nMatmul, nPe, nPePool, nPeReduce + 1, nNePool, nNeChanRed, hasPriorNe, true, footprints.push fp))
  | .nePool => do
    let fp ← verifyNePoolTaskMulti taskCount hasPriorNe hasPriorPe info task
    pure (ForInStep.yield (nConv, nAct, nView, nMatmul, nPe, nPePool, nPeReduce, nNePool + 1, nNeChanRed, true, hasPriorPe, footprints.push fp))
  | .neChannelReduce => do
    let fp ← verifyNeChannelReduceTaskMulti taskCount hasPriorNe hasPriorPe info task
    pure (ForInStep.yield (nConv, nAct, nView, nMatmul, nPe, nPePool, nPeReduce, nNePool, nNeChanRed + 1, true, hasPriorPe, footprints.push fp))
  | .unknown =>
    if true = true then do
      throw s!"task {task.taskIndex}: unrecognized task kind (missing conv, NE activation, view, matmul, pooling/reduction, and PE configuration registers)"
      pure (ForInStep.yield (nConv, nAct, nView, nMatmul, nPe, nPePool, nPeReduce, nNePool, nNeChanRed, hasPriorNe, hasPriorPe, footprints))
    else
      pure (ForInStep.yield (nConv, nAct, nView, nMatmul, nPe, nPePool, nPeReduce, nNePool, nNeChanRed, hasPriorNe, hasPriorPe, footprints))

private theorem verifyLoopStep_ok {n : Nat} {info : HwxInfo} {kBytes? : Option ByteArray}
    {task : DecodedTask} {s : VerifyLoopState} {step : ForInStep VerifyLoopState}
    (h : verifyLoopStep n info kBytes? task s = .ok step) :
    ∃ s' fp, step = .yield s' ∧
      verifyLoopFps s' = (verifyLoopFps s).push fp ∧
      TaskVerifiedBy n info kBytes? task fp := by
  unfold verifyLoopStep at h
  generalize hc : classifyTask task = kind at h
  cases kind with
  | neConv | neAct | neView | peOp | pePool | nePool | peReduce | neChannelReduce | neMatmul =>
    obtain ⟨fp, hV, hP⟩ := ex_bind_mf h; cases hP
    exact ⟨_, fp, rfl, rfl, s.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.1, by rw [hc]; exact hV⟩
  | unknown =>
    cases h

private theorem forIn_verifyLoop_inv {n : Nat} {info : HwxInfo} {kBytes? : Option ByteArray} :
    ∀ (l : List DecodedTask) (s0 s1 : VerifyLoopState),
      forIn l s0 (verifyLoopStep n info kBytes?) = .ok s1 →
      ∃ hSz : (verifyLoopFps s1).size = (verifyLoopFps s0).size + l.length,
        (∀ i (hi : i < (verifyLoopFps s0).size),
          (verifyLoopFps s1)[i]'(hSz.symm ▸ Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)) = (verifyLoopFps s0)[i]) ∧
        (∀ j (hj : j < l.length),
          TaskVerifiedBy n info kBytes? l[j] ((verifyLoopFps s1)[(verifyLoopFps s0).size + j]'(hSz.symm ▸ Nat.add_lt_add_left hj _))) := by
  intro l
  induction l with
  | nil =>
    intro s0 s1 h
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨(Nat.add_zero _).symm, fun _ _ => rfl, fun _ hj => by cases hj⟩
  | cons t rest ih =>
    intro s0 s1 h
    simp only [List.forIn_cons] at h
    obtain ⟨step, hStep, hRest⟩ := ex_bind_mf h
    obtain ⟨s', fp, rfl, hPush, hTask⟩ := verifyLoopStep_ok hStep
    dsimp only at hRest
    obtain ⟨hSz, hOld, hNew⟩ := ih s' s1 hRest
    have hPushSz : (verifyLoopFps s').size = (verifyLoopFps s0).size + 1 := by
      rw [hPush, Array.size_push]
    refine ⟨by rw [hSz, hPushSz, List.length_cons, Nat.add_assoc, Nat.add_comm 1], ?_, ?_⟩
    · intro i hi
      rw [hOld i (hPushSz.symm ▸ Nat.lt_succ_of_lt hi)]
      simp only [hPush, Array.getElem_push_lt hi]
    · intro j hj
      cases j with
      | zero =>
        simp only [Nat.add_zero, List.getElem_cons_zero]
        rw [hOld (verifyLoopFps s0).size (hPushSz.symm ▸ Nat.lt_succ_self _)]
        simp only [hPush, Array.getElem_push_eq]
        exact hTask
      | succ j' =>
        have h2 := hNew j' (Nat.lt_of_succ_lt_succ hj)
        simp only [List.getElem_cons_succ]
        have hIdx : (verifyLoopFps s').size + j' = (verifyLoopFps s0).size + (j' + 1) := by
          rw [hPushSz, Nat.add_assoc, Nat.add_comm 1]
        simp only [hIdx] at h2; exact h2

/-- Full extraction from `verifyHwxTasksWithFootprints hwx info true = .ok (summary, fps)`:
    recovers the decoded task stream, kernel section bytes, `fps.size = tasks.size`,
    `ExtProducersValid fps`, `verifyProgramHazards fps = .ok ()`, and per-task verification. -/
private theorem verifyHwxTasksWithFootprints_full
    {hwx : ByteArray} {info : HwxInfo} {summary : TaskVerifySummary} {fps : Array VerifiedTaskFootprint}
    (hOk : verifyHwxTasksWithFootprints hwx info true = .ok (summary, fps)) :
    ∃ (text : ByteArray) (tasks : Array DecodedTask) (kBytes? : Option ByteArray) (hSz : fps.size = tasks.size),
      readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat = .ok text ∧
      decodeTaskStream info.target text = .ok tasks ∧
      ExtProducersValid fps ∧
      verifyProgramHazards fps = .ok () ∧
      ∀ i (hi : i < tasks.size), TaskVerifiedBy tasks.size info kBytes? tasks[i] (fps[i]'(hSz ▸ hi)) := by
  obtain ⟨_, hExt, hHaz⟩ := verifyHwxTasksWithFootprints_props hwx info summary fps hOk
  unfold verifyHwxTasksWithFootprints at hOk
  obtain ⟨text, hText, hOk⟩ := ex_bind_mf hOk
  obtain ⟨tasks, hTasks, hOk⟩ := ex_bind_mf hOk
  extract_lets -underBinder +onlyGivenNames jpMax at hOk
  have hOk := (ex_throw_ite_prop hOk).2
  dsimp -zeta only [jpMax] at hOk
  extract_lets -underBinder +onlyGivenNames jpK at hOk
  have hKEx : ∃ kBytes?, jpK kBytes? = Except.ok (summary, fps) := by
    cases hk : info.kernelSection with
    | none =>
      rw [hk] at hOk
      obtain ⟨_, hP, hOk⟩ := ex_bind_mf hOk; cases hP
      exact ⟨none, hOk⟩
    | some kSec =>
      rw [hk] at hOk
      obtain ⟨kbOpt, hKb, hOk⟩ := ex_bind_mf hOk
      exact ⟨kbOpt, hOk⟩
  obtain ⟨kBytes?, hOk⟩ := hKEx
  dsimp -zeta only [jpK] at hOk
  obtain ⟨stLoop, hLoop, hAfter⟩ := ex_bind_mf hOk
  have hLoopList : forIn tasks.toList
      (0, 0, 0, 0, 0, 0, 0, 0, 0, false, false, Array.mkEmpty tasks.size)
      (verifyLoopStep tasks.size info kBytes?) = .ok stLoop := by
    rw [← Array.forIn_toList] at hLoop
    exact hLoop
  obtain ⟨hLoopSz, _, hLoopEach⟩ := forIn_verifyLoop_inv tasks.toList _ stLoop hLoopList
  have hFpEq : fps = verifyLoopFps stLoop := by
    have hAfter := (ex_throw_ite hAfter).2
    have hAfter := (ex_throw_ite hAfter).2
    dsimp -zeta only at hAfter
    extract_lets -underBinder +onlyGivenNames jpHaz at hAfter
    have hAfter2 : jpHaz () = Except.ok (summary, fps) := ex_ite_unit_jp hAfter
    dsimp -zeta only [jpHaz] at hAfter2
    obtain ⟨⟨⟩, _, hAfter3⟩ := ex_bind_mf hAfter2
    obtain ⟨⟨⟩, _, hPure⟩ := ex_bind_mf hAfter3
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPure
    exact hPure.2.symm
  have h0 : (verifyLoopFps (0, 0, 0, 0, 0, 0, 0, 0, 0, false, false, Array.mkEmpty tasks.size)).size = 0 := rfl
  have hSz : fps.size = tasks.size := by
    rw [hFpEq, hLoopSz, h0, Nat.zero_add, Array.length_toList]
  refine ⟨text, tasks, kBytes?, hSz, hText, hTasks, hExt, hHaz, ?_⟩
  intro i hi
  have hTask := hLoopEach i (Array.length_toList (xs := tasks).symm ▸ hi)
  simp only [h0, Nat.zero_add, Array.getElem_toList, ← hFpEq] at hTask
  exact hTask

/-- Combined extraction from `verifyHwxTasksWithFootprints` + `Machine.runProgram`:
    recovers decoded `tasks` and `ops`, size equalities, `ExtProducersValid`, `verifyProgramHazards`,
    per-task `DecodedTaskOpWf`, and per-task `TaskOpWithinFootprint`. -/
theorem verifyHwxTasksWithFootprints_ops_footprint
    {hwx : ByteArray} {info : HwxInfo} {summary : TaskVerifySummary} {fps : Array VerifiedTaskFootprint}
    {inputs : Array (Machine.Surface UInt16)} {outSurfs : Array (Machine.Surface UInt16)}
    (hVer : verifyHwxTasksWithFootprints hwx info true = .ok (summary, fps))
    (hRun : Machine.runProgram hwx info inputs = .ok outSurfs) :
    ∃ (text : ByteArray) (tasks : Array DecodedTask) (ops : Array DecodedTaskOp),
      readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat = .ok text ∧
      decodeTaskStream info.target text = .ok tasks ∧
      decodeProgramOps hwx info tasks = .ok ops ∧
      ∃ (hFpsSz : fps.size = tasks.size) (hOpsSz : ops.size = tasks.size),
        ExtProducersValid fps ∧
        verifyProgramHazards fps = .ok () ∧
        (∀ i (hi : i < ops.size), DecodedTaskOpWf ops[i]) ∧
        (∀ i (hi : i < ops.size), TaskOpWithinFootprint info (mySurfRes info) i ops[i] (fps[i]'(hFpsSz.symm ▸ hOpsSz ▸ hi))) := by
  obtain ⟨text, tasks, kBytes?, hFpsSz, hText, hTasks, hExt, hHaz, hPerTask⟩ :=
    verifyHwxTasksWithFootprints_full hVer
  obtain ⟨text', tasks', ops, hOpsSz, hText', hTasks', hDecOps, hEachOp, _⟩ :=
    evalMicroTrace_seqTrace_eq_runProgram hRun
  rw [hText] at hText'; cases hText'
  rw [hTasks] at hTasks'; cases hTasks'
  exact ⟨text, tasks, ops, hText, hTasks, hDecOps, hFpsSz, hOpsSz, hExt, hHaz,
    fun i hi => (hEachOp i (hOpsSz ▸ hi)).2,
    fun i hi => decodeTaskOp_footprint_sound (hDec := (hEachOp i (hOpsSz ▸ hi)).1) (hVer := hPerTask i (hOpsSz ▸ hi))⟩

-- ============================================================================
-- 6. Top-Level Concrete Concurrent Machine Refinement Theorems
-- ============================================================================

private theorem ite_err_ok {p : Prop} [Decidable p] {α : Type} {e : String} {k : Except String α} {r : α}
    (h : (if p then Except.error e else k) = .ok r) : ¬ p ∧ k = .ok r := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte] at h; cases h
  · simp only [hp, ↓reduceIte] at h; exact ⟨hp, h⟩

/-- Machine ↔ Verify Concrete Concurrent Refinement:
    For every HWX binary passing `verifyHwxTasksWithFootprints hwx info true` and
    `Machine.runProgram hwx info inputs = .ok outSurfs`, EVERY complete concurrent
    hardware trace `ConcTrace fps initConcState tr stEnd` evaluates under the concrete
    fp16 4-micro-op machine semantics `runProgramConcurrent` to the exact same `.ok outSurfs`. -/
theorem runProgramConcurrent_eq_runProgram : S_machine_footprint_concurrent := by
  intro hwx info summary fps inputs outSurfs hVer hRun tr stEnd hTr hDone
  obtain ⟨text, tasks, kBytes?, hFpsSz, hText, hTasks, hExt, hHaz, hPerTask⟩ :=
    verifyHwxTasksWithFootprints_full hVer
  obtain ⟨text', tasks', ops, hOpsSz, hText', hTasks', hDecOps, hEachOp, hSeqRun⟩ :=
    evalMicroTrace_seqTrace_eq_runProgram hRun
  rw [hText] at hText'; cases hText'
  rw [hTasks] at hTasks'; cases hTasks'
  have hFR : FootprintRespecting fps (machineMicroStep ops) :=
    machineMicroStep_footprintRespecting (hOpsSz.trans hFpsSz.symm)
      (fun i hi => (hEachOp i (hOpsSz ▸ hi)).2)
      (fun i hi => decodeTaskOp_footprint_sound (hDec := (hEachOp i (hOpsSz ▸ hi)).1) (hVer := hPerTask i (hOpsSz ▸ hi)))
  have hEvalEq :=
    (concurrent_trace_serializable fps (Or.inr hHaz) hExt tr stEnd hTr hDone).2
      (machineMicroStep ops) hFR
  unfold runProgramConcurrent at hSeqRun ⊢
  rw [hText] at hSeqRun ⊢; dsimp only [bind, Except.bind] at hSeqRun ⊢
  rw [hTasks] at hSeqRun ⊢; dsimp only [bind, Except.bind] at hSeqRun ⊢
  obtain ⟨h1, hSeqRun⟩ := ite_err_ok hSeqRun; simp only [h1, ↓reduceIte]
  obtain ⟨h2, hSeqRun⟩ := ite_err_ok hSeqRun; simp only [h2]
  obtain ⟨h3, hSeqRun⟩ := ite_err_ok hSeqRun; simp only [h3]
  obtain ⟨h4, hSeqRun⟩ := ite_err_ok hSeqRun; simp only [h4]
  obtain ⟨h5, hSeqRun⟩ := ite_err_ok hSeqRun; simp only [h5]
  rw [hDecOps] at hSeqRun ⊢; dsimp only [bind, Except.bind] at hSeqRun ⊢
  rw [hEvalEq, hFpsSz]
  exact hSeqRun

end Vane.Proofs
