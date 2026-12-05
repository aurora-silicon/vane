module

public import Vane.Proofs.V2.MachineFootprint.VerifyCommon
import all Vane.Verify
import Vane.Proofs.V2.ConcurrentSync.Core
import Vane.Proofs.V2.MachineFootprint.Concurrency
import Vane.Proofs.V2.MachineFootprint.StepEquiv
import Vane.Proofs.V2.MachineFootprint.VerifyNeAct
import Vane.Proofs.V2.MachineFootprint.VerifyNeChannelReduce
import Vane.Proofs.V2.MachineFootprint.VerifyNeConv
import Vane.Proofs.V2.MachineFootprint.VerifyNeMatmul
import Vane.Proofs.V2.MachineFootprint.VerifyNePool
import Vane.Proofs.V2.MachineFootprint.VerifyNeView
import Vane.Proofs.V2.MachineFootprint.VerifyPe
import Vane.Proofs.V2.MachineFootprint.VerifyPePool
import Vane.Proofs.V2.MachineFootprint.VerifyPeReduce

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

namespace Vane.Proofs.V2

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

/-- Per-task footprint containment: any task statically decoded by `decodeTaskOp` and verified
    by `verifyHwxTasksWithFootprints` has every L2/DRAM access covered by its `VerifiedTaskFootprint`. -/
private theorem decodeTaskOp_footprint_sound
    {hwx : ByteArray} {info : HwxInfo} {kBytes? : Option ByteArray}
    {totalTasks t : Nat} {task : DecodedTask} {op : DecodedTaskOp} {fp : VerifiedTaskFootprint}
    (hDec : decodeTaskOp hwx info totalTasks t task = .ok op)
    (hVer : TaskVerifiedBy totalTasks info kBytes? task fp) :
    TaskOpWithinFootprint info (mySurfRes info) t op fp := by
  unfold decodeTaskOp at hDec
  have ⟨_, hDec⟩ := ex_ite_err hDec
  rcases hVer with ⟨hpNe, hpPe, hVer⟩
  cases hc : classifyTask task with
  | peOp =>
    rw [hc] at hDec hVer
    exact verifyPeTaskMulti_footprint hVer hDec
  | neAct =>
    rw [hc] at hDec hVer
    obtain ⟨_, _, hDec⟩ := ex_bind_mf hDec
    obtain ⟨_, _, hDec⟩ := ex_bind_mf hDec
    have ⟨_, hDec⟩ := ex_ite_err hDec
    obtain ⟨_, _, hDec⟩ := ex_bind_mf hDec
    obtain ⟨_, _, hDec⟩ := ex_bind_mf hDec
    obtain ⟨_, _, hDec⟩ := ex_bind_mf hDec
    have ⟨_, hDec⟩ := ex_ite_err hDec
    obtain ⟨_, _, hDec⟩ := ex_bind_mf hDec
    obtain ⟨_, _, hDec⟩ := ex_bind_mf hDec
    have ⟨_, hDec⟩ := ex_ite_err hDec
    obtain ⟨_, _, hDec⟩ := ex_bind_mf hDec
    obtain ⟨_, _, hDec⟩ := ex_bind_mf hDec
    obtain ⟨relu, _, hDec⟩ := ex_bind_mf hDec
    obtain ⟨lut, _, hDec⟩ := ex_bind_mf hDec
    have ⟨_, hDec⟩ := ex_ite_err hDec
    obtain ⟨_, _, hDec⟩ := ex_bind_mf hDec
    obtain ⟨_, _, hDec⟩ := ex_bind_mf hDec
    split at hDec
    · have ⟨_, hDec⟩ := ex_ite_err hDec
      have ⟨_, hDec⟩ := ex_ite_err hDec
      exact verifyNeActTaskMulti_footprint hVer hDec
    · split at hDec
      · have ⟨_, hDec⟩ := ex_ite_err hDec
        have ⟨_, hDec⟩ := ex_ite_err hDec
        exact verifyNeActTaskMulti_footprint hVer hDec
      · split at hDec
        · have ⟨_, hDec⟩ := ex_ite_err hDec
          obtain ⟨_, _, hDec⟩ := ex_bind_mf hDec
          split at hDec
          · exact verifyNeActTaskMulti_footprint hVer hDec
          · obtain ⟨_, _, hDec⟩ := ex_bind_mf hDec
            obtain ⟨_, _, hDec⟩ := ex_bind_mf hDec
            have ⟨_, hDec⟩ := ex_ite_err hDec
            obtain ⟨_, _, hDec⟩ := ex_bind_mf hDec
            obtain ⟨_, _, hDec⟩ := ex_bind_mf hDec
            have ⟨_, hDec⟩ := ex_ite_err hDec
            exact verifyNeActTaskMulti_footprint hVer hDec
        · simp [unsupported] at hDec
  | neView =>
    rw [hc] at hDec hVer
    exact verifyNeViewTaskMulti_footprint hVer hDec
  | neConv =>
    rw [hc] at hDec hVer
    exact verifyConvTaskMulti_footprint hVer hDec
  | pePool =>
    rw [hc] at hDec hVer
    exact verifyPePoolTaskMulti_footprint hVer hDec
  | nePool =>
    rw [hc] at hDec hVer
    exact verifyNePoolTaskMulti_footprint hVer hDec
  | peReduce =>
    rw [hc] at hDec hVer
    exact verifyPeReduceTaskMulti_footprint hVer hDec
  | neChannelReduce =>
    rw [hc] at hDec hVer
    exact verifyNeChannelReduceTaskMulti_footprint hVer hDec
  | neMatmul =>
    rw [hc] at hDec hVer
    exact verifyNeMatmulTaskMulti_footprint hVer hDec
  | unknown =>
    rw [hc] at hDec; simp [unsupported] at hDec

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
  cases hc : classifyTask task with
  | neConv =>
    rw [hc] at h; obtain ⟨fp, hV, hP⟩ := ex_bind_mf h; cases hP
    exact ⟨_, fp, rfl, rfl, s.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.1, by rw [hc]; exact hV⟩
  | neAct =>
    rw [hc] at h; obtain ⟨fp, hV, hP⟩ := ex_bind_mf h; cases hP
    exact ⟨_, fp, rfl, rfl, s.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.1, by rw [hc]; exact hV⟩
  | neView =>
    rw [hc] at h; obtain ⟨fp, hV, hP⟩ := ex_bind_mf h; cases hP
    exact ⟨_, fp, rfl, rfl, s.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.1, by rw [hc]; exact hV⟩
  | peOp =>
    rw [hc] at h; obtain ⟨fp, hV, hP⟩ := ex_bind_mf h; cases hP
    exact ⟨_, fp, rfl, rfl, s.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.1, by rw [hc]; exact hV⟩
  | pePool =>
    rw [hc] at h; obtain ⟨fp, hV, hP⟩ := ex_bind_mf h; cases hP
    exact ⟨_, fp, rfl, rfl, s.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.1, by rw [hc]; exact hV⟩
  | nePool =>
    rw [hc] at h; obtain ⟨fp, hV, hP⟩ := ex_bind_mf h; cases hP
    exact ⟨_, fp, rfl, rfl, s.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.1, by rw [hc]; exact hV⟩
  | peReduce =>
    rw [hc] at h; obtain ⟨fp, hV, hP⟩ := ex_bind_mf h; cases hP
    exact ⟨_, fp, rfl, rfl, s.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.1, by rw [hc]; exact hV⟩
  | neChannelReduce =>
    rw [hc] at h; obtain ⟨fp, hV, hP⟩ := ex_bind_mf h; cases hP
    exact ⟨_, fp, rfl, rfl, s.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.1, by rw [hc]; exact hV⟩
  | neMatmul =>
    rw [hc] at h; obtain ⟨fp, hV, hP⟩ := ex_bind_mf h; cases hP
    exact ⟨_, fp, rfl, rfl, s.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.1, by rw [hc]; exact hV⟩
  | unknown =>
    rw [hc] at h; simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

private theorem forIn_verifyLoop_inv {n : Nat} {info : HwxInfo} {kBytes? : Option ByteArray} :
    ∀ (l : List DecodedTask) (s0 s1 : VerifyLoopState),
      forIn l s0 (verifyLoopStep n info kBytes?) = .ok s1 →
      ∃ hSz : (verifyLoopFps s1).size = (verifyLoopFps s0).size + l.length,
        (∀ i (hi : i < (verifyLoopFps s0).size),
          (verifyLoopFps s1)[i]'(by omega) = (verifyLoopFps s0)[i]) ∧
        (∀ j (hj : j < l.length),
          TaskVerifiedBy n info kBytes? l[j] ((verifyLoopFps s1)[(verifyLoopFps s0).size + j]'(by omega)))
  | [], s0, s1, h => by
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨by simp, fun _ _ => rfl, fun _ hj => by cases hj⟩
  | t :: rest, s0, s1, h => by
    simp only [List.forIn_cons] at h
    obtain ⟨step, hStep, hRest⟩ := ex_bind_mf h
    obtain ⟨s', fp, rfl, hPush, hTask⟩ := verifyLoopStep_ok hStep
    dsimp only at hRest
    obtain ⟨hSz, hOld, hNew⟩ := forIn_verifyLoop_inv rest s' s1 hRest
    have hPushSz : (verifyLoopFps s').size = (verifyLoopFps s0).size + 1 := by
      rw [hPush, Array.size_push]
    refine ⟨by simp [hSz, hPushSz]; omega, ?_, ?_⟩
    · intro i hi
      have h1 := hOld i (by omega)
      rw [h1]
      simp only [hPush, Array.getElem_push_lt hi]
    · intro j hj
      cases j with
      | zero =>
        have h1 := hOld (verifyLoopFps s0).size (by omega)
        simp only [Nat.add_zero, List.getElem_cons_zero]
        rw [h1]
        simp only [hPush, Array.getElem_push_eq]
        exact hTask
      | succ j' =>
        have h2 := hNew j' (by simpa using hj)
        simp only [List.getElem_cons_succ]
        have hIdx : (verifyLoopFps s').size + j' = (verifyLoopFps s0).size + (j' + 1) := by omega
        simpa [hIdx] using h2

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
  have ⟨_, hOk⟩ := ex_throw_ite_prop hOk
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
    have ⟨_, hAfter⟩ := ex_throw_ite hAfter
    have ⟨_, hAfter⟩ := ex_throw_ite hAfter
    dsimp -zeta only at hAfter
    extract_lets -underBinder +onlyGivenNames jpHaz at hAfter
    have hAfter2 : jpHaz () = Except.ok (summary, fps) := by
      split at hAfter
      · obtain ⟨⟨⟩, _, hAfter⟩ := ex_bind_mf hAfter; exact hAfter
      · exact hAfter
    dsimp -zeta only [jpHaz] at hAfter2
    obtain ⟨⟨⟩, _, hPure⟩ := ex_bind_mf hAfter2
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPure
    exact hPure.2.symm
  have hSz : fps.size = tasks.size := by
    rw [hFpEq, hLoopSz]; simp [verifyLoopFps]
  refine ⟨text, tasks, kBytes?, hSz, hText, hTasks, hExt, hHaz, ?_⟩
  intro i hi
  have hTask := hLoopEach i (by simpa using hi)
  have h0 : (verifyLoopFps (0, 0, 0, 0, 0, 0, 0, 0, 0, false, false, Array.mkEmpty tasks.size)).size = 0 := by
    simp [verifyLoopFps]
  simp only [h0, Nat.zero_add, Array.getElem_toList] at hTask
  simpa [hFpEq] using hTask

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
        (∀ i (hi : i < ops.size), TaskOpWithinFootprint info (mySurfRes info) i ops[i] (fps[i]'(by omega))) := by
  obtain ⟨text, tasks, kBytes?, hFpsSz, hText, hTasks, hExt, hHaz, hPerTask⟩ :=
    verifyHwxTasksWithFootprints_full hVer
  obtain ⟨text', tasks', ops, hOpsSz, hText', hTasks', hDecOps, hEachOp, _⟩ :=
    evalMicroTrace_seqTrace_eq_runProgram hRun
  rw [hText] at hText'; cases hText'
  rw [hTasks] at hTasks'; cases hTasks'
  exact ⟨text, tasks, ops, hText, hTasks, hDecOps, hFpsSz, hOpsSz, hExt, hHaz,
    fun i hi => (hEachOp i (by omega)).2,
    fun i hi => decodeTaskOp_footprint_sound (hDec := (hEachOp i (by omega)).1) (hVer := hPerTask i (by omega))⟩

-- ============================================================================
-- 6. Top-Level Concrete Concurrent Machine Refinement Theorems
-- ============================================================================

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
  have hOpsFpsSz : ops.size = fps.size := by omega
  have hFR : FootprintRespecting fps (machineMicroStep ops) :=
    machineMicroStep_footprintRespecting hOpsFpsSz
      (fun i hi => (hEachOp i (by omega)).2)
      (fun i hi =>
        decodeTaskOp_footprint_sound
          (hDec := (hEachOp i (by omega)).1)
          (hVer := by
            have hT := hPerTask i (by omega)
            exact hT))
  have hEvalEq :=
    (concurrent_trace_serializable fps (Or.inr hHaz) hExt tr stEnd hTr hDone).2
      (machineMicroStep ops) hFR
  -- Unfold `runProgramConcurrent` on both `tr` and `seqTrace tasks.size`
  unfold runProgramConcurrent at hSeqRun ⊢
  rw [hText] at hSeqRun ⊢
  dsimp only [bind, Except.bind] at hSeqRun ⊢
  rw [hTasks] at hSeqRun ⊢
  dsimp only [bind, Except.bind] at hSeqRun ⊢
  split at hSeqRun
  · cases hSeqRun
  · rename_i h1; simp only [h1, ↓reduceIte]
    split at hSeqRun
    · cases hSeqRun
    · rename_i h2; simp only [h2]
      split at hSeqRun
      · cases hSeqRun
      · rename_i h3; simp only [h3]
        split at hSeqRun
        · cases hSeqRun
        · rename_i h4; simp only [h4]
          split at hSeqRun
          · cases hSeqRun
          · rename_i h5; simp only [h5]
            rw [hDecOps] at hSeqRun ⊢
            dsimp only [bind, Except.bind] at hSeqRun ⊢
            rw [hEvalEq, hFpsSz]
            exact hSeqRun

end Vane.Proofs.V2
