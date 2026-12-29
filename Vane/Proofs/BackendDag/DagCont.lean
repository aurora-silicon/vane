module

import all Vane.Backend.ValidateDag
import Vane.Proofs.ProofHelpers
import Vane.Proofs.BackendDag.Concat
import Vane.Proofs.BackendDag.Conv
import Vane.Proofs.BackendDag.Matmul
import Vane.Proofs.BackendDag.SingleOp
import Vane.Proofs.BackendDag.Sok
import Vane.Proofs.BackendDag.View
public import Vane.Proofs.BackendDag.Core.NeNorm
import Vane.Proofs.BackendDag.Core

public section

/-!
# BackendDag `DagCont`

Continuation-passing DAG soundness: `DagContPost`, `validateDagStepsWithCont_sound_fuel`, and `validateDagStepsWithCont_sound`.
-/

namespace Vane.Proofs

open Vane.Binary Vane.Float16 Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify
open Vane.Lut Vane.Pe Vane.Pool Vane.IR Vane.Ane Vane.Spec Vane.Spec.Machine
open Vane.Backend.ValidatePe Vane.Backend.ValidateNeAct Vane.Backend.ValidateDag
open Vane.Proofs.ProofHelpers

inductive DagContPost {α : Type} (hwx : ByteArray) (info : HwxInfo) (out0 : ValidatedSurface) (totalTasks : Nat)
    (finish : Nat → List DecodedTask → LiveLocMap → Except String α) (forbidOutputSurf : Bool) (taskId : Nat) (vEnv : DagEnv)
    (nodes : List DagAneNode) (tasks : List DecodedTask) (st : ProgState) (res : α) : Prop where
  | mk (vEnvFinal : DagEnv) (stFinal : ProgState) (tsConsumed remTasks : List DecodedTask) (nextTaskId : Nat) (locFinal : LiveLocMap)
      (hTasks : tasks = tsConsumed ++ remTasks) (hNextId : nextTaskId = taskId + tsConsumed.length)
      (hEv : evalDagNodes vEnv nodes = some vEnvFinal) (hRun : Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal)
      (hInv : LiveStateMatch out0 vEnvFinal locFinal stFinal) (hFin : finish nextTaskId remTasks locFinal = .ok res)
      (hIn : stFinal.inputs = st.inputs) (hOut : forbidOutputSurf = true → stFinal.outputs = st.outputs)

private theorem dagNodesValid_append_elim :
    ∀ {l1 l2 : List DagAneNode} {se0 se2 : List (ValueId × TensorDims)},
      DagNodesValid se0 (l1 ++ l2) se2 → ∃ se1, DagNodesValid se0 l1 se1 ∧ DagNodesValid se1 l2 se2 := by
  intro l1
  induction l1 with
  | nil => intro _ se0 _ h; exact ⟨se0, rfl, h⟩
  | cons _ _ ih =>
    intro _ _ _ h
    rcases h with ⟨hx, hr⟩
    obtain ⟨se1, h1, h2⟩ := ih hr
    exact ⟨se1, ⟨hx, h1⟩, h2⟩

private theorem dagNodesValid_shape_mono :
    ∀ {l : List DagAneNode} {se0 se1 : List (ValueId × TensorDims)} {v : ValueId},
      DagNodesValid se0 l se1 → (lookupShape se0 v).isSome = true → (lookupShape se1 v).isSome = true := by
  intro l
  induction l with
  | nil => intro _ _ _ h hs; cases h; exact hs
  | cons x _ ih =>
    intro _ _ v h hs
    rcases h with ⟨_, hr⟩
    refine ih hr ?_
    unfold lookupShape
    cases hv : (x.outId == v) with
    | true => rfl
    | false => exact hs

theorem evalDagNodes_append_some :
    ∀ {l1 l2 : List DagAneNode} {ve0 ve1 : DagEnv},
      evalDagNodes ve0 l1 = some ve1 → evalDagNodes ve0 (l1 ++ l2) = evalDagNodes ve1 l2 := by
  intro l1
  induction l1 with
  | nil => intro _ _ _ h; cases h; rfl
  | cons x xs ih =>
    intro l2 ve0 _ h
    unfold evalDagNodes at h
    cases hx : evalDagNode ve0 x with
    | none => rw [hx] at h; cases h
    | some ve' =>
      rw [hx] at h; rw [List.cons_append]
      change (match evalDagNode ve0 x with | none => none | some env' => evalDagNodes env' (xs ++ l2)) = _
      rw [hx]; exact ih h

section DagCont

variable {α : Type} {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
  {totalTasks : Nat} {lastUse : ValueId → Nat}
  {finish : Nat → List DecodedTask → LiveLocMap → Except String α}
  {forbidOutputSurf : Bool}

private abbrev DagRecTail (hwx : ByteArray) (info : HwxInfo) (out0 : ValidatedSurface) (totalTasks : Nat)
    (lastUse : ValueId → Nat) (finish : Nat → List DecodedTask → LiveLocMap → Except String α) (forbidOutputSurf : Bool)
    (sEnv' : List (ValueId × TensorDims)) (nodeIdx' : Nat) (nds : List DagAneNode) (res : α) : Prop :=
  ∀ {tid vEnv' ts loc' st'},
    (∀ k, (lookupDagVal vEnv' k).isSome = (lookupShape sEnv' k).isSome) → LiveStateMatch out0 vEnv' loc' st' →
    validateDagStepsWithCont hwx info out0 totalTasks lastUse finish nodeIdx' tid nds ts loc' forbidOutputSurf = .ok res →
    DagContPost hwx info out0 totalTasks finish forbidOutputSurf tid vEnv' nds ts st' res

private abbrev sokFinishM (hwx : ByteArray) (info : HwxInfo) (out0 : ValidatedSurface) (totalTasks : Nat)
    (lastUse : ValueId → Nat) (finish : Nat → List DecodedTask → LiveLocMap → Except String α) (forbidOutputSurf : Bool)
    (nodeIdx taskId afterConvId : Nat) (outId : ValueId) (outDims : TensorDims)
    (nds : List DagAneNode) (afterConvTasks : List DecodedTask) (loc : LiveLocMap)
    (slices : List (MemRegion × TensorDims × Nat)) : Except String α :=
  let pruned := loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx
  match (do
      let parentReg ← checkSokZeroCopy outDims taskId slices
      validateDagStepsWithCont hwx info out0 totalTasks lastUse finish
        (nodeIdx + 1) afterConvId nds afterConvTasks ((outId, parentReg, outDims, true) :: pruned) forbidOutputSurf) with
    | .ok r => .ok r
    | .error _ => do
      let (parentReg, afterJoinId, afterJoinTasks) ←
        validateSokMatCopies info out0 pruned outDims slices afterConvId afterConvTasks forbidOutputSurf
      validateDagStepsWithCont hwx info out0 totalTasks lastUse finish
        (nodeIdx + 1) afterJoinId nds afterJoinTasks ((outId, parentReg, outDims, true) :: pruned) forbidOutputSurf

private theorem dagCont_prepend_step {taskId midTaskId : Nat} {vEnv vEnv' : DagEnv}
    {nd : DagAneNode} {nds : List DagAneNode} {tasks ts1 tsRest : List DecodedTask} {st st1 : ProgState} {res : α}
    (hTasks : tasks = ts1 ++ tsRest) (hMidId : midTaskId = taskId + ts1.length)
    (hEv1 : evalDagNode vEnv nd = some vEnv') (hRun1 : Machine.runTasksFrom hwx info totalTasks taskId ts1 st = .ok st1)
    (hIn1 : st1.inputs = st.inputs) (hOut1 : forbidOutputSurf = true → st1.outputs = st.outputs)
    (hRest : DagContPost hwx info out0 totalTasks finish forbidOutputSurf midTaskId vEnv' nds tsRest st1 res) :
    DagContPost hwx info out0 totalTasks finish forbidOutputSurf taskId vEnv (nd :: nds) tasks st res := by
  rcases hRest with ⟨vEnvF, stF, tsAfter, remTasks, nextIdF, locF, hTA, hNId, hEvR, hRunR, hInvF, hFin, hInF, hOutF⟩
  refine ⟨vEnvF, stF, ts1 ++ tsAfter, remTasks, nextIdF, locF,
    by rw [hTasks, hTA, List.append_assoc], by rw [hNId, hMidId, add_len_append],
    by unfold evalDagNodes; rw [hEv1]; exact hEvR, ?_, hInvF, hFin,
    hInF.trans hIn1, fun hF => (hOutF hF).trans (hOut1 hF)⟩
  rw [runTasksFrom_append_dag, hRun1]; simp only [bind, Except.bind, ← hMidId]; exact hRunR

private theorem dagCont_single_step {nodeIdx taskId : Nat} {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {nd : DagAneNode} {nds : List DagAneNode} {t0 : DecodedTask} {ts0 : List DecodedTask}
    {loc : LiveLocMap} {st : ProgState} {res : α} (hndV : nd.Valid sEnv)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome) (hInv : LiveStateMatch out0 vEnv loc st)
    (hRec : DagRecTail hwx info out0 totalTasks lastUse finish forbidOutputSurf ((nd.outId, nd.outDims) :: sEnv) (nodeIdx + 1) nds res)
    (hDo : (do
      let loc' ← validateDagStep hwx info out0 totalTasks lastUse nodeIdx taskId nd t0 loc forbidOutputSurf
      validateDagStepsWithCont hwx info out0 totalTasks lastUse finish (nodeIdx + 1) (taskId + 1) nds ts0 loc' forbidOutputSurf) = .ok res) :
    DagContPost hwx info out0 totalTasks finish forbidOutputSurf taskId vEnv (nd :: nds) (t0 :: ts0) st res :=
  bd_ebind hDo fun loc' hStepVal hRestVal => by
    obtain ⟨vEnv', st', hEv1, hRun1, hDom', hInv', hIn1, hOut1⟩ := validateDagStep_sound hndV hDom hInv hStepVal
    exact dagCont_prepend_step (ts1 := [t0]) rfl rfl hEv1
      (by simp only [Machine.runTasksFrom, hRun1, bind, Except.bind]) hIn1 hOut1 (hRec hDom' hInv' hRestVal)

private theorem dagCont_sok_finish {nodeIdx taskId afterConvId : Nat} {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {nd : DagAneNode} {nds : List DagAneNode} {tasks tsConv afterConvTasks : List DecodedTask}
    {loc : LiveLocMap} {st stConv : ProgState} {res : α} {fullOutT : Tensor UInt16 nd.outDims}
    {slices : List (MemRegion × TensorDims × Nat)}
    (hOutPos : 0 < nd.outDims.c ∧ 0 < nd.outDims.h ∧ 0 < nd.outDims.w)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome) (hFreshV : lookupDagVal vEnv nd.outId = none)
    (hEval1 : evalDagNode vEnv nd = some ((nd.outId, ⟨nd.outDims, fullOutT⟩) :: vEnv)) (hFullNorm : TensorNormed nd.outDims fullOutT)
    (hTasksConv : tasks = tsConv ++ afterConvTasks) (hAfterConvId : afterConvId = taskId + tsConv.length)
    (hRunConv : Machine.runTasksFrom hwx info totalTasks taskId tsConv st = .ok stConv) (hInvConv : LiveStateMatch out0 vEnv loc stConv)
    (hSlicesM : SokSlicesMatch stConv nd.outDims fullOutT slices) (hPart : SokPartition 0 nd.outDims.c slices)
    (hInConv : stConv.inputs = st.inputs) (hOutConv : forbidOutputSurf = true → stConv.outputs = st.outputs)
    (hRec : DagRecTail hwx info out0 totalTasks lastUse finish forbidOutputSurf ((nd.outId, nd.outDims) :: sEnv) (nodeIdx + 1) nds res)
    (hMatch : sokFinishM hwx info out0 totalTasks lastUse finish forbidOutputSurf nodeIdx taskId afterConvId nd.outId nd.outDims nds afterConvTasks loc slices = .ok res) :
    DagContPost hwx info out0 totalTasks finish forbidOutputSurf taskId vEnv (nd :: nds) tasks st res := by
  dsimp only [sokFinishM] at hMatch
  have hInvPruned := liveStateMatch_filter (fun e => lastUse e.1 > nodeIdx) hInvConv
  generalize h1A : (do
    let parentReg ← checkSokZeroCopy nd.outDims taskId slices
    validateDagStepsWithCont hwx info out0 totalTasks lastUse finish (nodeIdx + 1) afterConvId nds afterConvTasks
      ((nd.outId, parentReg, nd.outDims, true) :: loc.filter fun e => lastUse e.1 > nodeIdx) forbidOutputSurf) = res1A at hMatch
  cases res1A with
  | ok r1A =>
    cases hMatch; refine bd_ebind h1A fun parentReg hZc hRestVal => ?_
    obtain ⟨hParentV, hParentM⟩ := checkSokZeroCopy_sound hOutPos hSlicesM hPart hZc
    exact dagCont_prepend_step hTasksConv hAfterConvId hEval1 hRunConv hInConv hOutConv
      (hRec (domExt_cons hDom _ _ fullOutT) (liveStateMatch_cons_fresh (isNormed := true) hInvPruned hFreshV hParentV hParentM (fun _ => hFullNorm)) hRestVal)
  | error _ =>
    clear h1A; refine ebindTriple hMatch fun parentReg afterJoinId afterJoinTasks hMatSok hRestVal => ?_
    rcases validateSokMatCopies_sound hOutPos hFullNorm hInvPruned hSlicesM hPart hMatSok with
      ⟨hParentV, tsJoin, stJoin, hTasksJoin, hAfterJoinId, hRunJoin, hInvJoin, hParentM, hInJoin, hOutJoin⟩
    have hRunBoth : Machine.runTasksFrom hwx info totalTasks taskId (tsConv ++ tsJoin) st = .ok stJoin := by
      rw [runTasksFrom_append_dag, hRunConv]; simp only [bind, Except.bind, ← hAfterConvId]; exact hRunJoin
    exact dagCont_prepend_step (by rw [hTasksConv, hTasksJoin, List.append_assoc]) (by rw [hAfterJoinId, hAfterConvId, add_len_append])
      hEval1 hRunBoth (hInJoin.trans hInConv) (fun hF => (hOutJoin hF).trans (hOutConv hF))
      (hRec (domExt_cons hDom _ _ fullOutT) (liveStateMatch_cons_fresh (isNormed := true) hInvJoin hFreshV hParentV hParentM (fun _ => hFullNorm)) hRestVal)

private theorem dagCont_cSlice {nodeIdx taskId : Nat} {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {inId outId : ValueId} {inDims outDims : TensorDims} {cStart : Nat}
    {nds : List DagAneNode} {tasks : List DecodedTask} {loc : LiveLocMap} {st : ProgState} {res : α}
    (hndV : (DagAneNode.cSlice inId outId inDims outDims cStart).Valid sEnv)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome) (hInv : LiveStateMatch out0 vEnv loc st)
    (hRec : DagRecTail hwx info out0 totalTasks lastUse finish forbidOutputSurf ((outId, outDims) :: sEnv) (nodeIdx + 1) nds res)
    (hVal : validateDagStepsWithCont hwx info out0 totalTasks lastUse finish nodeIdx taskId (.cSlice inId outId inDims outDims cStart :: nds) tasks loc forbidOutputSurf = .ok res) :
    DagContPost hwx info out0 totalTasks finish forbidOutputSurf taskId vEnv (.cSlice inId outId inDims outDims cStart :: nds) tasks st res := by
  rcases hndV with ⟨hc0, hh0, hw0, hFreshS, _, _, _, _, hH, hW, hCB⟩
  have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
  have mkEval : ∀ (t : Tensor UInt16 inDims), lookupDagVal vEnv inId = some ⟨inDims, t⟩ →
      evalDagNode vEnv (.cSlice inId outId inDims outDims cStart) =
        some ((outId, ⟨outDims, fun ch r col => t ⟨cStart + ch.val, add_lt_of_lt_bound ch.isLt hCB⟩ ⟨r.val, hH ▸ r.isLt⟩ ⟨col.val, hW ▸ col.isLt⟩⟩) :: vEnv) := fun t ht => by
    dsimp only [evalDagNode]; rw [ht]; dsimp only; rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, hH, hW, hCB⟩)]
  let matRes : Except String α := do
    let (subReg, srcNorm) ← validateDagCSliceSubview loc inId inDims outDims cStart taskId
    guardOk srcNorm s!"DAG validator (task {taskId}): materialized cSlice requires neNorm-normalized input {inId}"
    match tasks with
    | task :: restTasks => do
      let (dst, stages) ← validateDagViewCopy info out0 task outDims subReg taskId
      if forbidOutputSurf then
        guardOk (match dst.target with | .outputSurf _ _ => false | _ => true)
          s!"DAG validator (task {taskId}): materialized cSlice output surface destination forbidden in this context"
      checkDisjointAll dst outDims taskId loc; checkStageDisjointAll stages taskId loc
      let pruned := loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx
      validateDagStepsWithCont hwx info out0 totalTasks lastUse finish (nodeIdx + 1) (taskId + 1) nds restTasks ((outId, dst, outDims, true) :: pruned) forbidOutputSurf
    | [] => .error s!"DAG validator (task {taskId}): missing task for materialized cSlice"
  have hVal' : (match matRes with
    | .ok r => Except.ok r
    | .error _ => do
      let (subReg, srcNorm) ← validateDagCSliceSubview loc inId inDims outDims cStart taskId
      let pruned := loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx
      validateDagStepsWithCont hwx info out0 totalTasks lastUse finish (nodeIdx + 1) taskId nds tasks ((outId, subReg, outDims, srcNorm) :: pruned) forbidOutputSurf) = .ok res :=
    (validateDagStepsWithCont.eq_def ..).symm.trans hVal
  clear hVal
  cases hMat : matRes with
  | ok rMat =>
    rw [hMat] at hVal'; cases hVal'; dsimp only [matRes] at hMat
    refine ebindPair hMat fun subReg srcNorm hSubVal hM1 => eguard hM1 fun hNormOk hM2 => ?_; clear hMat hM1
    cases tasks with | nil => cases hM2 | cons task restTasks =>
    refine ebindPair hM2 fun dst stages hViewCopy hM3 => eguardForbid hM3 fun hNoOutF hM4 => ebindDisj hM4 fun hDisjAll hStageAll hRestVal => ?_; clear hM2 hM3 hM4
    obtain ⟨_, t, htLookup, hSubM, hSubN⟩ := validateDagCSliceSubview_sound ⟨hc0, hh0, hw0⟩ hH hW hCB hInv hSubVal
    obtain ⟨hDstV, st', hStep1, hOuts', hDstM, hOutPres1, hFrame⟩ := validateDagViewCopy_sound (hwx := hwx) (totalTasks := totalTasks) ⟨hc0, hh0, hw0⟩ (hSubN hNormOk) hInv.1 hSubM hViewCopy
    have hInv' := liveStateMatch_after_step (lastUse := lastUse) (nodeIdx := nodeIdx) (isNormed := true) hInv hFreshV hOuts' hDstV hDstM (fun _ => hSubN hNormOk) hFrame hDisjAll hStageAll
    exact dagCont_prepend_step (ts1 := [task]) rfl rfl (mkEval t htLookup) (by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]) hOutPres1.1 (fun hF => hOutPres1.2.1 (hNoOutF hF)) (hRec (domExt_cons hDom outId outDims _) hInv' hRestVal)
  | error _ =>
    rw [hMat] at hVal'; clear hMat
    refine ebindPair hVal' fun subReg srcNorm hSubVal hRestVal => ?_; clear hVal'
    obtain ⟨hSubV, t, htLookup, hSubM, hSubN⟩ := validateDagCSliceSubview_sound ⟨hc0, hh0, hw0⟩ hH hW hCB hInv hSubVal
    exact dagCont_prepend_step (ts1 := []) rfl rfl (mkEval t htLookup) rfl rfl (fun _ => rfl)
      (hRec (domExt_cons hDom outId outDims _) (liveStateMatch_cons_fresh (liveStateMatch_filter (fun e => lastUse e.1 > nodeIdx) hInv) hFreshV hSubV hSubM hSubN) hRestVal)

private theorem dagCont_cConcat {nodeIdx taskId : Nat} {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {inIds : List ValueId} {outId : ValueId} {inDims : List TensorDims} {outDims : TensorDims}
    {nds : List DagAneNode} {tasks : List DecodedTask} {loc : LiveLocMap} {st : ProgState} {res : α}
    (hndV : (DagAneNode.cConcat inIds outId inDims outDims).Valid sEnv)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome) (hInv : LiveStateMatch out0 vEnv loc st)
    (hRec : DagRecTail hwx info out0 totalTasks lastUse finish forbidOutputSurf ((outId, outDims) :: sEnv) (nodeIdx + 1) nds res)
    (hVal : validateDagStepsWithCont hwx info out0 totalTasks lastUse finish nodeIdx taskId (.cConcat inIds outId inDims outDims :: nds) tasks loc forbidOutputSurf = .ok res) :
    DagContPost hwx info out0 totalTasks finish forbidOutputSurf taskId vEnv (.cConcat inIds outId inDims outDims :: nds) tasks st res := by
  rcases hndV with ⟨hc0, hh0, hw0, hFreshS, _, hLenEq, hAllZip, hSumC⟩
  have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
  have hAllD : ∀ d ∈ inDims, 0 < d.c ∧ d.h = outDims.h ∧ d.w = outDims.w := fun d hd => by obtain ⟨_, hm⟩ := mem_zip_right_of_len_eq hLenEq hd; exact (hAllZip _ hm).2
  let zcRes : Except String α := do
    let (parentReg, allNorm) ← validateDagZeroCopyCConcat loc inIds inDims outDims taskId
    let pruned := loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx
    validateDagStepsWithCont hwx info out0 totalTasks lastUse finish (nodeIdx + 1) taskId nds tasks ((outId, parentReg, outDims, allNorm) :: pruned) forbidOutputSurf
  have hVal' : (match zcRes with
    | .ok r => Except.ok r
    | .error _ => do
      let (parentReg, nextTaskId, restTasks) ← validateDagMatCConcat info out0 loc inIds inDims outDims taskId tasks
      if forbidOutputSurf then
        guardOk (match parentReg.target with | .outputSurf _ _ => false | _ => true)
          s!"DAG validator (task {taskId}): materialized cConcat output surface destination forbidden in this context"
      let pruned := loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx
      validateDagStepsWithCont hwx info out0 totalTasks lastUse finish (nodeIdx + 1) nextTaskId nds restTasks ((outId, parentReg, outDims, true) :: pruned) forbidOutputSurf) = .ok res :=
    (validateDagStepsWithCont.eq_def ..).symm.trans hVal
  clear hVal
  cases hZc : zcRes with
  | ok rZc =>
    rw [hZc] at hVal'; cases hVal'; dsimp only [zcRes] at hZc
    refine ebindPair hZc fun parentReg allNorm hZcVal hRestVal => ?_; clear hZc
    unfold validateDagZeroCopyCConcat at hZcVal
    cases hInIds : inIds with | nil => rw [hInIds] at hZcVal; cases hZcVal | cons v0 vs =>
    cases hInDims : inDims with | nil => rw [hInIds, hInDims] at hZcVal; cases hZcVal | cons d0 ds =>
    rw [hInIds, hInDims] at hZcVal; dsimp only at hZcVal
    refine ebindLive hInv hZcVal fun reg0 norm0 _ hReg0V _ _ hReg0M _ hZ2 =>
      eguardLayout hZ2 fun hLay0 hZ3 => bd_ebind hZ3 fun _ _ hZ4 => bd_ebind hZ4 fun allNorm' hSlices hPure => ?_
    cases hPure; clear hZcVal hZ2 hZ3 hZ4; rcases hReg0M with ⟨buf, hRead0, _⟩
    rw [hInIds, hInDims] at hLenEq; rw [hInDims] at hAllD hSumC
    obtain ⟨ts, hTsLookup, hElems⟩ := checkZeroCopyCConcatSlices_sound hInv hRead0 hLenEq hAllD hSlices
    let outT : Tensor UInt16 outDims := fun ch r col => evalConcatPixel outDims.h outDims.w ts ch.val r col
    have hInv' := liveStateMatch_cons_fresh (liveStateMatch_filter (fun e => lastUse e.1 > nodeIdx) hInv)
      hFreshV (regionValid_canonChw ⟨hc0, hh0, hw0⟩ (regionValid_base_dvd_64 hReg0V hLay0))
      ⟨buf, hRead0, fun ch r col => by simpa only [Nat.zero_add] using (hElems ch.val (hSumC.symm ▸ ch.isLt) r col).1⟩
      (fun hAN ch r col => (hElems ch.val (hSumC.symm ▸ ch.isLt) r col).2 hAN)
    exact dagCont_prepend_step (ts1 := []) rfl rfl (by simp only [evalDagNode, hTsLookup]; rfl) rfl rfl (fun _ => rfl) (hRec (domExt_cons hDom outId outDims outT) hInv' hRestVal)
  | error _ =>
    rw [hZc] at hVal'; clear hZc
    refine ebindTriple hVal' fun parentReg nextTaskId0 restTasks0 hMatVal hValAfterMat => eguardForbid hValAfterMat fun hNoOutParent hRestVal => ?_; clear hVal' hValAfterMat
    unfold validateDagMatCConcat at hMatVal
    cases hInIds : inIds with | nil => rw [hInIds] at hMatVal; cases hMatVal | cons v0 vs =>
    cases hInDims : inDims with | nil => rw [hInIds, hInDims] at hMatVal; cases hMatVal | cons d0 ds =>
    cases tasks with | nil => rw [hInIds, hInDims] at hMatVal; cases hMatVal | cons task0 tasks0 =>
    rw [hInIds, hInDims] at hMatVal; dsimp only at hMatVal
    refine ebindLive hInv hMatVal fun srcReg0 _ _ _ t0 ht0Lookup hSrcM0 hSrcN0 hM2 =>
      eguard hM2 fun hNorm0Ok hM3 => ebindPair hM3 fun dst0 stages0 hView0 hM4 =>
      eguardLayout hM4 fun hLay0 hM5 => eguardNotL2 hM5 fun hNotL2 hM6 => eguard hM6 fun hDst0Eq hM7 =>
      ebindDisj hM7 fun hDisj0 hStage0 hM9 => ebindPair hM9 fun nextTaskId' restTasks' hRestMat hPure => ?_
    cases hPure; clear hMatVal hM2 hM3 hM4 hM5 hM6 hM7 hM9
    rw [hInIds, hInDims] at hLenEq; rw [hInDims] at hAllD hSumC; rcases hAllD d0 (List.mem_cons_self ..) with ⟨hcD0, hhD0, hwD0⟩
    obtain ⟨hDst0V, st1, hStep0, hOuts1, hDstM0, hOutPres0, hFrame0⟩ := validateDagViewCopy_sound (hwx := hwx) (totalTasks := totalTasks) ⟨hcD0, hhD0 ▸ hh0, hwD0 ▸ hw0⟩ (hSrcN0 hNorm0Ok) hInv.1 hSrcM0 hView0
    rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hDst0Eq) hDstM0 with ⟨buf1, hRead1, hElem0⟩
    have hInv1 := liveStateMatch_frame hInv hOuts1 (fun _ h => h) hDisj0 hStage0 hFrame0
    let prev0 : Nat → Fin outDims.h → Fin outDims.w → UInt16 := fun ch' r col => if h : ch' < d0.c then t0 ⟨ch', h⟩ ⟨r.val, hhD0.symm ▸ r.isLt⟩ ⟨col.val, hwD0.symm ▸ col.isLt⟩ else 0x0000
    rcases validateDagMatCConcatRest_sound (hwx := hwx) (totalTasks := totalTasks) (prevVal := prev0) hNotL2 ⟨hc0, hh0, hw0⟩ (Nat.succ.inj hLenEq) (fun x hx => hAllD x (List.mem_cons_of_mem _ hx)) hInv1 hRead1
        (fun ch' hch' r col => by simp only [prev0, hch', ↓reduceDIte]; exact hElem0 ⟨ch', hch'⟩ ⟨r.val, hhD0.symm ▸ r.isLt⟩ ⟨col.val, hwD0.symm ▸ col.isLt⟩) hRestMat with
      ⟨tsRest, tsConsumedRest, stMid, bufMid, hTsRest, hTasksRest, hNextIdMid, hRunMid, hInvMid, hReadMid, hPrevMid, hRestMid, hNormRest, hInMid, hOutMid⟩
    let tsAll := ⟨d0, t0⟩ :: tsRest
    have hTsAll : lookupDagConcatInputs vEnv outDims.h outDims.w (v0 :: vs) (d0 :: ds) = some tsAll := by
      unfold lookupDagConcatInputs; rw [ht0Lookup, hTsRest]; exact dite_eq_left_of_eq_true (eq_true ⟨rfl, hhD0, hwD0⟩)
    let outT : Tensor UInt16 outDims := fun ch r col => evalConcatPixel outDims.h outDims.w tsAll ch.val r col
    dsimp only [cConcatSumC] at hSumC
    have hParentM : RegionMatches stMid ⟨dst0.target, ⟨.chw, dst0.port.base, surfPlane outDims, surfRow outDims⟩⟩ outDims outT :=
      ⟨bufMid, hReadMid, fun ch r col => by
        by_cases hlt : ch.val < d0.c
        · dsimp only [outT, tsAll]; rw [evalConcatPixel_cons_lt hlt hhD0 hwD0]; simpa only [prev0, hlt, ↓reduceDIte] using hPrevMid ch.val hlt r col
        · have hge := Nat.le_of_not_lt hlt; dsimp only [outT, tsAll]; rw [evalConcatPixel_cons_ge hlt]
          simpa only [Nat.add_sub_cancel' hge] using hRestMid (ch.val - d0.c) (Nat.sub_lt_left_of_lt_add hge (hSumC.symm ▸ ch.isLt)) r col⟩
    have hOutNorm : TensorNormed outDims outT := fun ch r col => by
      dsimp only [outT, tsAll]; by_cases hlt : ch.val < d0.c
      · rw [evalConcatPixel_cons_lt hlt hhD0 hwD0]; exact hSrcN0 hNorm0Ok _ _ _
      · rw [evalConcatPixel_cons_ge hlt]; exact hNormRest (ch.val - d0.c) r col
    have hInvMid' := liveStateMatch_cons_fresh (isNormed := true) (liveStateMatch_filter (fun e => lastUse e.1 > nodeIdx) hInvMid) hFreshV (regionValid_canonChw ⟨hc0, hh0, hw0⟩ (regionValid_base_dvd_64 hDst0V hLay0)) hParentM (fun _ => hOutNorm)
    exact dagCont_prepend_step (ts1 := task0 :: tsConsumedRest) (by rw [hTasksRest]; rfl) (by rw [hNextIdMid, add_len_cons])
      (by simp only [evalDagNode, hTsAll]; rfl) (by simp only [Machine.runTasksFrom, hStep0, bind, Except.bind]; exact hRunMid)
      (hInMid.trans hOutPres0.1) (fun hF => (hOutMid (hNoOutParent hF)).trans (hOutPres0.2.1 (hNoOutParent hF))) (hRec (domExt_cons hDom outId outDims outT) hInvMid' hRestVal)

private theorem dagCont_hwConcat {nodeIdx taskId : Nat} {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {inIds : List ValueId} {outId : ValueId} {inDims : List TensorDims} {outDims : TensorDims} {axis : Nat}
    {nds : List DagAneNode} {tasks : List DecodedTask} {loc : LiveLocMap} {st : ProgState} {res : α}
    (hndV : (DagAneNode.hwConcat inIds outId inDims outDims axis).Valid sEnv)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome) (hInv : LiveStateMatch out0 vEnv loc st)
    (hRec : DagRecTail hwx info out0 totalTasks lastUse finish forbidOutputSurf ((outId, outDims) :: sEnv) (nodeIdx + 1) nds res)
    (hVal : validateDagStepsWithCont hwx info out0 totalTasks lastUse finish nodeIdx taskId (.hwConcat inIds outId inDims outDims axis :: nds) tasks loc forbidOutputSurf = .ok res) :
    DagContPost hwx info out0 totalTasks finish forbidOutputSurf taskId vEnv (.hwConcat inIds outId inDims outDims axis :: nds) tasks st res := by
  rcases hndV with ⟨hc0, hh0, hw0, hFreshS, hAxis, _, hLenEq, hAllZip, hSumAx, hWAlign⟩
  have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
  have hAllD' : ∀ d ∈ inDims, 0 < d.c ∧ 0 < d.h ∧ 0 < d.w ∧ d.c = outDims.c ∧ (axis = 2 → d.w = outDims.w) ∧ (axis = 3 → d.h = outDims.h) := fun d hd => by
    obtain ⟨_, hm⟩ := mem_zip_right_of_len_eq hLenEq hd; exact (hAllZip _ hm).2
  have hMatCase : (do
    let (parentReg, nextTaskId, restTasks) ← validateDagMatHwConcat info out0 loc inIds inDims outDims axis taskId tasks
    if forbidOutputSurf then
      guardOk (match parentReg.target with | .outputSurf _ _ => false | _ => true)
        s!"DAG validator (task {taskId}): hwConcat output surface destination forbidden in this context"
    let pruned := loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx
    validateDagStepsWithCont hwx info out0 totalTasks lastUse finish (nodeIdx + 1) nextTaskId nds restTasks ((outId, parentReg, outDims, true) :: pruned) forbidOutputSurf) = .ok res →
    DagContPost hwx info out0 totalTasks finish forbidOutputSurf taskId vEnv (.hwConcat inIds outId inDims outDims axis :: nds) tasks st res := by
    intro hVal'
    refine ebindTriple hVal' fun parentReg nextTaskIdMid remAfterMat hMat hTail0 => eguardForbid hTail0 fun hNoOutP hRestVal => ?_; clear hVal' hTail0
    unfold validateDagMatHwConcat at hMat
    cases hInIds : inIds with | nil => rw [hInIds] at hMat; cases hMat | cons v0 vs =>
    cases hInDims : inDims with | nil => rw [hInIds, hInDims] at hMat; cases hMat | cons d0 ds =>
    cases tasks with | nil => rw [hInIds, hInDims] at hMat; cases hMat | cons task0 tasks0 =>
    rw [hInIds, hInDims] at hMat; dsimp only at hMat
    refine ebindLive hInv hMat fun srcReg0 _ _ _ t0 ht0Lookup hSrcM0 hSrcN0 hM2 =>
      eguard hM2 fun hNorm0Ok hM3 => eguard hM3 fun hNodup0 hM4 => eguardKind hM4 fun hCls0 hM5 =>
      ebindPair hM5 fun dst0 stages0 hView0 hM6 => eguardLayout hM6 fun hLay0 hM7 => eguardNotL2 hM7 fun hNotL2 hM8 =>
      eguard hM8 fun hDst0Eq hM9 => bd_ebind hM9 fun _ _ hM10 => ebindDisj hM10 fun hDisj0 hStage0 hM12 => ebindPair hM12 fun nextId' rem' hRestMat hPure => ?_
    cases hPure; clear hMat hM2 hM3 hM4 hM5 hM6 hM7 hM8 hM9 hM10 hM12
    rw [hInIds, hInDims] at hLenEq; rw [hInDims] at hAllD' hSumAx hWAlign; rcases hAllD' d0 (List.mem_cons_self ..) with ⟨hcD0, hhD0, hwD0, hDC0, hDW02, hDH03⟩
    obtain ⟨hDst0V, _, st1, hStep0Ne, hOuts1, hDstM0, hOutPres0, _, hFrame0⟩ := validateDagNeViewCopy_sound_exact ⟨hcD0, hhD0, hwD0⟩ hInv.1 hSrcM0 hView0
    rw [show (fun ch r col => neNorm (t0 ch r col)) = t0 from funext fun ch => funext fun r => funext fun col => hSrcN0 hNorm0Ok ch r col] at hDstM0
    have hStep0 : Machine.stepTask hwx info totalTasks taskId task0 st = .ok st1 := by rw [stepTask_of_nodup hNodup0, hCls0]; exact hStep0Ne
    rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hDst0Eq) hDstM0 with ⟨buf1, hRead1, hElem0⟩
    have hInv1 := liveStateMatch_frame hInv hOuts1 (fun _ h => h) hDisj0 hStage0 hFrame0
    have hBase64 : dst0.port.base % 64 = 0 := regionValid_base_dvd_64 hDst0V hLay0
    let step0 := if axis == 2 then d0.h else d0.w
    let prev0 : Fin outDims.c → Fin outDims.h → Fin outDims.w → UInt16 := fun ch r col =>
      if h2 : axis = 2 then if hlt : r.val < d0.h then t0 ⟨ch.val, hDC0.symm ▸ ch.isLt⟩ ⟨r.val, hlt⟩ ⟨col.val, (hDW02 h2).symm ▸ col.isLt⟩ else 0x0000
      else if hlt : col.val < d0.w then t0 ⟨ch.val, hDC0.symm ▸ ch.isLt⟩ ⟨r.val, (hDH03 (hAxis.resolve_left h2)).symm ▸ r.isLt⟩ ⟨col.val, hlt⟩ else 0x0000
    have hPrev0 : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w), (if axis = 2 then r.val else col.val) < step0 →
        buf1.getD ((MemPort.mk .chw dst0.port.base (surfPlane outDims) (surfRow outDims)).offset ch.val r.val col.val / 2) none = some (prev0 ch r col) := fun ch r col hlt => by
      rcases hAxis with rfl | rfl
      · simp only [step0, beq_self_eq_true, ↓reduceIte] at hlt; simp only [prev0, ↓reduceDIte, hlt]; exact hElem0 ⟨ch.val, hDC0.symm ▸ ch.isLt⟩ ⟨r.val, hlt⟩ ⟨col.val, (hDW02 rfl).symm ▸ col.isLt⟩
      · simp only [step0, three_beq_two, Bool.false_eq_true, ↓reduceIte, eq_false bd_three_ne_two] at hlt; simp only [prev0, eq_false bd_three_ne_two, ↓reduceDIte, hlt]; exact hElem0 ⟨ch.val, hDC0.symm ▸ ch.isLt⟩ ⟨r.val, (hDH03 rfl).symm ▸ r.isLt⟩ ⟨col.val, hlt⟩
    have hSumRest : step0 + hwConcatSumAxis axis ds ≤ (if axis = 2 then outDims.h else outDims.w) := by
      rcases hAxis with rfl | rfl
      · exact Nat.le_of_eq (by simpa only [hwConcatSumAxis, step0, beq_self_eq_true, ↓reduceIte] using hSumAx)
      · exact Nat.le_of_eq (by simpa only [hwConcatSumAxis, step0, three_beq_two, Bool.false_eq_true, eq_false bd_three_ne_two, ↓reduceIte] using hSumAx)
    have hWAlignRest : axis = 3 → wConcatPrefixAligned step0 ds = true := fun h3 => by
      subst h3; have hWA := hWAlign rfl; unfold wConcatPrefixAligned at hWA; simp only [Bool.and_eq_true, Nat.zero_add] at hWA
      simpa only [step0, three_beq_two, Bool.false_eq_true, ↓reduceIte] using hWA.2
    rcases validateDagMatHwConcatRest_sound (hwx := hwx) (totalTasks := totalTasks) hAxis hNotL2 hBase64 ⟨hc0, hh0, hw0⟩ (Nat.succ.inj hLenEq)
        (fun x hx => hAllD' x (List.mem_cons_of_mem _ hx)) hSumRest hWAlignRest hInv1 hRead1 hPrev0 hRestMat with
      ⟨tsRest, tsConsumedRest, stMid, bufMid, hTsRest, hTasksRest, hNextIdMid, hRunMid, hInvMid, hReadMid, hPrevMid, hRestMid, hNormRest, hInMid, hOutMid⟩
    clear hView0 hStep0Ne hOuts1 hDstM0 hFrame0 hElem0 hInv1 hPrev0 hRestMat hDisj0 hStage0 hDst0Eq
    let tsAll := ⟨d0, t0⟩ :: tsRest
    have hTsAll := lookupDagHwConcatInputs_cons hAxis hDC0 hDW02 hDH03 ht0Lookup hTsRest
    let outT : Tensor UInt16 outDims := fun ch r col => evalHwConcatPixel axis outDims tsAll ch r col (if axis == 2 then r.val else col.val)
    have hParentM : RegionMatches stMid ⟨dst0.target, ⟨.chw, dst0.port.base, surfPlane outDims, surfRow outDims⟩⟩ outDims outT :=
      ⟨bufMid, hReadMid, fun ch r col => by
        dsimp only [outT, tsAll]; rw [evalHwConcatPixel_cons_step hAxis hDC0 hDW02 hDH03]
        rcases hAxis with rfl | rfl
        · simp only [beq_self_eq_true, ↓reduceIte, ↓reduceDIte]
          by_cases hlt : r.val < d0.h
          · simp only [hlt, ↓reduceDIte]; simpa only [prev0, hlt, ↓reduceDIte] using hPrevMid ch r col (by simpa only [step0, beq_self_eq_true, ↓reduceIte] using hlt)
          · simp only [hlt, ↓reduceDIte]; have hSum2 : d0.h + hwConcatSumAxis 2 ds = outDims.h := by simpa only [hwConcatSumAxis, beq_self_eq_true, ↓reduceIte] using hSumAx
            simpa only [step0, beq_self_eq_true, ↓reduceIte] using hRestMid ch r col (by simpa only [step0, beq_self_eq_true, ↓reduceIte] using Nat.le_of_not_lt hlt) (by simp only [step0, beq_self_eq_true, ↓reduceIte, hSum2, r.isLt])
        · simp only [three_beq_two, Bool.false_eq_true, ↓reduceIte, eq_false bd_three_ne_two, ↓reduceDIte]
          by_cases hlt : col.val < d0.w
          · simp only [hlt, ↓reduceDIte]; simpa only [prev0, eq_false bd_three_ne_two, hlt, ↓reduceDIte] using hPrevMid ch r col (by simpa only [step0, three_beq_two, Bool.false_eq_true, eq_false bd_three_ne_two, ↓reduceIte] using hlt)
          · simp only [hlt, ↓reduceDIte]; have hSum3 : d0.w + hwConcatSumAxis 3 ds = outDims.w := by simpa only [hwConcatSumAxis, three_beq_two, Bool.false_eq_true, eq_false bd_three_ne_two, ↓reduceIte] using hSumAx
            simpa only [step0, three_beq_two, Bool.false_eq_true, eq_false bd_three_ne_two, ↓reduceIte] using hRestMid ch r col (by simpa only [step0, three_beq_two, Bool.false_eq_true, eq_false bd_three_ne_two, ↓reduceIte] using Nat.le_of_not_lt hlt) (by simp only [step0, three_beq_two, Bool.false_eq_true, eq_false bd_three_ne_two, ↓reduceIte, hSum3, col.isLt])⟩
    have hInvMid' := liveStateMatch_cons_fresh (isNormed := true) (liveStateMatch_filter (fun e => lastUse e.1 > nodeIdx) hInvMid) hFreshV (regionValid_canonChw ⟨hc0, hh0, hw0⟩ hBase64) hParentM (fun _ ch r col => neNorm_evalHwConcatPixel_cons hAxis hDC0 hDW02 hDH03 (hSrcN0 hNorm0Ok) hNormRest ch r col _)
    exact dagCont_prepend_step (ts1 := task0 :: tsConsumedRest) (by rw [hTasksRest]; rfl) (by rw [hNextIdMid, add_len_cons])
      (by simp only [evalDagNode, hTsAll]; rfl) (by simp only [Machine.runTasksFrom, hStep0, bind, Except.bind]; exact hRunMid)
      (hInMid.trans hOutPres0.1) (fun hF => (hOutMid (hNoOutP hF)).trans (hOutPres0.2.1 (hNoOutP hF))) (hRec (domExt_cons hDom outId outDims outT) hInvMid' hRestVal)
  rcases hAxis with rfl | rfl
  · have hVal' := (validateDagStepsWithCont.eq_def ..).symm.trans hVal
    simp only [show ((2 : Nat) == 3) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hVal'
    exact hMatCase hVal'
  · let zcRes : Except String α := do
      let (parentReg, allNorm) ← validateDagZeroCopyWConcat loc inIds inDims outDims taskId
      let pruned := loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx
      validateDagStepsWithCont hwx info out0 totalTasks lastUse finish (nodeIdx + 1) taskId nds tasks ((outId, parentReg, outDims, allNorm) :: pruned) forbidOutputSurf
    have hVal' : (match zcRes with
      | .ok r => Except.ok r
      | .error _ => do
        let (parentReg, nextTaskId, restTasks) ← validateDagMatHwConcat info out0 loc inIds inDims outDims 3 taskId tasks
        if forbidOutputSurf then
          guardOk (match parentReg.target with | .outputSurf _ _ => false | _ => true)
            s!"DAG validator (task {taskId}): hwConcat output surface destination forbidden in this context"
        let pruned := loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx
        validateDagStepsWithCont hwx info out0 totalTasks lastUse finish (nodeIdx + 1) nextTaskId nds restTasks ((outId, parentReg, outDims, true) :: pruned) forbidOutputSurf) = .ok res := by
      have h0 := (validateDagStepsWithCont.eq_def ..).symm.trans hVal
      simp only [beq_self_eq_true, ↓reduceIte] at h0; exact h0
    clear hVal
    cases hZc : zcRes with
    | error _ => rw [hZc] at hVal'; exact hMatCase hVal'
    | ok rZc =>
      rw [hZc] at hVal'; cases hVal'; dsimp only [zcRes] at hZc
      refine ebindPair hZc fun parentReg allNorm hZcVal hRestVal => ?_; clear hZc
      unfold validateDagZeroCopyWConcat at hZcVal
      cases hInIds : inIds with | nil => rw [hInIds] at hZcVal; cases hZcVal | cons v0 vs =>
      cases hInDims : inDims with | nil => rw [hInIds, hInDims] at hZcVal; cases hZcVal | cons d0 ds =>
      rw [hInIds, hInDims] at hZcVal; dsimp only at hZcVal
      refine ebindLive hInv hZcVal fun reg0 norm0 _ hReg0V _ _ hReg0M _ hZ2 =>
        eguardLayout hZ2 fun hLay0 hZ3 => bd_ebind hZ3 fun _ _ hZ4 => bd_ebind hZ4 fun allNorm' hSlices hPure => ?_
      cases hPure; clear hZcVal hZ2 hZ3 hZ4; rcases hReg0M with ⟨buf, hRead0, _⟩
      rw [hInIds, hInDims] at hLenEq; rw [hInDims] at hAllD' hSumAx
      have hAllD3 : ∀ d ∈ d0 :: ds, 0 < d.c ∧ 0 < d.h ∧ 0 < d.w ∧ d.c = outDims.c ∧ d.h = outDims.h := fun d hd => by
        rcases hAllD' d hd with ⟨h1, h2, h3, h4, _, h6⟩; exact ⟨h1, h2, h3, h4, h6 rfl⟩
      obtain ⟨ts, hTsLookup, hElems⟩ := checkZeroCopyWConcatSlices_sound hInv hRead0 hLenEq hAllD3 hSlices
      have hSum3 : hwConcatSumAxis 3 (d0 :: ds) = outDims.w := by
        simpa only [eq_false bd_three_ne_two, ↓reduceIte] using hSumAx
      let outT : Tensor UInt16 outDims := fun ch r col => evalHwConcatPixel 3 outDims ts ch r col col.val
      have hInv' := liveStateMatch_cons_fresh (liveStateMatch_filter (fun e => lastUse e.1 > nodeIdx) hInv)
        hFreshV (regionValid_canonChw ⟨hc0, hh0, hw0⟩ (regionValid_base_dvd_64 hReg0V hLay0))
        ⟨buf, hRead0, fun ch r col => by simpa only [Nat.sub_zero] using (hElems ch r col (Nat.zero_le _) (by rw [Nat.zero_add, hSum3]; exact col.isLt)).1⟩
        (fun hAN ch r col => by simpa only [Nat.sub_zero] using (hElems ch r col (Nat.zero_le _) (by rw [Nat.zero_add, hSum3]; exact col.isLt)).2 hAN)
      exact dagCont_prepend_step (ts1 := []) rfl rfl
        (by simp only [evalDagNode, hTsLookup, three_beq_two, Bool.false_eq_true, ↓reduceIte]; rfl)
        rfl rfl (fun _ => rfl) (hRec (domExt_cons hDom outId outDims outT) hInv' hRestVal)

private theorem dagCont_reshape {nodeIdx taskId : Nat} {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {inId outId : ValueId} {inDims outDims : TensorDims} {applyNorm : Bool}
    {nds : List DagAneNode} {tasks : List DecodedTask} {loc : LiveLocMap} {st : ProgState} {res : α}
    (hndV : (DagAneNode.reshape inId outId inDims outDims applyNorm).Valid sEnv)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome) (hInv : LiveStateMatch out0 vEnv loc st)
    (hRec : DagRecTail hwx info out0 totalTasks lastUse finish forbidOutputSurf ((outId, outDims) :: sEnv) (nodeIdx + 1) nds res)
    (hVal : validateDagStepsWithCont hwx info out0 totalTasks lastUse finish nodeIdx taskId (.reshape inId outId inDims outDims applyNorm :: nds) tasks loc forbidOutputSurf = .ok res) :
    DagContPost hwx info out0 totalTasks finish forbidOutputSurf taskId vEnv (.reshape inId outId inDims outDims applyNorm :: nds) tasks st res := by
  let nd := DagAneNode.reshape inId outId inDims outDims applyNorm
  let zcRes : Except String α := do
    let (outReg, srcNorm) ← validateDagZeroCopyReshape loc inId inDims outDims applyNorm taskId
    let pruned := loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx
    validateDagStepsWithCont hwx info out0 totalTasks lastUse finish (nodeIdx + 1) taskId nds tasks ((outId, outReg, outDims, srcNorm) :: pruned) forbidOutputSurf
  have hVal' : (match zcRes with
    | .ok r => Except.ok r
    | .error _ =>
      match tasks with
      | task :: restTasks => do
        let loc' ← validateDagStep hwx info out0 totalTasks lastUse nodeIdx taskId nd task loc forbidOutputSurf
        validateDagStepsWithCont hwx info out0 totalTasks lastUse finish (nodeIdx + 1) (taskId + 1) nds restTasks loc' forbidOutputSurf
      | [] => .error s!"DAG validator (task {taskId}): missing task for materialized reshape") = .ok res :=
    (validateDagStepsWithCont.eq_def ..).symm.trans hVal
  clear hVal
  cases hZc : zcRes with
  | ok rZc =>
    rw [hZc] at hVal'; cases hVal'; dsimp only [zcRes] at hZc
    rcases hndV with ⟨hc0, hh0, hw0, hFreshS, _, hic0, hih0, hiw0, hCount⟩
    have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
    refine ebindPair hZc fun outReg srcNorm hZcVal hRestVal => ?_; clear hZc
    obtain ⟨hOutV, t, htLookup, hOutM, hOutN⟩ := validateDagZeroCopyReshape_sound ⟨hic0, hih0, hiw0⟩ ⟨hc0, hh0, hw0⟩ hCount hInv hZcVal
    exact dagCont_prepend_step (ts1 := []) rfl rfl
      (by dsimp only [evalDagNode]; rw [htLookup]; dsimp only; rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, hic0, hih0, hiw0, hCount⟩)])
      rfl rfl (fun _ => rfl)
      (hRec (domExt_cons hDom outId outDims _) (liveStateMatch_cons_fresh (liveStateMatch_filter (fun e => lastUse e.1 > nodeIdx) hInv) hFreshV hOutV hOutM hOutN) hRestVal)
  | error _ =>
    rw [hZc] at hVal'; clear hZc
    cases tasks with | nil => cases hVal' | cons _ _ => exact dagCont_single_step hndV hDom hInv hRec hVal'

private theorem dagCont_transpose {nodeIdx taskId : Nat} {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {inId outId : ValueId} {inDims outDims : TensorDims} {perm : Array Nat}
    {nds : List DagAneNode} {tasks : List DecodedTask} {loc : LiveLocMap} {st : ProgState} {res : α}
    (hndV : (DagAneNode.transpose inId outId inDims outDims perm).Valid sEnv)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome) (hInv : LiveStateMatch out0 vEnv loc st)
    (hRec : DagRecTail hwx info out0 totalTasks lastUse finish forbidOutputSurf ((outId, outDims) :: sEnv) (nodeIdx + 1) nds res)
    (hVal : validateDagStepsWithCont hwx info out0 totalTasks lastUse finish nodeIdx taskId (.transpose inId outId inDims outDims perm :: nds) tasks loc forbidOutputSurf = .ok res) :
    DagContPost hwx info out0 totalTasks finish forbidOutputSurf taskId vEnv (.transpose inId outId inDims outDims perm :: nds) tasks st res := by
  rcases hndV with ⟨hc0, hh0, hw0, hFreshS, _, hic0, hih0, hiw0, _⟩
  have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
  have hVal' := (validateDagStepsWithCont.eq_def ..).symm.trans hVal; clear hVal
  cases tasks with | nil => cases hVal' | cons task restTasks =>
  dsimp only at hVal'
  refine eguard hVal' fun hNodupB h1 =>
    ebindLive hInv h1 fun srcReg _ _ _ t htLookup hSrcM hSrcN h2 =>
    eguard h2 fun hNormOk h3 => eguardKind h3 fun hCls h4 =>
    ebindPair h4 fun dst stages hTr h5 =>
    eguardForbid h5 fun hNoOutF h6 =>
    bd_ebind h6 fun _ hDisjS h7 => bd_ebind h7 fun _ hStageAll hRestVal => ?_
  clear hVal' h1 h2 h3 h4 h5 h6 h7
  obtain ⟨hDstV, hOutNorm, st', hStepNe, hOuts', hDstM, hOutPres, hFrameS⟩ :=
    validateDagTranspose_sound ⟨hic0, hih0, hiw0⟩ ⟨hc0, hh0, hw0⟩ (hSrcN hNormOk) hInv.1 hSrcM hTr
  have hStep : Machine.stepTask hwx info totalTasks taskId task st = .ok st' := by
    rw [stepTask_of_nodup hNodupB, hCls]; exact hStepNe
  have hInv' := liveStateMatch_after_strided_step (lastUse := lastUse) (nodeIdx := nodeIdx)
    hInv hFreshV hOuts' hDstV hDstM hOutNorm hFrameS hDisjS hStageAll
  exact dagCont_prepend_step (ts1 := [task]) rfl rfl
    (by simp only [evalDagNode, htLookup, ↓reduceDIte])
    (by simp only [Machine.runTasksFrom, hStep, bind, Except.bind])
    hOutPres.1 (fun hF => hOutPres.2.1 (hNoOutF hF))
    (hRec (domExt_cons hDom outId outDims _) hInv' hRestVal)

private theorem dagCont_slice4D {nodeIdx taskId : Nat} {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {inId outId : ValueId} {inDims outDims : TensorDims} {c0 h0 w0 cStep hStep : Nat}
    {nds : List DagAneNode} {tasks : List DecodedTask} {loc : LiveLocMap} {st : ProgState} {res : α}
    (hndV : (DagAneNode.slice4D inId outId inDims outDims c0 h0 w0 cStep hStep).Valid sEnv)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome) (hInv : LiveStateMatch out0 vEnv loc st)
    (hRec : DagRecTail hwx info out0 totalTasks lastUse finish forbidOutputSurf ((outId, outDims) :: sEnv) (nodeIdx + 1) nds res)
    (hVal : validateDagStepsWithCont hwx info out0 totalTasks lastUse finish nodeIdx taskId (.slice4D inId outId inDims outDims c0 h0 w0 cStep hStep :: nds) tasks loc forbidOutputSurf = .ok res) :
    DagContPost hwx info out0 totalTasks finish forbidOutputSurf taskId vEnv (.slice4D inId outId inDims outDims c0 h0 w0 cStep hStep :: nds) tasks st res := by
  let nd := DagAneNode.slice4D inId outId inDims outDims c0 h0 w0 cStep hStep
  let zcRes : Except String α := do
    let (subReg, srcNorm) ← validateDagHSliceSubview loc inId inDims outDims c0 h0 w0 cStep hStep taskId
    let pruned := loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx
    validateDagStepsWithCont hwx info out0 totalTasks lastUse finish (nodeIdx + 1) taskId nds tasks ((outId, subReg, outDims, srcNorm) :: pruned) forbidOutputSurf
  have hVal' : (match zcRes with
    | .ok r => Except.ok r
    | .error _ =>
      match tasks with
      | task :: restTasks => do
        let loc' ← validateDagStep hwx info out0 totalTasks lastUse nodeIdx taskId nd task loc forbidOutputSurf
        validateDagStepsWithCont hwx info out0 totalTasks lastUse finish (nodeIdx + 1) (taskId + 1) nds restTasks loc' forbidOutputSurf
      | [] => .error s!"DAG validator (task {taskId}): missing task for materialized slice4D") = .ok res :=
    (validateDagStepsWithCont.eq_def ..).symm.trans hVal
  clear hVal
  cases hZc : zcRes with
  | ok rZc =>
    rw [hZc] at hVal'; cases hVal'; dsimp only [zcRes] at hZc
    rcases hndV with ⟨hc0, hh0, hw0, hFreshS, _, _, _, _, _, _, _, _, _, hCB, hHB, hWB⟩
    have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
    refine ebindPair hZc fun subReg srcNorm hSubVal hRestVal => ?_; clear hZc
    obtain ⟨hSubV, t, htLookup, hSubM, hSubN⟩ := validateDagHSliceSubview_sound ⟨hc0, hh0, hw0⟩ hCB hHB hWB hInv hSubVal
    exact dagCont_prepend_step (ts1 := []) rfl rfl
      (by dsimp only [evalDagNode]; rw [htLookup]; dsimp only; rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, hCB, hHB, hWB⟩)])
      rfl rfl (fun _ => rfl)
      (hRec (domExt_cons hDom outId outDims _) (liveStateMatch_cons_fresh (liveStateMatch_filter (fun e => lastUse e.1 > nodeIdx) hInv) hFreshV hSubV hSubM hSubN) hRestVal)
  | error _ =>
    rw [hZc] at hVal'; clear hZc
    cases tasks with | nil => cases hVal' | cons _ _ => exact dagCont_single_step hndV hDom hInv hRec hVal'

private theorem dagCont_neConv_sok {nodeIdx taskId : Nat} {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {inId outId : ValueId} {inDims outDims : TensorDims} {kh kw sy sx pt pl : Nat}
    {weights : Array UInt16} {bias? : Option (Array UInt16)} {act : ConvActDesc}
    {nds : List DagAneNode} {task0 : DecodedTask} {rest0 : List DecodedTask} {loc : LiveLocMap} {st : ProgState} {res : α}
    (hndV : (DagAneNode.neConv inId outId inDims outDims kh kw sy sx pt pl false weights bias? act 1 1 false).Valid sEnv)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome) (hInv : LiveStateMatch out0 vEnv loc st)
    (hRec : DagRecTail hwx info out0 totalTasks lastUse finish forbidOutputSurf ((outId, outDims) :: sEnv) (nodeIdx + 1) nds res)
    (hVal2 : (do
      let (srcReg, srcD, _) ← requireSome (lookupLoc loc inId) s!"DAG validator (task {taskId}): SOK conv input value {inId} is not live"
      guardOk (decide (srcD = inDims)) s!"DAG validator (task {taskId}): SOK conv input value {inId} dims mismatch"
      let (slices, afterConvId, afterConvTasks) ← collectSokConvSlices hwx info out0 totalTasks inDims outDims kh kw sy sx pt pl weights bias? act srcReg loc 0 taskId (task0 :: rest0) [] [] forbidOutputSurf
      sokFinishM hwx info out0 totalTasks lastUse finish forbidOutputSurf nodeIdx taskId afterConvId outId outDims nds afterConvTasks loc slices) = .ok res) :
    DagContPost hwx info out0 totalTasks finish forbidOutputSurf taskId vEnv (.neConv inId outId inDims outDims kh kw sy sx pt pl false weights bias? act 1 1 false :: nds) (task0 :: rest0) st res := by
  rcases hndV with ⟨hc0, hh0, hw0, hFreshS, _, hInC, hInH, hInW, _, _, _, _, hSy, hSx, _, _, _, _, _, _, _, _, _, hWSz, hBSz, hActV, hEffSome⟩
  simp only [Nat.mul_one] at hWSz hBSz hEffSome
  cases hEff : effectiveConvBias? outDims.c bias? act with
  | none => rw [hEff] at hEffSome; cases hEffSome
  | some effBias? =>
    dsimp only at hVal2
    refine ebindLive hInv hVal2 fun srcReg srcNorm hLocMem _ t htLookup _ _ hV4 => ebindTriple hV4 fun slices afterConvId afterConvTasks hCollect hV5 => ?_; clear hVal2 hV4
    rcases collectSokConvSlices_sound ⟨hc0, hh0, hw0⟩ ⟨hInC, hInH, hInW⟩ hSy hSx hActV hEff
        (by simpa only [Bool.false_eq_true, ↓reduceIte, Nat.mul_assoc] using hWSz) hBSz ⟨inId, srcNorm, hLocMem, htLookup⟩
        (task0 :: rest0) (cOff := 0) (acc := []) hInv (fun _ _ _ hm => by cases hm) rfl (fun _ _ _ hm => by cases hm) hCollect with
      ⟨tsConv, stConv, hTasksConv, hAfterConvId, hRunConv, hInvConv, hSlicesM, hPart, hInConv, hOutConv⟩
    exact dagCont_sok_finish ⟨hc0, hh0, hw0⟩ hDom (lookupDagVal_none_of_shape_none hDom hFreshS)
      (by simp only [evalDagNode, htLookup, Nat.mul_one, hEff, ↓reduceDIte, Nat.div_one, Nat.mod_one, Nat.add_zero]; rfl)
      (fun _ _ _ => neNorm_convActDesc hActV (neNorm_q15ToFp16 _)) hTasksConv hAfterConvId hRunConv hInvConv hSlicesM hPart hInConv hOutConv hRec hV5

private theorem dagCont_neConvQuant_sok {nodeIdx taskId : Nat} {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {inId outId : ValueId} {inDims outDims : TensorDims} {kh kw pt pl : Nat}
    {qWeights : QuantConvWeights} {bias? : Option (Array UInt16)} {act : ConvActDesc}
    {nds : List DagAneNode} {task0 : DecodedTask} {rest0 : List DecodedTask} {loc : LiveLocMap} {st : ProgState} {res : α}
    (hndV : (DagAneNode.neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act).Valid sEnv)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome) (hInv : LiveStateMatch out0 vEnv loc st)
    (hRec : DagRecTail hwx info out0 totalTasks lastUse finish forbidOutputSurf ((outId, outDims) :: sEnv) (nodeIdx + 1) nds res)
    (hVal2 : (do
      let (srcReg, srcD, _) ← requireSome (lookupLoc loc inId) s!"DAG validator (task {taskId}): SOK quant conv input value {inId} is not live"
      guardOk (decide (srcD = inDims)) s!"DAG validator (task {taskId}): SOK quant conv input value {inId} dims mismatch"
      let forcedBShift? ← match qWeights, bias? with
        | .int _ _ storedScales scalePexp _ fbs?, some b => let (bShift, _) ← Vane.Quant.foldQuantBiasesExact storedScales scalePexp b fbs?; pure (some bShift)
        | _, _ => pure none
      let (slices, afterConvId, afterConvTasks) ← collectSokQuantConvSlices hwx info out0 totalTasks inDims outDims kh kw pt pl qWeights bias? forcedBShift? act srcReg loc 0 taskId (task0 :: rest0) [] [] forbidOutputSurf
      sokFinishM hwx info out0 totalTasks lastUse finish forbidOutputSurf nodeIdx taskId afterConvId outId outDims nds afterConvTasks loc slices) = .ok res) :
    DagContPost hwx info out0 totalTasks finish forbidOutputSurf taskId vEnv (.neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act :: nds) (task0 :: rest0) st res := by
  rcases hndV with ⟨hc0, hh0, hw0, hFreshS, _, _, _, _, _, _, _, hQWValid, hBiasOk, hActV, _⟩
  have hBSz : ∀ b, bias? = some b → b.size = outDims.c := fun b hb => by subst hb; unfold neConvQuantBiasOk at hBiasOk; simp only [Bool.and_eq_true, beq_iff_eq] at hBiasOk; exact hBiasOk.1.1
  dsimp only at hVal2
  refine ebindLive hInv hVal2 fun srcReg srcNorm hLocMem _ t htLookup _ _ hV4 => ?_; clear hVal2
  let kTail := fun forcedBShift? => do
    let (slices, afterConvId, afterConvTasks) ← collectSokQuantConvSlices hwx info out0 totalTasks inDims outDims kh kw pt pl qWeights bias? forcedBShift? act srcReg loc 0 taskId (task0 :: rest0) [] [] forbidOutputSurf
    sokFinishM hwx info out0 totalTasks lastUse finish forbidOutputSurf nodeIdx taskId afterConvId outId outDims nds afterConvTasks loc slices
  obtain ⟨forcedBShift?, hForcedProp, hVal4b⟩ : ∃ forcedBShift?,
      (match (generalizing := false) qWeights, bias? with
        | .int _ _ storedScales scalePexp _ fbs?, some b => ∃ bShift folded, Vane.Quant.foldQuantBiasesExact storedScales scalePexp b fbs? = .ok (bShift, folded) ∧ forcedBShift? = some bShift
        | _, _ => forcedBShift? = none) ∧ kTail forcedBShift? = .ok res := by
    cases hQW : qWeights <;> cases hbi : bias? <;> simp only [hQW, hbi] at hV4 ⊢
    · exact ⟨none, rfl, by simpa only [kTail, hQW, hbi, pure, Except.pure, bind, Except.bind] using hV4⟩
    · exact ⟨none, rfl, by simpa only [kTail, hQW, hbi, pure, Except.pure, bind, Except.bind] using hV4⟩
    · exact ⟨none, rfl, by simpa only [kTail, hQW, hbi, pure, Except.pure, bind, Except.bind] using hV4⟩
    · exact ebindPair hV4 fun bShift folded hFold hNext => ⟨some bShift, ⟨bShift, folded, hFold, rfl⟩, by simpa only [kTail, hQW, hbi, pure, Except.pure, bind, Except.bind] using hNext⟩
  clear hV4; refine ebindTriple hVal4b fun slices afterConvId afterConvTasks hCollect hV5 => ?_; clear hVal4b
  obtain ⟨fullOutT, hEvalQ⟩ := evalNeConvQuantTensor_isSome (inDims := inDims) (outDims := outDims) (kh := kh) (kw := kw) (pt := pt) (pl := pl) (act := act) hBiasOk t
  rcases collectSokQuantConvSlices_sound ⟨hc0, hh0, hw0⟩ hActV hQWValid hBSz hEvalQ hForcedProp ⟨inId, srcNorm, hLocMem, htLookup⟩
      (task0 :: rest0) (cOff := 0) (acc := []) hInv (fun _ _ _ hm => by cases hm) rfl (fun _ _ _ hm => by cases hm) hCollect with
    ⟨tsConv, stConv, hTasksConv, hAfterConvId, hRunConv, hInvConv, hSlicesM, hPart, hInConv, hOutConv⟩
  exact dagCont_sok_finish ⟨hc0, hh0, hw0⟩ hDom (lookupDagVal_none_of_shape_none hDom hFreshS)
    (by simp only [evalDagNode, htLookup, hEvalQ, ↓reduceDIte]; rfl) (neNorm_evalNeConvQuantTensor hActV hEvalQ)
    hTasksConv hAfterConvId hRunConv hInvConv hSlicesM hPart hInConv hOutConv hRec hV5

private theorem dagCont_matmulGroup {nodeIdx taskId : Nat} {sEnv sEnvOut : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {aId bId outId joinOutId : ValueId} {heads m k n m0 totalM : Nat} {scaleBits : UInt16}
    {nds remNds : List DagAneNode} {slices : List (ValueId × Nat × Nat)} {tasks : List DecodedTask} {loc : LiveLocMap} {st : ProgState} {res : α}
    (hndV : (DagAneNode.neMatmul aId bId outId heads m k n m0 totalM scaleBits).Valid sEnv)
    (hrestV : DagNodesValid ((outId, { c := heads * m, h := 1, w := n }) :: sEnv) nds sEnvOut)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome) (hInv : LiveStateMatch out0 vEnv loc st)
    (hSplit : splitMatmulSliceGroup aId bId heads k n totalM scaleBits 0 [] (.neMatmul aId bId outId heads m k n m0 totalM scaleBits :: nds) = some (slices, joinOutId, remNds))
    (hRec : ∀ {sEnvAfterJoin}, DagNodesValid sEnvAfterJoin remNds sEnvOut →
      DagRecTail hwx info out0 totalTasks lastUse finish forbidOutputSurf sEnvAfterJoin (nodeIdx + slices.length + 1) remNds res)
    (hVal : (do
      let joinNodeIdx := nodeIdx + slices.length
      guardOk (slices.all fun s => lastUse s.1 == joinNodeIdx) s!"DAG validator (task {taskId}): multi-slice neMatmul intermediate slice escapes matmulJoin"
      let (aReg, aD, _) ← requireSome (lookupLoc loc aId) s!"DAG validator (task {taskId}): multi-slice neMatmul input A value {aId} is not live"
      let (bReg, bD, _) ← requireSome (lookupLoc loc bId) s!"DAG validator (task {taskId}): multi-slice neMatmul input B value {bId} is not live"
      guardOk (decide (aD = ({ c := heads * totalM, h := 1, w := k } : TensorDims) ∧ bD = ({ c := heads * k, h := 1, w := n } : TensorDims))) s!"DAG validator (task {taskId}): multi-slice neMatmul input dims mismatch"
      let (parentReg, nextTaskId, remTasks) ← validateMatmulSlices info out0 totalTasks heads k n totalM scaleBits aReg bReg loc taskId slices tasks forbidOutputSurf
      let outDims : TensorDims := { c := heads * totalM, h := 1, w := n }
      let pruned := loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > joinNodeIdx
      validateDagStepsWithCont hwx info out0 totalTasks lastUse finish (joinNodeIdx + 1) nextTaskId remNds remTasks ((joinOutId, parentReg, outDims, true) :: pruned) forbidOutputSurf) = .ok res) :
    DagContPost hwx info out0 totalTasks finish forbidOutputSurf taskId vEnv (.neMatmul aId bId outId heads m k n m0 totalM scaleBits :: nds) tasks st res := by
  dsimp only at hVal
  refine eguard hVal fun hLastUseB hV1 => ebindLive2 hInv hV1 (fun _ _ => of_decide_eq_true) fun aReg bReg _ _ hMemA hMemB hAV hBV ta tb htaLu htbLu hAM hBM hV4 =>
    ebindTriple hV4 fun parentReg afterMmId afterMmTasks hMmVal hRestVal => ?_; clear hVal hV1 hV4; dsimp only at hRestVal
  have hLastUse : ∀ s ∈ slices, lastUse s.1 = nodeIdx + slices.length := fun s hs => beq_iff_eq.mp (List.all_eq_true.mp hLastUseB s hs)
  rcases hndV with ⟨hHPos, hm1, hM2, hKPos, hNPos, hmBound, hB2, hF2, hL2, hL3⟩
  have hTotPos : 0 < totalM := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans hm1 (Nat.le_add_left m m0))) hmBound
  rcases splitMatmulSliceGroup_props (acc := []) (expM0 := 0) rfl hSplit with ⟨suf, hSufEq, _, hPart, hNdsEq⟩
  simp only [List.reverse_nil, List.nil_append] at hSufEq; subst hSufEq
  let sliceNodes := slices.map fun s => DagAneNode.neMatmul aId bId s.1 heads s.2.2 k n s.2.1 totalM scaleBits
  let joinNode := DagAneNode.matmulJoin (slices.map (·.1)) joinOutId heads totalM n (slices.map (·.2.2))
  have hNdsEq' : DagAneNode.neMatmul aId bId outId heads m k n m0 totalM scaleBits :: nds = (sliceNodes ++ [joinNode]) ++ remNds := by rw [hNdsEq, List.append_assoc]; rfl
  have hAllV : DagNodesValid sEnv ((sliceNodes ++ [joinNode]) ++ remNds) sEnvOut := by rw [← hNdsEq']; exact ⟨⟨hHPos, hm1, hM2, hKPos, hNPos, hmBound, hB2, hF2, hL2, hL3⟩, hrestV⟩
  obtain ⟨sEnvAfterJoin, hGroupV, hRemV⟩ := dagNodesValid_append_elim hAllV
  obtain ⟨sEnvMid, hSlV, hJoinV, _⟩ := dagNodesValid_append_elim hGroupV
  obtain ⟨hParentV, hOutNorm, tsMm, stMm, hTasksMm, hAfterMmId, hRunMm, hInvMm, hParentM, hInMm, hOutMm⟩ :=
    validateMatmulSlices_sound (hwx := hwx) ⟨hHPos, hTotPos, hKPos, hNPos⟩ hInv hAM hBM hAV hBV (List.mem_map.mpr ⟨_, hMemA, rfl⟩) (List.mem_map.mpr ⟨_, hMemB, rfl⟩) hPart hMmVal
  obtain ⟨vEnvMid, hEvGroup, hDomAfterJoin, hPresGroup⟩ := evalDagNodes_matmulSliceGroup ⟨hHPos, hTotPos, hKPos, hNPos⟩ hGroupV hDom htaLu htbLu hPart
  let outDims : TensorDims := { c := heads * totalM, h := 1, w := n }
  let fullOutT : Tensor UInt16 outDims := fun outCh _ ni =>
    let bi := outCh.val / totalM; let row := outCh.val % totalM
    have hbi : bi < heads := Nat.div_lt_of_lt_mul (Nat.mul_comm heads totalM ▸ (outCh.isLt : outCh.val < heads * totalM))
    evalNeMatmulCell k scaleBits
      (fun ki => if hki : ki < k then ta ⟨bi * totalM + row, mul_add_lt_mul hbi (Nat.mod_lt _ hTotPos)⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩ else 0x0000)
      (fun ki => if hki : ki < k then tb ⟨bi * k + ki, mul_add_lt_mul hbi hki⟩ ⟨0, Nat.zero_lt_one⟩ ni else 0x0000)
  have hInvAfterJoin : LiveStateMatch out0 ((joinOutId, ⟨outDims, fullOutT⟩) :: vEnvMid)
      ((joinOutId, parentReg, outDims, true) :: loc.filter (fun e => lastUse e.1 > nodeIdx + slices.length)) stMm := by
    refine ⟨hInvMm.1, fun v r d nm hm => ?_⟩
    rcases List.mem_cons.mp hm with heq | hm'
    · cases heq; exact ⟨hParentV, fullOutT, by simp only [lookupDagVal, beq_self_eq_true, ↓reduceIte], hParentM, fun _ => hOutNorm⟩
    · rcases List.mem_filter.mp hm' with ⟨hmLoc, hGt⟩; have hGt := of_decide_eq_true hGt
      exact elimLive hInvMm hmLoc fun hrv tv htvLu hrm hrn => by
        have hNotSl : ∀ s ∈ slices, s.1 ≠ v := fun s hs hEq => by subst hEq; exact Nat.lt_irrefl _ (hLastUse s hs ▸ hGt)
        have hNeJoin : joinOutId ≠ v := fun hEq => by subst hEq; have hSomeMid := dagNodesValid_shape_mono hSlV (by rw [← hDom joinOutId, htvLu]; rfl); rw [hJoinV.2.2.2.1] at hSomeMid; cases hSomeMid
        exact ⟨hrv, tv, by rw [hPresGroup v hNotSl hNeJoin]; exact htvLu, hrm, hrn⟩
  rcases hRec hRemV hDomAfterJoin hInvAfterJoin hRestVal with ⟨vEnvF, stF, tsAfter, remTasks, nextTaskIdF, locF, hTasksAfter, hNextIdF, hEvRest, hRunRest, hInvF, hFin, hInF, hOutF⟩
  refine ⟨vEnvF, stF, tsMm ++ tsAfter, remTasks, nextTaskIdF, locF, by rw [hTasksMm, hTasksAfter, List.append_assoc], by rw [hNextIdF, hAfterMmId, add_len_append],
    by rw [hNdsEq', evalDagNodes_append_some hEvGroup]; exact hEvRest, ?_, hInvF, hFin, hInF.trans hInMm, fun hF => (hOutF hF).trans (hOutMm hF)⟩
  rw [runTasksFrom_append_dag, hRunMm]; simp only [bind, Except.bind, ← hAfterMmId]; exact hRunRest

private def isSingleStepNode : DagAneNode → Bool
  | .cSlice .. | .cConcat .. | .hwConcat .. | .reshape .. | .transpose .. | .slice4D .. | .neConv .. | .neConvQuant .. | .neMatmul .. | .matmulJoin .. => false
  | _ => true

private theorem validateDagStepsWithCont_single_eq {nodeIdx taskId : Nat} {nd : DagAneNode} {nds : List DagAneNode} {tasks : List DecodedTask} {loc : LiveLocMap}
    (hS : isSingleStepNode nd = true) :
    validateDagStepsWithCont hwx info out0 totalTasks lastUse finish nodeIdx taskId (nd :: nds) tasks loc forbidOutputSurf =
    match tasks with
    | task :: restTasks => do
        let loc' ← validateDagStep hwx info out0 totalTasks lastUse nodeIdx taskId nd task loc forbidOutputSurf
        validateDagStepsWithCont hwx info out0 totalTasks lastUse finish (nodeIdx + 1) (taskId + 1) nds restTasks loc' forbidOutputSurf
    | [] => Except.error s!"DAG validator (task {taskId}): ran out of decoded tasks at node {nodeIdx}" := by
  cases nd with
  | cSlice _ _ _ _ _ | cConcat _ _ _ _ | hwConcat _ _ _ _ _ | reshape _ _ _ _ _ | transpose _ _ _ _ _ | slice4D _ _ _ _ _ _ _ _ _ | neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ | neConvQuant _ _ _ _ _ _ _ _ _ _ _ | neMatmul _ _ _ _ _ _ _ _ _ _ | matmulJoin _ _ _ _ _ _ => cases hS
  | unary _ _ _ _ | binary _ _ _ _ _ _ _ _ | pePool _ _ _ _ _ _ _ _ _ _ _ | nePool _ _ _ _ _ _ _ _ _ _ _ | peReduce _ _ _ _ _ _ _ | neChannelReduce _ _ _ _ _ | matmulTr _ _ _ _ _ | constAnchor _ _ _ =>
    exact validateDagStepsWithCont.eq_def ..

private theorem validateDagStepsWithCont_neConv_nonStd_eq {nodeIdx taskId : Nat}
    {inId outId : ValueId} {inDims outDims : TensorDims} {kh kw sy sx pt pl : Nat} {isDw : Bool}
    {weights : Array UInt16} {bias? : Option (Array UInt16)} {act : ConvActDesc} {hx vy : Nat} {edgePad : Bool}
    {nds : List DagAneNode} {tasks : List DecodedTask} {loc : LiveLocMap}
    (hNonStd : ¬(isDw = false ∧ hx = 1 ∧ vy = 1 ∧ edgePad = false)) :
    validateDagStepsWithCont hwx info out0 totalTasks lastUse finish
      nodeIdx taskId (.neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad :: nds) tasks loc forbidOutputSurf =
    match tasks with
    | task :: restTasks => do
        let loc' ← validateDagStep hwx info out0 totalTasks lastUse nodeIdx taskId (.neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad) task loc forbidOutputSurf
        validateDagStepsWithCont hwx info out0 totalTasks lastUse finish (nodeIdx + 1) (taskId + 1) nds restTasks loc' forbidOutputSurf
    | [] => Except.error s!"DAG validator (task {taskId}): ran out of decoded tasks at node {nodeIdx}" := by
  cases isDw with
  | true => exact validateDagStepsWithCont.eq_def ..
  | false => cases hx with
    | zero => exact validateDagStepsWithCont.eq_def ..
    | succ hx' => cases hx' with
      | succ _ => exact validateDagStepsWithCont.eq_def ..
      | zero => cases vy with
        | zero => exact validateDagStepsWithCont.eq_def ..
        | succ vy' => cases vy' with
          | succ _ => exact validateDagStepsWithCont.eq_def ..
          | zero => cases edgePad with
            | true => exact validateDagStepsWithCont.eq_def ..
            | false => exact absurd ⟨rfl, rfl, rfl, rfl⟩ hNonStd

theorem validateDagStepsWithCont_sound_fuel :
    ∀ (fuel : Nat) {nodeIdx taskId : Nat} {sEnv sEnvOut : List (ValueId × TensorDims)} {vEnv : DagEnv}
      {nodes : List DagAneNode} {tasks : List DecodedTask} {loc : LiveLocMap} {st : ProgState} {res : α},
      nodes.length ≤ fuel → DagNodesValid sEnv nodes sEnvOut →
      (∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome) → LiveStateMatch out0 vEnv loc st →
      validateDagStepsWithCont hwx info out0 totalTasks lastUse finish nodeIdx taskId nodes tasks loc forbidOutputSurf = .ok res →
      DagContPost hwx info out0 totalTasks finish forbidOutputSurf taskId vEnv nodes tasks st res := by
  intro fuel; induction fuel with
  | zero =>
    intro _ taskId _ _ vEnv nodes tasks loc st _ hFuel _ _ hInv hVal
    cases nodes with
    | nil => exact ⟨vEnv, st, [], tasks, taskId, loc, rfl, rfl, rfl, rfl, hInv, (validateDagStepsWithCont.eq_def ..).symm.trans hVal, rfl, fun _ => rfl⟩
    | cons _ _ => exact absurd hFuel (Nat.not_succ_le_zero _)
  | succ fuel ih =>
    intro nodeIdx taskId sEnv sEnvOut vEnv nodes tasks loc st res hFuel hNodesV hDom hInv hVal
    cases nodes with
    | nil => exact ⟨vEnv, st, [], tasks, taskId, loc, rfl, rfl, rfl, rfl, hInv, (validateDagStepsWithCont.eq_def ..).symm.trans hVal, rfl, fun _ => rfl⟩
    | cons nd nds =>
      rcases hNodesV with ⟨hndV, hrestV⟩
      have hRecTail : DagRecTail hwx info out0 totalTasks lastUse finish forbidOutputSurf ((nd.outId, nd.outDims) :: sEnv) (nodeIdx + 1) nds res :=
        fun hD hI hV => ih (Nat.le_of_succ_le_succ hFuel) hrestV hD hI hV
      cases hSingleNode : isSingleStepNode nd with
      | true =>
        rw [validateDagStepsWithCont_single_eq hSingleNode] at hVal
        cases tasks with | nil => cases hVal | cons _ _ => exact dagCont_single_step hndV hDom hInv hRecTail hVal
      | false =>
        cases nd with
        | cSlice _ _ _ _ _ => exact dagCont_cSlice hndV hDom hInv hRecTail hVal
        | cConcat _ _ _ _ => exact dagCont_cConcat hndV hDom hInv hRecTail hVal
        | hwConcat _ _ _ _ _ => exact dagCont_hwConcat hndV hDom hInv hRecTail hVal
        | reshape _ _ _ _ _ => exact dagCont_reshape hndV hDom hInv hRecTail hVal
        | transpose _ _ _ _ _ => exact dagCont_transpose hndV hDom hInv hRecTail hVal
        | slice4D _ _ _ _ _ _ _ _ _ => exact dagCont_slice4D hndV hDom hInv hRecTail hVal
        | neConv _ _ _ outDims _ _ _ _ _ _ isDw _ _ _ hx vy edgePad =>
          by_cases hStd : isDw = false ∧ hx = 1 ∧ vy = 1 ∧ edgePad = false
          · rcases hStd with ⟨rfl, rfl, rfl, rfl⟩
            unfold validateDagStepsWithCont at hVal; dsimp only at hVal
            cases tasks with | nil => cases hVal | cons _ _ =>
            refine bd_ebind hVal fun _ _ hV1 => bd_ebind hV1 fun dTup _ hV2 => ?_; clear hVal hV1; rcases dTup with ⟨_, _, _, dc0, _, _⟩
            by_cases hDcEq : (dc0 == outDims.c) = true
            · simp only [hDcEq, ↓reduceIte] at hV2; exact dagCont_single_step hndV hDom hInv hRecTail hV2
            · simp only [hDcEq, Bool.false_eq_true, ↓reduceIte] at hV2; exact dagCont_neConv_sok hndV hDom hInv hRecTail hV2
          · rw [validateDagStepsWithCont_neConv_nonStd_eq hStd] at hVal
            cases tasks with | nil => cases hVal | cons _ _ => exact dagCont_single_step hndV hDom hInv hRecTail hVal
        | neConvQuant _ _ _ outDims _ _ _ _ _ _ _ =>
          unfold validateDagStepsWithCont at hVal; dsimp only at hVal
          cases tasks with | nil => cases hVal | cons _ _ =>
          refine bd_ebind hVal fun _ _ hV1 => bd_ebind hV1 fun dTup _ hV2 => ?_; clear hVal hV1; rcases dTup with ⟨_, _, _, dc0, _, _⟩
          by_cases hDcEq : (dc0 == outDims.c) = true
          · simp only [hDcEq, ↓reduceIte] at hV2; exact dagCont_single_step hndV hDom hInv hRecTail hV2
          · simp only [hDcEq, Bool.false_eq_true, ↓reduceIte] at hV2; exact dagCont_neConvQuant_sok hndV hDom hInv hRecTail hV2
        | neMatmul aId bId outId heads m k n m0 totalM scaleBits =>
          unfold validateDagStepsWithCont at hVal; dsimp only at hVal
          by_cases hSingle : (m == totalM && m0 == 0) = true
          · simp only [hSingle, ↓reduceIte] at hVal; cases tasks with | nil => cases hVal | cons _ _ => exact dagCont_single_step hndV hDom hInv hRecTail hVal
          · simp only [hSingle, Bool.false_eq_true, ↓reduceIte] at hVal
            cases hSplit : splitMatmulSliceGroup aId bId heads k n totalM scaleBits 0 [] (.neMatmul aId bId outId heads m k n m0 totalM scaleBits :: nds) with
            | none => rw [hSplit] at hVal; cases hVal
            | some triple =>
              rcases triple with ⟨slices, joinOutId, remNds⟩; rw [hSplit] at hVal; dsimp only at hVal
              exact dagCont_matmulGroup hndV hrestV hDom hInv hSplit
                (fun hRV => ih (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (splitMatmulSliceGroup_lt aId bId heads k n totalM scaleBits hSplit) hFuel)) hRV) hVal
        | matmulJoin _ _ _ _ _ _ => exact absurd ((validateDagStepsWithCont.eq_def ..).symm.trans hVal) (fun h => by cases h)
        | unary _ _ _ _ | binary _ _ _ _ _ _ _ _ | pePool _ _ _ _ _ _ _ _ _ _ _ | nePool _ _ _ _ _ _ _ _ _ _ _
        | peReduce _ _ _ _ _ _ _ | neChannelReduce _ _ _ _ _ | matmulTr _ _ _ _ _ | constAnchor _ _ _ => cases hSingleNode

end DagCont

/-- General continuation-passing soundness of `validateDagStepsWithCont` (supporting zero-copy and
    materialized `cSlice`/`cConcat`, Pattern 1A/1B SOK channel-split dense `.neConv`, and
    `forbidOutputSurf` preservation of `stFinal.outputs = st.outputs`). -/
theorem validateDagStepsWithCont_sound {α : Type}
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks : Nat} {lastUse : ValueId → Nat}
    {finish : Nat → List DecodedTask → LiveLocMap → Except String α}
    {forbidOutputSurf : Bool} :
    ∀ {nodeIdx taskId : Nat} {sEnv sEnvOut : List (ValueId × TensorDims)} {vEnv : DagEnv}
      {nodes : List DagAneNode} {tasks : List DecodedTask}
      {loc : LiveLocMap} {st : ProgState} {res : α},
      DagNodesValid sEnv nodes sEnvOut →
      (∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome) →
      LiveStateMatch out0 vEnv loc st →
      validateDagStepsWithCont hwx info out0 totalTasks lastUse finish
        nodeIdx taskId nodes tasks loc forbidOutputSurf = .ok res →
      ∃ vEnvFinal stFinal tsConsumed remTasks nextTaskId locFinal,
        tasks = tsConsumed ++ remTasks ∧
        nextTaskId = taskId + tsConsumed.length ∧
        evalDagNodes vEnv nodes = some vEnvFinal ∧
        Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
        LiveStateMatch out0 vEnvFinal locFinal stFinal ∧
        finish nextTaskId remTasks locFinal = .ok res ∧
        stFinal.inputs = st.inputs ∧
        (forbidOutputSurf = true → stFinal.outputs = st.outputs) := by
  intro _ _ _ _ _ _ _ _ _ _ hV hDom hInv hVal
  rcases validateDagStepsWithCont_sound_fuel _ (Nat.le_refl _) hV hDom hInv hVal with
    ⟨vEnvF, stF, tsC, remT, nId, locF, hT, hN, hE, hR, hI, hF, hIn, hO⟩
  exact ⟨vEnvF, stF, tsC, remT, nId, locF, hT, hN, hE, hR, hI, hF, hIn, hO⟩

end Vane.Proofs
