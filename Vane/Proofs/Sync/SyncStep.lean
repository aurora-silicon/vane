module

import all Vane.Backend.SyncAndEmit
public import Vane.Proofs.Sync.StepBasics
import Vane.Proofs.Sync.StepCore
import Vane.Proofs.Sync.Basic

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

/-- Pure `SyncStepState` leaf transition for a single DRAM access pair `(a, b)` in `syncStep`. -/
private def syncDramPairStepSt
    (pre : Array PreparedEmitTask) (initFps : Array VerifiedTaskFootprint)
    (latestPeArr : Array (Option Nat)) (i k : Nat) (a b : VerifiedDramAccess)
    (st : SyncStepState) : SyncStepState :=
  let ti0 := initFps[i]!
  let tk0 := initFps[k]!
  let latestPe := latestPeArr[i]!
  if a.resource == b.resource && (a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi then
    if !syncDramPairSatisfied st.fps st.hbTbl latestPe k i a b then
      if b.port == .kernel then
        match ti0.extProducerTask with
        | some p =>
          if k < p then syncStateApplyWait pre latestPeArr false k p tk0.engine st
          else st
        | none => st
      else if ti0.engine == .ne &&
              (b.port == .src1Dma || (ti0.sync.hasSrc1Dma && b.port != .resDma)) then
        let st1 :=
          if st.syncs[i]!.src1DepKind != 1 || st.syncs[i]!.src1DepDist != 0 then
            syncStateSetDep st i 1 0
          else st
        if !(k == i - 1 || reachB st1.hbTbl k (i - 1)) then
          syncStateApplyWait pre latestPeArr false k (i - 1) tk0.engine st1
        else
          syncStateApplyWait pre latestPeArr false k i tk0.engine st1
      else if ti0.engine == .pe && b.port == .src2Dma then
        syncStateApplyWait pre latestPeArr true k i tk0.engine st
      else
        syncStateApplyWait pre latestPeArr false k i tk0.engine st
    else st
  else st

/-- Pure `SyncStepState` leaf transition for a single L2 access pair `(a, b)` in `syncStep`. -/
private def syncL2PairStepSt
    (pre : Array PreparedEmitTask) (initFps : Array VerifiedTaskFootprint)
    (latestNeArr latestPeArr : Array (Option Nat)) (i k : Nat) (a b : VerifiedL2Access)
    (st : SyncStepState) : SyncStepState :=
  let ti0 := initFps[i]!
  let tk0 := initFps[k]!
  let latestNe := latestNeArr[i]!
  let latestPe := latestPeArr[i]!
  if (a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi then
    if !syncL2PairSatisfied st.fps st.hbTbl st.hblTbl latestNe latestPe k i a b then
      if ti0.engine == .pe && (b.role == .src2Stage || b.role == .src2L2) then
        syncStateApplyWait pre latestPeArr true k i tk0.engine st
      else if ti0.engine == .ne && ti0.sync.hasSrc1Dma &&
              b.role != .resStage && b.role != .resL2 then
        let st1 :=
          if st.syncs[i]!.src1DepKind != 1 || st.syncs[i]!.src1DepDist != 0 then
            syncStateSetDep st i 1 0
          else st
        let st2 :=
          if !(k == i - 1 || reachB st1.hbTbl k (i - 1)) then
            syncStateApplyWait pre latestPeArr false k (i - 1) tk0.engine st1
          else st1
        let resNeedsR := a.role == .resStage || (a.role == .resL2 && tk0.isMultiBatch)
        if b.role == .src1Stage && resNeedsR then
          syncStateApplyWait pre latestPeArr false k i tk0.engine st2
        else st2
      else
        syncStateApplyWait pre latestPeArr false k i tk0.engine st
    else st
  else st

/-- Pure `SyncStepState` leaf transition for a single all-pairs `BufferDonation` conflict `(k, i)`. -/
private def syncDonationPairStepSt
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation)
    (initFps : Array VerifiedTaskFootprint) (latestPeArr : Array (Option Nat))
    (i k : Nat) (st : SyncStepState) : SyncStepState :=
  if syncDonationPairConflict donations initFps[k]! initFps[i]! then
    if !reachB st.hbTbl k i then
      syncStateApplyWait pre latestPeArr false k i initFps[k]!.engine st
    else st
  else st

/-- Pure `SyncStepState` leaf transition for a single `BufferDonation`. -/
private def syncDonationStepSt
    (pre : Array PreparedEmitTask) (latestPeArr : Array (Option Nat))
    (i : Nat) (d : BufferDonation) (st : SyncStepState) : SyncStepState :=
  if d.firstWriteTask == i && d.lastReadTask < i then
    if !syncDonationSatisfied st.hbTbl d then
      syncStateApplyWait pre latestPeArr false d.lastReadTask i pre[d.lastReadTask]!.task.engine st
    else st
  else st

/-- Structured `List.foldl` form of `syncStep` on live `SyncStepState`. -/
private def syncStepLoopSt
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation)
    (initSyncs : Array TaskSyncInfo) : SyncStepState :=
  let initFps := buildSyncFootprints pre initSyncs
  let (initHbTbl, initHblTbl) := buildHBReachTables initFps
  let (latestNeArr, latestPeArr) := vLatestEngArrays initFps
  let st0 : SyncStepState := {
    syncs := initSyncs, fps := initFps, hbTbl := initHbTbl, hblTbl := initHblTbl, changed := false
  }
  (List.range' 1 (pre.size - 1) 1).foldl (fun st i =>
    let stK := (List.range' 0 i 1).foldl (fun st1 kRev =>
      let k := i - 1 - kRev
      let stD := initFps[k]!.dramAccesses.toList.foldl (fun st2 a =>
        initFps[i]!.dramAccesses.toList.foldl (fun st3 b =>
          syncDramPairStepSt pre initFps latestPeArr i k a b st3) st2) st1
      let stL := initFps[k]!.l2Accesses.toList.foldl (fun st2 a =>
        initFps[i]!.l2Accesses.toList.foldl (fun st3 b =>
          syncL2PairStepSt pre initFps latestNeArr latestPeArr i k a b st3) st2) stD
      syncDonationPairStepSt pre donations initFps latestPeArr i k stL) st
    donations.toList.foldl (fun st1 d =>
      syncDonationStepSt pre latestPeArr i d st1) stK) st0

private theorem syncStep_eq_loop
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation)
    (initSyncs : Array TaskSyncInfo) :
    syncStep pre donations initSyncs =
      let st := syncStepLoopSt pre donations initSyncs
      (st.syncs, st.changed) := by
  unfold syncStep syncStepLoopSt
  dsimp only [Id.run, bind, pure]
  refine congrArg (fun st : SyncStepState => (st.syncs, st.changed)) ?_
  refine forIn_range_id_eq_foldl rfl fun i st => congrArg ForInStep.yield ?_
  refine forIn_array_id_eq_foldl ?_ fun d st1 => ?_
  · refine forIn_range0_id_eq_foldl rfl fun kRev st1 => ?_
    let k := i - 1 - kRev
    have hDP : ∀ stL,
        (if syncDonationPairConflict donations (buildSyncFootprints pre initSyncs)[k]! (buildSyncFootprints pre initSyncs)[i]! = true then
          if (!reachB stL.hbTbl k i) = true then
            ForInStep.yield (syncStateApplyWait pre (vLatestEngArrays (buildSyncFootprints pre initSyncs)).2 false k i (buildSyncFootprints pre initSyncs)[k]!.engine stL)
          else ForInStep.yield stL
        else ForInStep.yield stL) =
        ForInStep.yield (syncDonationPairStepSt pre donations (buildSyncFootprints pre initSyncs) (vLatestEngArrays (buildSyncFootprints pre initSyncs)).2 i k stL) :=
      fun stL => ite_yield_id fun _ => ite_yield_id fun _ => rfl
    refine (hDP _).trans (congrArg (fun x => ForInStep.yield (syncDonationPairStepSt _ _ _ _ _ _ x)) ?_)
    refine forIn_array_id_eq_foldl ?_ fun a st2 => congrArg ForInStep.yield (forIn_array_id_eq_foldl rfl fun b st3 => ?_)
    · refine forIn_array_id_eq_foldl rfl fun a st2 => congrArg ForInStep.yield (forIn_array_id_eq_foldl rfl fun b st3 => ?_)
      unfold syncDramPairStepSt; dsimp only
      refine ite_yield_id fun _ => ite_yield_id fun _ => ite_yield_both (fun _ => ?_) (fun _ => ?_)
      · cases (buildSyncFootprints pre initSyncs)[i]!.extProducerTask with
        | none => rfl
        | some p => dsimp only; split <;> rfl
      · refine ite_yield_both (fun _ => ?_) (fun _ => ?_)
        · cases (st3.syncs[i]!.src1DepKind != 1 || st3.syncs[i]!.src1DepDist != 0) <;>
            simp only [Bool.false_eq_true, ↓reduceIte] <;>
            exact ite_yield_both (fun _ => rfl) (fun _ => rfl)
        · exact ite_yield_both (fun _ => rfl) (fun _ => rfl)
    · unfold syncL2PairStepSt; dsimp only
      refine ite_yield_id fun _ => ite_yield_id fun _ => ite_yield_both (fun _ => rfl)
        (fun _ => ite_yield_both (fun _ => ?_) (fun _ => rfl))
      cases (st3.syncs[i]!.src1DepKind != 1 || st3.syncs[i]!.src1DepDist != 0) <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;>
        (cases (!(k == i - 1 || reachB _ k (i - 1))) <;>
          simp only [Bool.false_eq_true, ↓reduceIte] <;>
          exact ite_yield_id fun _ => rfl)
  · unfold syncDonationStepSt
    exact ite_yield_id fun _ => ite_yield_id fun _ => rfl

private theorem syncStateApplyWait_preserves_true
    (pre : Array PreparedEmitTask) (latestPeArr : Array (Option Nat))
    (isSrc2 : Bool) (k target : Nat) (eng : Engine) (st : SyncStepState)
    (h : st.changed = true) :
    (syncStateApplyWait pre latestPeArr isSrc2 k target eng st).changed = true := by
  rw [syncStateApplyWait_changed_eq, h]
  unfold applyWaitAndCascade; dsimp only
  cases (srcWaitSetter isSrc2 (st.syncs[target]!) eng).2 <;>
    cases (eng == .pe) <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;>
    (try cases (cascadePeChainLoop (fun a b => a == b || reachB st.hbTbl a b) latestPeArr k _ false latestPeArr[target]! (List.range' 0 pre.size 1)).2.1) <;>
    rfl

private theorem syncDramPairStepSt_monoSt
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation)
    (initSyncs : Array TaskSyncInfo) (hValid : SyncPreValid pre donations)
    (i k : Nat) (hki : k < i) (hiLt : i < pre.size)
    (a b : VerifiedDramAccess)
    (haMem : a ∈ (buildSyncFootprints pre initSyncs)[k]!.dramAccesses.toList)
    (hbMem : b ∈ (buildSyncFootprints pre initSyncs)[i]!.dramAccesses.toList) :
    let fps := buildSyncFootprints pre initSyncs
    MonoStepSt pre (syncDramPairStepSt pre fps (vLatestEngArrays fps).2 i k a b) := by
  intro fps
  unfold syncDramPairStepSt; dsimp only
  refine monoStepSt_if_id _ fun hConf =>
    monoStepSt_if_st_id _ <| monoStepSt_ite _ (fun hK => ?_) (fun _ =>
      monoStepSt_ite _ (fun hNeBar => ?_) fun _ =>
        monoStepSt_ite _ (fun _ => syncStateApplyWait_monoSt true pre initSyncs k i hiLt fps[k]!.engine)
                         (fun _ => syncStateApplyWait_monoSt false pre initSyncs k i hiLt fps[k]!.engine))
  · obtain ⟨_, p, hpEq, _, hpLt⟩ := kernelProducer_of_fps_mem hValid hki hiLt haMem hbMem hConf hK
    rw [hpEq]
    by_cases hkp : k < p
    · simp only [hkp, ↓reduceIte]; exact syncStateApplyWait_monoSt false pre initSyncs k p (Nat.lt_trans hpLt hiLt) fps[k]!.engine
    · simp only [hkp, ↓reduceIte]; exact monoStepSt_id pre
  · simp only [Bool.and_eq_true] at hNeBar
    have hiNe : pre[i]!.task.engine = .ne := by rw [buildSyncFootprints_getElem! pre initSyncs i hiLt] at hNeBar; exact engine_beq_eq hNeBar.1
    have hDep0 := setNeDep_monoSt pre i hiLt hiNe
    exact syncMonoSt_comp hDep0 <| monoStepSt_ite_st (fun st => !(k == i - 1 || reachB st.hbTbl k (i - 1)))
      (syncStateApplyWait_monoSt false pre initSyncs k (i - 1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hiLt) fps[k]!.engine)
      (syncStateApplyWait_monoSt false pre initSyncs k i hiLt fps[k]!.engine)

private theorem syncDramPairStepSt_false_imp_old
    (pre : Array PreparedEmitTask) (initFps : Array VerifiedTaskFootprint)
    (initHbTbl initHblTbl : Array (Array Bool)) (latestPeArr : Array (Option Nat))
    (initSyncs : Array TaskSyncInfo) (i k : Nat) (a b : VerifiedDramAccess) :
    let st0 : SyncStepState := { syncs := initSyncs, fps := initFps, hbTbl := initHbTbl, hblTbl := initHblTbl, changed := false }
    (syncDramPairStepSt pre initFps latestPeArr i k a b st0).changed = false →
    (syncDramPairStep pre initFps initHbTbl latestPeArr i k a b (initSyncs, false)).2 = false := by
  intro st0 hF
  unfold syncDramPairStepSt at hF
  unfold syncDramPairStep
  dsimp only [st0] at hF ⊢
  cases hC : (a.resource == b.resource && (a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi) with
  | false => rfl
  | true =>
    simp only [hC, ↓reduceIte] at hF ⊢
    cases hSat : (!syncDramPairSatisfied initFps initHbTbl latestPeArr[i]! k i a b) with
    | false => rfl
    | true =>
      simp only [hSat, ↓reduceIte] at hF ⊢
      cases hK : (b.port == .kernel) with
      | true =>
        simp only [hK, ↓reduceIte] at hF ⊢
        cases hExt : initFps[i]!.extProducerTask with
        | none => rfl
        | some p =>
          simp only [hExt] at hF ⊢
          by_cases hkp : k < p
          · simp only [hkp, ↓reduceIte] at hF ⊢
            rw [syncStateApplyWait_changed_eq] at hF; exact hF
          · simp only [hkp, ↓reduceIte]
      | false =>
        simp only [hK, Bool.false_eq_true, ↓reduceIte] at hF ⊢
        cases hNeC : (initFps[i]!.engine == .ne &&
                      (b.port == .src1Dma || (initFps[i]!.sync.hasSrc1Dma && b.port != .resDma))) with
        | true =>
          simp only [hNeC, ↓reduceIte] at hF ⊢
          cases hDep : (initSyncs[i]!.src1DepKind != 1 || initSyncs[i]!.src1DepDist != 0) with
          | true =>
            simp only [hDep, ↓reduceIte] at hF
            cases hHb : (!(k == i - 1 || reachB initHbTbl k (i - 1))) <;>
              simp only [syncStateSetDep, hHb, Bool.false_eq_true, ↓reduceIte] at hF <;>
              (rw [syncStateApplyWait_preserves_true _ _ _ _ _ _ _ rfl] at hF; cases hF)
          | false =>
            simp only [hDep, Bool.false_eq_true, ↓reduceIte] at hF ⊢
            cases hHb : (!(k == i - 1 || reachB initHbTbl k (i - 1))) <;>
              simp only [hHb, Bool.false_eq_true, ↓reduceIte] at hF ⊢ <;>
              (rw [syncStateApplyWait_changed_eq] at hF; exact hF)
        | false =>
          simp only [hNeC, Bool.false_eq_true, ↓reduceIte] at hF ⊢
          cases hPe : (initFps[i]!.engine == .pe && b.port == .src2Dma) <;>
            simp only [hPe, Bool.false_eq_true, ↓reduceIte] at hF ⊢ <;>
            (rw [syncStateApplyWait_changed_eq] at hF; exact hF)

private theorem syncL2PairStepSt_false_imp_old
    (pre : Array PreparedEmitTask) (initSyncs : Array TaskSyncInfo)
    (hInv : SyncLoopInv pre initSyncs) (i k : Nat) (hiLt : i < pre.size)
    (a b : VerifiedL2Access) :
    let fps := buildSyncFootprints pre initSyncs
    let tbls := buildHBReachTables fps
    let lats := vLatestEngArrays fps
    let st0 : SyncStepState := { syncs := initSyncs, fps := fps, hbTbl := tbls.1, hblTbl := tbls.2, changed := false }
    (syncL2PairStepSt pre fps lats.1 lats.2 i k a b st0).changed = false →
    (syncL2PairStep pre fps tbls.1 tbls.2 lats.1 lats.2 i k a b (initSyncs, false)).2 = false := by
  intro fps tbls lats st0 hF
  unfold syncL2PairStepSt at hF
  unfold syncL2PairStep
  dsimp only [st0] at hF ⊢
  cases hC : ((a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi) with
  | false => rfl
  | true =>
    simp only [hC, ↓reduceIte] at hF ⊢
    cases hSat : (!syncL2PairSatisfied fps tbls.1 tbls.2 lats.1[i]! lats.2[i]! k i a b) with
    | false => rfl
    | true =>
      simp only [hSat, ↓reduceIte] at hF ⊢
      cases hPe : (fps[i]!.engine == .pe && (b.role == .src2Stage || b.role == .src2L2)) with
      | true =>
        simp only [hPe, ↓reduceIte] at hF ⊢
        rw [syncStateApplyWait_changed_eq] at hF; exact hF
      | false =>
        simp only [hPe, Bool.false_eq_true, ↓reduceIte] at hF ⊢
        cases hNeL2 : (fps[i]!.engine == .ne && fps[i]!.sync.hasSrc1Dma &&
                         b.role != .resStage && b.role != .resL2) with
        | false =>
          simp only [hNeL2, Bool.false_eq_true, ↓reduceIte] at hF ⊢
          rw [syncStateApplyWait_changed_eq] at hF; exact hF
        | true =>
          simp only [hNeL2, ↓reduceIte] at hF ⊢
          have hLiftTrue : ∀ (st : SyncStepState), st.changed = true →
              (if (b.role == .src1Stage && (a.role == .resStage || (a.role == .resL2 && fps[k]!.isMultiBatch))) = true then
                syncStateApplyWait pre lats.2 false k i fps[k]!.engine st
              else st).changed = true := fun st hT => by
            cases (b.role == .src1Stage && (a.role == .resStage || (a.role == .resL2 && fps[k]!.isMultiBatch))) with
            | false => exact hT
            | true => exact syncStateApplyWait_preserves_true pre lats.2 false k i fps[k]!.engine st hT
          cases hDep : (initSyncs[i]!.src1DepKind != 1 || initSyncs[i]!.src1DepDist != 0) with
          | true =>
            simp only [hDep, ↓reduceIte] at hF
            have hT2 : (if (!(k == i - 1 || reachB (syncStateSetDep st0 i 1 0).hbTbl k (i - 1))) = true then
                syncStateApplyWait pre lats.2 false k (i - 1) fps[k]!.engine (syncStateSetDep st0 i 1 0)
              else syncStateSetDep st0 i 1 0).changed = true := by
              cases (!(k == i - 1 || reachB (syncStateSetDep st0 i 1 0).hbTbl k (i - 1))) with
              | false => rfl
              | true => exact syncStateApplyWait_preserves_true pre lats.2 false k (i - 1) fps[k]!.engine (syncStateSetDep st0 i 1 0) rfl
            rw [hLiftTrue _ hT2] at hF; cases hF
          | false =>
            simp only [hDep, Bool.false_eq_true, ↓reduceIte] at hF ⊢
            cases hHb : (!(k == i - 1 || reachB tbls.1 k (i - 1))) with
            | false =>
              simp only [hHb, Bool.false_eq_true, ↓reduceIte] at hF ⊢
              cases hR : (b.role == .src1Stage && (a.role == .resStage || (a.role == .resL2 && fps[k]!.isMultiBatch))) with
              | false => rfl
              | true =>
                simp only [hR, ↓reduceIte] at hF ⊢
                rw [syncStateApplyWait_changed_eq] at hF; exact hF
            | true =>
              simp only [hHb, ↓reduceIte] at hF ⊢
              have hW := syncStateApplyWait_monoSt false pre initSyncs k (i - 1)
                (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hiLt) fps[k]!.engine st0 hInv
              have hPrevF : (syncStateApplyWait pre lats.2 false k (i - 1) fps[k]!.engine st0).changed = false := by
                cases hC : (syncStateApplyWait pre lats.2 false k (i - 1) fps[k]!.engine st0).changed with
                | false => rfl
                | true => rw [hLiftTrue _ hC] at hF; cases hF
              have hStEq : syncStateApplyWait pre lats.2 false k (i - 1) fps[k]!.engine st0 = st0 :=
                hW.2 rfl hPrevF
              have hPrevOldF : (applyWaitAndCascade pre tbls.1 lats.2 syncSetSrc1Wait k (i - 1) fps[k]!.engine (initSyncs, false)).2 = false := by
                have hChEq := syncStateApplyWait_changed_eq pre lats.2 false k (i - 1) fps[k]!.engine st0
                exact hChEq.symm.trans hPrevF
              have hEqPrev : applyWaitAndCascade pre tbls.1 lats.2 syncSetSrc1Wait k (i - 1) fps[k]!.engine (initSyncs, false) = (initSyncs, false) := by
                have hM := applyWaitAndCascade_monoStep pre fps tbls.1 lats.2
                  (fun t ht => (vLatestEngArrays_spec_local fps).2.2.2 t (buildSyncFootprints_size pre initSyncs ▸ ht))
                  syncSetSrc1Wait k (i - 1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hiLt) fps[k]!.engine
                  (setSrcWait_monoStep false pre (i - 1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hiLt) fps[k]!.engine)
                  initSyncs false hInv
                exact Prod.ext (hM.2.2.2.2.2 rfl hPrevOldF) hPrevOldF
              rw [hStEq] at hF
              rw [hEqPrev]
              cases hR : (b.role == .src1Stage && (a.role == .resStage || (a.role == .resL2 && fps[k]!.isMultiBatch))) with
              | false => rfl
              | true =>
                simp only [hR, ↓reduceIte] at hF ⊢
                rw [syncStateApplyWait_changed_eq] at hF; exact hF

/-- Core analysis of `syncStep`: simultaneously establishes monotonicity/invariant preservation AND
    extracts per-element witness equations when `changed = false`. -/
private theorem syncStep_core
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation)
    (initSyncs : Array TaskSyncInfo)
    (hValid : SyncPreValid pre donations)
    (hInv : SyncLoopInv pre initSyncs) :
    (let (nextSyncs, changed) := syncStep pre donations initSyncs
     SyncLoopInv pre nextSyncs ∧
     SyncStepMono pre initSyncs nextSyncs ∧
     syncProgressMeasure pre initSyncs ≤ syncProgressMeasure pre nextSyncs ∧
     (changed = true → syncProgressMeasure pre initSyncs + 1 ≤ syncProgressMeasure pre nextSyncs) ∧
     (changed = false → nextSyncs = initSyncs)) ∧
    ((syncStep pre donations initSyncs).2 = false →
      let fps := buildSyncFootprints pre initSyncs
      let tbls := buildHBReachTables fps
      let lats := vLatestEngArrays fps
      (∀ i, 1 ≤ i → i < pre.size → ∀ k < i,
        (∀ a ∈ fps[k]!.dramAccesses.toList, ∀ b ∈ fps[i]!.dramAccesses.toList,
          (syncDramPairStep pre fps tbls.1 lats.2 i k a b (initSyncs, false)).2 = false) ∧
        (∀ a ∈ fps[k]!.l2Accesses.toList, ∀ b ∈ fps[i]!.l2Accesses.toList,
          (syncL2PairStep pre fps tbls.1 tbls.2 lats.1 lats.2 i k a b (initSyncs, false)).2 = false) ∧
        (syncDonationPairStep pre donations fps tbls.1 lats.2 i k (initSyncs, false)).2 = false) ∧
      (∀ i, 1 ≤ i → i < pre.size → ∀ d ∈ donations.toList,
        (syncDonationStep pre tbls.1 lats.2 i d (initSyncs, false)).2 = false)) := by
  let fps := buildSyncFootprints pre initSyncs
  let tbls := buildHBReachTables fps
  let lats := vLatestEngArrays fps
  let st0 : SyncStepState := { syncs := initSyncs, fps := fps, hbTbl := tbls.1, hblTbl := tbls.2, changed := false }
  let gDram := fun (i k : Nat) st =>
    fps[k]!.dramAccesses.toList.foldl (fun st2 a =>
      fps[i]!.dramAccesses.toList.foldl (fun st3 b =>
        syncDramPairStepSt pre fps lats.2 i k a b st3) st2) st
  let gL2 := fun (i k : Nat) st =>
    fps[k]!.l2Accesses.toList.foldl (fun st2 a =>
      fps[i]!.l2Accesses.toList.foldl (fun st3 b =>
        syncL2PairStepSt pre fps lats.1 lats.2 i k a b st3) st2) st
  let gK := fun (i : Nat) st =>
    (List.range' 0 i 1).foldl (fun st1 kRev =>
      let k := i - 1 - kRev
      syncDonationPairStepSt pre donations fps lats.2 i k (gL2 i k (gDram i k st1))) st
  let gDon := fun (i : Nat) st =>
    donations.toList.foldl (fun st1 d => syncDonationStepSt pre lats.2 i d st1) st
  have hDramMono := fun i (_ : 1 ≤ i) (hiLt : i < pre.size) k (hki : k < i) =>
    foldl2_syncMonoSt pre fps[k]!.dramAccesses.toList fps[i]!.dramAccesses.toList
      (syncDramPairStepSt pre fps lats.2 i k)
      (fun a ha b hb => syncDramPairStepSt_monoSt pre donations initSyncs hValid i k hki hiLt a b ha hb)
  have hL2Mono := fun i (_ : 1 ≤ i) (hiLt : i < pre.size) k (_ : k < i) =>
    foldl2_syncMonoSt pre fps[k]!.l2Accesses.toList fps[i]!.l2Accesses.toList
      (syncL2PairStepSt pre fps lats.1 lats.2 i k) fun a _ b _ => by
        unfold syncL2PairStepSt; dsimp only
        refine monoStepSt_if_id _ fun _ =>
          monoStepSt_if_st_id _ <|
            monoStepSt_ite _
              (fun _ => syncStateApplyWait_monoSt true pre initSyncs k i hiLt fps[k]!.engine)
              (fun _ => monoStepSt_ite _ (fun hNeL2 => ?_)
                (fun _ => syncStateApplyWait_monoSt false pre initSyncs k i hiLt fps[k]!.engine))
        simp only [Bool.and_eq_true] at hNeL2
        have hiNe : pre[i]!.task.engine = .ne := by rw [buildSyncFootprints_getElem! pre initSyncs i hiLt] at hNeL2; exact engine_beq_eq hNeL2.1.1.1
        have hDep0 := setNeDep_monoSt pre i hiLt hiNe
        have hS2 := syncMonoSt_comp hDep0 <| monoStepSt_if_st_id (fun st => !(k == i - 1 || reachB st.hbTbl k (i - 1)))
          (syncStateApplyWait_monoSt false pre initSyncs k (i - 1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hiLt) fps[k]!.engine)
        exact syncMonoSt_comp hS2 <| monoStepSt_if_id _ fun _ =>
          syncStateApplyWait_monoSt false pre initSyncs k i hiLt fps[k]!.engine
  have hDPMono := fun i (hiLt : i < pre.size) k => by
    show MonoStepSt pre (syncDonationPairStepSt pre donations fps lats.2 i k)
    unfold syncDonationPairStepSt
    exact monoStepSt_if_id _ fun _ =>
      monoStepSt_if_st_id _
        (syncStateApplyWait_monoSt false pre initSyncs k i hiLt fps[k]!.engine)
  have hKMono : ∀ i (hi1 : 1 ≤ i) (hiLt : i < pre.size),
      MonoStepSt pre (gK i) ∧
      (∀ st, SyncLoopInv pre st.syncs → st.changed = false → (gK i st).changed = false →
        ∀ k < i,
          (∀ a ∈ fps[k]!.dramAccesses.toList, ∀ b ∈ fps[i]!.dramAccesses.toList,
            (syncDramPairStepSt pre fps lats.2 i k a b st).changed = false) ∧
          (∀ a ∈ fps[k]!.l2Accesses.toList, ∀ b ∈ fps[i]!.l2Accesses.toList,
            (syncL2PairStepSt pre fps lats.1 lats.2 i k a b st).changed = false) ∧
          (syncDonationPairStepSt pre donations fps lats.2 i k st).changed = false) := by
    intro i hi1 hiLt
    have hLoop := foldl_syncMonoSt pre
      (fun kRev st =>
        let k := i - 1 - kRev
        syncDonationPairStepSt pre donations fps lats.2 i k (gL2 i k (gDram i k st)))
      (List.range' 0 i 1) fun kRev hkRev => by
        have hkRevLt : kRev < i := Nat.zero_add i ▸ (List.mem_range'_1.mp hkRev).2
        have hki : i - 1 - kRev < i := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hi1) Nat.zero_lt_one)
        exact syncMonoSt_comp (syncMonoSt_comp (hDramMono i hi1 hiLt _ hki).1 (hL2Mono i hi1 hiLt _ hki).1) (hDPMono i hiLt _)
    refine ⟨hLoop.1, fun st hs hStF hF k hki => ?_⟩
    let kRev := i - 1 - k
    have hkRevLt : kRev < i := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hi1) Nat.zero_lt_one)
    have hkEq : i - 1 - kRev = k := by omega
    have hAll3 := hLoop.2 st hs hStF hF kRev (List.mem_range'_1.mpr ⟨Nat.zero_le _, by rw [Nat.zero_add]; exact hkRevLt⟩)
    dsimp only at hAll3; rw [hkEq] at hAll3
    have hD := hDramMono i hi1 hiLt k hki
    have hL := hL2Mono i hi1 hiLt k hki
    have hDL := syncMonoSt_comp hD.1 hL.1
    obtain ⟨hFDL, hFDP⟩ := monoStepSt_comp_false_imp hDL (hDPMono i hiLt k) hs hStF hAll3
    obtain ⟨hFD, hFL⟩ := monoStepSt_comp_false_imp hD.1 hL.1 hs hStF hFDL
    exact ⟨hD.2 st hs hStF hFD, hL.2 st hs hStF hFL, hFDP⟩
  have hDonMono := fun i (_ : 1 ≤ i) (hiLt : i < pre.size) =>
    foldl_syncMonoSt pre (syncDonationStepSt pre lats.2 i) donations.toList fun d _ => by
      unfold syncDonationStepSt
      exact monoStepSt_if_id _ fun _ =>
        monoStepSt_if_st_id _
          (syncStateApplyWait_monoSt false pre initSyncs d.lastReadTask i hiLt pre[d.lastReadTask]!.task.engine)
  have hAll := foldl_syncMonoSt pre (fun i st => gDon i (gK i st)) (List.range' 1 (pre.size - 1) 1) fun i hi => by
    obtain ⟨hi1, hiLt⟩ := mem_range'_1_sub_1_lt hi
    exact syncMonoSt_comp (hKMono i hi1 hiLt).1 (hDonMono i hi1 hiLt).1
  have hEq : syncStep pre donations initSyncs =
      let st := (List.range' 1 (pre.size - 1) 1).foldl (fun st i => gDon i (gK i st)) st0
      (st.syncs, st.changed) :=
    syncStep_eq_loop pre donations initSyncs
  have hRes : MonoStepRes pre initSyncs false (syncStep pre donations initSyncs) :=
    hEq.symm ▸ (hAll.1 st0 hInv).1
  have hMemRange : ∀ i, 1 ≤ i → i < pre.size → i ∈ List.range' 1 (pre.size - 1) 1 := fun i hi1 hiLt =>
    List.mem_range'_1.mpr ⟨hi1, by rw [Nat.add_sub_cancel' (Nat.le_trans hi1 (Nat.le_of_lt hiLt))]; exact hiLt⟩
  refine ⟨⟨hRes.1, hRes.2.1, hRes.2.2.1, fun hT => hRes.2.2.2.2.1 rfl hT, fun hF => hRes.2.2.2.2.2 rfl hF⟩,
    fun hF => ⟨?_, ?_⟩⟩
  · intro i hi1 hiLt k hki
    have hFoldF : ((List.range' 1 (pre.size - 1) 1).foldl (fun st i => gDon i (gK i st)) st0).changed = false := by
      have h2 := congrArg Prod.snd hEq; dsimp only at h2; rw [← h2]; exact hF
    have hOutF := hAll.2 st0 hInv rfl hFoldF i (hMemRange i hi1 hiLt)
    have hKi := hKMono i hi1 hiLt
    obtain ⟨hDramF, hL2F, hDPF⟩ := hKi.2 st0 hInv rfl
      (monoStepSt_comp_false_imp hKi.1 (hDonMono i hi1 hiLt).1 hInv rfl hOutF).1 k hki
    refine ⟨fun a ha b hb => syncDramPairStepSt_false_imp_old pre fps tbls.1 tbls.2 lats.2 initSyncs i k a b (hDramF a ha b hb),
      fun a ha b hb => syncL2PairStepSt_false_imp_old pre initSyncs hInv i k hiLt a b (hL2F a ha b hb), ?_⟩
    unfold syncDonationPairStepSt at hDPF; unfold syncDonationPairStep; dsimp only [st0] at hDPF ⊢
    cases hConf : syncDonationPairConflict donations fps[k]! fps[i]! with
    | false => rfl
    | true =>
      simp only [hConf, ↓reduceIte] at hDPF ⊢
      cases hHb : (!reachB tbls.1 k i) with
      | false => rfl
      | true => simp only [hHb, ↓reduceIte] at hDPF ⊢; rw [syncStateApplyWait_changed_eq] at hDPF; exact hDPF
  · intro i hi1 hiLt d hd
    have hFoldF : ((List.range' 1 (pre.size - 1) 1).foldl (fun st i => gDon i (gK i st)) st0).changed = false := by
      have h2 := congrArg Prod.snd hEq; dsimp only at h2; rw [← h2]; exact hF
    have hOutF := hAll.2 st0 hInv rfl hFoldF i (hMemRange i hi1 hiLt)
    have hDi := hDonMono i hi1 hiLt
    have hDF := hDi.2 st0 hInv rfl (monoStepSt_comp_false_imp (hKMono i hi1 hiLt).1 hDi.1 hInv rfl hOutF).2 d hd
    unfold syncDonationStepSt at hDF; unfold syncDonationStep; dsimp only [st0] at hDF ⊢
    cases hMatch : (d.firstWriteTask == i && decide (d.lastReadTask < i)) with
    | false => rfl
    | true =>
      simp only [hMatch, ↓reduceIte] at hDF ⊢
      cases hSat : (!syncDonationSatisfied tbls.1 d) with
      | false => rfl
      | true => simp only [hSat, ↓reduceIte] at hDF ⊢; rw [syncStateApplyWait_changed_eq] at hDF; exact hDF

/-- `syncStep` preserves `SyncLoopInv` (size, `hasSrc1Dma`, `hasSrc2Dma`, `src2HandoffNe = false`,
    PE scratch coherence), satisfies `SyncStepMono` (wait-bit & NE dep monotonicity), never decreases
    `syncProgressMeasure`, and strictly increases `syncProgressMeasure` by at least `+1` whenever
    `changed = true`. -/
theorem syncStep_mono
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation)
    (initSyncs : Array TaskSyncInfo)
    (hValid : SyncPreValid pre donations)
    (hInv : SyncLoopInv pre initSyncs) :
    let (nextSyncs, changed) := syncStep pre donations initSyncs
    SyncLoopInv pre nextSyncs ∧
    SyncStepMono pre initSyncs nextSyncs ∧
    syncProgressMeasure pre initSyncs ≤ syncProgressMeasure pre nextSyncs ∧
    (changed = true → syncProgressMeasure pre initSyncs + 1 ≤ syncProgressMeasure pre nextSyncs) ∧
    (changed = false → nextSyncs = initSyncs) :=
  (syncStep_core pre donations initSyncs hValid hInv).1

private theorem syncAllLt_false_exists (p : Nat → Bool) :
    ∀ n, syncAllLt p n = false → ∃ i < n, p i = false := by
  intro n
  induction n with
  | zero => intro h; cases h
  | succ m ih =>
    intro h
    rcases Bool.and_eq_false_iff.mp h with hPrev | hM
    · obtain ⟨i, hi, hp⟩ := ih hPrev; exact ⟨i, Nat.lt_succ_of_lt hi, hp⟩
    · exact ⟨m, Nat.lt_succ_self m, hM⟩

private theorem bool_ite_true_eq_false {c b : Bool} (h : (if c = true then b else true) = false) :
    c = true ∧ b = false := by
  cases c with
  | false => cases h
  | true => exact ⟨rfl, h⟩

/-- Progress theorem for `syncStep`: whenever `SyncPreValid pre donations`, `SyncLoopInv pre initSyncs`,
    and `syncStateConverged pre donations initSyncs = false`, `syncStep pre donations initSyncs`
    is GUARANTEED to return `(nextSyncs, true)` with `SyncLoopInv pre nextSyncs` and
    `syncProgressMeasure pre nextSyncs ≥ syncProgressMeasure pre initSyncs + 1`. -/
theorem syncStep_progress
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation)
    (initSyncs : Array TaskSyncInfo)
    (hValid : SyncPreValid pre donations)
    (hInv : SyncLoopInv pre initSyncs)
    (hNotConv : syncStateConverged pre donations initSyncs = false) :
    let (nextSyncs, changed) := syncStep pre donations initSyncs
    SyncLoopInv pre nextSyncs ∧
    changed = true ∧
    syncProgressMeasure pre initSyncs + 1 ≤ syncProgressMeasure pre nextSyncs := by
  obtain ⟨hMono, hWit⟩ := syncStep_core pre donations initSyncs hValid hInv
  dsimp only
  suffices hCh : (syncStep pre donations initSyncs).2 = true by
    exact ⟨hMono.1, hCh, hMono.2.2.2.1 hCh⟩
  cases hC : (syncStep pre donations initSyncs).2 with
  | true => rfl
  | false =>
    exfalso
    obtain ⟨hWitK, hWitD⟩ := hWit hC
    clear hMono hWit hC
    unfold syncStateConverged at hNotConv
    extract_lets -underBinder +onlyGivenNames fps at hNotConv
    dsimp -zetaDelta only at hNotConv
    have hFpsSz : fps.size = pre.size := buildSyncFootprints_size pre initSyncs
    rcases Bool.and_eq_false_iff.mp hNotConv with hTasksF | hDonsF
    · clear hNotConv hWitD
      obtain ⟨i, hiSz, hiF⟩ := syncAllLt_false_exists _ fps.size hTasksF; clear hTasksF
      have hiLt : i < pre.size := hFpsSz ▸ hiSz
      have hiPos : 1 ≤ i := by cases i with | zero => cases hiF | succ _ => exact Nat.succ_pos _
      rw [beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hiPos), bool_ite_f] at hiF
      obtain ⟨k, hki, hkF⟩ := syncAllLt_false_exists _ i hiF; clear hiF
      rcases Bool.and_eq_false_iff.mp hkF with hDLF | hDonPairF
      · clear hkF
        rcases Bool.and_eq_false_iff.mp hDLF with hDramF | hL2F
        · clear hDLF
          obtain ⟨ia, hia, hiaF⟩ := syncAllLt_false_exists _ fps[k]!.dramAccesses.size hDramF; clear hDramF
          obtain ⟨ib, hib, hibF⟩ := syncAllLt_false_exists _ fps[i]!.dramAccesses.size hiaF; clear hiaF
          obtain ⟨hConf, hibF⟩ := bool_ite_true_eq_false hibF
          have haMem := getElem!_pos fps[k]!.dramAccesses ia hia ▸ Array.getElem_mem_toList hia
          have hbMem := getElem!_pos fps[i]!.dramAccesses ib hib ▸ Array.getElem_mem_toList hib
          have hT := syncDramPairStep_progress pre donations initSyncs hValid hInv i k hki hiLt _ _ haMem hbMem hConf hibF
          have hF := (hWitK i hiPos hiLt k hki).1 _ haMem _ hbMem
          rw [hT] at hF; cases hF
        · clear hDLF
          obtain ⟨ia, hia, hiaF⟩ := syncAllLt_false_exists _ fps[k]!.l2Accesses.size hL2F; clear hL2F
          obtain ⟨ib, hib, hibF⟩ := syncAllLt_false_exists _ fps[i]!.l2Accesses.size hiaF; clear hiaF
          obtain ⟨hConf, hibF⟩ := bool_ite_true_eq_false hibF
          have hT := syncL2PairStep_progress pre initSyncs hInv i k hki hiLt _ _ hConf hibF
          have hF := (hWitK i hiPos hiLt k hki).2.1 _ (getElem!_pos fps[k]!.l2Accesses ia hia ▸ Array.getElem_mem_toList hia)
            _ (getElem!_pos fps[i]!.l2Accesses ib hib ▸ Array.getElem_mem_toList hib)
          rw [hT] at hF; cases hF
      · clear hkF
        obtain ⟨hConf, hDonPairF⟩ := bool_ite_true_eq_false hDonPairF
        have hT := syncDonationPairStep_progress pre donations initSyncs hInv i k hki hiLt hConf hDonPairF
        have hF := (hWitK i hiPos hiLt k hki).2.2
        rw [hT] at hF; cases hF
    · clear hNotConv hWitK
      obtain ⟨di, hdi, hdiF⟩ := syncAllLt_false_exists _ donations.size hDonsF; clear hDonsF
      obtain ⟨hCond, hdiF⟩ := bool_ite_true_eq_false hdiF
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      have hiLt : donations[di]!.firstWriteTask < pre.size := hFpsSz ▸ hCond.1
      have hT := syncDonationStep_progress pre initSyncs hInv donations[di]!.firstWriteTask hiLt donations[di]! rfl hCond.2 hdiF
      have hF := hWitD donations[di]!.firstWriteTask (Nat.lt_of_le_of_lt (Nat.zero_le _) hCond.2) hiLt _ (getElem!_pos donations di hdi ▸ Array.getElem_mem_toList hdi)
      rw [hT] at hF; cases hF

end Vane.Proofs.Sync
