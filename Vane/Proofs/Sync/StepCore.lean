module

import all Vane.Verify
import all Vane.Backend.SyncAndEmit
import Vane.Proofs.Sync.Converged
public import Vane.Proofs.Sync.StepBasics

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

-- ----------------------------------------------------------------------------
-- `syncStep` pure leaf transitions, monotonicity, equivalence, and progress
-- ----------------------------------------------------------------------------

/-- Pure leaf transition for a single DRAM access pair `(a, b)` in `syncStep`. -/
@[expose] def syncDramPairStep
    (pre : Array PreparedEmitTask) (fps : Array VerifiedTaskFootprint)
    (hbTbl : Array (Array Bool)) (latestPeArr : Array (Option Nat))
    (i k : Nat) (a b : VerifiedDramAccess) (st : Array TaskSyncInfo × Bool) :
    Array TaskSyncInfo × Bool :=
  let hbEq := fun x y => x == y || reachB hbTbl x y
  if a.resource == b.resource && (a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi then
    if !syncDramPairSatisfied fps hbTbl latestPeArr[i]! k i a b then
      if b.port == .kernel then
        match fps[i]!.extProducerTask with
        | some p =>
          if k < p then applyWaitAndCascade pre hbTbl latestPeArr syncSetSrc1Wait k p fps[k]!.engine st
          else st
        | none => st
      else if fps[i]!.engine == .ne &&
              (b.port == .src1Dma || (fps[i]!.sync.hasSrc1Dma && b.port != .resDma)) then
        let st1 :=
          if st.1[i]!.src1DepKind != 1 || st.1[i]!.src1DepDist != 0 then
            (st.1.set! i { st.1[i]! with src1DepKind := 1, src1DepDist := 0 }, true)
          else st
        if !hbEq k (i - 1) then
          applyWaitAndCascade pre hbTbl latestPeArr syncSetSrc1Wait k (i - 1) fps[k]!.engine st1
        else
          applyWaitAndCascade pre hbTbl latestPeArr syncSetSrc1Wait k i fps[k]!.engine st1
      else if fps[i]!.engine == .pe && b.port == .src2Dma then
        applyWaitAndCascade pre hbTbl latestPeArr syncSetSrc2Wait k i fps[k]!.engine st
      else
        applyWaitAndCascade pre hbTbl latestPeArr syncSetSrc1Wait k i fps[k]!.engine st
    else st
  else st

/-- Pure leaf transition for a single L2 access pair `(a, b)` in `syncStep`. -/
@[expose] def syncL2PairStep
    (pre : Array PreparedEmitTask) (fps : Array VerifiedTaskFootprint)
    (hbTbl hblTbl : Array (Array Bool)) (latestNeArr latestPeArr : Array (Option Nat))
    (i k : Nat) (a b : VerifiedL2Access) (st : Array TaskSyncInfo × Bool) :
    Array TaskSyncInfo × Bool :=
  let hbEq := fun x y => x == y || reachB hbTbl x y
  if (a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi then
    if !syncL2PairSatisfied fps hbTbl hblTbl latestNeArr[i]! latestPeArr[i]! k i a b then
      if fps[i]!.engine == .pe && (b.role == .src2Stage || b.role == .src2L2) then
        applyWaitAndCascade pre hbTbl latestPeArr syncSetSrc2Wait k i fps[k]!.engine st
      else if fps[i]!.engine == .ne && fps[i]!.sync.hasSrc1Dma &&
              b.role != .resStage && b.role != .resL2 then
        let st1 :=
          if st.1[i]!.src1DepKind != 1 || st.1[i]!.src1DepDist != 0 then
            (st.1.set! i { st.1[i]! with src1DepKind := 1, src1DepDist := 0 }, true)
          else st
        let st2 :=
          if !hbEq k (i - 1) then
            applyWaitAndCascade pre hbTbl latestPeArr syncSetSrc1Wait k (i - 1) fps[k]!.engine st1
          else st1
        let resNeedsR := a.role == .resStage || (a.role == .resL2 && fps[k]!.isMultiBatch)
        if b.role == .src1Stage && resNeedsR then
          applyWaitAndCascade pre hbTbl latestPeArr syncSetSrc1Wait k i fps[k]!.engine st2
        else st2
      else
        applyWaitAndCascade pre hbTbl latestPeArr syncSetSrc1Wait k i fps[k]!.engine st
    else st
  else st

/-- Pure leaf transition for a single `BufferDonation` in `syncStep`. -/
@[expose] def syncDonationStep
    (pre : Array PreparedEmitTask)
    (hbTbl : Array (Array Bool)) (latestPeArr : Array (Option Nat))
    (i : Nat) (d : BufferDonation) (st : Array TaskSyncInfo × Bool) :
    Array TaskSyncInfo × Bool :=
  if d.firstWriteTask == i && d.lastReadTask < i then
    if !syncDonationSatisfied hbTbl d then
      applyWaitAndCascade pre hbTbl latestPeArr syncSetSrc1Wait d.lastReadTask i pre[d.lastReadTask]!.task.engine st
    else st
  else st

/-- Pure leaf transition for a single all-pairs `BufferDonation` conflict `(k, i)` in `syncStep`. -/
@[expose] def syncDonationPairStep
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation)
    (fps : Array VerifiedTaskFootprint)
    (hbTbl : Array (Array Bool)) (latestPeArr : Array (Option Nat))
    (i k : Nat) (st : Array TaskSyncInfo × Bool) :
    Array TaskSyncInfo × Bool :=
  if syncDonationPairConflict donations fps[k]! fps[i]! then
    if !reachB hbTbl k i then
      applyWaitAndCascade pre hbTbl latestPeArr syncSetSrc1Wait k i fps[k]!.engine st
    else st
  else st

theorem kernelProducer_of_fps_mem
    {pre : Array PreparedEmitTask} {donations : Array BufferDonation} {initSyncs : Array TaskSyncInfo}
    (hValid : SyncPreValid pre donations) {i k : Nat} (hki : k < i) (hiLt : i < pre.size)
    {a b : VerifiedDramAccess}
    (haMem : a ∈ (buildSyncFootprints pre initSyncs)[k]!.dramAccesses.toList)
    (hbMem : b ∈ (buildSyncFootprints pre initSyncs)[i]!.dramAccesses.toList)
    (hConf : (a.resource == b.resource && (a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi) = true)
    (hK : (b.port == .kernel) = true) :
    a.isWrite = true ∧ ∃ p, (buildSyncFootprints pre initSyncs)[i]!.extProducerTask = some p ∧ k ≤ p ∧ p < i := by
  have haPre : a ∈ pre[k]!.dramAccesses.toList := by
    rw [buildSyncFootprints_getElem! pre initSyncs k (Nat.lt_trans hki hiLt)] at haMem; exact haMem
  have hbPre : b ∈ pre[i]!.dramAccesses.toList := by
    rw [buildSyncFootprints_getElem! pre initSyncs i hiLt] at hbMem; exact hbMem
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hConf
  obtain ⟨hAW, p, hpEq, hkp, hpLt⟩ := hValid.kernelProducerValid i hiLt k hki a haPre b hbPre
    (barResource_beq_eq hConf.1.1) hConf.1.2 hConf.2 (dramPort_beq_eq hK)
  exact ⟨hAW, p, by rw [buildSyncFootprints_getElem! pre initSyncs i hiLt]; exact hpEq, hkp, hpLt⟩

theorem syncDramPairStep_progress
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation)
    (initSyncs : Array TaskSyncInfo)
    (hValid : SyncPreValid pre donations) (hInv : SyncLoopInv pre initSyncs)
    (i k : Nat) (hki : k < i) (hiLt : i < pre.size)
    (a b : VerifiedDramAccess)
    (haMem : a ∈ (buildSyncFootprints pre initSyncs)[k]!.dramAccesses.toList)
    (hbMem : b ∈ (buildSyncFootprints pre initSyncs)[i]!.dramAccesses.toList)
    (hConf : (a.resource == b.resource && (a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi) = true)
    (hUnsat : syncDramPairSatisfied (buildSyncFootprints pre initSyncs)
      (buildHBReachTables (buildSyncFootprints pre initSyncs)).1
      (vLatestEngArrays (buildSyncFootprints pre initSyncs)).2[i]! k i a b = false) :
    let fps := buildSyncFootprints pre initSyncs
    (syncDramPairStep pre fps (buildHBReachTables fps).1 (vLatestEngArrays fps).2 i k a b
      (initSyncs, false)).2 = true := by
  intro fps
  let hbTbl := (buildHBReachTables fps).1
  let latestPeArr := (vLatestEngArrays fps).2
  have hkLt : k < pre.size := Nat.lt_trans hki hiLt
  have hiSync : fps[i]!.sync = initSyncs[i]! := by rw [buildSyncFootprints_getElem! pre initSyncs i hiLt]
  unfold syncDramPairStep; dsimp only
  have hUnsat' : syncDramPairSatisfied fps hbTbl latestPeArr[i]! k i a b = false := hUnsat
  rw [hConf, hUnsat', Bool.not_false, bool_ite_t, bool_ite_t]
  unfold syncDramPairSatisfied at hUnsat'; dsimp only at hUnsat'
  cases hK : (b.port == .kernel) with
  | true =>
    rw [bool_ite_t]; rw [hK, bool_ite_t] at hUnsat'
    obtain ⟨_, p, hpEq, hkpLe, hpLt⟩ := kernelProducer_of_fps_mem hValid hki hiLt haMem hbMem hConf hK
    rw [hpEq] at hUnsat' ⊢
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hUnsat'
    have hkp : k < p := Nat.lt_of_le_of_ne hkpLe hUnsat'.1
    dsimp only; rw [ite_eq_left hkp]
    exact src1Wait_or_cascade_progress pre initSyncs hInv k p hkp (Nat.lt_trans hpLt hiLt) hUnsat'.2
  | false =>
    rw [bool_ite_f]; rw [hK, bool_ite_f] at hUnsat'
    cases hNeBar : (fps[i]!.engine == .ne &&
        (b.port == .src1Dma || (fps[i]!.sync.hasSrc1Dma && b.port != .resDma))) with
    | true =>
      rw [bool_ite_t]
      have hNC := (Bool.and_eq_true _ _).mp hNeBar
      have hSatFalse : (fps[i]!.sync.src1DepKind == 1 && fps[i]!.sync.src1DepDist == 0 &&
          (k == i - 1 || reachB hbTbl k (i - 1))) = false := by
        cases hS1 : (b.port == .src1Dma) with
        | true =>
          rw [show (fps[i]!.engine == .ne && b.port == .src1Dma) = true by
            rw [hNC.1, hS1]; rfl, bool_ite_t] at hUnsat'
          exact hUnsat'
        | false =>
          have hS1' : (fps[i]!.sync.hasSrc1Dma && b.port != .resDma) = true := by
            rw [hS1, Bool.false_or] at hNC; exact hNC.2
          have hNotPe : (fps[i]!.engine == .pe) = false := by rw [engine_beq_eq hNC.1]; rfl
          rw [show (fps[i]!.engine == .ne && b.port == .src1Dma) = false by rw [hS1, Bool.and_false],
              bool_ite_f,
              show (fps[i]!.engine == .pe && b.port == .src2Dma) = false by rw [hNotPe, Bool.false_and],
              bool_ite_f,
              show (fps[i]!.engine == .ne && fps[i]!.sync.hasSrc1Dma && b.port != .resDma) = true by
                have h2 := (Bool.and_eq_true _ _).mp hS1'
                rw [hNC.1, h2.1, h2.2]; rfl,
              bool_ite_t] at hUnsat'
          exact hUnsat'
      cases hDepNeed : (initSyncs[i]!.src1DepKind != 1 || initSyncs[i]!.src1DepDist != 0) with
      | true =>
        rw [bool_ite_t]
        cases (!(k == i - 1 || reachB hbTbl k (i - 1))) with
        | true => exact applyWaitAndCascade_snd_true pre hbTbl latestPeArr syncSetSrc1Wait k (i - 1) fps[k]!.engine _
        | false => exact applyWaitAndCascade_snd_true pre hbTbl latestPeArr syncSetSrc1Wait k i fps[k]!.engine _
      | false =>
        rw [bool_ite_f]
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hDepNeed
        rw [show (fps[i]!.sync.src1DepKind == 1) = true from beq_iff_eq.mpr (hiSync ▸ hDepNeed.1),
            show (fps[i]!.sync.src1DepDist == 0) = true from beq_iff_eq.mpr (hiSync ▸ hDepNeed.2),
            Bool.true_and, Bool.true_and] at hSatFalse
        simp only [Bool.or_eq_false_iff] at hSatFalse
        have hNotHb : (!(k == i - 1 || reachB hbTbl k (i - 1))) = true := by
          rw [hSatFalse.1, hSatFalse.2]; rfl
        rw [hNotHb, bool_ite_t]
        exact src1Wait_or_cascade_progress pre initSyncs hInv k (i - 1)
          (Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt hki) (beq_eq_false_iff_ne.mp hSatFalse.1))
          (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hiLt) hSatFalse.2
    | false =>
      rw [bool_ite_f]
      have hNeS1F : (fps[i]!.engine == .ne && b.port == .src1Dma) = false := by
        cases h1 : (fps[i]!.engine == .ne) with
        | false => rw [Bool.false_and]
        | true => cases h2 : (b.port == .src1Dma) with
          | false => rfl
          | true => rw [h1, h2] at hNeBar; cases hNeBar
      rw [hNeS1F, bool_ite_f] at hUnsat'
      cases hPeS2 : (fps[i]!.engine == .pe && b.port == .src2Dma) with
      | true =>
        rw [bool_ite_t]; rw [hPeS2, bool_ite_t] at hUnsat'; simp only [Bool.or_eq_false_iff] at hUnsat'
        exact vSrcWait_or_cascade_progress true pre initSyncs hInv k i hki hiLt hUnsat'.2 hUnsat'.1.2
      | false =>
        rw [bool_ite_f]; rw [hPeS2, bool_ite_f] at hUnsat'
        have hNeNonResF : (fps[i]!.engine == .ne && fps[i]!.sync.hasSrc1Dma && b.port != .resDma) = false := by
          cases h1 : (fps[i]!.engine == .ne) with
          | false => rw [Bool.false_and, Bool.false_and]
          | true => cases h2 : (fps[i]!.sync.hasSrc1Dma && b.port != .resDma) with
            | false =>
              cases h3 : fps[i]!.sync.hasSrc1Dma with
              | false => rw [Bool.and_false, Bool.false_and]
              | true => rw [h3, Bool.true_and] at h2; rw [h2, Bool.and_false]
            | true => rw [h1, h2, Bool.or_true] at hNeBar; cases hNeBar
        rw [hNeNonResF, bool_ite_f] at hUnsat'
        have hNotHb : reachB hbTbl k i = false := by
          cases hWr : (a.isWrite && !b.isWrite) with
          | true => rw [hWr] at hUnsat'; exact (Bool.or_eq_false_iff.mp hUnsat').1
          | false => rw [hWr] at hUnsat'; exact hUnsat'
        exact src1Wait_or_cascade_progress pre initSyncs hInv k i hki hiLt hNotHb

theorem syncL2PairStep_progress
    (pre : Array PreparedEmitTask) (initSyncs : Array TaskSyncInfo)
    (hInv : SyncLoopInv pre initSyncs) (i k : Nat) (hki : k < i) (hiLt : i < pre.size)
    (a b : VerifiedL2Access)
    (hConf : ((a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi) = true)
    (hUnsat : syncL2PairSatisfied (buildSyncFootprints pre initSyncs)
      (buildHBReachTables (buildSyncFootprints pre initSyncs)).1
      (buildHBReachTables (buildSyncFootprints pre initSyncs)).2
      (vLatestEngArrays (buildSyncFootprints pre initSyncs)).1[i]!
      (vLatestEngArrays (buildSyncFootprints pre initSyncs)).2[i]! k i a b = false) :
    let fps := buildSyncFootprints pre initSyncs
    let tbls := buildHBReachTables fps
    let lats := vLatestEngArrays fps
    (syncL2PairStep pre fps tbls.1 tbls.2 lats.1 lats.2 i k a b (initSyncs, false)).2 = true := by
  intro fps tbls lats
  have hiSync : fps[i]!.sync = initSyncs[i]! := by rw [buildSyncFootprints_getElem! pre initSyncs i hiLt]
  unfold syncL2PairStep; dsimp only
  have hUnsat' : syncL2PairSatisfied fps tbls.1 tbls.2 lats.1[i]! lats.2[i]! k i a b = false := hUnsat
  rw [hConf, hUnsat', Bool.not_false, bool_ite_t, bool_ite_t]
  unfold syncL2PairSatisfied vL2PairOrdered at hUnsat'; dsimp only at hUnsat'
  cases hPeS2 : (fps[i]!.engine == .pe && (b.role == .src2Stage || b.role == .src2L2)) with
  | true =>
    rw [bool_ite_t]; rw [hPeS2, bool_ite_t] at hUnsat'; simp only [Bool.or_eq_false_iff] at hUnsat'
    exact vSrcWait_or_cascade_progress true pre initSyncs hInv k i hki hiLt hUnsat'.1.2 hUnsat'.1.1
  | false =>
    rw [bool_ite_f]; rw [hPeS2, bool_ite_f] at hUnsat'
    cases hNeL2 : (fps[i]!.engine == .ne && fps[i]!.sync.hasSrc1Dma &&
        b.role != .resStage && b.role != .resL2) with
    | true =>
      rw [bool_ite_t]; rw [hNeL2, bool_ite_t] at hUnsat'
      have hNC := (Bool.and_eq_true _ _).mp hNeL2
      have hNC1 := (Bool.and_eq_true _ _).mp hNC.1
      have hNC2 := (Bool.and_eq_true _ _).mp hNC1.1
      have hBarEq : vNeSrc1Barrier fps (fun x y => x == y || reachB tbls.1 x y) k i =
          (fps[i]!.sync.src1DepKind == 1 && fps[i]!.sync.src1DepDist == 0 && (k == i - 1 || reachB tbls.1 k (i - 1))) := by
        unfold vNeSrc1Barrier; dsimp only; rw [hNC2.1, hNC2.2]; simp only [Bool.true_and]
      rw [hBarEq] at hUnsat'
      clear hBarEq
      cases hDepNeed : (initSyncs[i]!.src1DepKind != 1 || initSyncs[i]!.src1DepDist != 0) with
      | true =>
        rw [bool_ite_t]
        have hS2 : (if (!(k == i - 1 || reachB tbls.1 k (i - 1))) = true then
            applyWaitAndCascade pre tbls.1 lats.2 syncSetSrc1Wait k (i - 1) fps[k]!.engine
              (initSyncs.set! i { initSyncs[i]! with src1DepKind := 1, src1DepDist := 0 }, true)
            else (initSyncs.set! i { initSyncs[i]! with src1DepKind := 1, src1DepDist := 0 }, true)).2 = true := by
          cases (!(k == i - 1 || reachB tbls.1 k (i - 1))) with
          | false => rfl
          | true => exact applyWaitAndCascade_snd_true pre tbls.1 lats.2 syncSetSrc1Wait k (i - 1) fps[k]!.engine _
        cases (b.role == .src1Stage && (a.role == .resStage || (a.role == .resL2 && fps[k]!.isMultiBatch))) with
        | false => exact hS2
        | true =>
          have hPair : ∀ p : Array TaskSyncInfo × Bool, p.2 = true →
              (applyWaitAndCascade pre tbls.1 lats.2 syncSetSrc1Wait k i fps[k]!.engine p).2 = true := by
            intro ⟨s, b0⟩ hb0; subst hb0
            exact applyWaitAndCascade_snd_true pre tbls.1 lats.2 syncSetSrc1Wait k i fps[k]!.engine s
          exact hPair _ hS2
      | false =>
        rw [bool_ite_f]
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hDepNeed
        rw [show (fps[i]!.sync.src1DepKind == 1) = true from beq_iff_eq.mpr (hiSync ▸ hDepNeed.1),
            show (fps[i]!.sync.src1DepDist == 0) = true from beq_iff_eq.mpr (hiSync ▸ hDepNeed.2),
            Bool.true_and, Bool.true_and] at hUnsat'
        by_cases hHbPrev : (k == i - 1 || reachB tbls.1 k (i - 1)) = true
        · simp only [hHbPrev, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hUnsat' ⊢
          by_cases hStg : (b.role == .src1Stage && (a.role == .resStage || (a.role == .resL2 && fps[k]!.isMultiBatch))) = true
          · simp only [hStg, ↓reduceIte, Bool.and_true] at hUnsat' ⊢
            simp only [Bool.or_eq_false_iff] at hUnsat'
            exact vSrcWait_or_cascade_progress false pre initSyncs hInv k i hki hiLt hUnsat'.1 hUnsat'.2
          · have hStgF : (b.role == .src1Stage && (a.role == .resStage || (a.role == .resL2 && fps[k]!.isMultiBatch))) = false :=
              Bool.eq_false_iff.mpr hStg
            simp only [hStgF, Bool.false_eq_true, ↓reduceIte] at hUnsat'; cases hUnsat'
        · have hHbPrevF : (k == i - 1 || reachB tbls.1 k (i - 1)) = false := Bool.eq_false_iff.mpr hHbPrev
          simp only [hHbPrevF, Bool.not_false, ↓reduceIte]
          simp only [Bool.or_eq_false_iff] at hHbPrevF
          have hS2 : (applyWaitAndCascade pre tbls.1 lats.2 syncSetSrc1Wait k (i - 1) fps[k]!.engine
              (initSyncs, false)).2 = true :=
            src1Wait_or_cascade_progress pre initSyncs hInv k (i - 1)
              (Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt hki) (beq_eq_false_iff_ne.mp hHbPrevF.1))
              (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hiLt) hHbPrevF.2
          cases (b.role == .src1Stage && (a.role == .resStage || (a.role == .resL2 && fps[k]!.isMultiBatch))) with
          | false => exact hS2
          | true =>
            have hPair : ∀ p : Array TaskSyncInfo × Bool, p.2 = true →
                (applyWaitAndCascade pre tbls.1 lats.2 syncSetSrc1Wait k i fps[k]!.engine p).2 = true := by
              intro ⟨s, b0⟩ hb0; subst hb0
              exact applyWaitAndCascade_snd_true pre tbls.1 lats.2 syncSetSrc1Wait k i fps[k]!.engine s
            exact hPair _ hS2
    | false =>
      rw [bool_ite_f]; rw [hNeL2, bool_ite_f] at hUnsat'
      cases hStg : (b.role == .src1Stage && (a.role == .resStage || (a.role == .resL2 && fps[k]!.isMultiBatch))) with
      | true =>
        rw [hStg, bool_ite_t] at hUnsat'; simp only [Bool.or_eq_false_iff] at hUnsat'
        exact vSrcWait_or_cascade_progress false pre initSyncs hInv k i hki hiLt hUnsat'.1 hUnsat'.2
      | false =>
        rw [hStg, bool_ite_f] at hUnsat'
        cases hARes : (a.role == .resStage || (a.role == .resL2 && fps[k]!.isMultiBatch)) with
        | true =>
          rw [hARes, bool_ite_t] at hUnsat'
          exact src1Wait_or_cascade_progress pre initSyncs hInv k i hki hiLt hUnsat'
        | false =>
          rw [hARes, bool_ite_f] at hUnsat'; simp only [Bool.or_eq_false_iff] at hUnsat'
          have hNotHb : reachB tbls.1 k i = false := by
            cases hR : reachB tbls.1 k i with
            | false => rfl
            | true => rw [buildHBReachTables_hb_imp_hbl fps k i hR] at hUnsat'; cases hUnsat'.1
          exact src1Wait_or_cascade_progress pre initSyncs hInv k i hki hiLt hNotHb

theorem syncDonationStep_progress
    (pre : Array PreparedEmitTask) (initSyncs : Array TaskSyncInfo)
    (hInv : SyncLoopInv pre initSyncs) (i : Nat) (hiLt : i < pre.size) (d : BufferDonation)
    (hFirst : d.firstWriteTask = i) (hOrd : d.lastReadTask < i)
    (hUnsat : syncDonationSatisfied (buildHBReachTables (buildSyncFootprints pre initSyncs)).1 d = false) :
    let fps := buildSyncFootprints pre initSyncs
    (syncDonationStep pre (buildHBReachTables fps).1 (vLatestEngArrays fps).2 i d
      (initSyncs, false)).2 = true := by
  intro fps
  unfold syncDonationStep
  have hUnsat' : syncDonationSatisfied (buildHBReachTables fps).1 d = false := hUnsat
  have hCond : (d.firstWriteTask == i && decide (d.lastReadTask < i)) = true := by
    rw [beq_iff_eq.mpr hFirst, decide_eq_true hOrd]; rfl
  rw [hCond, hUnsat']
  simp only [Bool.not_false, ↓reduceIte]
  unfold syncDonationSatisfied at hUnsat'; rw [hFirst] at hUnsat'
  rw [show pre[d.lastReadTask]!.task.engine = fps[d.lastReadTask]!.engine by
    rw [buildSyncFootprints_getElem! pre initSyncs d.lastReadTask (Nat.lt_trans hOrd hiLt)]]
  exact src1Wait_or_cascade_progress pre initSyncs hInv d.lastReadTask i hOrd hiLt hUnsat'

theorem syncDonationPairStep_progress
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation) (initSyncs : Array TaskSyncInfo)
    (hInv : SyncLoopInv pre initSyncs) (i k : Nat) (hki : k < i) (hiLt : i < pre.size)
    (hConf : syncDonationPairConflict donations
      (buildSyncFootprints pre initSyncs)[k]! (buildSyncFootprints pre initSyncs)[i]! = true)
    (hUnsat : reachB (buildHBReachTables (buildSyncFootprints pre initSyncs)).1 k i = false) :
    let fps := buildSyncFootprints pre initSyncs
    (syncDonationPairStep pre donations fps (buildHBReachTables fps).1 (vLatestEngArrays fps).2 i k
      (initSyncs, false)).2 = true := by
  intro fps
  unfold syncDonationPairStep
  have hConf' : syncDonationPairConflict donations fps[k]! fps[i]! = true := hConf
  have hUnsat' : reachB (buildHBReachTables fps).1 k i = false := hUnsat
  rw [hConf', hUnsat']; simp only [Bool.not_false, ↓reduceIte]
  exact src1Wait_or_cascade_progress pre initSyncs hInv k i hki hiLt hUnsat'

theorem ite_yield_id {β : Type} {c : Bool} {t : ForInStep β} {a b : β}
    (h : c = true → t = ForInStep.yield a) :
    (if c = true then t else ForInStep.yield b) = ForInStep.yield (if c = true then a else b) := by
  cases c with | false => rfl | true => exact h rfl

theorem ite_yield_both {β : Type} {c : Bool} {t e : ForInStep β} {a b : β}
    (ht : c = true → t = ForInStep.yield a) (he : c = false → e = ForInStep.yield b) :
    (if c = true then t else e) = ForInStep.yield (if c = true then a else b) := by
  cases c with | false => exact he rfl | true => exact ht rfl

private def cascadeStLoop
    (hbEq : Nat → Nat → Bool) (latestPeArr : Array (Option Nat)) (k : Nat)
    (s0 : Array TaskSyncInfo) (fps0 : Array VerifiedTaskFootprint)
    (ch0 dirty0 : Bool) (cur0 : Option Nat) (steps : List Nat) :
    Array TaskSyncInfo × Array VerifiedTaskFootprint × Bool × Bool × Option Nat :=
  forIn (m := Id) steps (s0, fps0, ch0, dirty0, cur0) fun _ st =>
    match st.2.2.2.2 with
    | some cur =>
      if k < cur && !hbEq k cur then
        let (sc, c) := syncSetSrc1Wait st.1[cur]! .pe
        if c then
          pure (ForInStep.yield (st.1.set! cur sc, st.2.1.set! cur { st.2.1[cur]! with sync := sc }, true, true, latestPeArr[cur]!))
        else
          pure (ForInStep.yield (st.1, st.2.1, st.2.2.1, st.2.2.2.1, latestPeArr[cur]!))
      else
        pure (ForInStep.done st)
    | none => pure (ForInStep.done st)

private theorem cascadeStLoop_mono
    (pre : Array PreparedEmitTask) (fpsRef : Array VerifiedTaskFootprint)
    (hbEq : Nat → Nat → Bool) (latestPeArr : Array (Option Nat))
    (hLat : ∀ t < pre.size, latestPeArr[t]! = vLatestEngBefore fpsRef .pe t)
    (k : Nat) (steps : List Nat) :
    ∀ (s0 : Array TaskSyncInfo) (fps0 : Array VerifiedTaskFootprint)
      (ch0 dirty0 : Bool) (cur0 : Option Nat),
      SyncLoopInv pre s0 →
      (∀ cur, cur0 = some cur → cur < pre.size) →
      let res := cascadeStLoop hbEq latestPeArr k s0 fps0 ch0 dirty0 cur0 steps
      MonoStepRes pre s0 ch0 (res.1, res.2.2.1) ∧
      (ch0 = false → res.2.2.1 = false → res.1 = s0 ∧ res.2.1 = fps0 ∧ res.2.2.2.1 = dirty0) := by
  induction steps with
  | nil =>
    intro s0 fps0 ch0 dirty0 cur0 hInv _
    dsimp only [cascadeStLoop]; rw [List.forIn_nil]
    exact ⟨monoStepRes_refl hInv, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
  | cons _ rest ih =>
    intro s0 fps0 ch0 dirty0 cur0 hInv hCurLt
    dsimp only [cascadeStLoop]; rw [List.forIn_cons]
    cases cur0 with
    | none => exact ⟨monoStepRes_refl hInv, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
    | some cur =>
      have hcurSz : cur < pre.size := hCurLt cur rfl
      cases hCond : (decide (k < cur) && !hbEq k cur) with
      | false =>
        simp only [hCond, Bool.false_eq_true, ↓reduceIte]
        exact ⟨monoStepRes_refl hInv, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
      | true =>
        simp only [hCond, ↓reduceIte]
        have hStep := setSrcWait_monoStep false pre cur hcurSz .pe s0 ch0 hInv
        dsimp only [srcWaitSetter] at hStep
        have hNextCur : ∀ c, latestPeArr[cur]! = some c → c < pre.size := fun c hc => by
          rw [hLat cur hcurSz] at hc
          exact Nat.lt_trans (vLatestEngBefore_spec fpsRef .pe cur c hc).1 hcurSz
        cases hC : (syncSetSrc1Wait s0[cur]! .pe).2 with
        | true =>
          simp only [hC, ↓reduceIte] at hStep ⊢
          dsimp only [bind, pure]
          have h2 := ih (s0.set! cur (syncSetSrc1Wait s0[cur]! .pe).1)
            (fps0.set! cur { fps0[cur]! with sync := (syncSetSrc1Wait s0[cur]! .pe).1 })
            true true latestPeArr[cur]! hStep.1 hNextCur
          have hT2 := h2.1.2.2.2.1 rfl
          refine ⟨⟨h2.1.1, hStep.2.1.trans h2.1.2.1, Nat.le_trans hStep.2.2.1 h2.1.2.2.1,
            fun _ => hT2, fun hF _ => Nat.le_trans (hStep.2.2.2.2.1 hF rfl) h2.1.2.2.1,
            fun _ hF2 => by cases hT2.symm.trans hF2⟩,
            fun _ hF2 => by cases hT2.symm.trans hF2⟩
        | false =>
          simp only [hC, Bool.false_eq_true, ↓reduceIte] at hStep ⊢
          dsimp only [bind, pure]
          exact ih s0 fps0 ch0 dirty0 latestPeArr[cur]! hInv hNextCur

private theorem cascadeStLoop_eq_cascadePeChainLoop
    (hbEq : Nat → Nat → Bool) (latestPeArr : Array (Option Nat)) (k : Nat) (steps : List Nat) :
    ∀ (s0 : Array TaskSyncInfo) (fps0 : Array VerifiedTaskFootprint)
      (ch0 dirty0 : Bool) (cur0 : Option Nat),
      let rSt := cascadeStLoop hbEq latestPeArr k s0 fps0 ch0 dirty0 cur0 steps
      let rOld := cascadePeChainLoop hbEq latestPeArr k s0 ch0 cur0 steps
      rSt.1 = rOld.1 ∧ rSt.2.2.1 = rOld.2.1 := by
  induction steps with
  | nil =>
    intro s0 fps0 ch0 dirty0 cur0
    dsimp only [cascadeStLoop, cascadePeChainLoop]
    rw [List.forIn_nil, List.forIn_nil]
    exact ⟨rfl, rfl⟩
  | cons _ rest ih =>
    intro s0 fps0 ch0 dirty0 cur0
    dsimp only [cascadeStLoop, cascadePeChainLoop]
    rw [List.forIn_cons, List.forIn_cons]
    cases cur0 with
    | none => exact ⟨rfl, rfl⟩
    | some cur =>
      cases hCond : (decide (k < cur) && !hbEq k cur) with
      | false =>
        simp only [hCond, Bool.false_eq_true, ↓reduceIte]
        exact ⟨rfl, rfl⟩
      | true =>
        simp only [hCond, ↓reduceIte]
        cases (syncSetSrc1Wait s0[cur]! .pe).2 with
        | true =>
          simp only [↓reduceIte]
          exact ih _ _ true true latestPeArr[cur]!
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih s0 fps0 ch0 dirty0 latestPeArr[cur]!

private theorem syncStateApplyWait_eq_loop
    (pre : Array PreparedEmitTask) (latestPeArr : Array (Option Nat))
    (isSrc2 : Bool) (k target : Nat) (eng : Engine) (st : SyncStepState) :
    let (s', ch) := srcWaitSetter isSrc2 st.syncs[target]! eng
    let syncs1 := if ch then st.syncs.set! target s' else st.syncs
    let fps1 := if ch then st.fps.set! target { st.fps[target]! with sync := s' } else st.fps
    let ch1 := if ch then true else st.changed
    let dirty1 := if ch && !isSrc2 then true else false
    let res :=
      if eng == .pe then
        let c := cascadeStLoop (fun a b => a == b || reachB st.hbTbl a b) latestPeArr k
          syncs1 fps1 ch1 dirty1 latestPeArr[target]! (List.range' 0 pre.size 1)
        (c.1, c.2.1, c.2.2.1, c.2.2.2.1)
      else (syncs1, fps1, ch1, dirty1)
    let (hbTbl', hblTbl') :=
      if res.2.2.2 then rebuildHBReachTablesFast pre latestPeArr res.1
      else (st.hbTbl, st.hblTbl)
    syncStateApplyWait pre latestPeArr isSrc2 k target eng st =
      { syncs := res.1, fps := res.2.1, hbTbl := hbTbl', hblTbl := hblTbl', changed := res.2.2.1 } := by
  have hSz : [:pre.size].size = pre.size := by simp [Std.Legacy.Range.size]
  unfold syncStateApplyWait
  dsimp only [Id.run, bind, pure]
  cases isSrc2 with
  | false =>
    simp only [srcWaitSetter, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
    rcases Bool.eq_false_or_eq_true (syncSetSrc1Wait st.syncs[target]! eng).2 with hCh | hCh <;>
    rcases Bool.eq_false_or_eq_true (eng == .pe) with hPe | hPe <;>
      (simp only [hCh, hPe, Bool.false_eq_true, Bool.true_and, Bool.false_and, ↓reduceIte,
        Std.Legacy.Range.forIn_eq_forIn_range', hSz, cascadeStLoop]; try rfl)
  | true =>
    simp only [srcWaitSetter, Bool.not_true, ↓reduceIte]
    rcases Bool.eq_false_or_eq_true (syncSetSrc2Wait st.syncs[target]! eng).2 with hCh | hCh <;>
    rcases Bool.eq_false_or_eq_true (eng == .pe) with hPe | hPe <;>
      (simp only [hCh, hPe, Bool.false_eq_true, Bool.and_false, ↓reduceIte,
        Std.Legacy.Range.forIn_eq_forIn_range', hSz, cascadeStLoop]; try rfl)

theorem syncStateApplyWait_monoSt
    (isSrc2 : Bool) (pre : Array PreparedEmitTask) (initSyncs : Array TaskSyncInfo)
    (k target : Nat) (htarget : target < pre.size) (eng : Engine) :
    let fpsRef := buildSyncFootprints pre initSyncs
    MonoStepSt pre (syncStateApplyWait pre (vLatestEngArrays fpsRef).2 isSrc2 k target eng) := by
  intro fpsRef st hInv
  have hFpsSz : fpsRef.size = pre.size := buildSyncFootprints_size pre initSyncs
  have hLat : ∀ t < pre.size, (vLatestEngArrays fpsRef).2[t]! = vLatestEngBefore fpsRef .pe t :=
    fun t ht => (vLatestEngArrays_spec_local fpsRef).2.2.2 t (hFpsSz ▸ ht)
  have hNextCur : ∀ c, (vLatestEngArrays fpsRef).2[target]! = some c → c < pre.size := fun c hc => by
    rw [hLat target htarget] at hc
    exact Nat.lt_trans (vLatestEngBefore_spec fpsRef .pe target c hc).1 htarget
  have hBranchFalse : ∀ (hSet : MonoStepRes pre st.syncs st.changed (st.syncs, st.changed)),
      let res :=
        if (eng == .pe) = true then
          let c := cascadeStLoop (fun a b => a == b || reachB st.hbTbl a b) (vLatestEngArrays fpsRef).2 k
            st.syncs st.fps st.changed false (vLatestEngArrays fpsRef).2[target]! (List.range' 0 pre.size 1)
          (c.1, c.2.1, c.2.2.1, c.2.2.2.1)
        else (st.syncs, st.fps, st.changed, false)
      let st' : SyncStepState :=
        let (hbTbl', hblTbl') :=
          if res.2.2.2 then rebuildHBReachTablesFast pre (vLatestEngArrays fpsRef).2 res.1
          else (st.hbTbl, st.hblTbl)
        { syncs := res.1, fps := res.2.1, hbTbl := hbTbl', hblTbl := hblTbl', changed := res.2.2.1 }
      MonoStepRes pre st.syncs st.changed (st'.syncs, st'.changed) ∧
        (st.changed = false → st'.changed = false → st' = st) := fun hSet => by
    cases (eng == .pe) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨hSet, fun _ _ => trivial⟩
    | true =>
      simp only [↓reduceIte]
      obtain ⟨hC, hCEq⟩ := cascadeStLoop_mono pre fpsRef (fun a b => a == b || reachB st.hbTbl a b)
        (vLatestEngArrays fpsRef).2 hLat k (List.range' 0 pre.size 1)
        st.syncs st.fps st.changed false (vLatestEngArrays fpsRef).2[target]! hInv hNextCur
      refine ⟨hC, fun hStF hResF => ?_⟩
      obtain ⟨hS, hFps, hDirty⟩ := hCEq hStF hResF
      rcases st with ⟨s, fp, hb, hbl, ch⟩
      dsimp only at hStF hS hFps hDirty hResF ⊢
      subst hStF
      rw [hDirty]; simp only [Bool.false_eq_true, ↓reduceIte, hS, hFps, hResF]
  have hBranchTrue : ∀ (s' : TaskSyncInfo) (dirty1 : Bool)
      (hSet : MonoStepRes pre st.syncs st.changed (st.syncs.set! target s', true)),
      let s1 := st.syncs.set! target s'
      let fps1 := st.fps.set! target { st.fps[target]! with sync := s' }
      let res :=
        if (eng == .pe) = true then
          let c := cascadeStLoop (fun a b => a == b || reachB st.hbTbl a b) (vLatestEngArrays fpsRef).2 k
            s1 fps1 true dirty1 (vLatestEngArrays fpsRef).2[target]! (List.range' 0 pre.size 1)
          (c.1, c.2.1, c.2.2.1, c.2.2.2.1)
        else (s1, fps1, true, dirty1)
      let st' : SyncStepState :=
        let (hbTbl', hblTbl') :=
          if res.2.2.2 then rebuildHBReachTablesFast pre (vLatestEngArrays fpsRef).2 res.1
          else (st.hbTbl, st.hblTbl)
        { syncs := res.1, fps := res.2.1, hbTbl := hbTbl', hblTbl := hblTbl', changed := res.2.2.1 }
      MonoStepRes pre st.syncs st.changed (st'.syncs, st'.changed) ∧
        (st.changed = false → st'.changed = false → st' = st) := fun s' dirty1 hSet => by
    cases (eng == .pe) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨hSet, fun _ hF => by cases hF⟩
    | true =>
      simp only [↓reduceIte]
      have hC := (cascadeStLoop_mono pre fpsRef (fun a b => a == b || reachB st.hbTbl a b)
        (vLatestEngArrays fpsRef).2 hLat k (List.range' 0 pre.size 1)
        (st.syncs.set! target s') (st.fps.set! target { st.fps[target]! with sync := s' })
        true dirty1 (vLatestEngArrays fpsRef).2[target]! hSet.1 hNextCur).1
      have hT := hC.2.2.2.1 rfl
      refine ⟨⟨hC.1, hSet.2.1.trans hC.2.1, Nat.le_trans hSet.2.2.1 hC.2.2.1,
        fun _ => hT, fun hF _ => Nat.le_trans (hSet.2.2.2.2.1 hF rfl) hC.2.2.1,
        fun _ hF2 => by rw [hF2] at hT; cases hT⟩,
        fun _ hF2 => by rw [hF2] at hT; cases hT⟩
  rw [syncStateApplyWait_eq_loop]
  have hSet := setSrcWait_monoStep isSrc2 pre target htarget eng st.syncs st.changed hInv
  cases isSrc2 with
  | false =>
    dsimp only [srcWaitSetter] at hSet ⊢
    cases hCh : (syncSetSrc1Wait st.syncs[target]! eng).2 with
    | false =>
      simp only [hCh, Bool.false_eq_true, Bool.false_and, ↓reduceIte] at hSet ⊢
      exact hBranchFalse hSet
    | true =>
      simp only [hCh, Bool.not_false, Bool.true_and, ↓reduceIte] at hSet ⊢
      exact hBranchTrue (syncSetSrc1Wait st.syncs[target]! eng).1 true hSet
  | true =>
    dsimp only [srcWaitSetter] at hSet ⊢
    cases hCh : (syncSetSrc2Wait st.syncs[target]! eng).2 with
    | false =>
      simp only [hCh, Bool.false_eq_true, Bool.false_and, ↓reduceIte] at hSet ⊢
      exact hBranchFalse hSet
    | true =>
      simp only [hCh, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hSet ⊢
      exact hBranchTrue (syncSetSrc2Wait st.syncs[target]! eng).1 false hSet

private theorem cascadePeChainLoop_true_const
    (hbEq : Nat → Nat → Bool) (latestPeArr : Array (Option Nat)) (k : Nat) :
    ∀ (m : List Nat) (s : Array TaskSyncInfo) (c : Option Nat),
      (cascadePeChainLoop hbEq latestPeArr k s true c m).2.1 = true := by
  intro m
  induction m with
  | nil => intro _ _; dsimp only [cascadePeChainLoop]; rw [List.forIn_nil]; rfl
  | cons _ r ihr =>
    intro s c; dsimp only [cascadePeChainLoop]; rw [List.forIn_cons]
    cases c with
    | none => rfl
    | some cur' =>
      cases hCond : (decide (k < cur') && !hbEq k cur') with
      | false => simp only [hCond, Bool.false_eq_true, ↓reduceIte]; rfl
      | true =>
        simp only [hCond, ↓reduceIte]
        cases (syncSetSrc1Wait s[cur']! .pe).2 <;>
          simp only [Bool.false_eq_true, ↓reduceIte] <;>
          exact ihr _ _

private theorem cascadePeChainLoop_ch_shift
    (hbEq : Nat → Nat → Bool) (latestPeArr : Array (Option Nat)) (k : Nat) :
    ∀ (l : List Nat) (s0 : Array TaskSyncInfo) (ch0 : Bool) (cur0 : Option Nat),
      (cascadePeChainLoop hbEq latestPeArr k s0 ch0 cur0 l).2.1 =
      (if (cascadePeChainLoop hbEq latestPeArr k s0 false cur0 l).2.1 then true else ch0) := by
  intro l
  induction l with
  | nil =>
    intro _ ch0 _
    simp only [cascadePeChainLoop, List.forIn_nil, pure, Bool.false_eq_true, ↓reduceIte]
  | cons _ rest ih =>
    intro s0 ch0 cur0
    simp only [cascadePeChainLoop, List.forIn_cons]
    cases cur0 with
    | none => simp only [bind, pure, Bool.false_eq_true, ↓reduceIte]
    | some cur =>
      cases hCond : (decide (k < cur) && !hbEq k cur) with
      | false => simp only [hCond, Bool.false_eq_true, ↓reduceIte, bind, pure]
      | true =>
        simp only [hCond, ↓reduceIte]
        cases (syncSetSrc1Wait s0[cur]! .pe).2 with
        | true =>
          simp only [↓reduceIte]
          have hT : (cascadePeChainLoop hbEq latestPeArr k
              (s0.set! cur (syncSetSrc1Wait s0[cur]! .pe).1) true latestPeArr[cur]! rest).2.1 = true :=
            cascadePeChainLoop_true_const hbEq latestPeArr k rest _ _
          dsimp only [cascadePeChainLoop, bind, pure] at hT ⊢
          simp only [hT, ↓reduceIte]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih s0 ch0 latestPeArr[cur]!

theorem syncStateApplyWait_changed_eq
    (pre : Array PreparedEmitTask) (latestPeArr : Array (Option Nat))
    (isSrc2 : Bool) (k target : Nat) (eng : Engine) (st : SyncStepState) :
    (syncStateApplyWait pre latestPeArr isSrc2 k target eng st).changed =
    (applyWaitAndCascade pre st.hbTbl latestPeArr (srcWaitSetter isSrc2) k target eng (st.syncs, st.changed)).2 := by
  rw [syncStateApplyWait_eq_loop]
  unfold applyWaitAndCascade
  cases isSrc2 with
  | false =>
    dsimp only [srcWaitSetter]
    cases (syncSetSrc1Wait st.syncs[target]! eng).2 <;> cases (eng == .pe) <;>
      simp only [Bool.false_eq_true, Bool.not_false, Bool.true_and, Bool.false_and, ↓reduceIte]
    · have hEq := (cascadeStLoop_eq_cascadePeChainLoop (fun a b => a == b || reachB st.hbTbl a b)
        latestPeArr k (List.range' 0 pre.size 1) st.syncs st.fps st.changed false latestPeArr[target]!).2
      rw [hEq, cascadePeChainLoop_ch_shift]
      cases (cascadePeChainLoop (fun a b => a == b || reachB st.hbTbl a b) latestPeArr k st.syncs false latestPeArr[target]! (List.range' 0 pre.size 1)).2.1 <;> rfl
    · have hEq := (cascadeStLoop_eq_cascadePeChainLoop (fun a b => a == b || reachB st.hbTbl a b)
        latestPeArr k (List.range' 0 pre.size 1)
        (st.syncs.set! target (syncSetSrc1Wait st.syncs[target]! eng).1)
        (st.fps.set! target { st.fps[target]! with sync := (syncSetSrc1Wait st.syncs[target]! eng).1 })
        true true latestPeArr[target]!).2
      rw [hEq, cascadePeChainLoop_true_const]
      cases (cascadePeChainLoop (fun a b => a == b || reachB st.hbTbl a b) latestPeArr k
        (st.syncs.set! target (syncSetSrc1Wait st.syncs[target]! eng).1) false latestPeArr[target]! (List.range' 0 pre.size 1)).2.1 <;> rfl
  | true =>
    dsimp only [srcWaitSetter]
    cases (syncSetSrc2Wait st.syncs[target]! eng).2 <;> cases (eng == .pe) <;>
      simp only [Bool.false_eq_true, Bool.not_true, Bool.true_and, Bool.false_and, ↓reduceIte]
    · have hEq := (cascadeStLoop_eq_cascadePeChainLoop (fun a b => a == b || reachB st.hbTbl a b)
        latestPeArr k (List.range' 0 pre.size 1) st.syncs st.fps st.changed false latestPeArr[target]!).2
      rw [hEq, cascadePeChainLoop_ch_shift]
      cases (cascadePeChainLoop (fun a b => a == b || reachB st.hbTbl a b) latestPeArr k st.syncs false latestPeArr[target]! (List.range' 0 pre.size 1)).2.1 <;> rfl
    · have hEq := (cascadeStLoop_eq_cascadePeChainLoop (fun a b => a == b || reachB st.hbTbl a b)
        latestPeArr k (List.range' 0 pre.size 1)
        (st.syncs.set! target (syncSetSrc2Wait st.syncs[target]! eng).1)
        (st.fps.set! target { st.fps[target]! with sync := (syncSetSrc2Wait st.syncs[target]! eng).1 })
        true false latestPeArr[target]!).2
      rw [hEq, cascadePeChainLoop_true_const]
      cases (cascadePeChainLoop (fun a b => a == b || reachB st.hbTbl a b) latestPeArr k
        (st.syncs.set! target (syncSetSrc2Wait st.syncs[target]! eng).1) false latestPeArr[target]! (List.range' 0 pre.size 1)).2.1 <;> rfl

private theorem syncStateSetDep_monoSt
    (pre : Array PreparedEmitTask) (i : Nat) (hi : i < pre.size)
    (hiNe : pre[i]!.task.engine = .ne) (newKind newDist : Nat)
    (cond : TaskSyncInfo → Bool)
    (hStrict : ∀ s, cond s = true →
      syncDepMeasure (taskWantDepKind pre i) s + 1 ≤
      syncDepMeasure (taskWantDepKind pre i) { s with src1DepKind := newKind, src1DepDist := newDist }) :
    MonoStepSt pre (fun st =>
      if cond st.syncs[i]! = true then syncStateSetDep st i newKind newDist else st) := by
  have hBase := setNeDep_monoStep pre i hi hiNe newKind newDist cond hStrict
  intro st hInv
  have r := hBase st.syncs st.changed hInv
  cases hC : cond st.syncs[i]! with
  | false =>
    simp only [hC, Bool.false_eq_true, ↓reduceIte] at r ⊢
    exact ⟨r, fun _ _ => trivial⟩
  | true =>
    simp only [hC, ↓reduceIte] at r ⊢
    exact ⟨r, fun _ hF => by cases hF⟩

theorem setNeDep_monoSt (pre : Array PreparedEmitTask) (i : Nat) (hiLt : i < pre.size)
    (hiNe : pre[i]!.task.engine = .ne) :
    MonoStepSt pre (fun st =>
      if (st.syncs[i]!.src1DepKind != 1 || st.syncs[i]!.src1DepDist != 0) = true then
        syncStateSetDep st i 1 0
      else st) :=
  syncStateSetDep_monoSt pre i hiLt hiNe 1 0
    (fun s => s.src1DepKind != 1 || s.src1DepDist != 0) fun s hCond => by
      have hWant1 : taskWantDepKind pre i = 1 := by
        unfold taskWantDepKind; rw [hiNe]; rfl
      unfold syncDepMeasure; rw [hWant1]
      simp only [Bool.or_eq_true, bne_iff_ne] at hCond
      simp only [beq_self_eq_true, ↓reduceIte]
      by_cases h1 : s.src1DepKind = 1
      · have h2 : s.src1DepDist ≠ 0 := hCond.elim (fun hne => absurd h1 hne) id
        rw [beq_iff_eq.mpr h1, beq_eq_false_iff_ne.mpr h2]; exact Nat.le_refl 2
      · rw [beq_eq_false_iff_ne.mpr h1]; exact Nat.le_succ 1

end Vane.Proofs.Sync
