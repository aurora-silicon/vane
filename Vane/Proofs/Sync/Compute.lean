module

import all Vane.Verify
import all Vane.Backend.SyncAndEmit
import Vane.Proofs.ProofHelpers
import Vane.Proofs.Sync.Converged
import Vane.Proofs.Sync
public import Vane.Proofs.Sync.StepBasics
import Vane.Proofs.Sync.StepCore
import Vane.Proofs.Sync.SyncStep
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

-- ----------------------------------------------------------------------------
-- `cleanupRedundantHandoffs` preserves `syncStateConverged`
-- ----------------------------------------------------------------------------

private theorem buildSyncFootprints_map_cleanup
    (pre : Array PreparedEmitTask) (syncs : Array TaskSyncInfo) (hSz : syncs.size = pre.size) :
    buildSyncFootprints pre (syncs.map cleanupRedundantHandoffs) =
    cleanupFootprints (buildSyncFootprints pre syncs) := by
  apply Array.ext (by rw [buildSyncFootprints_size, cleanupFootprints_size, buildSyncFootprints_size])
  intro i hi1 hi2
  have hiPre : i < pre.size := buildSyncFootprints_size pre _ ▸ hi1
  have hiSync : i < syncs.size := hSz ▸ hiPre
  rw [← getElem!_pos _ i hi1, ← getElem!_pos _ i hi2,
      buildSyncFootprints_getElem! pre (syncs.map cleanupRedundantHandoffs) i hiPre,
      cleanupFootprints_getElem! (buildSyncFootprints pre syncs) i (by rw [buildSyncFootprints_size]; exact hiPre),
      buildSyncFootprints_getElem! pre syncs i hiPre,
      getElem!_pos (syncs.map cleanupRedundantHandoffs) i (by rw [Array.size_map]; exact hiSync),
      Array.getElem_map, ← getElem!_pos syncs i hiSync]

private theorem hbl_reach_of_latest_and_wait (fps : Array VerifiedTaskFootprint)
    (eng : Engine) (k i : Nat) (hi : i < fps.size)
    (latOpt : Option Nat)
    (hMatch : (match latOpt with | some j => k == j || reachB (buildHBReachTables fps).2 k j | none => false) = true)
    (hLat : latOpt = vLatestEngBefore fps eng i)
    (hEdge : ∀ j, j < i → j < fps.size → fps[j]!.engine = eng → HBL fps j i) :
    reachB (buildHBReachTables fps).2 k i = true := by
  cases latOpt with
  | none => cases hMatch
  | some j =>
    obtain ⟨hji, hjSz, hjEng⟩ := vLatestEngBefore_spec fps eng i j hLat.symm
    have hHblJI := hEdge j hji hjSz hjEng
    have hHblKI : HBL fps k i := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hMatch
      rcases hMatch with rfl | hReachJ
      · exact hHblJI
      · exact Relation.TransGen.trans ((Vane.Proofs.buildHBReachTables_hbl_iff fps k j hjSz).mp hReachJ) hHblJI
    exact (Vane.Proofs.buildHBReachTables_hbl_iff fps k i hi).mpr hHblKI

private theorem cleanupFootprints_preserves_syncL2PairSatisfied
    (fps : Array VerifiedTaskFootprint)
    (k i : Nat) (hki : k < i) (hi : i < fps.size)
    (_hNoS2 : fps[i]!.sync.src2HandoffNe = false)
    (a b : VerifiedL2Access)
    (hPair : syncL2PairSatisfied fps (buildHBReachTables fps).1 (buildHBReachTables fps).2
      (vLatestEngArrays fps).1[i]! (vLatestEngArrays fps).2[i]! k i a b = true) :
    syncL2PairSatisfied (cleanupFootprints fps) (buildHBReachTables fps).1 (buildHBReachTables fps).2
      (vLatestEngArrays fps).1[i]! (vLatestEngArrays fps).2[i]! k i a b = true := by
  unfold syncL2PairSatisfied vL2PairOrdered vSrc2Wait5 vSrc1Wait5 vSrc1Wait22 vSrc2Wait22 vNeSrc1Barrier at hPair ⊢
  dsimp only at hPair ⊢
  let hbEq := fun x y => x == y || reachB (buildHBReachTables fps).1 x y
  rw [cleanupFootprints_vSrcWait5 fps (hbEq k) TaskSyncInfo.src2WaitNe5 (fun _ => rfl) k i hki hi,
      cleanupFootprints_vSrc2Kind fps hbEq k i hi,
      cleanupFootprints_vSrcWait5 fps (hbEq k) TaskSyncInfo.src1WaitNe5 (fun _ => rfl) k i hki hi,
      cleanupFootprints_getElem! fps i hi, cleanupFootprints_getElem! fps k (Nat.lt_trans hki hi)]
  dsimp only [cleanupRedundantHandoffs]
  by_cases hB1 : (fps[i]!.engine == .pe && (b.role == .src2Stage || b.role == .src2L2)) = true
  · simp only [hB1, ↓reduceIte] at hPair ⊢; exact hPair
  · have hB1F := Bool.eq_false_iff.mpr hB1
    simp only [hB1F, Bool.false_eq_true, ↓reduceIte] at hPair ⊢
    by_cases hNC : (fps[i]!.engine == .ne && fps[i]!.sync.hasSrc1Dma &&
        b.role != .resStage && b.role != .resL2) = true
    · simp only [hNC, ↓reduceIte] at hPair ⊢; exact hPair
    · have hNCF := Bool.eq_false_iff.mpr hNC
      simp only [hNCF, Bool.false_eq_true, ↓reduceIte] at hPair ⊢
      by_cases hB2 : (b.role == .src1Stage && (a.role == .resStage || (a.role == .resL2 && fps[k]!.isMultiBatch))) = true
      · simp only [hB2, ↓reduceIte] at hPair ⊢; exact hPair
      · have hB2F := Bool.eq_false_iff.mpr hB2
        simp only [hB2F, Bool.false_eq_true, ↓reduceIte] at hPair ⊢
        by_cases hB3 : (a.role == .resStage || (a.role == .resL2 && fps[k]!.isMultiBatch)) = true
        · simp only [hB3, ↓reduceIte] at hPair ⊢; exact hPair
        · have hB3F := Bool.eq_false_iff.mpr hB3
          simp only [hB3F, Bool.false_eq_true, ↓reduceIte] at hPair ⊢
          simp only [Bool.or_eq_true] at hPair ⊢
          rcases hPair with hHbl | hHo3
          · exact Or.inl hHbl
          · cases hW22 : fps[i]!.sync.src1WaitPe22 with
            | false =>
              exact Or.inr (by simpa only [hW22, Bool.not_false, Bool.and_true] using hHo3)
            | true =>
              exact Or.inl (hbl_reach_of_latest_and_wait fps .pe k i hi (vLatestEngArrays fps).2[i]!
                ((Bool.and_eq_true _ _).mp hHo3).2 ((vLatestEngArrays_spec_local fps).2.2.2 i hi)
                (fun j hji _ hjPe => waitPe22_implies_hbl_all_prior_pe fps j i hji hi hjPe hW22))

private theorem syncAllLt_imp {p q : Nat → Bool} {n : Nat}
    (hp : syncAllLt p n = true) (h : ∀ i < n, p i = true → q i = true) :
    syncAllLt q n = true :=
  (syncAllLt_iff q n).mpr fun i hi => h i hi ((syncAllLt_iff p n).mp hp i hi)

private theorem bool_ite_imp {c b1 b2 : Bool}
    (h1 : (if c = true then b1 else true) = true) (h : c = true → b1 = true → b2 = true) :
    (if c = true then b2 else true) = true := by
  cases c with
  | false => rfl
  | true => exact h rfl h1

/-- `cleanupRedundantHandoffs` preserves `syncStateConverged pre donations syncs = true`
    whenever `syncs.size = pre.size` and `src2HandoffNe = false` on all tasks (which holds
    throughout `computeSynchronization` because Phase 1 never sets `src2HandoffNe`). -/
theorem cleanupRedundantHandoffs_preserves_syncStateConverged
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation) (syncs : Array TaskSyncInfo)
    (hSz : syncs.size = pre.size)
    (hNoS2Ho : ∀ i < pre.size, syncs[i]!.src2HandoffNe = false)
    (hConv : syncStateConverged pre donations syncs = true) :
    syncStateConverged pre donations (syncs.map cleanupRedundantHandoffs) = true := by
  unfold syncStateConverged at hConv ⊢
  extract_lets -underBinder +onlyGivenNames fps at hConv
  have hFpsSz : fps.size = pre.size := buildSyncFootprints_size pre syncs
  rw [buildSyncFootprints_map_cleanup pre syncs hSz]
  extract_lets -underBinder +onlyGivenNames fpsC
  dsimp -zetaDelta only at hConv ⊢
  rw [show buildHBReachTables fpsC = buildHBReachTables fps from cleanupFootprints_preserves_buildHBReachTables fps,
      show vLatestEngArrays fpsC = vLatestEngArrays fps from cleanupFootprints_vLatestEngArrays fps,
      show fpsC.size = fps.size from cleanupFootprints_size fps]
  obtain ⟨hConvTasks, hConvDons⟩ := (Bool.and_eq_true _ _).mp hConv
  refine (Bool.and_eq_true _ _).mpr ⟨?_, hConvDons⟩
  refine syncAllLt_imp hConvTasks fun i hiFps hiOld => ?_
  have hiPre : i < pre.size := hFpsSz ▸ hiFps
  cases hI0 : (i == 0) with
  | true => rfl
  | false =>
    rw [bool_ite_f]; rw [hI0, bool_ite_f] at hiOld
    refine syncAllLt_imp hiOld fun k hki hkOld => ?_
    have hkFps : k < fps.size := Nat.lt_trans hki hiFps
    obtain ⟨hDL, hDon⟩ := (Bool.and_eq_true _ _).mp hkOld
    obtain ⟨hDramOld, hL2Old⟩ := (Bool.and_eq_true _ _).mp hDL
    rw [show fpsC[k]! = { fps[k]! with sync := cleanupRedundantHandoffs fps[k]!.sync } from cleanupFootprints_getElem! fps k hkFps,
        show fpsC[i]! = { fps[i]! with sync := cleanupRedundantHandoffs fps[i]!.sync } from cleanupFootprints_getElem! fps i hiFps]
    dsimp -zetaDelta only
    refine (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨?_, ?_⟩, hDon⟩
    · refine syncAllLt_imp hDramOld fun ia _ hia => syncAllLt_imp hia fun ib _ hPair =>
        bool_ite_imp hPair fun _ hSat => ?_
      rw [cleanupFootprints_syncDramPairSatisfied fps (buildHBReachTables fps).1 (vLatestEngArrays fps).2[i]! k i hki hiFps]; exact hSat
    · refine syncAllLt_imp hL2Old fun ia _ hia => syncAllLt_imp hia fun ib _ hPair =>
        bool_ite_imp hPair fun _ hSat => ?_
      have hNoS2 : fps[i]!.sync.src2HandoffNe = false := by
        rw [buildSyncFootprints_getElem! pre syncs i hiPre]; exact hNoS2Ho i hiPre
      exact cleanupFootprints_preserves_syncL2PairSatisfied fps k i hki hiFps hNoS2 _ _ hSat

-- ----------------------------------------------------------------------------
-- Phase 1, Phase 2, Phase 4 & Main Completeness Theorem
-- ----------------------------------------------------------------------------

private theorem foldl_option_isSome {α β : Type}
    (step : α → Option β → Option β)
    (hPres : ∀ x o, o.isSome = true → (step x o).isSome = true) (xs : List α) :
    ∀ (o : Option β),
      (o.isSome = true ∨ ∃ x ∈ xs, ∀ o', (step x o').isSome = true) →
      (xs.foldl (fun r x => step x r) o).isSome = true := by
  induction xs with
  | nil =>
    intro o h
    rcases h with hSome | ⟨_, hx, _⟩
    · exact hSome
    · cases hx
  | cons hd tl ih =>
    intro o h
    apply ih (step hd o)
    rcases h with hSome | ⟨x, hx, hHit⟩
    · exact Or.inl (hPres hd o hSome)
    · rcases List.mem_cons.mp hx with rfl | hTl
      · exact Or.inl (hHit o)
      · exact Or.inr ⟨x, hTl, hHit⟩

private theorem latestScratchWriterBefore_isSome
    (pre : Array PreparedEmitTask) (i k lo hi : Nat) (hki : k < i)
    (a : VerifiedDramAccess) (haMem : a ∈ pre[k]!.dramAccesses.toList)
    (hRes : a.resource = .scratch) (hW : a.isWrite = true)
    (hOv : vIntervalsOverlap a.lo a.hi lo hi = true) :
    (latestScratchWriterBefore pre i lo hi).isSome = true := by
  let innerStep := fun (j : Nat) (x : VerifiedDramAccess) (r : Option Nat) =>
    if x.resource == .scratch && x.isWrite && intervalsOverlap x.lo x.hi lo hi then some j else r
  have hInnerPres : ∀ j x o, o.isSome = true → (innerStep j x o).isSome = true := fun j x o h => by
    dsimp only [innerStep]
    cases (x.resource == .scratch && x.isWrite && intervalsOverlap x.lo x.hi lo hi)
    · exact h
    · rfl
  let outerStep := fun (j : Nat) (r : Option Nat) =>
    pre[j]!.dramAccesses.toList.foldl (fun r2 x => innerStep j x r2) r
  unfold latestScratchWriterBefore
  dsimp only [Id.run, bind, pure]
  rw [forIn_range0_id_eq_foldl (g := outerStep) rfl fun j r =>
    congrArg ForInStep.yield (forIn_array_id_eq_foldl rfl fun x r2 => by
      dsimp only [innerStep]
      cases (x.resource == .scratch && x.isWrite && intervalsOverlap x.lo x.hi lo hi) <;> rfl)]
  refine foldl_option_isSome outerStep
    (fun j o h => foldl_option_isSome (innerStep j) (hInnerPres j) _ o (Or.inl h))
    (List.range' 0 i 1) none (Or.inr ⟨k, List.mem_range'_1.mpr ⟨Nat.zero_le _, by rw [Nat.zero_add]; exact hki⟩, fun o' => ?_⟩)
  refine foldl_option_isSome (innerStep k) (hInnerPres k) pre[k]!.dramAccesses.toList o' (Or.inr ⟨a, haMem, fun _ => ?_⟩)
  have hCond : (a.resource == .scratch && a.isWrite && intervalsOverlap a.lo a.hi lo hi) = true := by
    rw [hRes, hW]; exact hOv
  dsimp only [innerStep]; rw [hCond]; rfl

private theorem cleanupLoop_eq_map (n : Nat) (syncs : Array TaskSyncInfo) (hSz : syncs.size = n) :
    forIn (m := Id) [:n] syncs (fun i s =>
      pure (ForInStep.yield (s.set! i (cleanupRedundantHandoffs s[i]!)))) =
    syncs.map cleanupRedundantHandoffs := by
  let g := fun (i : Nat) (s : Array TaskSyncInfo) => s.set! i (cleanupRedundantHandoffs s[i]!)
  have hFold : forIn (m := Id) [:n] syncs (fun i s =>
      pure (ForInStep.yield (s.set! i (cleanupRedundantHandoffs s[i]!)))) =
      (List.range' 0 n 1).foldl (fun s i => g i s) syncs :=
    forIn_range0_id_eq_foldl (g := g) rfl (fun _ _ => rfl)
  rw [hFold]
  have hAux : ∀ (k : Nat), k ≤ n →
      let res := (List.range' 0 k 1).foldl (fun s i => g i s) syncs
      res.size = n ∧ ∀ j < n, res[j]! = if j < k then cleanupRedundantHandoffs syncs[j]! else syncs[j]! := by
    intro k
    induction k with
    | zero => intro _; exact ⟨hSz, fun _ _ => (ite_eq_right (Nat.not_lt_zero _)).symm⟩
    | succ m ih =>
      intro hm
      dsimp only; rw [foldl_range'_succ_snoc, Nat.zero_add]
      obtain ⟨hSzM, hGetM⟩ := ih (Nat.le_of_succ_le hm)
      refine ⟨by rw [Array.size_set!]; exact hSzM, fun j hj => ?_⟩
      by_cases hEq : j = m
      · subst hEq; rw [Array.getElem!_set!_self _ j _ (hSzM.symm ▸ hj), hGetM j hj,
          ite_eq_right (Nat.lt_irrefl j), ite_eq_left (Nat.lt_succ_self j)]
      · rw [Array.getElem!_set!_ne _ m j _ (Ne.symm hEq), hGetM j hj]
        by_cases hjm : j < m
        · rw [ite_eq_left hjm, ite_eq_left (Nat.lt_succ_of_lt hjm)]
        · rw [ite_eq_right hjm, ite_eq_right (Nat.not_lt.mpr (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.not_lt.mp hjm) (Ne.symm hEq))))]
  obtain ⟨hSzN, hGetN⟩ := hAux n (Nat.le_refl n)
  apply Array.ext (by rw [hSzN, Array.size_map, hSz])
  intro j hj1 _
  have hjn : j < n := hSzN ▸ hj1
  rw [← getElem!_pos _ j hj1, hGetN j hjn, ite_eq_left hjn,
      Array.getElem_map, ← getElem!_pos syncs j (hSz.symm ▸ hjn)]

private def SyncBaseInv (pre : Array PreparedEmitTask) (s : Array TaskSyncInfo) : Prop :=
  s.size = pre.size ∧
  (∀ i < pre.size, s[i]!.hasSrc1Dma = pre[i]!.hasSrc1Dma) ∧
  (∀ i < pre.size, s[i]!.hasSrc2Dma = pre[i]!.hasSrc2Dma) ∧
  (∀ i < pre.size, s[i]!.src2HandoffNe = false)

private theorem syncBaseInv_set! {pre : Array PreparedEmitTask} {s : Array TaskSyncInfo}
    {i : Nat} {v : TaskSyncInfo} (hB : SyncBaseInv pre s) (hi : i < pre.size)
    (h1 : v.hasSrc1Dma = s[i]!.hasSrc1Dma) (h2 : v.hasSrc2Dma = s[i]!.hasSrc2Dma)
    (h3 : v.src2HandoffNe = s[i]!.src2HandoffNe) :
    SyncBaseInv pre (s.set! i v) :=
  let hiS : i < s.size := hB.1 ▸ hi
  ⟨by rw [Array.size_set!]; exact hB.1,
   fun j hj => (array_set!_eq hiS TaskSyncInfo.hasSrc1Dma h1 j).trans (hB.2.1 j hj),
   fun j hj => (array_set!_eq hiS TaskSyncInfo.hasSrc2Dma h2 j).trans (hB.2.2.1 j hj),
   fun j hj => (array_set!_eq hiS TaskSyncInfo.src2HandoffNe h3 j).trans (hB.2.2.2 j hj)⟩

private def syncPhase2Step (pre : Array PreparedEmitTask) (i : Nat)
    (b : VerifiedDramAccess) (s : Array TaskSyncInfo) : Array TaskSyncInfo :=
  if b.resource == .scratch && !b.isWrite then
    match latestScratchWriterBefore pre i b.lo b.hi with
    | some j =>
      let depKind := if pre[i]!.task.isMultiBatch || anyActiveMultiBatchScratchWriterBefore pre i b.lo b.hi then 1 else 2
      let dist := min 15 (i - j - 1)
      if b.port == .src1Dma then
        s.set! i { s[i]! with src1DepKind := depKind, src1DepDist := dist }
      else if b.port == .src2Dma then
        s.set! i { s[i]! with src2DepKind := depKind, src2DepDist := dist }
      else s
    | none => s
  else s

private def syncPhase2Inner (pre : Array PreparedEmitTask) (i : Nat)
    (bs : List VerifiedDramAccess) (syncs : Array TaskSyncInfo) : Array TaskSyncInfo :=
  bs.foldl (fun s b => syncPhase2Step pre i b s) syncs

private def Phase2InnerRes (pre : Array PreparedEmitTask) (i : Nat)
    (bs : List VerifiedDramAccess) (s res : Array TaskSyncInfo) : Prop :=
  SyncBaseInv pre res ∧
  (∀ j, j ≠ i → res[j]! = s[j]!) ∧
  ((s[i]!.src1DepKind = 1 ∨ s[i]!.src1DepKind = 2) → res[i]!.src1DepKind = 1 ∨ res[i]!.src1DepKind = 2) ∧
  ((s[i]!.src2DepKind = 1 ∨ s[i]!.src2DepKind = 2) → res[i]!.src2DepKind = 1 ∨ res[i]!.src2DepKind = 2) ∧
  (∀ b ∈ bs, b.resource = .scratch → b.isWrite = false →
    (latestScratchWriterBefore pre i b.lo b.hi).isSome = true →
    (b.port = .src1Dma → res[i]!.src1DepKind = 1 ∨ res[i]!.src1DepKind = 2) ∧
    (b.port = .src2Dma → res[i]!.src2DepKind = 1 ∨ res[i]!.src2DepKind = 2))

private theorem syncPhase2Step_spec (pre : Array PreparedEmitTask) (i : Nat) (hi : i < pre.size)
    (b : VerifiedDramAccess) (s : Array TaskSyncInfo) (hB : SyncBaseInv pre s) :
    Phase2InnerRes pre i [b] s (syncPhase2Step pre i b s) := by
  unfold syncPhase2Step
  cases hSc : (b.resource == .scratch && !b.isWrite) with
  | false =>
    rw [bool_ite_f]
    exact ⟨hB, fun _ _ => rfl, id, id, fun b' hb' hR hW _ => by cases List.mem_singleton.mp hb'; rw [hR, hW] at hSc; cases hSc⟩
  | true =>
    rw [bool_ite_t]
    cases hLat : latestScratchWriterBefore pre i b.lo b.hi with
    | none =>
      exact ⟨hB, fun _ _ => rfl, id, id, fun b' hb' _ _ hSome => by cases List.mem_singleton.mp hb'; rw [hLat] at hSome; cases hSome⟩
    | some j =>
      dsimp only
      let dk := if pre[i]!.task.isMultiBatch || anyActiveMultiBatchScratchWriterBefore pre i b.lo b.hi then 1 else 2
      have hDk12 : dk = 1 ∨ dk = 2 := by
        dsimp only [dk]; cases (pre[i]!.task.isMultiBatch || anyActiveMultiBatchScratchWriterBefore pre i b.lo b.hi) <;>
          first | exact Or.inr rfl | exact Or.inl rfl
      cases hPort : b.port with
      | src1Dma | src2Dma =>
        have hSetRes : ∀ (v : TaskSyncInfo), SyncBaseInv pre (s.set! i v) →
            ((s[i]!.src1DepKind = 1 ∨ s[i]!.src1DepKind = 2) → v.src1DepKind = 1 ∨ v.src1DepKind = 2) →
            ((s[i]!.src2DepKind = 1 ∨ s[i]!.src2DepKind = 2) → v.src2DepKind = 1 ∨ v.src2DepKind = 2) →
            (b.port = .src1Dma → v.src1DepKind = 1 ∨ v.src1DepKind = 2) →
            (b.port = .src2Dma → v.src2DepKind = 1 ∨ v.src2DepKind = 2) →
            Phase2InnerRes pre i [b] s (s.set! i v) := fun v hv hDk1 hDk2 hB1 hB2 => by
          have hSelf := Array.getElem!_set!_self s i v (hB.1 ▸ hi)
          exact ⟨hv, fun j hj => Array.getElem!_set!_ne s i j _ (Ne.symm hj),
            fun h => by rw [hSelf]; exact hDk1 h, fun h => by rw [hSelf]; exact hDk2 h,
            fun b' hb' _ _ _ => by cases List.mem_singleton.mp hb'; exact ⟨fun hp => by rw [hSelf]; exact hB1 hp, fun hp => by rw [hSelf]; exact hB2 hp⟩⟩
        first
        | exact hSetRes _ (syncBaseInv_set! hB hi rfl rfl rfl) (fun _ => hDk12) id (fun _ => hDk12) (fun hp => by rw [hPort] at hp; cases hp)
        | exact hSetRes _ (syncBaseInv_set! hB hi rfl rfl rfl) id (fun _ => hDk12) (fun hp => by rw [hPort] at hp; cases hp) (fun _ => hDk12)
      | resDma | kernel | lut =>
        exact ⟨hB, fun _ _ => rfl, id, id, fun b' hb' _ _ _ => by
          cases List.mem_singleton.mp hb'
          exact ⟨(fun hp => by rw [hPort] at hp; cases hp), (fun hp => by rw [hPort] at hp; cases hp)⟩⟩

private theorem syncPhase2Inner_spec (pre : Array PreparedEmitTask) (i : Nat) (hi : i < pre.size)
    (bs : List VerifiedDramAccess) :
    ∀ (s : Array TaskSyncInfo), SyncBaseInv pre s →
      Phase2InnerRes pre i bs s (syncPhase2Inner pre i bs s) := by
  induction bs with
  | nil => intro s hB; exact ⟨hB, fun _ _ => rfl, id, id, fun _ h => by cases h⟩
  | cons hd tl ih =>
    intro s hB
    have r1 := syncPhase2Step_spec pre i hi hd s hB
    have r2 := ih (syncPhase2Step pre i hd s) r1.1
    refine ⟨r2.1, fun j hj => (r2.2.1 j hj).trans (r1.2.1 j hj),
      fun h => r2.2.2.1 (r1.2.2.1 h), fun h => r2.2.2.2.1 (r1.2.2.2.1 h), fun b hb hR hW hSome => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hmem
    · obtain ⟨h1, h2⟩ := r1.2.2.2.2 b List.mem_cons_self hR hW hSome
      exact ⟨fun hp => r2.2.2.1 (h1 hp), fun hp => r2.2.2.2.1 (h2 hp)⟩
    · exact r2.2.2.2.2 b hmem hR hW hSome

private def PeScratchSeededAt (pre : Array PreparedEmitTask) (i : Nat) (si : TaskSyncInfo) : Prop :=
  pre[i]!.task.engine = .pe →
  ∀ k < i, ∀ a ∈ pre[k]!.dramAccesses.toList, ∀ b ∈ pre[i]!.dramAccesses.toList,
    a.resource = .scratch → b.resource = .scratch → a.isWrite = true → b.isWrite = false →
    vIntervalsOverlap a.lo a.hi b.lo b.hi = true →
    (b.port = .src1Dma → si.src1DepKind = 1 ∨ si.src1DepKind = 2) ∧
    (b.port = .src2Dma → si.src2DepKind = 1 ∨ si.src2DepKind = 2)

private theorem syncPhase2_establishes_loopInv (pre : Array PreparedEmitTask) (s1 : Array TaskSyncInfo)
    (hBase1 : SyncBaseInv pre s1) :
    let p2Step := fun i syncs =>
      if pre[i]!.task.engine == .pe then syncPhase2Inner pre i pre[i]!.dramAccesses.toList syncs else syncs
    SyncLoopInv pre ((List.range' 1 (pre.size - 1) 1).foldl (fun syncs i => p2Step i syncs) s1) := by
  intro p2Step
  have hP2List : ∀ (m : Nat), m ≤ pre.size - 1 →
      let res := (List.range' 1 m 1).foldl (fun syncs i => p2Step i syncs) s1
      SyncBaseInv pre res ∧ ∀ i, 1 ≤ i → i < 1 + m → PeScratchSeededAt pre i res[i]! := by
    intro m
    induction m with
    | zero => intro _; exact ⟨hBase1, fun _ hi1 hiLt => absurd hiLt (Nat.not_lt.mpr hi1)⟩
    | succ r ih =>
      intro hr
      dsimp only; rw [foldl_range'_succ_snoc]
      obtain ⟨hBr, hSeedR⟩ := ih (Nat.le_of_succ_le hr)
      have hIdxLt : 1 + r < pre.size := by
        cases h : pre.size with
        | zero => rw [h] at hr; cases hr
        | succ p => rw [h] at hr; rw [Nat.add_comm 1 r]; exact Nat.lt_succ_of_le hr
      dsimp only [p2Step]
      cases hPe : (pre[1 + r]!.task.engine == .pe) with
      | true =>
        rw [bool_ite_t]
        have rIn := syncPhase2Inner_spec pre (1 + r) hIdxLt pre[1 + r]!.dramAccesses.toList _ hBr
        refine ⟨rIn.1, fun i hi1 hiLt => ?_⟩
        by_cases hEq : i = 1 + r
        · subst hEq; exact fun _ k hki a ha b hb hRa hRb hAW hBW hOv =>
            rIn.2.2.2.2 b hb hRb hBW (latestScratchWriterBefore_isSome pre (1 + r) k b.lo b.hi hki a ha hRa hAW hOv)
        · rw [rIn.2.1 i hEq]; exact hSeedR i hi1 (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hiLt) hEq)
      | false =>
        rw [bool_ite_f]
        refine ⟨hBr, fun i hi1 hiLt => ?_⟩
        by_cases hEq : i = 1 + r
        · subst hEq; intro hiPe; rw [hiPe] at hPe; cases hPe
        · exact hSeedR i hi1 (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hiLt) hEq)
  obtain ⟨hB2, hSeed2⟩ := hP2List (pre.size - 1) (Nat.le_refl _)
  exact ⟨hB2.1, hB2.2.1, hB2.2.2.1, hB2.2.2.2,
    fun i hi hiPe k hki =>
      have hi1 : 1 ≤ i := Nat.lt_of_le_of_lt (Nat.zero_le _) hki
      hSeed2 i hi1 (by rw [Nat.add_sub_cancel' (Nat.le_trans hi1 (Nat.le_of_lt hi))]; exact hi) hiPe k hki⟩

private def syncPhase1Step (pre : Array PreparedEmitTask) (i : Nat) (syncs : Array TaskSyncInfo) :
    Array TaskSyncInfo :=
  match pre[i]!.src1Storage with
  | .l2 _ _ =>
    let isBcastSrc1 : Bool := match pre[i]!.task.tilePlan with
      | .pe pp => pp.hwSrc2?.isSome && pp.hwSrc1 != pp.outDims
      | _ => false
    match pre[i]!.src1L2Producer? with
    | some prod =>
      let prodEng := pre[prod]!.task.engine
      if isBcastSrc1 || pre[prod]!.task.isMultiBatch || prodEng == .ne then
        if prodEng == .ne then syncs.set! i { syncs[i]! with src1WaitNe5 := true }
        else syncs.set! i { syncs[i]! with src1WaitPe22 := true }
      else if prodEng == .pe && latestEngineBefore pre .pe i == some prod then
        syncs.set! i { syncs[i]! with src1HandoffPe := true }
      else syncs
    | none => syncs
  | _ => syncs

private theorem syncPhase1Step_preserves_baseInv (pre : Array PreparedEmitTask) (i : Nat)
    (hi : i < pre.size) (s : Array TaskSyncInfo) (hB : SyncBaseInv pre s) :
    SyncBaseInv pre (syncPhase1Step pre i s) := by
  unfold syncPhase1Step
  cases pre[i]!.src1Storage with
  | surface _ _ _ _ _ _ | dramScratch _ _ => exact hB
  | l2 _ _ =>
    cases pre[i]!.src1L2Producer? with
    | none => exact hB
    | some prod =>
      dsimp only
      cases ((match pre[i]!.task.tilePlan with | .pe pp => pp.hwSrc2?.isSome && pp.hwSrc1 != pp.outDims | _ => false) ||
          pre[prod]!.task.isMultiBatch || pre[prod]!.task.engine == .ne)
      · cases (pre[prod]!.task.engine == .pe && latestEngineBefore pre .pe i == some prod)
        · exact hB
        · exact syncBaseInv_set! hB hi rfl rfl rfl
      · cases (pre[prod]!.task.engine == .ne) <;> exact syncBaseInv_set! hB hi rfl rfl rfl

private theorem cleanupMap_preserves_loopInv (pre : Array PreparedEmitTask)
    (s : Array TaskSyncInfo) (hInv : SyncLoopInv pre s) :
    SyncLoopInv pre (s.map cleanupRedundantHandoffs) := by
  have hMapGet : ∀ i < pre.size, (s.map cleanupRedundantHandoffs)[i]! = cleanupRedundantHandoffs s[i]! := fun i hi => by
    have hiS : i < s.size := hInv.sizeEq ▸ hi
    rw [getElem!_pos _ i (by rw [Array.size_map]; exact hiS), Array.getElem_map, ← getElem!_pos s i hiS]
  exact ⟨by rw [Array.size_map]; exact hInv.sizeEq,
    fun i hi => by rw [hMapGet i hi]; exact hInv.hasSrc1 i hi,
    fun i hi => by rw [hMapGet i hi]; exact hInv.hasSrc2 i hi,
    fun i hi => by rw [hMapGet i hi]; unfold cleanupRedundantHandoffs; rw [hInv.noSrc2HandoffNe i hi]; rfl,
    fun i hi hpe k hk a ha b hb hRa hRb hAW hBW hOv => by
      rw [hMapGet i hi]; exact hInv.peScratchSeeded i hi hpe k hk a ha b hb hRa hRb hAW hBW hOv⟩

/-- Combined completeness & loop-invariant theorem for `computeSynchronization`:
    for ANY `pre` and `donations` satisfying `SyncPreValid pre donations`,
    `computeSynchronization pre donations` satisfies BOTH `SyncLoopInv` and
    `syncStateConverged pre donations (computeSynchronization pre donations) = true`. -/
theorem computeSynchronization_complete_with_inv
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation)
    (hValid : SyncPreValid pre donations) :
    let syncs := computeSynchronization pre donations
    SyncLoopInv pre syncs ∧ syncStateConverged pre donations syncs = true := by
  let n := pre.size
  let s0 : Array TaskSyncInfo := Array.ofFn (n := n) fun i => {
    hasSrc1Dma := pre[i.val]!.hasSrc1Dma
    hasSrc2Dma := pre[i.val]!.hasSrc2Dma
  }
  have hBase0 : SyncBaseInv pre s0 := by
    refine ⟨Array.size_ofFn, ?_, ?_, ?_⟩
    all_goals intro i hi; rw [getElem!_pos s0 i (Array.size_ofFn.symm ▸ hi)]; simp only [s0, Array.getElem_ofFn]
  let s1 : Array TaskSyncInfo := (List.range' 1 (n - 1) 1).foldl (fun syncs i => syncPhase1Step pre i syncs) s0
  have hBase1 : SyncBaseInv pre s1 :=
    foldl_inv (SyncBaseInv pre) (syncPhase1Step pre) (List.range' 1 (n - 1) 1) s0 hBase0 fun i hi a hBa =>
      syncPhase1Step_preserves_baseInv pre i (mem_range'_1_sub_1_lt hi).2 a hBa
  let s2 : Array TaskSyncInfo := (List.range' 1 (n - 1) 1).foldl
    (fun syncs i => if pre[i]!.task.engine == .pe then syncPhase2Inner pre i pre[i]!.dramAccesses.toList syncs else syncs) s1
  have hInv2 : SyncLoopInv pre s2 := syncPhase2_establishes_loopInv pre s1 hBase1
  let s3 : Array TaskSyncInfo := forIn (m := Id) [:8 * n + 2] s2 fun _ syncs =>
    if syncStateConverged pre donations syncs = true then pure (ForInStep.done syncs)
    else
      let p := syncStep pre donations syncs
      if (!p.2) = true then pure (ForInStep.done p.1)
      else pure (ForInStep.yield p.1)
  have hConv3 : SyncLoopInv pre s3 ∧ syncStateConverged pre donations s3 = true := by
    dsimp only [s3]
    rw [Std.Legacy.Range.forIn_eq_forIn_range', range_0_toList]
    have hBoundLt : 6 * n - syncProgressMeasure pre s2 < 8 * n + 2 :=
      Nat.lt_of_le_of_lt (Nat.sub_le _ _)
        (Nat.lt_succ_of_le (Nat.le_trans (Nat.mul_le_mul_right n (Nat.le_succ_of_le (Nat.le_succ 6))) (Nat.le_succ _)))
    exact forIn_id_fixpoint_converges (SyncLoopInv pre) (syncProgressMeasure pre) (6 * n)
      (syncStateConverged pre donations) (syncStep pre donations)
      (fun s _ => syncProgressMeasure_le_6n pre s)
      (fun s hI hNC => syncStep_progress pre donations s hValid hI hNC)
      (8 * n + 2) 0 s2 hInv2 hBoundLt
  have hInv4 := cleanupMap_preserves_loopInv pre s3 hConv3.1
  have hConv4 := cleanupRedundantHandoffs_preserves_syncStateConverged pre donations s3
    hConv3.1.sizeEq hConv3.1.noSrc2HandoffNe hConv3.2
  have hCompEq : computeSynchronization pre donations = s3.map cleanupRedundantHandoffs := by
    have hSz3 := hConv3.1.sizeEq
    clear hBase0 hBase1 hInv2 hConv3 hInv4 hConv4 hValid
    rw [← cleanupLoop_eq_map n s3 hSz3]
    unfold computeSynchronization
    dsimp only [Id.run, s3, s2, s1, syncPhase1Step, syncPhase2Inner, syncPhase2Step, bind, pure]
    apply congrArg (fun x => forIn (m := Id) [:n] x _)
    apply congrArg (fun x => forIn (m := Id) [:8 * n + 2] x _)
    refine forIn_range_id_eq_foldl ?_ fun i syncs => ?_
    · refine forIn_range_id_eq_foldl rfl fun i syncs => ?_
      cases pre[i]!.src1Storage with
      | surface _ _ _ _ _ _ | dramScratch _ _ => rfl
      | l2 _ _ =>
        cases pre[i]!.src1L2Producer? with
        | none => rfl
        | some prod =>
          dsimp only
          cases pre[i]!.task.tilePlan <;>
            exact ite_yield_both
              (fun _ => ite_yield_both (fun _ => rfl) (fun _ => rfl))
              (fun _ => ite_yield_both (fun _ => rfl) (fun _ => rfl))
    · cases (pre[i]!.task.engine == .pe) with
      | false => rfl
      | true =>
        refine congrArg ForInStep.yield (forIn_array_id_eq_foldl rfl fun b s => ?_)
        cases (b.resource == .scratch && !b.isWrite) with
        | false => rfl
        | true =>
          cases latestScratchWriterBefore pre i b.lo b.hi with
          | none => rfl
          | some _ => dsimp only; cases (b.port == .src1Dma) <;> first | rfl | (cases (b.port == .src2Dma) <;> rfl)
  dsimp only; rw [hCompEq]; exact ⟨hInv4, hConv4⟩

/-- **Main sync-pass completeness theorem**: for ANY well-formed task ordering `pre`
    (arbitrary unbounded `N`, arbitrary NE/PE interleaving) and `donations` satisfying
    `SyncPreValid pre donations`, `computeSynchronization pre donations` is GUARANTEED
    to converge (`syncStateConverged pre donations (computeSynchronization pre donations) = true`). -/
theorem computeSynchronization_complete
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation)
    (hValid : SyncPreValid pre donations) :
    syncStateConverged pre donations (computeSynchronization pre donations) = true :=
  (computeSynchronization_complete_with_inv pre donations hValid).2

-- ----------------------------------------------------------------------------
-- Direct S5 Verifier Corollary (`verifyPairwiseHazards = .ok ()`)
-- ----------------------------------------------------------------------------

private theorem checkRange_eq_ok (lo hi : Nat) (f : Nat → Except String Unit)
    (h : ∀ i, lo ≤ i → i < hi → f i = .ok ()) :
    checkRange lo hi f = .ok () := by
  have hAux : ∀ d lo, d = hi - lo → (∀ i, lo ≤ i → i < hi → f i = .ok ()) → checkRange lo hi f = .ok () := by
    intro d
    induction d with
    | zero =>
      intro lo hd _; unfold checkRange
      rw [dite_eq_right (Nat.not_lt.mpr (Nat.sub_eq_zero_iff_le.mp hd.symm))]
    | succ r ih =>
      intro lo hd hF
      have hLt : lo < hi := Nat.lt_of_sub_ne_zero (hd ▸ Nat.succ_ne_zero r)
      unfold checkRange
      simp only [hLt, ↓reduceDIte]
      rw [hF lo (Nat.le_refl lo) hLt]
      exact ih (lo + 1) (by rw [Nat.sub_succ, ← hd]; rfl) (fun i h1 h2 => hF i (Nat.le_of_succ_le h1) h2)
  exact hAux (hi - lo) lo rfl h

private theorem bool_ite_except_ok {c : Bool} {e : Except String Unit}
    (h : c = true → e = .ok ()) : (if c = true then e else .ok ()) = .ok () := by
  cases c with
  | false => rfl
  | true => exact h rfl

private theorem depKind_not_one_or_two_false {dk : Nat} (h : dk = 1 ∨ dk = 2) :
    (!(dk == 1 || dk == 2)) = false := by
  rcases h with rfl | rfl <;> rfl

/-- **Direct S5 verifier completeness corollary**: for ANY `(pre, donations)` satisfying
    `SyncPreValid pre donations`, the footprints emitted by `computeSynchronization pre donations`
    are GUARANTEED to pass `Vane.Verify.verifyPairwiseHazards = .ok ()` (covering all L2 hazards,
    all DRAM hazards, and all BAR 3 scratch coherence `depKind ∈ {1, 2}` checks across both NE and PE). -/
theorem computeSynchronization_verifyPairwiseHazards
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation)
    (hValid : SyncPreValid pre donations) :
    let fps := buildSyncFootprints pre (computeSynchronization pre donations)
    let tbls := buildHBReachTables fps
    let lats := vLatestEngArrays fps
    verifyPairwiseHazards fps tbls.1 tbls.2 lats.1 lats.2 = .ok () := by
  intro fps tbls lats
  obtain ⟨hInv, hConv⟩ := computeSynchronization_complete_with_inv pre donations hValid
  have hFpsSz : fps.size = pre.size := buildSyncFootprints_size pre (computeSynchronization pre donations)
  unfold verifyPairwiseHazards
  apply checkRange_eq_ok; intro i hi1 hiSz
  have hiPre : i < pre.size := hFpsSz ▸ hiSz
  apply checkRange_eq_ok; intro k _ hki
  have hkPre : k < pre.size := Nat.lt_trans hki hiPre
  apply ProofHelpers.except_bind_eq_ok
  · -- A. L2 pairwise hazard checks
    apply checkRange_eq_ok; intro ia _ hia
    apply checkRange_eq_ok; intro ib _ hib
    refine bool_ite_except_ok fun hConf => ?_
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hConf
    rw [syncStateConverged_s3_s4_l2_ordered pre donations (computeSynchronization pre donations)
      hConv i hiPre k hki ia hia ib hib hConf.1 hConf.2]
    rfl
  · -- B. DRAM pairwise hazard + BAR 3 scratch coherence checks
    apply checkRange_eq_ok; intro ia _ hia
    apply checkRange_eq_ok; intro ib _ hib
    refine bool_ite_except_ok fun hConf => ?_
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hConf
    let a := fps[k]!.dramAccesses[ia]!
    let b := fps[i]!.dramAccesses[ib]!
    have hResEq := barResource_beq_eq hConf.1.1
    have hDramMem : ∀ (t : Nat) (_ : t < pre.size) (idx : Nat) (_ : idx < fps[t]!.dramAccesses.size),
        fps[t]!.dramAccesses[idx]! ∈ pre[t]!.dramAccesses.toList := fun t ht idx hidx => by
      have hD : fps[t]!.dramAccesses = pre[t]!.dramAccesses :=
        congrArg VerifiedTaskFootprint.dramAccesses (buildSyncFootprints_getElem! pre _ t ht)
      rw [← hD, getElem!_pos fps[t]!.dramAccesses idx hidx]; exact Array.getElem_mem_toList hidx
    have haMem : a ∈ pre[k]!.dramAccesses.toList := hDramMem k hkPre ia hia
    have hbMem : b ∈ pre[i]!.dramAccesses.toList := hDramMem i hiPre ib hib
    have hKern : b.port = .kernel → a.isWrite = true ∧ fps[i]!.extProducerTask.isSome = true := fun hP => by
      obtain ⟨hAW, _, hpEq, _, _⟩ := hValid.kernelProducerValid i hiPre k hki a haMem b hbMem hResEq hConf.1.2 hConf.2 hP
      exact ⟨hAW, by rw [buildSyncFootprints_getElem! pre _ i hiPre]; dsimp only; rw [hpEq]; rfl⟩
    have hNeSrc1 : fps[i]!.engine = .ne → b.port = .src1Dma → a.isWrite = true ∧ fps[i]!.sync.hasSrc1Dma = true := by
      intro hEng hP
      have hPreNe : pre[i]!.task.engine = .ne := by rw [buildSyncFootprints_getElem! pre _ i hiPre] at hEng; exact hEng
      obtain ⟨hBW, hHas1⟩ := hValid.neSrc1ReadOnly i hiPre hPreNe b hbMem hP
      exact ⟨hConf.1.2.elim id (fun h2 => by rw [hBW] at h2; cases h2),
        by rw [buildSyncFootprints_getElem! pre _ i hiPre]; exact (hInv.hasSrc1 i hiPre).trans hHas1⟩
    rw [syncStateConverged_s1_s2_dram_ordered pre donations (computeSynchronization pre donations)
      hConv i hiPre k hki ia hia ib hib hResEq hConf.1.2 hConf.2 hKern hNeSrc1]
    clear hKern hNeSrc1 hDramMem
    dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine bool_ite_except_ok fun hScRaw => ?_
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hScRaw
    have hResA := barResource_beq_eq hScRaw.1.1
    have hResB : b.resource = .scratch := hResEq.symm.trans hResA
    have hCkDep : ∀ (port : DramAccessPort) (dk : Nat),
        (b.port = port → dk = 1 ∨ dk = 2) → (b.port == port && !(dk == 1 || dk == 2)) = false := fun port dk h => by
      cases hp : (b.port == port) with | false => rfl | true => exact depKind_not_one_or_two_false (h (dramPort_beq_eq hp))
    have hCk1 := hCkDep .src1Dma fps[i]!.sync.src1DepKind fun hPort1 => by
      cases hEng : pre[i]!.task.engine with
      | pe =>
        rw [buildSyncFootprints_getElem! pre _ i hiPre]
        exact (hInv.peScratchSeeded i hiPre hEng k hki a haMem b hbMem hResA hResB hScRaw.1.2 hScRaw.2 hConf.2).1 hPort1
      | ne =>
        have hSat := syncStateConverged_dram_at pre donations (computeSynchronization pre donations)
          hConv i hiPre k hki ia hia ib hib hResEq (Or.inl hScRaw.1.2) hConf.2
        dsimp only at hSat; unfold syncDramPairSatisfied at hSat; dsimp only at hSat
        have hFpsEng : fps[i]!.engine = .ne := by rw [buildSyncFootprints_getElem! pre _ i hiPre]; exact hEng
        change (if (b.port == .kernel) = true then _ else _) = true at hSat
        rw [hPort1, hFpsEng,
            show (DramAccessPort.src1Dma == DramAccessPort.kernel) = false from rfl, bool_ite_f,
            show (Engine.ne == Engine.ne && DramAccessPort.src1Dma == DramAccessPort.src1Dma) = true from rfl,
            bool_ite_t] at hSat
        exact Or.inl (beq_iff_eq.mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hSat).1).1)
    have hCk2 := hCkDep .src2Dma fps[i]!.sync.src2DepKind fun hPort2 => by
      have hPe := hValid.src2OnlyOnPe i hiPre b hbMem hPort2
      rw [buildSyncFootprints_getElem! pre _ i hiPre]
      exact (hInv.peScratchSeeded i hiPre hPe k hki a haMem b hbMem hResA hResB hScRaw.1.2 hScRaw.2 hConf.2).2 hPort2
    change (if (b.port == .src1Dma && _) = true then _ else if (b.port == .src2Dma && _) = true then _ else _) = Except.ok ()
    rw [hCk1, hCk2]; rfl

end Vane.Proofs.Sync
