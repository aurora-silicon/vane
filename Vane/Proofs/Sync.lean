module

public import Vane.IR.Validate
public import Vane.Backend.SyncAndEmit
import all Vane.Verify
import all Vane.Backend.SyncAndEmit
import Vane.Proofs.DmaView
public import Vane.Proofs.Sync.Basic
import Vane.Proofs.Sync.Converged
import Vane.Proofs.Sync.Coverage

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
-- 3B. Monotonicity & Redundant-Handoff Cleanup Soundness
-- ============================================================================

/-- Adding whole-task wait bits is monotone with respect to `stepHB`! -/
theorem stepHB_mono_waitBits (fps1 fps2 : Array VerifiedTaskFootprint)
    (hSz : fps1.size = fps2.size)
    (hSame : ∀ m (hm : m < fps1.size),
      fps1[m].engine = (fps2[m]'(hSz ▸ hm)).engine ∧
      fps1[m].dramAccesses = (fps2[m]'(hSz ▸ hm)).dramAccesses ∧
      SyncWaitLe fps1[m].sync (fps2[m]'(hSz ▸ hm)).sync) :
    ∀ j i, stepHB fps1 j i = true → stepHB fps2 j i = true := by
  have hLat := vLatestEngBefore_congr fps1 fps2 hSz (fun m hm => (hSame m hm).1) .pe
  intro j i h
  unfold stepHB at h ⊢
  by_cases hlt : j < i ∧ i < fps1.size
  · rw [not_lt_and_lt_eq_false hlt.1 hlt.2] at h
    rw [not_lt_and_lt_eq_false hlt.1 (hSz ▸ hlt.2)]
    simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    have hjLt : j < fps1.size := Nat.lt_trans hlt.1 hlt.2
    have hSj := hSame j hjLt
    have hSi := hSame i hlt.2
    rw [getElem!_pos fps1 j hjLt, getElem!_pos fps1 i hlt.2] at h
    rw [getElem!_pos fps2 j (hSz ▸ hjLt), getElem!_pos fps2 i (hSz ▸ hlt.2), ← hLat i, ← hSj.1]
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h ⊢
    rcases h with ⟨hNe, hw5⟩ | ⟨⟨hPe, hLp⟩, hw22⟩
    · exact Or.inl ⟨hNe, hSi.2.2.waitNe5 hw5⟩
    · exact Or.inr ⟨⟨hPe, hLp⟩, hSi.2.2.waitPe22 hw22⟩
  · rw [not_lt_and_lt_eq_true hlt] at h; cases h

/-- Apply `cleanupRedundantHandoffs` to every footprint in `fps`. -/
@[expose] def cleanupFootprints (fps : Array VerifiedTaskFootprint) : Array VerifiedTaskFootprint :=
  fps.map fun fp => { fp with sync := cleanupRedundantHandoffs fp.sync }

theorem cleanupFootprints_size (fps : Array VerifiedTaskFootprint) :
    (cleanupFootprints fps).size = fps.size := Array.size_map

theorem cleanupFootprints_getElem! (fps : Array VerifiedTaskFootprint) (j : Nat)
    (hj : j < fps.size) :
    (cleanupFootprints fps)[j]! = { fps[j]! with sync := cleanupRedundantHandoffs fps[j]!.sync } := by
  rw [getElem!_pos (cleanupFootprints fps) j (by rw [cleanupFootprints_size]; exact hj)]
  simp only [cleanupFootprints, Array.getElem_map]
  rw [← getElem!_pos fps j hj]

private theorem cleanupFootprints_vLatestEngBefore (fps : Array VerifiedTaskFootprint) (eng : Engine) (m : Nat) :
    vLatestEngBefore (cleanupFootprints fps) eng m = vLatestEngBefore fps eng m :=
  vLatestEngBefore_congr (cleanupFootprints fps) fps (cleanupFootprints_size fps)
    (fun r hr => by simp only [cleanupFootprints, Array.getElem_map]) eng m

theorem cleanupFootprints_vLatestEngArrays (fps : Array VerifiedTaskFootprint) :
    vLatestEngArrays (cleanupFootprints fps) = vLatestEngArrays fps := by
  obtain ⟨h1a, h2a, h3a, h4a⟩ := vLatestEngArrays_spec_local (cleanupFootprints fps)
  obtain ⟨h1b, h2b, h3b, h4b⟩ := vLatestEngArrays_spec_local fps
  have hSz := cleanupFootprints_size fps
  have mkExt : ∀ {a b : Array (Option Nat)} (eng : Engine),
      a.size = (cleanupFootprints fps).size → b.size = fps.size →
      (∀ i < (cleanupFootprints fps).size, a[i]! = vLatestEngBefore (cleanupFootprints fps) eng i) →
      (∀ i < fps.size, b[i]! = vLatestEngBefore fps eng i) → a = b := fun eng ha hb hga hgb =>
    Array.ext (ha.trans (hSz.trans hb.symm)) fun i hi1 hi2 => by
      rw [← getElem!_pos _ i hi1, ← getElem!_pos _ i hi2,
          hga i (ha ▸ hi1), hgb i (hb ▸ hi2), cleanupFootprints_vLatestEngBefore]
  exact Prod.ext (mkExt .ne h1a h1b h3a h3b) (mkExt .pe h2a h2b h4a h4b)

theorem cleanupFootprints_vSrcWait5 (fps : Array VerifiedTaskFootprint)
    (p : Nat → Bool) (w5 : TaskSyncInfo → Bool)
    (hw5 : ∀ s, w5 (cleanupRedundantHandoffs s) = w5 s)
    (k i : Nat) (hki : k < i) (hi : i < fps.size) :
    (w5 (cleanupFootprints fps)[i]!.sync &&
      ((cleanupFootprints fps)[k]!.engine == .ne ||
       anyLt (fun j => (cleanupFootprints fps)[j]!.engine == .ne && p j) i)) =
    (w5 fps[i]!.sync &&
      (fps[k]!.engine == .ne || anyLt (fun j => fps[j]!.engine == .ne && p j) i)) := by
  rw [cleanupFootprints_getElem! fps i hi, cleanupFootprints_getElem! fps k (Nat.lt_trans hki hi),
      anyLt_congr _ _ i (fun j hj => by rw [cleanupFootprints_getElem! fps j (Nat.lt_trans hj hi)]), hw5]

theorem cleanupFootprints_vSrc2Kind (fps : Array VerifiedTaskFootprint)
    (hbEq : Nat → Nat → Bool) (k i : Nat) (hi : i < fps.size) :
    vSrc2Kind (cleanupFootprints fps) hbEq k i = vSrc2Kind fps hbEq k i := by
  unfold vSrc2Kind; dsimp only
  rw [cleanupFootprints_getElem! fps i hi,
      cleanupFootprints_getElem! fps (i - 1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi)]; rfl

theorem cleanupFootprints_syncDramPairSatisfied
    (fps : Array VerifiedTaskFootprint) (hbTbl : Array (Array Bool)) (latestPe : Option Nat)
    (k i : Nat) (hki : k < i) (hi : i < fps.size) (a b : VerifiedDramAccess) :
    syncDramPairSatisfied (cleanupFootprints fps) hbTbl latestPe k i a b =
    syncDramPairSatisfied fps hbTbl latestPe k i a b := by
  unfold syncDramPairSatisfied vDramRawKind vSrc2Wait22 vSrc2Wait5 vSrc1DramReadsFromWrite
  dsimp only
  rw [cleanupFootprints_vSrc2Kind fps _ k i hi,
      cleanupFootprints_vSrcWait5 fps (fun j => k == j || reachB hbTbl k j) TaskSyncInfo.src2WaitNe5 (fun _ => rfl) k i hki hi,
      cleanupFootprints_getElem! fps i hi,
      cleanupFootprints_getElem! fps (i - 1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi)]; rfl

/-- `cleanupRedundantHandoffs` preserves `stepHB` identically (since `stepHB` does not depend on handoff bits). -/
theorem cleanupFootprints_preserves_stepHB (fps : Array VerifiedTaskFootprint) (j i : Nat) :
    stepHB (cleanupFootprints fps) j i = stepHB fps j i := by
  unfold stepHB; rw [cleanupFootprints_size]
  by_cases hlt : j < i ∧ i < fps.size
  · rw [not_lt_and_lt_eq_false hlt.1 hlt.2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [cleanupFootprints_getElem! fps j (Nat.lt_trans hlt.1 hlt.2),
        cleanupFootprints_getElem! fps i hlt.2, cleanupFootprints_vLatestEngBefore]; rfl
  · rw [not_lt_and_lt_eq_true hlt]; rfl

/-- `cleanupRedundantHandoffs` preserves `stepHBL` identically. -/
theorem cleanupFootprints_preserves_stepHBL (fps : Array VerifiedTaskFootprint) (j i : Nat) :
    stepHBL (cleanupFootprints fps) j i = stepHBL fps j i := by
  unfold stepHBL; rw [cleanupFootprints_size, cleanupFootprints_preserves_stepHB]
  by_cases hlt : j < i ∧ i < fps.size
  · rw [not_lt_and_lt_eq_false hlt.1 hlt.2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [cleanupFootprints_getElem! fps i hlt.2, cleanupFootprints_vLatestEngBefore]
  · rw [not_lt_and_lt_eq_true hlt]; rfl

/-- `cleanupRedundantHandoffs` preserves `HB` and `HBL` relations identically! -/
theorem cleanupFootprints_preserves_hb_hbl (fps : Array VerifiedTaskFootprint) (k i : Nat) :
    (HB (cleanupFootprints fps) k i ↔ HB fps k i) ∧
    (HBL (cleanupFootprints fps) k i ↔ HBL fps k i) := by
  have hHB : (fun a b => stepHB (cleanupFootprints fps) a b = true) = (fun a b => stepHB fps a b = true) :=
    funext fun a => funext fun b => by rw [cleanupFootprints_preserves_stepHB]
  have hHBL : (fun a b => stepHBL (cleanupFootprints fps) a b = true) = (fun a b => stepHBL fps a b = true) :=
    funext fun a => funext fun b => by rw [cleanupFootprints_preserves_stepHBL]
  exact ⟨by unfold HB; rw [hHB], by unfold HBL; rw [hHBL]⟩

/-- `cleanupRedundantHandoffs` preserves `buildHBReachTables` identically! -/
theorem cleanupFootprints_preserves_buildHBReachTables (fps : Array VerifiedTaskFootprint) :
    buildHBReachTables (cleanupFootprints fps) = buildHBReachTables fps := by
  unfold buildHBReachTables
  rw [cleanupFootprints_vLatestEngArrays, cleanupFootprints_size]
  dsimp only
  let hbMatOf := fun (a : Array VerifiedTaskFootprint) =>
    Array.ofFn (n := fps.size) fun iFin =>
      let ti := a[iFin.val]!
      let latestPe := (vLatestEngArrays fps).2[iFin.val]!
      Array.ofFn (n := iFin.val) fun jFin =>
        let tj := a[jFin.val]!
        (tj.engine == .ne && ti.sync.src1WaitNe5) ||
        (tj.engine == .pe && latestPe == some jFin.val && ti.sync.src1WaitPe22)
  have hHbMat : hbMatOf (cleanupFootprints fps) = hbMatOf fps :=
    array_ofFn_congr fun iFin => array_ofFn_congr fun jFin => by
      dsimp only
      rw [cleanupFootprints_getElem! fps jFin.val (Nat.lt_trans jFin.isLt iFin.isLt),
          cleanupFootprints_getElem! fps iFin.val iFin.isLt]; rfl
  dsimp only [hbMatOf] at hHbMat
  rw [hHbMat]
  apply congrArg (Prod.mk _)
  apply congrArg (fun hblMat =>
    reachTableAux (fun j i => if j < i && i < fps.size then hblMat[i]![j]! else false) fps.size fps.size)
  exact array_ofFn_congr fun iFin => array_ofFn_congr fun jFin => by
    rw [cleanupFootprints_getElem! fps iFin.val iFin.isLt]

/-- S1/S2 DRAM & BAR 3 race-freedom directly from `syncStateConverged` (the real fixpoint
    termination predicate of `computeSynchronization`): every conflicting DRAM/scratch pair
    `(a, b)` on `k < i` satisfies `Vane.Verify.vDramPairOrdered = true`! -/
theorem syncStateConverged_s1_s2_dram_ordered
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation) (syncs : Array TaskSyncInfo)
    (hConv : syncStateConverged pre donations syncs = true)
    (i : Nat) (hi : i < pre.size) (k : Nat) (hk : k < i)
    (ia : Nat) (hia : ia < (buildSyncFootprints pre syncs)[k]!.dramAccesses.size)
    (ib : Nat) (hib : ib < (buildSyncFootprints pre syncs)[i]!.dramAccesses.size)
    (hRes : (buildSyncFootprints pre syncs)[k]!.dramAccesses[ia]!.resource =
            (buildSyncFootprints pre syncs)[i]!.dramAccesses[ib]!.resource)
    (hW : (buildSyncFootprints pre syncs)[k]!.dramAccesses[ia]!.isWrite = true ∨
          (buildSyncFootprints pre syncs)[i]!.dramAccesses[ib]!.isWrite = true)
    (hOv : vIntervalsOverlap
      (buildSyncFootprints pre syncs)[k]!.dramAccesses[ia]!.lo
      (buildSyncFootprints pre syncs)[k]!.dramAccesses[ia]!.hi
      (buildSyncFootprints pre syncs)[i]!.dramAccesses[ib]!.lo
      (buildSyncFootprints pre syncs)[i]!.dramAccesses[ib]!.hi = true)
    (hKern : (buildSyncFootprints pre syncs)[i]!.dramAccesses[ib]!.port = .kernel →
      (buildSyncFootprints pre syncs)[k]!.dramAccesses[ia]!.isWrite = true ∧
      (buildSyncFootprints pre syncs)[i]!.extProducerTask.isSome = true)
    (hNeSrc1 : (buildSyncFootprints pre syncs)[i]!.engine = .ne →
      (buildSyncFootprints pre syncs)[i]!.dramAccesses[ib]!.port = .src1Dma →
      (buildSyncFootprints pre syncs)[k]!.dramAccesses[ia]!.isWrite = true ∧
      (buildSyncFootprints pre syncs)[i]!.sync.hasSrc1Dma = true) :
    let fps := buildSyncFootprints pre syncs
    vDramPairOrdered fps (buildHBReachTables fps).1 (vLatestEngArrays fps).2[i]! k i
      fps[k]!.dramAccesses[ia]! fps[i]!.dramAccesses[ib]! = true :=
  syncDramPairSatisfied_implies_vDramPairOrdered (buildSyncFootprints pre syncs)
    (buildHBReachTables (buildSyncFootprints pre syncs)).1
    (vLatestEngArrays (buildSyncFootprints pre syncs)).2[i]! k i _ _
    (syncStateConverged_dram_at pre donations syncs hConv i hi k hk ia hia ib hib hRes hW hOv)
    hKern hNeSrc1

/-- S1/S2 DRAM WAR/WAW happens-before directly from `syncStateConverged` (NO port preconditions):
    for any DRAM WAR or WAW conflict (`b.isWrite = true`, `b.port = .resDma`),
    `reachB (buildHBReachTables fps).1 k i = true` holds directly! -/
theorem syncStateConverged_s1_s2_dram_war_waw_hb
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation) (syncs : Array TaskSyncInfo)
    (hConv : syncStateConverged pre donations syncs = true)
    (i : Nat) (hi : i < pre.size) (k : Nat) (hk : k < i)
    (ia : Nat) (hia : ia < (buildSyncFootprints pre syncs)[k]!.dramAccesses.size)
    (ib : Nat) (hib : ib < (buildSyncFootprints pre syncs)[i]!.dramAccesses.size)
    (hRes : (buildSyncFootprints pre syncs)[k]!.dramAccesses[ia]!.resource =
            (buildSyncFootprints pre syncs)[i]!.dramAccesses[ib]!.resource)
    (hBW : (buildSyncFootprints pre syncs)[i]!.dramAccesses[ib]!.isWrite = true)
    (hPort : (buildSyncFootprints pre syncs)[i]!.dramAccesses[ib]!.port = .resDma)
    (hOv : vIntervalsOverlap
      (buildSyncFootprints pre syncs)[k]!.dramAccesses[ia]!.lo
      (buildSyncFootprints pre syncs)[k]!.dramAccesses[ia]!.hi
      (buildSyncFootprints pre syncs)[i]!.dramAccesses[ib]!.lo
      (buildSyncFootprints pre syncs)[i]!.dramAccesses[ib]!.hi = true) :
    let fps := buildSyncFootprints pre syncs
    reachB (buildHBReachTables fps).1 k i = true := by
  have hOrd := syncStateConverged_s1_s2_dram_ordered pre donations syncs hConv i hi k hk ia hia ib hib
    hRes (Or.inr hBW) hOv
    (fun h => by rw [hPort] at h; cases h)
    (fun _ h => by rw [hPort] at h; cases h)
  dsimp only at hOrd
  unfold vDramPairOrdered at hOrd
  rw [hPort, hBW] at hOrd
  simpa only [show (DramAccessPort.resDma == DramAccessPort.kernel) = false from rfl,
    show (DramAccessPort.resDma == DramAccessPort.src1Dma) = false from rfl,
    show (DramAccessPort.resDma == DramAccessPort.src2Dma) = false from rfl,
    show (DramAccessPort.resDma != DramAccessPort.resDma) = false from rfl,
    Bool.and_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using hOrd

/-- S3/S4 rolling cascade L2 slot-reuse WAR/WAW happens-before directly from `syncStateConverged`:
    whenever task `i` writes an L2-resident slot (`b.role = .resL2`, `b.isWrite = true`)
    overlapping an earlier task `k`'s L2 access `a`, `reachB (buildHBReachTables fps).2 k i = true`! -/
theorem syncStateConverged_s3_s4_l2_slot_reuse_hbl
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation) (syncs : Array TaskSyncInfo)
    (hConv : syncStateConverged pre donations syncs = true)
    (i : Nat) (hi : i < pre.size) (k : Nat) (hk : k < i)
    (ia : Nat) (hia : ia < (buildSyncFootprints pre syncs)[k]!.l2Accesses.size)
    (ib : Nat) (hib : ib < (buildSyncFootprints pre syncs)[i]!.l2Accesses.size)
    (hResL2 : (buildSyncFootprints pre syncs)[i]!.l2Accesses[ib]!.role = .resL2)
    (hBW : (buildSyncFootprints pre syncs)[i]!.l2Accesses[ib]!.isWrite = true)
    (hOv : vIntervalsOverlap
      (buildSyncFootprints pre syncs)[k]!.l2Accesses[ia]!.lo
      (buildSyncFootprints pre syncs)[k]!.l2Accesses[ia]!.hi
      (buildSyncFootprints pre syncs)[i]!.l2Accesses[ib]!.lo
      (buildSyncFootprints pre syncs)[i]!.l2Accesses[ib]!.hi = true) :
    let fps := buildSyncFootprints pre syncs
    reachB (buildHBReachTables fps).2 k i = true := by
  have hOrd := syncStateConverged_s3_s4_l2_ordered pre donations syncs hConv i hi k hk ia hia ib hib
    (Or.inr hBW) hOv
  dsimp only at hOrd
  unfold vL2PairOrdered at hOrd
  rw [hResL2] at hOrd
  simp only [show (L2AccessRole.resL2 == L2AccessRole.src2Stage) = false from rfl,
    show (L2AccessRole.resL2 == L2AccessRole.src2L2) = false from rfl,
    show (L2AccessRole.resL2 == L2AccessRole.src1Stage) = false from rfl,
    show (L2AccessRole.resL2 == L2AccessRole.src1L2) = false from rfl,
    show (L2AccessRole.resL2 != L2AccessRole.resL2) = false from rfl,
    Bool.or_self, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.or_false] at hOrd
  cases hARes : ((buildSyncFootprints pre syncs)[k]!.l2Accesses[ia]!.role == L2AccessRole.resStage ||
      ((buildSyncFootprints pre syncs)[k]!.l2Accesses[ia]!.role == L2AccessRole.resL2 &&
       (buildSyncFootprints pre syncs)[k]!.isMultiBatch)) with
  | true =>
    rw [hARes] at hOrd
    exact buildHBReachTables_hb_imp_hbl _ k i (by simpa only [↓reduceIte] using hOrd)
  | false =>
    rw [hARes] at hOrd
    simpa only [Bool.false_eq_true, ↓reduceIte] using hOrd

/-- Donation barrier soundness directly from `syncStateConverged`: EVERY active `BufferDonation`
    in `donations` satisfies `reachB (buildHBReachTables fps).1 d.lastReadTask d.firstWriteTask = true`! -/
theorem syncStateConverged_donation_hb
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation) (syncs : Array TaskSyncInfo)
    (hConv : syncStateConverged pre donations syncs = true)
    (di : Nat) (hdi : di < donations.size)
    (hOrd : donations[di].lastReadTask < donations[di].firstWriteTask)
    (hBound : donations[di].firstWriteTask < pre.size) :
    let fps := buildSyncFootprints pre syncs
    reachB (buildHBReachTables fps).1 donations[di].lastReadTask donations[di].firstWriteTask = true := by
  unfold syncStateConverged at hConv
  dsimp only at hConv
  have hDons := (syncAllLt_iff _ _).mp ((Bool.and_eq_true _ _).mp hConv).2 di hdi
  rw [getElem!_pos donations di hdi, show (buildSyncFootprints pre syncs).size = pre.size from Array.size_ofFn] at hDons
  simpa only [hBound, hOrd, decide_true, Bool.and_self, ↓reduceIte, syncDonationSatisfied] using hDons

/-- S5 BAR 3 dense coverage soundness: if ANY prior dense scratch write `[wLo, wHi)` covers
    the read interval `[lo, hi)` (`wLo ≤ lo ∧ hi ≤ wHi`), then `Vane.Verify.intervalsCover`
    returns `true`! -/
theorem dense_writer_covers_scratch_read (ivs : List (Nat × Nat)) (wLo wHi lo hi : Nat)
    (hMem : (wLo, wHi) ∈ ivs) (hLo : wLo ≤ lo) (hHi : hi ≤ wHi) :
    intervalsCover ivs lo hi = true := by
  unfold intervalsCover
  by_cases hle : hi ≤ lo
  · rw [ite_eq_left hle]
  · rw [ite_eq_right hle, decide_eq_true_eq]
    exact Nat.le_trans hHi
      (sweepCover_ge_of_mem_sorted (sortIntervals ivs) (sortIntervals_sorted ivs) wLo wHi lo
        ((mem_sortIntervals _ _).mpr hMem) hLo)

/-- No uninitialized reads in any `WellFormed` SSA graph: every input `v` of node `j` is EITHER
    a graph input surface (`v ∈ g.inputIds`) OR an output of a strictly earlier node `i < j`! -/
theorem no_uninitialized_ssa_reads {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g)
    (j : Nat) (hj : j < g.nodes.size) (v : ValueId) (hv : v ∈ g.nodes[j].inputs.toList) :
    v ∈ g.inputIds ∨ ∃ i : Nat, ∃ hi : i < j, v ∈ (g.nodes[i]'(Nat.lt_trans hi hj)).outputIds := by
  have hDef := hwf.defBeforeUse j hj v hv
  unfold SSAGraph.allDefinedIdsBefore at hDef
  rcases List.mem_append.mp hDef with hIn | hNd
  · exact Or.inl hIn
  · right
    obtain ⟨nd, hnd, hvNd⟩ := List.mem_flatMap.mp hNd
    obtain ⟨i, hiLen, hndEq⟩ := List.mem_iff_getElem.mp hnd
    have hiTake : i < j :=
      Nat.lt_of_lt_of_le (by simpa only [List.length_take, Array.length_toList] using hiLen) (Nat.min_le_left _ _)
    have hEqNd : g.nodes[i]'(Nat.lt_trans hiTake hj) = nd := by rw [← hndEq, List.getElem_take]; rfl
    exact ⟨i, hiTake, hEqNd ▸ hvNd⟩

end Vane.Proofs.Sync
