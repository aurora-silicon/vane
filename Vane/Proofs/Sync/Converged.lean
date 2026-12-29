module

public import Vane.Backend.SyncAndEmit
import all Vane.Verify
import all Vane.Backend.SyncAndEmit
import Vane.Proofs.Alloc
public import Vane.Proofs.Sync.Basic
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
-- 3C. Real `syncStateConverged` → S1–S5 & Donation Soundness (Zero Shadow Structs)
-- ============================================================================

/-- `syncAllLt p n = true` iff `p i = true` for every `i < n`. -/
theorem syncAllLt_iff (p : Nat → Bool) (n : Nat) :
    syncAllLt p n = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩
  | succ m ih =>
    simp only [syncAllLt, Bool.and_eq_true, ih]
    constructor
    · intro ⟨hPrev, hM⟩ i hi
      by_cases hEq : i = m
      · subst hEq; exact hM
      · exact hPrev i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) hEq)
    · intro hAll
      exact ⟨fun i hi => hAll i (Nat.lt_succ_of_lt hi), hAll m (Nat.lt_succ_self _)⟩

/-- Real `syncDramPairSatisfied` (checked inside `computeSynchronization`) implies
    `Vane.Verify.vDramPairOrdered = true` under the exact footprint port invariants:
    - `.kernel` reads are non-writes (`a.isWrite = true` on conflict) with a recorded `extProducerTask`,
    - NE `.src1Dma` reads are non-writes (`a.isWrite = true` on conflict) with `hasSrc1Dma = true`. -/
theorem syncDramPairSatisfied_implies_vDramPairOrdered
    (fps : Array VerifiedTaskFootprint)
    (hbTbl : Array (Array Bool)) (latestPe : Option Nat)
    (k i : Nat) (a b : VerifiedDramAccess)
    (hSat : syncDramPairSatisfied fps hbTbl latestPe k i a b = true)
    (hKern : b.port = .kernel → a.isWrite = true ∧ fps[i]!.extProducerTask.isSome = true)
    (hNeSrc1 : fps[i]!.engine = .ne → b.port = .src1Dma →
      a.isWrite = true ∧ fps[i]!.sync.hasSrc1Dma = true) :
    vDramPairOrdered fps hbTbl latestPe k i a b = true := by
  unfold syncDramPairSatisfied at hSat
  unfold vDramPairOrdered
  dsimp only at hSat ⊢
  cases hK : (b.port == .kernel) with
  | true =>
    rw [bool_ite_t]; rw [hK, bool_ite_t] at hSat
    obtain ⟨hAW, hExtSome⟩ := hKern (dramPort_beq_eq hK)
    rw [hAW, Bool.true_and]
    cases hExt : fps[i]!.extProducerTask with
    | none => rw [hExt] at hExtSome; cases hExtSome
    | some _ => rw [hExt] at hSat; exact hSat
  | false =>
    rw [bool_ite_f]; rw [hK, bool_ite_f] at hSat
    cases hNeS1 : (fps[i]!.engine == .ne && b.port == .src1Dma) with
    | true =>
      rw [bool_ite_t]; rw [hNeS1, bool_ite_t] at hSat
      have hNS := (Bool.and_eq_true _ _).mp hNeS1
      obtain ⟨hAW, hDma⟩ := hNeSrc1 (engine_beq_eq hNS.1) (dramPort_beq_eq hNS.2)
      unfold vNeSrc1Barrier; dsimp only
      rw [hAW, hNS.1, hDma]
      simpa only [Bool.true_and] using hSat
    | false =>
      rw [bool_ite_f]; rw [hNeS1, bool_ite_f] at hSat
      cases hPeS2 : (fps[i]!.engine == .pe && b.port == .src2Dma) with
      | true => rw [bool_ite_t]; rw [hPeS2, bool_ite_t] at hSat; exact hSat
      | false =>
        rw [bool_ite_f]; rw [hPeS2, bool_ite_f] at hSat
        cases hNeNonRes : (fps[i]!.engine == .ne && fps[i]!.sync.hasSrc1Dma && b.port != .resDma) with
        | true =>
          rw [bool_ite_t]; rw [hNeNonRes, bool_ite_t] at hSat
          have hNN := (Bool.and_eq_true _ _).mp hNeNonRes
          have hNN1 := (Bool.and_eq_true _ _).mp hNN.1
          unfold vNeSrc1Barrier; dsimp only
          rw [hNN1.1, hNN1.2]
          simpa only [Bool.true_and] using hSat
        | false =>
          rw [bool_ite_f]; rw [hNeNonRes, bool_ite_f] at hSat
          exact hSat

/-- Real `syncL2PairSatisfied` (checked inside `computeSynchronization`) is definitionally
    identical to `Vane.Verify.vL2PairOrdered`! -/
theorem syncL2PairSatisfied_eq_vL2PairOrdered
    (fps : Array VerifiedTaskFootprint) (hbTbl hblTbl : Array (Array Bool))
    (latestNe latestPe : Option Nat) (k i : Nat) (a b : VerifiedL2Access) :
    syncL2PairSatisfied fps hbTbl hblTbl latestNe latestPe k i a b =
    vL2PairOrdered fps hbTbl hblTbl latestNe latestPe k i a b := by
  rfl

private theorem syncStateConverged_pair_at
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation) (syncs : Array TaskSyncInfo)
    (hConv : syncStateConverged pre donations syncs = true)
    (i : Nat) (hi : i < pre.size) (k : Nat) (hk : k < i) :
    let fps := buildSyncFootprints pre syncs
    let tbls := buildHBReachTables fps
    let lats := vLatestEngArrays fps
    let ti := fps[i]!
    let tk := fps[k]!
    (syncAllLt (fun ia =>
      let a := tk.dramAccesses[ia]!
      syncAllLt (fun ib =>
        let b := ti.dramAccesses[ib]!
        if a.resource == b.resource && (a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi then
          syncDramPairSatisfied fps tbls.1 lats.2[i]! k i a b
        else true) ti.dramAccesses.size) tk.dramAccesses.size = true) ∧
    (syncAllLt (fun ia =>
      let a := tk.l2Accesses[ia]!
      syncAllLt (fun ib =>
        let b := ti.l2Accesses[ib]!
        if (a.isWrite || b.isWrite) && vIntervalsOverlap a.lo a.hi b.lo b.hi then
          syncL2PairSatisfied fps tbls.1 tbls.2 lats.1[i]! lats.2[i]! k i a b
        else true) ti.l2Accesses.size) tk.l2Accesses.size = true) ∧
    ((if syncDonationPairConflict donations tk ti then reachB tbls.1 k i else true) = true) := by
  unfold syncStateConverged at hConv
  dsimp only at hConv
  have hConv1 := (Bool.and_eq_true _ _).mp hConv
  have hSz : (buildSyncFootprints pre syncs).size = pre.size := Array.size_ofFn
  have hiOk := (syncAllLt_iff _ _).mp hConv1.1 i (hSz ▸ hi)
  have hiNe0 : (i == 0) = false :=
    beq_eq_false_iff_ne.mpr (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le k) hk))
  simp only [hiNe0, Bool.false_eq_true, ↓reduceIte] at hiOk
  have hkOk := (syncAllLt_iff _ _).mp hiOk k hk
  have h1 := (Bool.and_eq_true _ _).mp hkOk
  have h2 := (Bool.and_eq_true _ _).mp h1.1
  exact ⟨h2.1, h2.2, h1.2⟩

theorem syncStateConverged_dram_at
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
      (buildSyncFootprints pre syncs)[i]!.dramAccesses[ib]!.hi = true) :
    let fps := buildSyncFootprints pre syncs
    syncDramPairSatisfied fps (buildHBReachTables fps).1 (vLatestEngArrays fps).2[i]! k i
      fps[k]!.dramAccesses[ia]! fps[i]!.dramAccesses[ib]! = true := by
  have hDram := (syncStateConverged_pair_at pre donations syncs hConv i hi k hk).1
  have hibOk := (syncAllLt_iff _ _).mp ((syncAllLt_iff _ _).mp hDram ia hia) ib hib
  have hResB : ((buildSyncFootprints pre syncs)[k]!.dramAccesses[ia]!.resource ==
                (buildSyncFootprints pre syncs)[i]!.dramAccesses[ib]!.resource) = true := by
    rw [hRes]; exact barResource_beq_self _
  have hWb : ((buildSyncFootprints pre syncs)[k]!.dramAccesses[ia]!.isWrite ||
              (buildSyncFootprints pre syncs)[i]!.dramAccesses[ib]!.isWrite) = true :=
    (Bool.or_eq_true _ _).mpr hW
  dsimp only at hibOk
  rw [hResB, hWb, hOv] at hibOk
  simpa only [Bool.and_self, ↓reduceIte] using hibOk

/-- S3/S4 L2 race-freedom directly from `syncStateConverged`: EVERY conflicting L2 access pair
    `(a, b)` on `k < i` satisfies `Vane.Verify.vL2PairOrdered = true`! -/
theorem syncStateConverged_s3_s4_l2_ordered
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation) (syncs : Array TaskSyncInfo)
    (hConv : syncStateConverged pre donations syncs = true)
    (i : Nat) (hi : i < pre.size) (k : Nat) (hk : k < i)
    (ia : Nat) (hia : ia < (buildSyncFootprints pre syncs)[k]!.l2Accesses.size)
    (ib : Nat) (hib : ib < (buildSyncFootprints pre syncs)[i]!.l2Accesses.size)
    (hW : (buildSyncFootprints pre syncs)[k]!.l2Accesses[ia]!.isWrite = true ∨
          (buildSyncFootprints pre syncs)[i]!.l2Accesses[ib]!.isWrite = true)
    (hOv : vIntervalsOverlap
      (buildSyncFootprints pre syncs)[k]!.l2Accesses[ia]!.lo
      (buildSyncFootprints pre syncs)[k]!.l2Accesses[ia]!.hi
      (buildSyncFootprints pre syncs)[i]!.l2Accesses[ib]!.lo
      (buildSyncFootprints pre syncs)[i]!.l2Accesses[ib]!.hi = true) :
    let fps := buildSyncFootprints pre syncs
    let tbls := buildHBReachTables fps
    let lats := vLatestEngArrays fps
    vL2PairOrdered fps tbls.1 tbls.2 lats.1[i]! lats.2[i]! k i
      fps[k]!.l2Accesses[ia]! fps[i]!.l2Accesses[ib]! = true := by
  have hL2 := (syncStateConverged_pair_at pre donations syncs hConv i hi k hk).2.1
  have hibOk := (syncAllLt_iff _ _).mp ((syncAllLt_iff _ _).mp hL2 ia hia) ib hib
  have hWb : ((buildSyncFootprints pre syncs)[k]!.l2Accesses[ia]!.isWrite ||
              (buildSyncFootprints pre syncs)[i]!.l2Accesses[ib]!.isWrite) = true :=
    (Bool.or_eq_true _ _).mpr hW
  dsimp only at hibOk
  rw [hWb, hOv] at hibOk
  simp only [Bool.and_self, ↓reduceIte] at hibOk
  exact hibOk

/-- Monotonicity of `buildHBReachTables`: whole-task `HB` reachability implies L2 `HBL` reachability. -/
theorem buildHBReachTables_hb_imp_hbl (fps : Array VerifiedTaskFootprint) (k i : Nat)
    (h : reachB (buildHBReachTables fps).1 k i = true) :
    reachB (buildHBReachTables fps).2 k i = true := by
  by_cases hi : i < fps.size
  · exact (Vane.Proofs.buildHBReachTables_hbl_iff fps k i hi).mpr
      (Vane.Proofs.happensBefore_imp_l2 fps ((Vane.Proofs.buildHBReachTables_hb_iff fps k i hi).mp h))
  · have hSz : (buildHBReachTables fps).1.size = fps.size :=
      Vane.Proofs.reachTableAux_size _ fps.size fps.size
    unfold reachB at h
    rw [Array.getElem?_eq_none (hSz ▸ Nat.not_lt.mp hi)] at h
    cases h

/-- All-pairs donation barrier soundness directly from `syncStateConverged`:
    every `(k, i)` with `k < i < pre.size` and `syncDonationPairConflict donations fps[k]! fps[i]! = true`
    satisfies `reachB (buildHBReachTables fps).1 k i = true` and `HB fps k i`! -/
theorem syncStateConverged_donation_all_pairs_ordered
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation) (syncs : Array TaskSyncInfo)
    (hConv : syncStateConverged pre donations syncs = true)
    (i : Nat) (hi : i < pre.size) (k : Nat) (hk : k < i)
    (hConf : syncDonationPairConflict donations
      (buildSyncFootprints pre syncs)[k]! (buildSyncFootprints pre syncs)[i]! = true) :
    let fps := buildSyncFootprints pre syncs
    reachB (buildHBReachTables fps).1 k i = true ∧ HB fps k i := by
  have hDon := (syncStateConverged_pair_at pre donations syncs hConv i hi k hk).2.2
  rw [hConf] at hDon
  simp only [↓reduceIte] at hDon
  have hSz : (buildSyncFootprints pre syncs).size = pre.size := Array.size_ofFn
  exact ⟨hDon, (Vane.Proofs.buildHBReachTables_hb_iff (buildSyncFootprints pre syncs) k i (hSz ▸ hi)).mp hDon⟩

end Vane.Proofs.Sync
