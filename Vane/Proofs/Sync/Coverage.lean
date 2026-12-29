module

public import Vane.Backend.SyncAndEmit
import all Vane.Verify
import all Vane.Backend.SyncAndEmit
import Vane.Proofs.DmaView
public import Vane.Proofs.Sync.Basic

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
-- 3D. S5 BAR 3 Coverage, No Uninitialized Reads, liveL2Mask & Monotone Progress
-- ============================================================================

private theorem sweepCover_ge_init (ivs : List (Nat × Nat)) (cur : Nat) :
    cur ≤ sweepCover ivs cur := by
  induction ivs generalizing cur with
  | nil => exact Nat.le_refl _
  | cons iv rest ih =>
    unfold sweepCover
    by_cases hle : iv.1 ≤ cur
    · rw [ite_eq_left hle]; exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
    · rw [ite_eq_right hle]; exact Nat.le_refl _

private theorem insertInterval_sorted (y : Nat × Nat) (xs : List (Nat × Nat))
    (hs : xs.Pairwise (fun a b => a.1 ≤ b.1)) :
    (insertInterval y xs).Pairwise (fun a b => a.1 ≤ b.1) := by
  induction xs with
  | nil => exact List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil
  | cons hd tl ih =>
    obtain ⟨hHd, hTl⟩ := List.pairwise_cons.mp hs
    unfold insertInterval
    by_cases hle : y.1 ≤ hd.1
    · rw [ite_eq_left hle]
      exact List.Pairwise.cons (fun z hz =>
        (List.mem_cons.mp hz).elim (· ▸ hle) (fun hmem => Nat.le_trans hle (hHd z hmem))) hs
    · rw [ite_eq_right hle]
      exact List.Pairwise.cons (fun z hz =>
        ((mem_insertInterval y z tl).mp hz).elim (· ▸ Nat.le_of_lt (Nat.lt_of_not_ge hle)) (hHd z)) (ih hTl)

theorem sortIntervals_sorted (xs : List (Nat × Nat)) :
    (sortIntervals xs).Pairwise (fun a b => a.1 ≤ b.1) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons hd tl ih => exact insertInterval_sorted hd (sortIntervals tl) ih

theorem sweepCover_ge_of_mem_sorted (ivs : List (Nat × Nat))
    (hs : ivs.Pairwise (fun a b => a.1 ≤ b.1)) (wLo wHi cur : Nat)
    (hMem : (wLo, wHi) ∈ ivs) (hLo : wLo ≤ cur) : wHi ≤ sweepCover ivs cur := by
  induction ivs generalizing cur with
  | nil => cases hMem
  | cons iv rest ih =>
    obtain ⟨hHd, hRest⟩ := List.pairwise_cons.mp hs
    unfold sweepCover
    rcases List.mem_cons.mp hMem with rfl | htl
    · rw [ite_eq_left hLo]
      exact Nat.le_trans (Nat.le_max_right _ _) (sweepCover_ge_init rest _)
    · have hivLe : iv.1 ≤ cur := Nat.le_trans (hHd (wLo, wHi) htl) hLo
      rw [ite_eq_left hivLe]
      exact ih hRest (max cur iv.2) htl (Nat.le_trans hLo (Nat.le_max_left _ _))

/-- `header[7]` (`liveL2Mask`) bitmask computation is order-independent (associative, commutative,
    idempotent under bitwise OR) and depends solely on the set of live L2 ranges at task `t`. -/
theorem l2BlockMask_foldl_or_set_invariant (rs1 rs2 : List Range)
    (hSame : ∀ r, r ∈ rs1 ↔ r ∈ rs2) :
    rs1.foldl (fun acc r => acc ||| l2BlockMask r.base r.hi) (0 : UInt32) =
    rs2.foldl (fun acc r => acc ||| l2BlockMask r.base r.hi) (0 : UInt32) := by
  have hBitFold : ∀ (rs : List Range) (init : UInt32) (b : Nat) (hb : b < 32),
      (rs.foldl (fun acc r => acc ||| l2BlockMask r.base r.hi) init).toBitVec[b] =
      (init.toBitVec[b] || rs.any (fun r => (l2BlockMask r.base r.hi).toBitVec[b])) := by
    intro rs
    induction rs with
    | nil => intro init b _; exact (Bool.or_false _).symm
    | cons r rest ih =>
      intro init b hb
      simp only [List.foldl_cons, List.any_cons]
      rw [ih (init ||| l2BlockMask r.base r.hi) b hb, UInt32.toBitVec_or, BitVec.getElem_or, Bool.or_assoc]
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getElem_eq
  intro b hb
  rw [hBitFold rs1 0 b hb, hBitFold rs2 0 b hb]
  simp only [UInt32.toBitVec_ofNat, BitVec.getElem_zero, Bool.false_or]
  cases h1 : rs1.any (fun r => (l2BlockMask r.base r.hi).toBitVec[b]) with
  | true =>
    obtain ⟨r, hr1, hbit⟩ := List.any_eq_true.mp h1
    exact (List.any_eq_true.mpr ⟨r, (hSame r).mp hr1, hbit⟩).symm
  | false =>
    exact (List.any_eq_false.mpr fun r hr2 => List.any_eq_false.mp h1 r ((hSame r).mpr hr2)).symm

/-- Number of set whole-task wait bits on a `TaskSyncInfo` (monotone progress measure in `[0, 4]`). -/
@[expose] def syncWaitMeasure (s : TaskSyncInfo) : Nat :=
  (if s.src1WaitNe5 then 1 else 0) +
  (if s.src1WaitPe22 then 1 else 0) +
  (if s.src2WaitNe5 then 1 else 0) +
  (if s.src2WaitPe22 then 1 else 0)

private theorem bool_ite_1_0_le_1 (b : Bool) : (if b = true then 1 else 0) ≤ 1 := by
  cases b
  · exact Nat.zero_le 1
  · exact Nat.le_refl 1

/-- Every `TaskSyncInfo` has at most 4 whole-task wait bits. -/
theorem syncWaitMeasure_le_4 (s : TaskSyncInfo) : syncWaitMeasure s ≤ 4 :=
  Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (bool_ite_1_0_le_1 _) (bool_ite_1_0_le_1 _)) (bool_ite_1_0_le_1 _))
    (bool_ite_1_0_le_1 _)

private theorem syncSetWait_of_flag (s s' : TaskSyncInfo) (flag : Bool)
    (hLe : flag = false → SyncWaitLe s s')
    (hInc : flag = false → syncWaitMeasure s' = syncWaitMeasure s + 1) :
    let (r, ch) := if !flag then (s', true) else (s, false)
    SyncWaitLe s r ∧ (ch = true → syncWaitMeasure r = syncWaitMeasure s + 1) ∧ (ch = false → r = s) := by
  cases flag
  · exact ⟨hLe rfl, fun _ => hInc rfl, (fun hc => by cases hc)⟩
  · exact ⟨⟨id, id, id, id, rfl, rfl, rfl⟩, (fun hc => by cases hc), fun _ => rfl⟩

/-- `syncSetSrc1Wait` (called directly by `syncStep`) is monotone in `SyncWaitLe` (preserving
    all prior `stepHB` edges), strictly increases `syncWaitMeasure` by `+1` whenever it reports
    `changed = true`, and leaves `s` unchanged when `changed = false`. -/
theorem syncSetSrc1Wait_monotone_progress (s : TaskSyncInfo) (eng : Engine) :
    let (s', ch) := syncSetSrc1Wait s eng
    SyncWaitLe s s' ∧
    (ch = true → syncWaitMeasure s' = syncWaitMeasure s + 1) ∧
    (ch = false → s' = s) := by
  cases eng with
  | ne =>
    exact syncSetWait_of_flag s _ s.src1WaitNe5 (fun _ => ⟨fun _ => rfl, id, id, id, rfl, rfl, rfl⟩) (fun h => by
      simp only [syncWaitMeasure, h, ↓reduceIte, Bool.false_eq_true, Nat.zero_add]
      rw [Nat.add_comm 1, Nat.add_right_comm _ 1, Nat.add_right_comm _ 1])
  | pe =>
    exact syncSetWait_of_flag s _ s.src1WaitPe22 (fun _ => ⟨id, fun _ => rfl, id, id, rfl, rfl, rfl⟩) (fun h => by
      simp only [syncWaitMeasure, h, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
      rw [Nat.add_right_comm _ 1, Nat.add_right_comm _ 1])

/-- `syncSetSrc2Wait` (called directly by `syncStep`) is monotone in `SyncWaitLe`, strictly
    increases `syncWaitMeasure` by `+1` whenever `changed = true`, and is identity otherwise. -/
theorem syncSetSrc2Wait_monotone_progress (s : TaskSyncInfo) (eng : Engine) :
    let (s', ch) := syncSetSrc2Wait s eng
    SyncWaitLe s s' ∧
    (ch = true → syncWaitMeasure s' = syncWaitMeasure s + 1) ∧
    (ch = false → s' = s) := by
  cases eng with
  | ne =>
    exact syncSetWait_of_flag s _ s.src2WaitNe5 (fun _ => ⟨id, id, fun _ => rfl, id, rfl, rfl, rfl⟩) (fun h => by
      simp only [syncWaitMeasure, h, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]; rw [Nat.add_right_comm _ 1])
  | pe =>
    exact syncSetWait_of_flag s _ s.src2WaitPe22 (fun _ => ⟨id, id, id, fun _ => rfl, rfl, rfl, rfl⟩) (fun h => by
      simp only [syncWaitMeasure, h, ↓reduceIte, Bool.false_eq_true, Nat.add_zero])

/-- Total whole-task wait-bit measure across an `n`-task `syncs` array is bounded by `4 * n`. -/
theorem syncs_totalWaitMeasure_le_4n (syncs : Array TaskSyncInfo) :
    syncs.toList.foldl (fun acc s => acc + syncWaitMeasure s) 0 ≤ 4 * syncs.size := by
  have hList : ∀ (l : List TaskSyncInfo) (init : Nat),
      l.foldl (fun acc s => acc + syncWaitMeasure s) init ≤ init + 4 * l.length := by
    intro l
    induction l with
    | nil => intro init; exact Nat.le_refl _
    | cons hd tl ih =>
      intro init
      simp only [List.foldl_cons, List.length_cons, Nat.mul_succ]
      exact Nat.le_trans (ih _) (by rw [← Nat.add_assoc, Nat.add_right_comm init _ 4]; exact Nat.add_le_add_right (Nat.add_le_add_left (syncWaitMeasure_le_4 hd) init) _)
  simpa only [Nat.zero_add, Array.length_toList] using hList syncs.toList 0

end Vane.Proofs.Sync
