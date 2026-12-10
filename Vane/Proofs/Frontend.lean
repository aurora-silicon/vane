module

public import Vane.View
import all Vane.View

public section

namespace Vane.Proofs

open Vane.View

-- ============================================================================
-- Split Interval Soundness Invariants
-- ============================================================================

/-- `sliceIntervalsAux` preserves list length. -/
theorem split_intervals_length (acc : Nat) (sizes : List Nat) :
    (sliceIntervalsAux acc sizes).length = sizes.length := by
  induction sizes generalizing acc with
  | nil => rfl
  | cons sz rest ih => exact congrArg Nat.succ (ih (acc + sz))

private theorem sliceIntervalsAux_ge_acc (a : Nat) (ls : List Nat) (p : Nat × Nat)
    (hp : p ∈ sliceIntervalsAux a ls) : a ≤ p.1 := by
  induction ls generalizing a with
  | nil => cases hp
  | cons s _ ih =>
    rcases List.mem_cons.mp hp with rfl | hm
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_add_right a s) (ih (a + s) hm)

/-- Adjacent slice intervals emitted for `Split` are exactly contiguous (`hi_i = lo_{i+1}`). -/
theorem split_intervals_contiguous (acc : Nat) (sizes : List Nat) (i : Nat) (hi : i + 1 < sizes.length) :
    ((sliceIntervalsAux acc sizes)[i]'(by rw [split_intervals_length]; exact Nat.lt_of_succ_lt hi)).2 =
    ((sliceIntervalsAux acc sizes)[i + 1]'(by rw [split_intervals_length]; exact hi)).1 := by
  induction sizes generalizing acc i with
  | nil => cases hi
  | cons sz rest ih =>
    rcases i with _ | i'
    · cases rest with | nil => cases Nat.lt_of_succ_lt_succ hi | cons _ _ => rfl
    · exact ih (acc + sz) i' (Nat.lt_of_succ_lt_succ hi)

/-- Any two distinct intervals `i < j` emitted by `sliceIntervalsAux` are non-overlapping (`hi_i ≤ lo_j`). -/
theorem split_intervals_disjoint (acc : Nat) (sizes : List Nat)
    (i j : Nat) (hi : i < sizes.length) (hj : j < sizes.length) (hij : i < j) :
    ((sliceIntervalsAux acc sizes)[i]'(by rw [split_intervals_length]; exact hi)).2 ≤
    ((sliceIntervalsAux acc sizes)[j]'(by rw [split_intervals_length]; exact hj)).1 := by
  induction sizes generalizing acc i j with
  | nil => cases hi
  | cons sz rest ih =>
    rcases i with _ | i' <;> rcases j with _ | j'
    · exact absurd hij (Nat.lt_irrefl 0)
    · exact sliceIntervalsAux_ge_acc (acc + sz) rest _
        (List.getElem_mem ((split_intervals_length _ _).symm ▸ Nat.lt_of_succ_lt_succ hj))
    · cases hij
    · exact ih (acc + sz) i' j'
        (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hij)

/-- W-axis split offset alignment: `start % 32 = 0` implies fp16 byte offset `2 * start` is 64-byte aligned. -/
theorem split_w_aligned_offset (start : Nat) (h : start % 32 = 0) : (2 * start) % 64 = 0 := by
  rw [← Nat.div_add_mod start 32, h, Nat.add_zero, ← Nat.mul_assoc]
  exact Nat.mul_mod_right 64 _

end Vane.Proofs
