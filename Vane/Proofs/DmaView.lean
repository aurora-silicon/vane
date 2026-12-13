module

public import Vane.View
import all Vane.View
import all Vane.Verify
import Vane.Proofs.WordLayout

public section

namespace Vane.Proofs

open Vane.Binary
open Vane.Register
open Vane.View
open Vane.Verify

-- ============================================================================
-- 13. Milestone 5C view layouts, groupCode bounds, prefix partitions & S5 coverage
-- ============================================================================

theorem neViewCommonLayout_valid : (validateWordLayout neViewCommonLayout).isOk = true := rfl

theorem neViewCommon_roundTrip
    (kind shPref shMin shMax f transposeOut transposeWideGroup : UInt32)
    (hk : kind < 256) (hsp : shPref < 8) (hsm : shMin < 8) (hsx : shMax < 8)
    (hf : f < 8) (ht : transposeOut < 2) (hwg : transposeWideGroup < 2) :
    ∃ w, encodeWord neViewCommonLayout #[
        ("kind", kind), ("shPref", shPref), ("shMin", shMin), ("shMax", shMax),
        ("F", f), ("transposeOut", transposeOut), ("transposeWideGroup", transposeWideGroup)
      ] = .ok w ∧
      decodeFieldChecked neViewCommonLayout w "kind" = .ok kind ∧
      decodeFieldChecked neViewCommonLayout w "shPref" = .ok shPref ∧
      decodeFieldChecked neViewCommonLayout w "shMin" = .ok shMin ∧
      decodeFieldChecked neViewCommonLayout w "shMax" = .ok shMax ∧
      decodeFieldChecked neViewCommonLayout w "F" = .ok f ∧
      decodeFieldChecked neViewCommonLayout w "transposeOut" = .ok transposeOut ∧
      decodeFieldChecked neViewCommonLayout w "transposeWideGroup" = .ok transposeWideGroup :=
  encodeWord_roundTrip_of_bounds neViewCommonLayout _ neViewCommonLayout_valid rfl
    ⟨u32_toNat_lt hk, u32_toNat_lt hsp, u32_toNat_lt hsm, u32_toNat_lt hsx,
     u32_toNat_lt hf, u32_toNat_lt ht, u32_toNat_lt hwg⟩

private theorem groupCode_cases (c : Nat) {P : Nat → Nat → Prop}
    (h1 : c ≤ 16 → P 1 0) (h2 : c ≤ 32 → P 2 1) (h3 : c ≤ 64 → P 4 2) (h4 : P 8 3) :
    P (groupCode c) (groupCodeLog2 c) := by
  unfold groupCode groupCodeLog2
  by_cases c1 : c ≤ 16
  · rw [ite_eq_left c1, ite_eq_left c1]; exact h1 c1
  · rw [ite_eq_right c1, ite_eq_right c1]
    by_cases c2 : c ≤ 32
    · rw [ite_eq_left c2, ite_eq_left c2]; exact h2 c2
    · rw [ite_eq_right c2, ite_eq_right c2]
      by_cases c3 : c ≤ 64
      · rw [ite_eq_left c3, ite_eq_left c3]; exact h3 c3
      · rw [ite_eq_right c3, ite_eq_right c3]; exact h4

/-- `groupCode c` is always at least `1`. -/
theorem groupCode_pos (c : Nat) : 1 ≤ groupCode c :=
  groupCode_cases (P := fun g _ => 1 ≤ g) c (fun _ => Nat.le_refl 1) (fun _ => Nat.le_of_ble_eq_true rfl)
    (fun _ => Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)

/-- `groupCode c` is always at most `8`. -/
theorem groupCode_le_eight (c : Nat) : groupCode c ≤ 8 :=
  groupCode_cases (P := fun g _ => g ≤ 8) c (fun _ => Nat.le_of_ble_eq_true rfl)
    (fun _ => Nat.le_of_ble_eq_true rfl) (fun _ => Nat.le_of_ble_eq_true rfl) (Nat.le_refl 8)

/-- `groupCodeLog2 c` always fits in the 2-bit range `0..3`. -/
theorem groupCodeLog2_le_three (c : Nat) : groupCodeLog2 c ≤ 3 :=
  groupCode_cases (P := fun _ l => l ≤ 3) c (fun _ => Nat.zero_le 3)
    (fun _ => Nat.le_of_ble_eq_true rfl) (fun _ => Nat.le_of_ble_eq_true rfl) (Nat.le_refl 3)

/-- `groupCode c` is the exact power of two `1 <<< groupCodeLog2 c`. -/
theorem groupCode_eq_pow (c : Nat) : groupCode c = 1 <<< groupCodeLog2 c :=
  groupCode_cases (P := fun g l => g = 1 <<< l) c (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl

/-- Single-task T-mode channel-group coverage bound: for all `c ≤ 128`,
    `F = 4` with `ocg = groupCodeLog2 c` covers all `c` channels (`c ≤ 2 ^ (4 + groupCodeLog2 c)`). -/
theorem tmode_channel_coverage_le_128 (c : Nat) (hc : c ≤ 128) :
    c ≤ 2 ^ (4 + groupCodeLog2 c) :=
  groupCode_cases (P := fun _ l => c ≤ 2 ^ (4 + l)) c (fun h => h) (fun h => h) (fun h => h) hc

/-- `prefixStartsAux` preserves list length. -/
theorem prefixStartsAux_length (acc : Nat) (sizes : List Nat) :
    (prefixStartsAux acc sizes).length = sizes.length := by
  induction sizes generalizing acc with
  | nil => rfl
  | cons sz _ ih => exact congrArg Nat.succ (ih (acc + sz))

/-- `prefixStarts` preserves list length. -/
theorem prefixStarts_length (sizes : List Nat) :
    (prefixStarts sizes).length = sizes.length :=
  prefixStartsAux_length 0 sizes

/-- Every interval `(a, b)` in `sliceIntervalsAux acc sizes` lies within `[acc, acc + sumSizes sizes]`. -/
theorem sliceIntervalsAux_bounds (acc : Nat) (sizes : List Nat) :
    ∀ iv ∈ sliceIntervalsAux acc sizes, acc ≤ iv.1 ∧ iv.1 ≤ iv.2 ∧ iv.2 ≤ acc + sumSizes sizes := by
  induction sizes generalizing acc with
  | nil => exact fun _ hiv => False.elim (List.not_mem_nil hiv)
  | cons sz rest ih =>
    intro iv hiv
    rcases List.mem_cons.mp hiv with rfl | hmem
    · exact ⟨Nat.le_refl acc, Nat.le_add_right acc sz,
        Nat.add_assoc acc sz (sumSizes rest) ▸ Nat.le_add_right (acc + sz) _⟩
    · obtain ⟨h1, h2, h3⟩ := ih (acc + sz) iv hmem
      exact ⟨Nat.le_trans (Nat.le_add_right acc sz) h1, h2,
        Nat.add_assoc acc sz (sumSizes rest) ▸ h3⟩

/-- Every interval `(a, b)` in `sliceIntervals sizes` lies within `[0, sumSizes sizes]`. -/
theorem sliceIntervals_bounds (sizes : List Nat) :
    ∀ iv ∈ sliceIntervals sizes, iv.1 ≤ iv.2 ∧ iv.2 ≤ sumSizes sizes := fun iv hiv => by
  obtain ⟨_, h2, h3⟩ := sliceIntervalsAux_bounds 0 sizes iv hiv
  exact ⟨h2, Nat.zero_add (sumSizes sizes) ▸ h3⟩

/-- Intervals generated by `sliceIntervalsAux` are pairwise strictly non-overlapping (`a.2 ≤ b.1`). -/
theorem sliceIntervalsAux_pairwise_disjoint (acc : Nat) (sizes : List Nat) :
    (sliceIntervalsAux acc sizes).Pairwise (fun a b => a.2 ≤ b.1) := by
  induction sizes generalizing acc with
  | nil => exact List.Pairwise.nil
  | cons sz rest ih =>
    exact List.Pairwise.cons
      (fun iv hiv => (sliceIntervalsAux_bounds (acc + sz) rest iv hiv).1)
      (ih (acc + sz))

/-- Intervals generated by `sliceIntervals` are pairwise non-overlapping (`a.2 ≤ b.1`). -/
theorem sliceIntervals_pairwise_disjoint (sizes : List Nat) :
    (sliceIntervals sizes).Pairwise (fun a b => a.2 ≤ b.1) :=
  sliceIntervalsAux_pairwise_disjoint 0 sizes

private theorem insertInterval_head_of_le (a : Nat × Nat) (xs : List (Nat × Nat))
    (hle : ∀ b ∈ xs, a.1 ≤ b.1) :
    insertInterval a xs = a :: xs := by
  cases xs with
  | nil => rfl
  | cons hd tl =>
    unfold insertInterval
    simp only [hle hd List.mem_cons_self, ↓reduceIte]

private theorem sortIntervals_sliceIntervalsAux (acc : Nat) (sizes : List Nat) :
    sortIntervals (sliceIntervalsAux acc sizes) = sliceIntervalsAux acc sizes := by
  induction sizes generalizing acc with
  | nil => rfl
  | cons sz rest ih =>
    simp only [sliceIntervalsAux, sortIntervals]
    rw [ih (acc + sz)]
    exact insertInterval_head_of_le _ _ fun iv hiv =>
      Nat.le_trans (Nat.le_add_right acc sz) (sliceIntervalsAux_bounds (acc + sz) rest iv hiv).1

private theorem sweepCover_sliceIntervalsAux (acc : Nat) (sizes : List Nat) :
    sweepCover (sliceIntervalsAux acc sizes) acc = acc + sumSizes sizes := by
  induction sizes generalizing acc with
  | nil => exact (Nat.add_zero acc).symm
  | cons sz rest ih =>
    simp only [sliceIntervalsAux, sweepCover, sumSizes, Nat.le_refl, ↓reduceIte]
    rw [Nat.max_eq_right (Nat.le_add_right acc sz), ih (acc + sz), Nat.add_assoc]

/-- Contiguous `sliceIntervals sizes` completely cover `[0, sumSizes sizes)` under `Vane.Verify.intervalsCover`. -/
theorem sliceIntervals_cover (sizes : List Nat) :
    intervalsCover (sliceIntervals sizes) 0 (sumSizes sizes) = true := by
  unfold intervalsCover sliceIntervals
  by_cases h0 : sumSizes sizes ≤ 0
  · rw [ite_eq_left h0]
  · rw [ite_eq_right h0, sortIntervals_sliceIntervalsAux 0 sizes, sweepCover_sliceIntervalsAux 0 sizes,
      Nat.zero_add]
    exact decide_eq_true (Nat.le_refl _)

/-- Membership characterization for `Vane.Verify.insertInterval`. -/
theorem mem_insertInterval (iv x : Nat × Nat) (xs : List (Nat × Nat)) :
    x ∈ insertInterval iv xs ↔ x = iv ∨ x ∈ xs := by
  induction xs with
  | nil => simp only [insertInterval, List.mem_singleton, List.not_mem_nil, or_false]
  | cons hd tl ih =>
    unfold insertInterval
    by_cases hle : iv.1 ≤ hd.1
    · rw [ite_eq_left hle]; exact List.mem_cons
    · rw [ite_eq_right hle, List.mem_cons, ih, List.mem_cons]; exact or_left_comm

/-- Membership preservation for `Vane.Verify.sortIntervals`. -/
theorem mem_sortIntervals (x : Nat × Nat) (xs : List (Nat × Nat)) :
    x ∈ sortIntervals xs ↔ x ∈ xs := by
  induction xs with
  | nil => exact Iff.rfl
  | cons hd tl ih =>
    simp only [sortIntervals, mem_insertInterval, ih, List.mem_cons]

/-- Soundness of `Vane.Verify.sweepCover`: every byte offset `x ∈ [cur, sweepCover ivs cur)` is
    covered by at least one interval in `ivs`. -/
theorem sweepCover_sound (ivs : List (Nat × Nat)) (cur x : Nat)
    (hcur : cur ≤ x) (hlt : x < sweepCover ivs cur) :
    ∃ iv ∈ ivs, iv.1 ≤ x ∧ x < iv.2 := by
  induction ivs generalizing cur with
  | nil => exact absurd hlt (Nat.not_lt_of_ge hcur)
  | cons iv rest ih =>
    rcases iv with ⟨a, b⟩
    simp only [sweepCover] at hlt
    by_cases hac : a ≤ cur
    · rw [ite_eq_left hac] at hlt
      by_cases hxb : x < b
      · exact ⟨(a, b), List.mem_cons_self, Nat.le_trans hac hcur, hxb⟩
      · obtain ⟨w, hwMem, hwLo, hwHi⟩ :=
          ih (max cur b) (Nat.max_le.mpr ⟨hcur, Nat.le_of_not_lt hxb⟩) hlt
        exact ⟨w, List.mem_cons_of_mem _ hwMem, hwLo, hwHi⟩
    · rw [ite_eq_right hac] at hlt
      exact absurd hlt (Nat.not_lt_of_ge hcur)

/-- Soundness of `Vane.Verify.intervalsCover`: if `intervalsCover ivs lo hi = true`, then every
    byte offset `x ∈ [lo, hi)` is written by at least one interval `(a, b) ∈ ivs`. -/
theorem intervalsCover_sound (ivs : List (Nat × Nat)) (lo hi x : Nat)
    (hcov : intervalsCover ivs lo hi = true) (hlo : lo ≤ x) (hhi : x < hi) :
    ∃ iv ∈ ivs, iv.1 ≤ x ∧ x < iv.2 := by
  unfold intervalsCover at hcov
  rw [ite_eq_right (Nat.not_le_of_gt (Nat.lt_of_le_of_lt hlo hhi))] at hcov
  obtain ⟨iv, hivMem, hivLo, hivHi⟩ :=
    sweepCover_sound (sortIntervals ivs) lo x hlo (Nat.lt_of_lt_of_le hhi (of_decide_eq_true hcov))
  exact ⟨iv, (mem_sortIntervals iv ivs).mp hivMem, hivLo, hivHi⟩

/-- Every element index `x < sumSizes sizes` belongs to a slice interval in `sliceIntervals sizes`. -/
theorem sliceIntervals_cover_point (sizes : List Nat) (x : Nat) (hx : x < sumSizes sizes) :
    ∃ iv ∈ sliceIntervals sizes, iv.1 ≤ x ∧ x < iv.2 :=
  intervalsCover_sound (sliceIntervals sizes) 0 (sumSizes sizes) x
    (sliceIntervals_cover sizes) (Nat.zero_le x) hx

/-- Soundness of periodic multi-writer coverage (`Vane.Verify.periodicGroupCovered`):
    if `periodicGroupCovered outerBase outerCount outerStride innerIvs = some (lo, hi)`,
    then every byte offset `x ∈ [lo, hi)` falls inside `[outerBase + j * outerStride + iv.1,
    outerBase + j * outerStride + iv.2)` for some outer repetition `j < outerCount` and
    some inner slice `iv ∈ innerIvs`. -/
theorem periodicGroupCovered_sound
    (outerBase outerCount outerStride : Nat) (innerIvs : List (Nat × Nat))
    (lo hi x : Nat)
    (h : periodicGroupCovered outerBase outerCount outerStride innerIvs = some (lo, hi))
    (hlo : lo ≤ x) (hhi : x < hi) :
    ∃ j < outerCount, ∃ iv ∈ innerIvs,
      outerBase + j * outerStride + iv.1 ≤ x ∧
      x < outerBase + j * outerStride + iv.2 := by
  unfold periodicGroupCovered at h
  cases hcond : (decide (outerCount > 0) && decide (outerStride > 0) && intervalsCover innerIvs 0 outerStride) with
  | false => rw [hcond, ite_eq_right Bool.false_ne_true] at h; cases h
  | true =>
    rw [hcond, ite_eq_left rfl] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨⟨_, hStridePos⟩, hcov⟩ := hcond
    let d := x - outerBase
    have hdLt : d < outerCount * outerStride :=
      Nat.sub_lt_left_of_lt_add hlo (Nat.add_comm _ _ ▸ hhi)
    have hjLt : d / outerStride < outerCount :=
      Nat.div_lt_of_lt_mul (Nat.mul_comm outerCount outerStride ▸ hdLt)
    have hrLt : d % outerStride < outerStride := Nat.mod_lt d hStridePos
    have hdecomp : outerBase + (d / outerStride) * outerStride + d % outerStride = x := by
      rw [Nat.add_assoc, Nat.mul_comm, Nat.div_add_mod, Nat.add_sub_of_le hlo]
    obtain ⟨iv, hivMem, hivLo, hivHi⟩ :=
      intervalsCover_sound innerIvs 0 outerStride (d % outerStride) hcov (Nat.zero_le _) hrLt
    exact ⟨d / outerStride, hjLt, iv, hivMem,
      hdecomp ▸ Nat.add_le_add_left hivLo _,
      hdecomp ▸ Nat.add_lt_add_left hivHi _⟩

end Vane.Proofs
