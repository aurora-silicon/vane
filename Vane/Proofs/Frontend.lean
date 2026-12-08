module

public import Vane.Frontend.Lower
import all Vane.View
import all Vane.Frontend.SafeTensors
import all Vane.Frontend.Lower
public import Vane.IR.Passes.Decompose

public section

namespace Vane.Proofs

open Vane.Binary
open Vane.Tiling
open Vane.View
open Vane.Frontend.SafeTensors
open Vane.Frontend.Lower

-- ============================================================================
-- 21. Lean-Native SafeTensors & ONNX Frontend Soundness Invariants
-- ============================================================================

/-- Every recognized SafeTensors dtype has positive element width in `[1, 8]` bytes. -/
theorem safeTensors_dtypeBytes_pos (dtype : String) (b : Nat) (h : dtypeBytes? dtype = some b) :
    1 ≤ b ∧ b ≤ 8 := by
  unfold dtypeBytes? at h
  split at h <;> cases h <;> exact ⟨Nat.ble_eq.mp rfl, Nat.ble_eq.mp rfl⟩

/-- A validated SafeTensors span `[beginOff, endOff)` satisfies exact in-bounds slicing
    `dataBase + beginOff ≤ dataBase + endOff ≤ fileSize`. -/
theorem safeTensors_validSpan_bounds (dataBase fileSize : Nat) (s : TensorSpan)
    (h : validSpan dataBase fileSize s = true) :
    s.beginOff ≤ s.endOff ∧ dataBase + s.beginOff ≤ dataBase + s.endOff ∧ dataBase + s.endOff ≤ fileSize := by
  simp only [validSpan, decide_eq_true_eq] at h
  exact ⟨h.1, Nat.add_le_add_left h.1 dataBase, h.2⟩

/-- A validated SafeTensors span whose byte length equals `numElems * elemBytes` fits
    within `fileSize` without overflow. -/
theorem safeTensors_validSpan_byteLen (dataBase fileSize numElems elemBytes : Nat) (s : TensorSpan)
    (h : validSpan dataBase fileSize s = true)
    (hlen : s.endOff - s.beginOff = numElems * elemBytes) :
    dataBase + s.beginOff + numElems * elemBytes ≤ fileSize := by
  simp only [validSpan, decide_eq_true_eq] at h
  rw [Nat.add_assoc, ← hlen, Nat.add_sub_of_le h.1]
  exact h.2

/-- Every span in a list is individually ordered (`beginOff ≤ endOff`). -/
def allSpansOrdered : List TensorSpan → Prop
  | [] => True
  | s :: rest => s.beginOff ≤ s.endOff ∧ allSpansOrdered rest

/-- If a sorted span list passes adjacent non-overlap checking, the head span ends at or before
    every subsequent span begins. -/
theorem safeTensors_checkSorted_head_le_all (a : TensorSpan) (rest : List TensorSpan)
    (hCheck : checkSortedSpansNonOverlapping (a :: rest) = true)
    (hOrd : allSpansOrdered (a :: rest)) :
    ∀ b ∈ rest, a.endOff ≤ b.beginOff := by
  induction rest generalizing a with
  | nil => intro _ hb; cases hb
  | cons c cs ih =>
    simp only [checkSortedSpansNonOverlapping, Bool.and_eq_true, decide_eq_true_eq] at hCheck
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hmem
    · exact hCheck.1
    · exact Nat.le_trans hCheck.1 (Nat.le_trans hOrd.2.1 (ih c hCheck.2 hOrd.2 b hmem))

/-- Adjacent non-overlap checking on an ordered span list guarantees pairwise disjointness
    for every pair of distinct indices `i < j`. -/
theorem safeTensors_checkSorted_pairwise_disjoint (spans : List TensorSpan)
    (hCheck : checkSortedSpansNonOverlapping spans = true)
    (hOrd : allSpansOrdered spans)
    (i j : Nat) (hi : i < spans.length) (hj : j < spans.length) (hij : i < j) :
    spansDisjoint spans[i] spans[j] = true := by
  induction spans generalizing i j with
  | nil => cases hi
  | cons a rest ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd hij (Nat.lt_irrefl 0)
      | succ j' =>
        have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
        exact decide_eq_true
          (Or.inl (safeTensors_checkSorted_head_le_all a rest hCheck hOrd _ (List.getElem_mem hj')))
    | succ i' =>
      cases j with
      | zero => cases hij
      | succ j' =>
        have hCheckRest : checkSortedSpansNonOverlapping rest = true := by
          cases rest with
          | nil => rfl
          | cons _ _ => exact (Bool.and_eq_true _ _ |>.mp hCheck).2
        exact ih hCheckRest hOrd.2 i' j'
          (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hij)

/-- Sum of `n` equal split chunks of size `k` equals `n * k`. -/
theorem split_replicate_sum (n k : Nat) : sumSizes (List.replicate n k) = n * k := by
  induction n with
  | zero => exact (Nat.zero_mul k).symm
  | succ m ih => rw [List.replicate_succ, sumSizes, ih, Nat.succ_mul, Nat.add_comm]

/-- `sumSizes` distributes over list append. -/
theorem split_append_sum (xs ys : List Nat) : sumSizes (xs ++ ys) = sumSizes xs + sumSizes ys := by
  induction xs with
  | nil => rw [List.nil_append, sumSizes, Nat.zero_add]
  | cons x rest ih => rw [List.cons_append, sumSizes, sumSizes, ih, Nat.add_assoc]

/-- `computeDefaultSplitSizes` produces exact partition sizes summing to `dim` with every chunk `≥ 1`. -/
theorem split_defaultSizes_sound (dim n : Nat) (sizes : List Nat)
    (h : computeDefaultSplitSizes dim n = .ok sizes) :
    sizes.length = n ∧ sumSizes sizes = dim ∧ ∀ s ∈ sizes, 1 ≤ s := by
  unfold computeDefaultSplitSizes at h
  split at h
  · cases h
  · rename_i hn0
    have hnNe : n ≠ 0 := by simpa using hn0
    have hnPos : 0 < n := Nat.pos_of_ne_zero hnNe
    split at h
    · cases h
    · rename_i hlt
      have hle : n ≤ dim := Nat.le_of_not_lt hlt
      split at h
      · rename_i hmod
        cases h
        refine ⟨List.length_replicate, ?_, fun s hs => ?_⟩
        · rw [split_replicate_sum, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod))]
        · rw [(List.mem_replicate.mp hs).2]; exact Nat.div_pos hle hnPos
      · dsimp only at h
        split at h
        · rename_i hpre
          cases h
          have hchunkPos : 1 ≤ ceilDiv dim n := by
            unfold ceilDiv; rw [beq_false_of_ne hnNe]; simp only [Bool.false_eq_true, ↓reduceIte]
            exact Nat.div_pos (Nat.le_trans hle (Nat.le_sub_of_add_le (Nat.add_le_add_left hnPos dim))) hnPos
          refine ⟨by rw [List.length_append, List.length_replicate, List.length_singleton, Nat.sub_add_cancel hnPos], ?_, ?_⟩
          · rw [split_append_sum, split_replicate_sum, sumSizes, sumSizes, Nat.add_zero, Nat.mul_comm (n - 1)]
            exact Nat.add_sub_of_le (Nat.le_of_lt hpre)
          · intro s hs
            rcases List.mem_append.mp hs with h1 | h2
            · rw [(List.mem_replicate.mp h1).2]; exact hchunkPos
            · rw [List.mem_singleton.mp h2]; exact Nat.sub_pos_of_lt hpre
        · cases h

/-- `sliceIntervalsAux` preserves list length. -/
theorem split_intervals_length (acc : Nat) (sizes : List Nat) :
    (sliceIntervalsAux acc sizes).length = sizes.length := by
  induction sizes generalizing acc with
  | nil => rfl
  | cons sz rest ih => simp [sliceIntervalsAux, ih]

/-- Every interval `(lo, hi)` emitted by `sliceIntervalsAux acc sizes` for positive sizes
    lies strictly within `[acc, acc + sumSizes sizes]` with `lo < hi`. -/
theorem split_intervals_bounds (acc : Nat) (sizes : List Nat) (hPos : ∀ s ∈ sizes, 1 ≤ s) :
    ∀ p ∈ sliceIntervalsAux acc sizes, acc ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ acc + sumSizes sizes := by
  induction sizes generalizing acc with
  | nil => intro _ hp; cases hp
  | cons sz rest ih =>
    have hsz : 1 ≤ sz := hPos sz List.mem_cons_self
    have hrest : ∀ s ∈ rest, 1 ≤ s := fun s hs => hPos s (List.mem_cons_of_mem sz hs)
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact ⟨Nat.le_refl _, Nat.lt_add_of_pos_right hsz, Nat.add_assoc acc sz _ ▸ Nat.le_add_right _ _⟩
    · have hb := ih (acc + sz) hrest p hmem
      exact ⟨Nat.le_trans (Nat.le_add_right acc sz) hb.1, hb.2.1, Nat.add_assoc acc sz _ ▸ hb.2.2⟩

private theorem sliceIntervalsAux_ge_acc (a : Nat) (ls : List Nat) (p : Nat × Nat)
    (hp : p ∈ sliceIntervalsAux a ls) : a ≤ p.1 := by
  induction ls generalizing a with
  | nil => cases hp
  | cons s rs ih =>
    rcases List.mem_cons.mp hp with rfl | hm
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_add_right a s) (ih (a + s) hm)

/-- Adjacent slice intervals emitted for ONNX `Split` are exactly contiguous (`hi_i = lo_{i+1}`). -/
theorem split_intervals_contiguous (acc : Nat) (sizes : List Nat) (i : Nat) (hi : i + 1 < sizes.length) :
    ((sliceIntervalsAux acc sizes)[i]'(by rw [split_intervals_length]; omega)).2 =
    ((sliceIntervalsAux acc sizes)[i + 1]'(by rw [split_intervals_length]; omega)).1 := by
  induction sizes generalizing acc i with
  | nil => cases hi
  | cons sz rest ih =>
    cases i with
    | zero =>
      cases rest with
      | nil => cases Nat.lt_of_succ_lt_succ hi
      | cons _ _ => rfl
    | succ i' => exact ih (acc + sz) i' (Nat.lt_of_succ_lt_succ hi)

/-- Any two distinct intervals `i < j` emitted by `sliceIntervalsAux` are non-overlapping (`hi_i ≤ lo_j`). -/
theorem split_intervals_disjoint (acc : Nat) (sizes : List Nat)
    (i j : Nat) (hi : i < sizes.length) (hj : j < sizes.length) (hij : i < j) :
    ((sliceIntervalsAux acc sizes)[i]'(by rw [split_intervals_length]; omega)).2 ≤
    ((sliceIntervalsAux acc sizes)[j]'(by rw [split_intervals_length]; omega)).1 := by
  induction sizes generalizing acc i j with
  | nil => cases hi
  | cons sz rest ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd hij (Nat.lt_irrefl 0)
      | succ j' =>
        have hj' : j' < (sliceIntervalsAux (acc + sz) rest).length :=
          (split_intervals_length _ _).symm ▸ Nat.lt_of_succ_lt_succ hj
        exact sliceIntervalsAux_ge_acc (acc + sz) rest _ (List.getElem_mem hj')
    | succ i' =>
      cases j with
      | zero => cases hij
      | succ j' =>
        exact ih (acc + sz) i' j'
          (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hij)

/-- W-axis split offset alignment: `start % 32 = 0` implies fp16 byte offset `2 * start` is 64-byte aligned. -/
theorem split_w_aligned_offset (start : Nat) (h : start % 32 = 0) : (2 * start) % 64 = 0 := by
  rw [← Nat.div_add_mod start 32, h, Nat.add_zero, ← Nat.mul_assoc]
  exact Nat.mul_mod_right 64 _

/-- Every supported `PowKind` round-trips through `powKindToF64Bits` and `classifyPowBits`. -/
theorem pow_classify_roundTrip (k : PowKind) :
    classifyPowBits (powKindToF64Bits k) = some k := by
  cases k <;> rfl

/-- `powKindToF64Bits` is injective across all 5 supported `PowKind` variants. -/
theorem pow_bits_injective (k1 k2 : PowKind)
    (h : powKindToF64Bits k1 = powKindToF64Bits k2) : k1 = k2 := by
  cases k1 <;> cases k2 <;> first | rfl | cases h

/-- `classifyPowBits` accepts a bit pattern iff it equals `powKindToF64Bits k`. -/
theorem pow_classify_complete (b : UInt64) (k : PowKind)
    (h : classifyPowBits b = some k) : b = powKindToF64Bits k := by
  unfold classifyPowBits at h
  split at h
  · cases h; exact beq_iff_eq.mp ‹_›
  · split at h
    · cases h; exact beq_iff_eq.mp ‹_›
    · split at h
      · cases h; exact beq_iff_eq.mp ‹_›
      · split at h
        · cases h; exact beq_iff_eq.mp ‹_›
        · split at h
          · cases h; exact beq_iff_eq.mp ‹_›
          · cases h

/-- `classifyGeluApprox` accepts `""` and `"none"` as exact erf GELU. -/
theorem geluApprox_exact_iff (s : String) :
    classifyGeluApprox s = .ok .exact ↔ s = "" ∨ s = "none" := by
  unfold classifyGeluApprox
  split
  · exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
  · exact ⟨fun _ => Or.inr rfl, fun _ => rfl⟩
  · exact ⟨fun h => (by cases h), fun h => by rcases h with h | h <;> simp at h⟩
  · rename_i h1 h2 _
    exact ⟨fun h => (by cases h), fun h => by rcases h with h | h; exact absurd h h1; exact absurd h h2⟩

/-- `classifyGeluApprox` explicitly rejects `"tanh"` instead of silently approximating. -/
theorem geluApprox_tanh_rejected :
    (classifyGeluApprox "tanh").isOk = false := rfl

/-- `classifyGeluApprox` rejects every value outside `{"", "none"}`. -/
theorem geluApprox_invalid_rejected (s : String) (h1 : s ≠ "") (h2 : s ≠ "none") :
    (classifyGeluApprox s).isOk = false := by
  unfold classifyGeluApprox
  split
  · exact absurd rfl h1
  · exact absurd rfl h2
  · rfl
  · rfl

/-- `isValidLayerNormParamShape` rejects any parameter tensor whose rank exceeds the input rank. -/
theorem layerNorm_paramShape_rejects_excess_rank (dims : Array Nat) (normAxis normDim inRank : Nat)
    (h : dims.size > inRank) :
    isValidLayerNormParamShape dims normAxis normDim inRank = false := by
  unfold isValidLayerNormParamShape
  simp [h]

/-- `isValidLayerNormParamShape` accepts `[C]`, `[C, 1, 1]`, and `[1, C, 1, 1]` for 4D `axis=1`. -/
theorem layerNorm_paramShape_axis1_exact (c : Nat) :
    isValidLayerNormParamShape #[c] 1 c 4 = true ∧
    isValidLayerNormParamShape #[c, 1, 1] 1 c 4 = true ∧
    isValidLayerNormParamShape #[1, c, 1, 1] 1 c 4 = true := by
  simp [isValidLayerNormParamShape]

/-- `isValidLayerNormParamShape` accepts `[W]` and `[1, 1, 1, W]` for 4D `axis=3`. -/
theorem layerNorm_paramShape_axis3_exact (w : Nat) :
    isValidLayerNormParamShape #[w] 3 w 4 = true ∧
    isValidLayerNormParamShape #[1, 1, 1, w] 3 w 4 = true := by
  simp [isValidLayerNormParamShape]

end Vane.Proofs
