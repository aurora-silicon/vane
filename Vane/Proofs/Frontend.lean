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
  by_cases h1 : dtype = "BOOL"; · subst h1; cases h; exact ⟨Nat.le_refl 1, Nat.le_of_ble_eq_true rfl⟩
  by_cases h2 : dtype = "U8"; · subst h2; cases h; exact ⟨Nat.le_refl 1, Nat.le_of_ble_eq_true rfl⟩
  by_cases h3 : dtype = "I8"; · subst h3; cases h; exact ⟨Nat.le_refl 1, Nat.le_of_ble_eq_true rfl⟩
  by_cases h4 : dtype = "F8_E5M2"; · subst h4; cases h; exact ⟨Nat.le_refl 1, Nat.le_of_ble_eq_true rfl⟩
  by_cases h5 : dtype = "F8_E4M3"; · subst h5; cases h; exact ⟨Nat.le_refl 1, Nat.le_of_ble_eq_true rfl⟩
  by_cases h6 : dtype = "F16"; · subst h6; cases h; exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
  by_cases h7 : dtype = "BF16"; · subst h7; cases h; exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
  by_cases h8 : dtype = "I16"; · subst h8; cases h; exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
  by_cases h9 : dtype = "U16"; · subst h9; cases h; exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
  by_cases h10 : dtype = "F32"; · subst h10; cases h; exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
  by_cases h11 : dtype = "I32"; · subst h11; cases h; exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
  by_cases h12 : dtype = "U32"; · subst h12; cases h; exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
  by_cases h13 : dtype = "F64"; · subst h13; cases h; exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_refl 8⟩
  by_cases h14 : dtype = "I64"; · subst h14; cases h; exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_refl 8⟩
  by_cases h15 : dtype = "U64"; · subst h15; cases h; exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_refl 8⟩
  simp only [dtypeBytes?] at h; cases h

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
    rcases i with _ | i' <;> rcases j with _ | j'
    · exact absurd hij (Nat.lt_irrefl 0)
    · exact decide_eq_true (Or.inl
        (safeTensors_checkSorted_head_le_all a rest hCheck hOrd _ (List.getElem_mem (Nat.lt_of_succ_lt_succ hj))))
    · cases hij
    · have hCheckRest : checkSortedSpansNonOverlapping rest = true := by
        cases rest with | nil => rfl | cons _ _ => exact (Bool.and_eq_true _ _ |>.mp hCheck).2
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

private theorem except_ite_err {α : Type} {c : Prop} [Decidable c] {e : String} {k : Except String α} {v : α}
    (h : (if c then Except.error e else k) = .ok v) : ¬ c ∧ k = .ok v := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h; exact ⟨hc, h⟩

/-- `computeDefaultSplitSizes` produces exact partition sizes summing to `dim` with every chunk `≥ 1`. -/
theorem split_defaultSizes_sound (dim n : Nat) (sizes : List Nat)
    (h : computeDefaultSplitSizes dim n = .ok sizes) :
    sizes.length = n ∧ sumSizes sizes = dim ∧ ∀ s ∈ sizes, 1 ≤ s := by
  unfold computeDefaultSplitSizes at h
  obtain ⟨hn0, h⟩ := except_ite_err h
  obtain ⟨hlt, h⟩ := except_ite_err h
  have hn0f : (n == 0) = false := Bool.eq_false_iff.mpr hn0
  have hnPos : 0 < n := Nat.pos_of_ne_zero (beq_eq_false_iff_ne.mp hn0f)
  have hle : n ≤ dim := Nat.le_of_not_lt hlt
  cases hmod : (dim % n == 0) with
  | true =>
    rw [hmod, ite_eq_left rfl] at h; cases h
    exact ⟨List.length_replicate,
      by rw [split_replicate_sum, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod))],
      fun _ hs => (List.mem_replicate.mp hs).2 ▸ Nat.div_pos hle hnPos⟩
  | false =>
    rw [hmod, ite_eq_right Bool.false_ne_true] at h
    dsimp only at h
    by_cases hpre : ceilDiv dim n * (n - 1) < dim
    · rw [ite_eq_left hpre] at h; cases h
      have hchunkPos : 1 ≤ ceilDiv dim n := by
        unfold ceilDiv; rw [hn0f, ite_eq_right Bool.false_ne_true]
        exact Nat.div_pos (Nat.le_trans hle (Nat.le_sub_of_add_le (Nat.add_le_add_left hnPos dim))) hnPos
      refine ⟨by rw [List.length_append, List.length_replicate, List.length_singleton, Nat.sub_add_cancel hnPos],
        by rw [split_append_sum, split_replicate_sum, sumSizes, sumSizes, Nat.add_zero, Nat.mul_comm (n - 1)]
           exact Nat.add_sub_of_le (Nat.le_of_lt hpre), fun s hs => ?_⟩
      rcases List.mem_append.mp hs with h1 | h2
      · exact (List.mem_replicate.mp h1).2 ▸ hchunkPos
      · exact (List.mem_singleton.mp h2) ▸ Nat.sub_pos_of_lt hpre
    · rw [ite_eq_right hpre] at h; cases h

/-- `sliceIntervalsAux` preserves list length. -/
theorem split_intervals_length (acc : Nat) (sizes : List Nat) :
    (sliceIntervalsAux acc sizes).length = sizes.length := by
  induction sizes generalizing acc with
  | nil => rfl
  | cons sz rest ih => exact congrArg Nat.succ (ih (acc + sz))

/-- Every interval `(lo, hi)` emitted by `sliceIntervalsAux acc sizes` for positive sizes
    lies strictly within `[acc, acc + sumSizes sizes]` with `lo < hi`. -/
theorem split_intervals_bounds (acc : Nat) (sizes : List Nat) (hPos : ∀ s ∈ sizes, 1 ≤ s) :
    ∀ p ∈ sliceIntervalsAux acc sizes, acc ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ acc + sumSizes sizes := by
  induction sizes generalizing acc with
  | nil => intro _ hp; cases hp
  | cons sz rest ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (hPos sz List.mem_cons_self), Nat.add_assoc acc sz _ ▸ Nat.le_add_right _ _⟩
    · have hb := ih (acc + sz) (fun s hs => hPos s (List.mem_cons_of_mem sz hs)) p hmem
      exact ⟨Nat.le_trans (Nat.le_add_right acc sz) hb.1, hb.2.1, Nat.add_assoc acc sz _ ▸ hb.2.2⟩

private theorem sliceIntervalsAux_ge_acc (a : Nat) (ls : List Nat) (p : Nat × Nat)
    (hp : p ∈ sliceIntervalsAux a ls) : a ≤ p.1 := by
  induction ls generalizing a with
  | nil => cases hp
  | cons s _ ih =>
    rcases List.mem_cons.mp hp with rfl | hm
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_add_right a s) (ih (a + s) hm)

/-- Adjacent slice intervals emitted for ONNX `Split` are exactly contiguous (`hi_i = lo_{i+1}`). -/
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

/-- Every supported `PowKind` round-trips through `powKindToF64Bits` and `classifyPowBits`. -/
theorem pow_classify_roundTrip (k : PowKind) :
    classifyPowBits (powKindToF64Bits k) = some k := by
  cases k <;> rfl

/-- `powKindToF64Bits` is injective across all 5 supported `PowKind` variants. -/
theorem pow_bits_injective (k1 k2 : PowKind)
    (h : powKindToF64Bits k1 = powKindToF64Bits k2) : k1 = k2 :=
  Option.some.inj ((pow_classify_roundTrip k1).symm.trans (h ▸ pow_classify_roundTrip k2))

private theorem pow_ite_step {b c : UInt64} {k0 k : PowKind} {rest : Option PowKind}
    (h0 : c = powKindToF64Bits k0) (h : (if (b == c) = true then some k0 else rest) = some k)
    (hrest : rest = some k → b = powKindToF64Bits k) : b = powKindToF64Bits k := by
  cases hbc : (b == c) with
  | true => rw [hbc, ite_eq_left rfl] at h; exact (Option.some.inj h) ▸ (beq_iff_eq.mp hbc).trans h0
  | false => rw [hbc, ite_eq_right Bool.false_ne_true] at h; exact hrest h

/-- `classifyPowBits` accepts a bit pattern iff it equals `powKindToF64Bits k`. -/
theorem pow_classify_complete (b : UInt64) (k : PowKind)
    (h : classifyPowBits b = some k) : b = powKindToF64Bits k := by
  unfold classifyPowBits at h
  exact pow_ite_step (k0 := .square) rfl h fun h => pow_ite_step (k0 := .identity) rfl h fun h =>
    pow_ite_step (k0 := .sqrt) rfl h fun h => pow_ite_step (k0 := .rsqrt) rfl h fun h =>
    pow_ite_step (k0 := .reciprocal) rfl h fun h => by cases h

/-- `classifyGeluApprox` explicitly rejects `"tanh"` instead of silently approximating. -/
theorem geluApprox_tanh_rejected :
    (classifyGeluApprox "tanh").isOk = false := rfl

/-- `classifyGeluApprox` rejects every value outside `{"", "none"}`. -/
theorem geluApprox_invalid_rejected (s : String) (h1 : s ≠ "") (h2 : s ≠ "none") :
    (classifyGeluApprox s).isOk = false := by
  by_cases h3 : s = "tanh"
  · subst h3; rfl
  · simp only [classifyGeluApprox]; rfl

/-- `classifyGeluApprox` accepts `""` and `"none"` as exact erf GELU. -/
theorem geluApprox_exact_iff (s : String) :
    classifyGeluApprox s = .ok .exact ↔ s = "" ∨ s = "none" := by
  by_cases h1 : s = ""
  · subst h1; exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
  · by_cases h2 : s = "none"
    · subst h2; exact ⟨fun _ => Or.inr rfl, fun _ => rfl⟩
    · exact ⟨fun h => (by have hb := geluApprox_invalid_rejected s h1 h2; rw [h] at hb; cases hb),
             fun h => h.elim (fun h => absurd h h1) (fun h => absurd h h2)⟩

/-- `isValidLayerNormParamShape` rejects any parameter tensor whose rank exceeds the input rank. -/
theorem layerNorm_paramShape_rejects_excess_rank (dims : Array Nat) (normAxis normDim inRank : Nat)
    (h : dims.size > inRank) :
    isValidLayerNormParamShape dims normAxis normDim inRank = false := by
  unfold isValidLayerNormParamShape; exact ite_eq_left h

private theorem ln_paramShape_of_branch {dims : Array Nat} {ax dim : Nat} (hsz : ¬ dims.size > 4)
    (hbr : (if (ax == 1) = true then
      dims == #[dim] || true && (dims == #[dim, 1, 1] || dims == #[1, dim, 1, 1]) || false && dims == #[1, dim]
      else decide (dims.size ≥ 1) && dims[dims.size - 1]! == dim && (dims.extract 0 (dims.size - 1)).all (· == 1)) = true) :
    isValidLayerNormParamShape dims ax dim 4 = true := by
  unfold isValidLayerNormParamShape; rw [ite_eq_right hsz]; cases dims.all (· == 1) <;> first | rfl | exact hbr

/-- `isValidLayerNormParamShape` accepts `[C]`, `[C, 1, 1]`, and `[1, C, 1, 1]` for 4D `axis=1`. -/
theorem layerNorm_paramShape_axis1_exact (c : Nat) :
    isValidLayerNormParamShape #[c] 1 c 4 = true ∧
    isValidLayerNormParamShape #[c, 1, 1] 1 c 4 = true ∧
    isValidLayerNormParamShape #[1, c, 1, 1] 1 c 4 = true :=
  ⟨ln_paramShape_of_branch (Nat.not_lt_of_ge (Nat.le_of_ble_eq_true rfl)) (by simp only [beq_self_eq_true, ↓reduceIte, Bool.true_or]),
   ln_paramShape_of_branch (Nat.not_lt_of_ge (Nat.le_of_ble_eq_true rfl)) (by simp only [beq_self_eq_true, ↓reduceIte, Bool.true_or, Bool.or_true, Bool.true_and]),
   ln_paramShape_of_branch (Nat.not_lt_of_ge (Nat.le_of_ble_eq_true rfl)) (by simp only [beq_self_eq_true, ↓reduceIte, Bool.or_true, Bool.true_or, Bool.true_and])⟩

/-- `isValidLayerNormParamShape` accepts `[W]` and `[1, 1, 1, W]` for 4D `axis=3`. -/
theorem layerNorm_paramShape_axis3_exact (w : Nat) :
    isValidLayerNormParamShape #[w] 3 w 4 = true ∧
    isValidLayerNormParamShape #[1, 1, 1, w] 3 w 4 = true := by
  refine ⟨ln_paramShape_of_branch (Nat.not_lt_of_ge (Nat.le_of_ble_eq_true rfl)) ?_,
          ln_paramShape_of_branch (Nat.not_lt_of_ge (Nat.le_of_ble_eq_true rfl)) ?_⟩
  · rw [show ((3 : Nat) == 1) = false from rfl, ite_eq_right Bool.false_ne_true]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Array.all_eq_true_iff_forall_mem]
    exact ⟨⟨Nat.le_refl 1, rfl⟩, fun x hx => by have h := Array.mem_def.mp hx; rw [Array.toList_extract] at h; cases h⟩
  · rw [show ((3 : Nat) == 1) = false from rfl, ite_eq_right Bool.false_ne_true]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Array.all_eq_true_iff_forall_mem]
    refine ⟨⟨Nat.le_of_ble_eq_true rfl, rfl⟩, fun x hx => ?_⟩
    have h := Array.mem_def.mp hx; rw [Array.toList_extract] at h
    simp only [List.size_toArray, List.length_cons, List.length_nil, List.toList_toArray,
      List.extract_eq_take_drop, List.drop_zero, List.take_succ_cons, List.take_zero,
      List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> rfl

end Vane.Proofs
