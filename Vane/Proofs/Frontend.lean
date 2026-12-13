module

public import Vane.Spec.FrozenVerifiedOpAll
import all Vane.View
import all Vane.Frontend.SafeTensors
import all Vane.Frontend.Onnx
import all Vane.Frontend.VerifiedOnnxModel
import all Vane.Frontend.Lower
import Vane.Proofs.VerifiedOp
import Vane.Proofs.VerifiedOpWave2
import Vane.Proofs.VerifiedOpWave3
import Vane.Proofs.VerifiedOpWave4
import Vane.Proofs.VerifiedOpWave5
import Vane.Proofs.VerifiedOpWave6

public section

namespace Vane.Proofs

open Vane.Binary
open Vane.Tiling
open Vane.View
open Vane.Spec
open Vane.Frontend.SafeTensors
open Vane.Frontend.Onnx
open Vane.Frontend.OnnxSem
open Vane.Frontend.VerifiedOp
open Vane.Frontend.VerifiedOpWave2
open Vane.Frontend.VerifiedOpWave3
open Vane.Frontend.VerifiedOpWave4
open Vane.Frontend.VerifiedOpWave5
open Vane.Frontend.VerifiedOpWave6
open Vane.Frontend.VerifiedOnnxModel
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

-- ============================================================================
-- 22. Type-Sealed 0-Legacy ONNX Frontend (`FrozenVerifiedOpAll`)
-- ============================================================================

private theorem mem_allVerifiedOnnxOps_iff (s : String) :
    s ∈ allVerifiedOnnxOps.toList ↔
      s ∈ verifiedOnnxOps.toList ∨
      s ∈ verifiedOnnxOpsWave2.toList ∨
      s ∈ verifiedOnnxOpsWave3.toList ∨
      s ∈ verifiedOnnxOpsWave4.toList ∨
      s ∈ verifiedOnnxOpsWave5.toList ∨
      s ∈ verifiedOnnxOpsWave6.toList := by
  simp only [allVerifiedOnnxOps, Array.toList_append, List.mem_append, or_assoc]

private theorem verifiedOnnxOpsWave6_disjoint_wave5 :
    ∀ opType ∈ verifiedOnnxOpsWave6.toList, opType ∉ verifiedOnnxOpsWave5.toList := by
  decide

private theorem nodup_append_of_disjoint {α : Type} {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hd : ∀ x ∈ l₂, x ∉ l₁) : (l₁ ++ l₂).Nodup :=
  List.nodup_append.mpr ⟨h1, h2, fun _ ha b hb hab => hd b hb (hab ▸ ha)⟩

/-- 1. The combined Wave 1–6 registry contains exactly 89 verified ONNX operators. -/
theorem allVerifiedOnnxOps_count : S_allVerifiedOnnxOps_count := rfl

/-- 2. The combined Wave 1–6 registry has zero duplicates across or within waves. -/
theorem allVerifiedOnnxOps_nodup : S_allVerifiedOnnxOps_nodup := by
  simp only [S_allVerifiedOnnxOps_nodup, allVerifiedOnnxOps, Array.toList_append]
  have h12 : (verifiedOnnxOps.toList ++ verifiedOnnxOpsWave2.toList).Nodup :=
    nodup_append_of_disjoint verifiedOnnxOps_nodup verifiedOnnxOpsWave2_nodup
      verifiedOnnxOpsWave2_disjoint_wave1
  have h123 : ((verifiedOnnxOps.toList ++ verifiedOnnxOpsWave2.toList) ++ verifiedOnnxOpsWave3.toList).Nodup :=
    nodup_append_of_disjoint h12 verifiedOnnxOpsWave3_nodup fun x hx hm => by
      have ⟨h1, h2⟩ := verifiedOnnxOpsWave3_disjoint x hx
      rcases List.mem_append.mp hm with m1 | m2
      · exact h1 m1
      · exact h2 m2
  have h1234 : (((verifiedOnnxOps.toList ++ verifiedOnnxOpsWave2.toList) ++ verifiedOnnxOpsWave3.toList) ++
      verifiedOnnxOpsWave4.toList).Nodup :=
    nodup_append_of_disjoint h123 verifiedOnnxOpsWave4_nodup fun x hx hm => by
      have ⟨h1, h2, h3⟩ := verifiedOnnxOpsWave4_disjoint x hx
      rcases List.mem_append.mp hm with m12 | m3
      · rcases List.mem_append.mp m12 with m1 | m2
        · exact h1 m1
        · exact h2 m2
      · exact h3 m3
  have h12345 : ((((verifiedOnnxOps.toList ++ verifiedOnnxOpsWave2.toList) ++ verifiedOnnxOpsWave3.toList) ++
      verifiedOnnxOpsWave4.toList) ++ verifiedOnnxOpsWave5.toList).Nodup :=
    nodup_append_of_disjoint h1234 verifiedOnnxOpsWave5_nodup fun x hx hm => by
      have ⟨h1, h2, h3, h4⟩ := verifiedOnnxOpsWave5_disjoint x hx
      rcases List.mem_append.mp hm with m123 | m4
      · rcases List.mem_append.mp m123 with m12 | m3
        · rcases List.mem_append.mp m12 with m1 | m2
          · exact h1 m1
          · exact h2 m2
        · exact h3 m3
      · exact h4 m4
  exact nodup_append_of_disjoint h12345 verifiedOnnxOpsWave6_nodup fun x hx hm => by
    have ⟨h1, h2, h3, h4⟩ := verifiedOnnxOpsWave6_disjoint x hx
    have h5 := verifiedOnnxOpsWave6_disjoint_wave5 x hx
    rcases List.mem_append.mp hm with m1234 | m5
    · rcases List.mem_append.mp m1234 with m123 | m4
      · rcases List.mem_append.mp m123 with m12 | m3
        · rcases List.mem_append.mp m12 with m1 | m2
          · exact h1 m1
          · exact h2 m2
        · exact h3 m3
      · exact h4 m4
    · exact h5 m5

private theorem verifiedOpAnyWaveProof_of_mem (s : String) (h : s ∈ allVerifiedOnnxOps.toList) :
    VerifiedOpAnyWaveProof s := by
  rcases (mem_allVerifiedOnnxOps_iff s).mp h with h1 | h2 | h3 | h4 | h5 | h6
  · exact .wave1 (verifiedOnnxOps_all_sound s h1)
  · exact .wave2 (verifiedOnnxOpsWave2_complete.2 s h2).2
  · exact .wave3 (verifiedOnnxOpsWave3_complete.2 s h3).2
  · exact .wave4 (verifiedOnnxOpsWave4_complete.2 s h4).2
  · exact .wave5 (verifiedOnnxOpsWave5_complete.2 s h5).2.2
  · exact .wave6 (verifiedOnnxOpsWave6_complete.2 s h6).2

private theorem verifiedOnnxOp_opTypeName_mem (op : VerifiedOnnxOp) :
    op.opTypeName ∈ allVerifiedOnnxOps.toList := by
  cases op with
  | wave1Unary k => cases k <;> decide
  | swish => decide
  | wave1Binary k => cases k <;> decide
  | paramUnary k => cases k <;> decide
  | compositeUnary k => cases k <;> decide
  | highUnary k => cases k <;> decide
  | passthrough k => cases k <;> decide
  | compare k => cases k <;> decide
  | logic k => cases k <;> decide
  | whereOp => decide
  | prelu => decide
  | cast => decide
  | reduce k => cases k <;> decide
  | softmax => decide
  | logSoftmax => decide
  | argExtremum k => cases k <;> decide
  | constant => decide
  | viewCore k => cases k <;> decide
  | partition k => cases k <;> decide
  | repPad k => cases k <;> decide
  | spatialLayout k => cases k <;> decide
  | conv k => cases k <;> decide
  | pool k => cases k <;> decide
  | linear k => cases k <;> decide
  | norm k => cases k <;> decide
  | gather => decide
  | dequantizeLinear => decide

/-- 5. Every constructor inhabitant of `VerifiedOnnxOp` carries a Wave 1–6 soundness proof. -/
theorem verifiedOnnxOp_all_sound : S_verifiedOnnxOp_all_sound :=
  fun op => verifiedOpAnyWaveProof_of_mem op.opTypeName (verifiedOnnxOp_opTypeName_mem op)

private theorem parseOnnxUnaryOp_name {s : String} {u : OnnxScalarUnaryOp}
    (hne : s ≠ "Swish") (h : parseOnnxUnaryOp? s = some u) :
    (VerifiedOnnxOp.wave1Unary u).opTypeName = s := by
  unfold parseOnnxUnaryOp? at h
  split at h <;> cases h
  all_goals first | rfl | exact absurd rfl hne

private theorem parseOnnxBinaryOp_name {s : String} {b : OnnxScalarBinaryOp}
    (h : parseOnnxBinaryOp? s = some b) : (VerifiedOnnxOp.wave1Binary b).opTypeName = s := by
  unfold parseOnnxBinaryOp? at h; split at h <;> cases h <;> rfl

private theorem parseParamUnaryCoreOp_name {s : String} {p : ParamUnaryCoreKind}
    (h : parseParamUnaryCoreOp? s = some p) : (VerifiedOnnxOp.paramUnary p).opTypeName = s := by
  unfold parseParamUnaryCoreOp? at h; split at h <;> cases h <;> rfl

private theorem parseCompositeUnaryCoreOp_name {s : String} {c : CompositeUnaryCoreKind}
    (h : parseCompositeUnaryCoreOp? s = some c) : (VerifiedOnnxOp.compositeUnary c).opTypeName = s := by
  unfold parseCompositeUnaryCoreOp? at h; split at h <;> cases h <;> rfl

private theorem parseHighUnaryOp_name {s : String} {k : HighUnaryOpKind}
    (h : parseHighUnaryOp? s = some k) : (VerifiedOnnxOp.highUnary k).opTypeName = s := by
  unfold parseHighUnaryOp? at h; split at h <;> cases h <;> rfl

private theorem parsePassthroughOp_name {s : String} {pt : PassthroughOpKind}
    (h : parsePassthroughOp? s = some pt) : (VerifiedOnnxOp.passthrough pt).opTypeName = s := by
  unfold parsePassthroughOp? at h; split at h <;> cases h <;> rfl

private theorem parseCompareOp_name {s : String} {cmp : CompareOpKind}
    (h : parseCompareOp? s = some cmp) : (VerifiedOnnxOp.compare cmp).opTypeName = s := by
  unfold parseCompareOp? at h; split at h <;> cases h <;> rfl

private theorem parseLogicOp_name {s : String} {lg : LogicOpKind}
    (h : parseLogicOp? s = some lg) : (VerifiedOnnxOp.logic lg).opTypeName = s := by
  unfold parseLogicOp? at h; split at h <;> cases h <;> rfl

private theorem parseReduceOp_name {s : String} {r : Vane.Pool.ReduceOp} {k : VerifiedReduceOpKind}
    (hr : parseReduceOp? s = some r)
    (hm : (match r with
      | .l1 => some (VerifiedOnnxOp.reduce .l1)
      | .l2 => some (.reduce .l2)
      | .max => some (.reduce .max)
      | .mean => some (.reduce .mean)
      | .min => some (.reduce .min)
      | .sum => some (.reduce .sum)
      | .sumSquare => some (.reduce .sumSquare)
      | _ => none) = some (.reduce k)) :
    (VerifiedOnnxOp.reduce k).opTypeName = s := by
  unfold parseReduceOp? at hr
  split at hr <;> cases hr <;> cases hm <;> rfl

private theorem parseArgExtremumOp_name {s : String} {ae : ArgExtremumKind}
    (h : parseArgExtremumOp? s = some ae) : (VerifiedOnnxOp.argExtremum ae).opTypeName = s := by
  unfold parseArgExtremumOp? at h; split at h <;> cases h <;> rfl

private theorem parseViewCoreOp_name {s : String} {vc : ViewCoreOpKind}
    (h : parseViewCoreOp? s = some vc) : (VerifiedOnnxOp.viewCore vc).opTypeName = s := by
  unfold parseViewCoreOp? at h; split at h <;> cases h <;> rfl

private theorem parsePartitionOp_name {s : String} {pt : PartitionOpKind}
    (h : parsePartitionOp? s = some pt) : (VerifiedOnnxOp.partition pt).opTypeName = s := by
  unfold parsePartitionOp? at h; split at h <;> cases h <;> rfl

private theorem parseRepPadOp_name {s : String} {rp : RepPadOpKind}
    (h : parseRepPadOp? s = some rp) : (VerifiedOnnxOp.repPad rp).opTypeName = s := by
  unfold parseRepPadOp? at h; split at h <;> cases h <;> rfl

private theorem parseSpatialLayoutOp_name {s : String} {sl : SpatialLayoutOpKind}
    (h : parseSpatialLayoutOp? s = some sl) : (VerifiedOnnxOp.spatialLayout sl).opTypeName = s := by
  unfold parseSpatialLayoutOp? at h; split at h <;> cases h <;> rfl

private theorem parseConvOp_name {s : String} {cv : ConvOpKind}
    (h : parseConvOp? s = some cv) : (VerifiedOnnxOp.conv cv).opTypeName = s := by
  unfold parseConvOp? at h; split at h <;> cases h <;> rfl

private theorem parsePoolOp_name {s : String} {pl : PoolOpKind}
    (h : parsePoolOp? s = some pl) : (VerifiedOnnxOp.pool pl).opTypeName = s := by
  unfold parsePoolOp? at h; split at h <;> cases h <;> rfl

private theorem parseLinearOp_name {s : String} {ln : LinearOpKind}
    (h : parseLinearOp? s = some ln) : (VerifiedOnnxOp.linear ln).opTypeName = s := by
  unfold parseLinearOp? at h; split at h <;> cases h <;> rfl

private theorem parseNormOp_name {s : String} {nm : NormOpKind}
    (h : parseNormOp? s = some nm) : (VerifiedOnnxOp.norm nm).opTypeName = s := by
  unfold parseNormOp? at h; split at h <;> cases h <;> rfl

private theorem parseVerifiedOnnxOp_eq_some_name (s : String) (op : VerifiedOnnxOp)
    (h : parseVerifiedOnnxOp? s = some op) : op.opTypeName = s := by
  unfold parseVerifiedOnnxOp? at h
  by_cases hSw : s = "Swish"
  · subst hSw; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h; rfl
  rw [show (s == "Swish") = false from beq_false_of_ne hSw, ite_eq_right Bool.false_ne_true] at h
  cases hu : parseOnnxUnaryOp? s with
  | some u => rw [hu] at h; cases h; exact parseOnnxUnaryOp_name hSw hu
  | none =>
    rw [hu] at h; dsimp only at h
    cases hb : parseOnnxBinaryOp? s with
    | some b => rw [hb] at h; cases h; exact parseOnnxBinaryOp_name hb
    | none =>
      rw [hb] at h; dsimp only at h
      cases hp : parseParamUnaryCoreOp? s with
      | some p => rw [hp] at h; cases h; exact parseParamUnaryCoreOp_name hp
      | none =>
        rw [hp] at h; dsimp only at h
        cases hc : parseCompositeUnaryCoreOp? s with
        | some c => rw [hc] at h; cases h; exact parseCompositeUnaryCoreOp_name hc
        | none =>
          rw [hc] at h; dsimp only at h
          cases hh : parseHighUnaryOp? s with
          | some k => rw [hh] at h; cases h; exact parseHighUnaryOp_name hh
          | none =>
            rw [hh] at h; dsimp only at h
            cases hpt : parsePassthroughOp? s with
            | some pt => rw [hpt] at h; cases h; exact parsePassthroughOp_name hpt
            | none =>
              rw [hpt] at h; dsimp only at h
              cases hcmp : parseCompareOp? s with
              | some cmp => rw [hcmp] at h; cases h; exact parseCompareOp_name hcmp
              | none =>
                rw [hcmp] at h; dsimp only at h
                cases hlg : parseLogicOp? s with
                | some lg => rw [hlg] at h; cases h; exact parseLogicOp_name hlg
                | none =>
                  rw [hlg] at h; dsimp only at h
                  cases hwh : isVerifiedWhereOp s with
                  | true =>
                    rw [hwh, ite_eq_left rfl] at h; cases h
                    unfold isVerifiedWhereOp at hwh; exact (beq_iff_eq.mp hwh).symm
                  | false =>
                    rw [hwh, ite_eq_right Bool.false_ne_true] at h
                    cases hpr : isVerifiedPReluOp s with
                    | true =>
                      rw [hpr, ite_eq_left rfl] at h; cases h
                      unfold isVerifiedPReluOp at hpr; exact (beq_iff_eq.mp hpr).symm
                    | false =>
                      rw [hpr, ite_eq_right Bool.false_ne_true] at h
                      cases hca : isVerifiedCastOp s with
                      | true =>
                        rw [hca, ite_eq_left rfl] at h; cases h
                        unfold isVerifiedCastOp at hca; exact (beq_iff_eq.mp hca).symm
                      | false =>
                        rw [hca, ite_eq_right Bool.false_ne_true] at h
                        cases hr : parseReduceOp? s with
                        | some r =>
                          rw [hr] at h; dsimp only at h
                          cases r <;> cases h <;> exact parseReduceOp_name hr rfl
                        | none =>
                          rw [hr] at h; dsimp only at h
                          cases hsm : isVerifiedSoftmaxOp s with
                          | true =>
                            rw [hsm, ite_eq_left rfl] at h; cases h
                            unfold isVerifiedSoftmaxOp at hsm; exact (beq_iff_eq.mp hsm).symm
                          | false =>
                            rw [hsm, ite_eq_right Bool.false_ne_true] at h
                            cases hls : isVerifiedLogSoftmaxOp s with
                            | true =>
                              rw [hls, ite_eq_left rfl] at h; cases h
                              unfold isVerifiedLogSoftmaxOp at hls; exact (beq_iff_eq.mp hls).symm
                            | false =>
                              rw [hls, ite_eq_right Bool.false_ne_true] at h
                              cases hae : parseArgExtremumOp? s with
                              | some ae => rw [hae] at h; cases h; exact parseArgExtremumOp_name hae
                              | none =>
                                rw [hae] at h; dsimp only at h
                                cases hco : isVerifiedConstantOp s with
                                | true =>
                                  rw [hco, ite_eq_left rfl] at h; cases h
                                  unfold isVerifiedConstantOp at hco; exact (beq_iff_eq.mp hco).symm
                                | false =>
                                  rw [hco, ite_eq_right Bool.false_ne_true] at h
                                  cases hvc : parseViewCoreOp? s with
                                  | some vc => rw [hvc] at h; cases h; exact parseViewCoreOp_name hvc
                                  | none =>
                                    rw [hvc] at h; dsimp only at h
                                    cases hpa : parsePartitionOp? s with
                                    | some pa => rw [hpa] at h; cases h; exact parsePartitionOp_name hpa
                                    | none =>
                                      rw [hpa] at h; dsimp only at h
                                      cases hrp : parseRepPadOp? s with
                                      | some rp => rw [hrp] at h; cases h; exact parseRepPadOp_name hrp
                                      | none =>
                                        rw [hrp] at h; dsimp only at h
                                        cases hsl : parseSpatialLayoutOp? s with
                                        | some sl => rw [hsl] at h; cases h; exact parseSpatialLayoutOp_name hsl
                                        | none =>
                                          rw [hsl] at h; dsimp only at h
                                          cases hcv : parseConvOp? s with
                                          | some cv => rw [hcv] at h; cases h; exact parseConvOp_name hcv
                                          | none =>
                                            rw [hcv] at h; dsimp only at h
                                            cases hpl : parsePoolOp? s with
                                            | some pl => rw [hpl] at h; cases h; exact parsePoolOp_name hpl
                                            | none =>
                                              rw [hpl] at h; dsimp only at h
                                              cases hln : parseLinearOp? s with
                                              | some ln => rw [hln] at h; cases h; exact parseLinearOp_name hln
                                              | none =>
                                                rw [hln] at h; dsimp only at h
                                                cases hnm : parseNormOp? s with
                                                | some nm => rw [hnm] at h; cases h; exact parseNormOp_name hnm
                                                | none =>
                                                  rw [hnm] at h; dsimp only at h
                                                  cases hga : isVerifiedGatherOp s with
                                                  | true =>
                                                    rw [hga, ite_eq_left rfl] at h; cases h
                                                    unfold isVerifiedGatherOp at hga; exact (beq_iff_eq.mp hga).symm
                                                  | false =>
                                                    rw [hga, ite_eq_right Bool.false_ne_true] at h
                                                    cases hdq : isVerifiedDequantizeLinearOp s with
                                                    | true =>
                                                      rw [hdq, ite_eq_left rfl] at h; cases h
                                                      unfold isVerifiedDequantizeLinearOp at hdq; exact (beq_iff_eq.mp hdq).symm
                                                    | false =>
                                                      rw [hdq, ite_eq_right Bool.false_ne_true] at h; cases h

private theorem parseVerifiedOnnxOp_wave1_isSome :
    ∀ s ∈ verifiedOnnxOps.toList, (parseVerifiedOnnxOp? s).isSome = true := by decide

private theorem parseVerifiedOnnxOp_wave2_isSome :
    ∀ s ∈ verifiedOnnxOpsWave2.toList, (parseVerifiedOnnxOp? s).isSome = true := by decide

private theorem parseVerifiedOnnxOp_wave3_isSome :
    ∀ s ∈ verifiedOnnxOpsWave3.toList, (parseVerifiedOnnxOp? s).isSome = true := by decide

private theorem parseVerifiedOnnxOp_wave4_isSome :
    ∀ s ∈ verifiedOnnxOpsWave4.toList, (parseVerifiedOnnxOp? s).isSome = true := by decide

private theorem parseVerifiedOnnxOp_wave5_isSome :
    ∀ s ∈ verifiedOnnxOpsWave5.toList, (parseVerifiedOnnxOp? s).isSome = true := by decide

private theorem parseVerifiedOnnxOp_wave6_isSome :
    ∀ s ∈ verifiedOnnxOpsWave6.toList, (parseVerifiedOnnxOp? s).isSome = true := by decide

/-- 3. `parseVerifiedOnnxOp?` accepts a string iff it belongs to the 89-op verified registry. -/
theorem parseVerifiedOnnxOp_complete : S_parseVerifiedOnnxOp_complete := by
  intro s
  constructor
  · intro h
    cases hp : parseVerifiedOnnxOp? s with
    | none => rw [hp] at h; cases h
    | some op =>
      have hEq := parseVerifiedOnnxOp_eq_some_name s op hp
      exact hEq ▸ verifiedOnnxOp_opTypeName_mem op
  · intro hs
    rcases (mem_allVerifiedOnnxOps_iff s).mp hs with h1 | h2 | h3 | h4 | h5 | h6
    · exact parseVerifiedOnnxOp_wave1_isSome s h1
    · exact parseVerifiedOnnxOp_wave2_isSome s h2
    · exact parseVerifiedOnnxOp_wave3_isSome s h3
    · exact parseVerifiedOnnxOp_wave4_isSome s h4
    · exact parseVerifiedOnnxOp_wave5_isSome s h5
    · exact parseVerifiedOnnxOp_wave6_isSome s h6

/-- 4. Every accepted string parses to a `VerifiedOnnxOp` whose `opTypeName` equals `s`
       and carries a kernel-checked Wave 1–6 soundness proof. -/
theorem parseVerifiedOnnxOp_sound : S_parseVerifiedOnnxOp_sound := by
  intro s op h
  have hEq := parseVerifiedOnnxOp_eq_some_name s op h
  exact ⟨hEq, hEq ▸ verifiedOnnxOp_all_sound op⟩

/-- 6. Lean-kernel type-sealing lock pinning `decodeOnnxToHighGraph`, `lowerOnnx`, and
       `compileOnnx` to `VerifiedOnnxModel`. -/
theorem lowerOnnx_type_sealed : S_lowerOnnx_type_sealed :=
  ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩,
   fun _ nd _ => verifiedOnnxOp_all_sound nd.op,
   fun _ _ _ nd _ => verifiedOnnxOp_all_sound nd.op,
   fun _ _ _ nd _ => verifiedOnnxOp_all_sound nd.op⟩

-- Bridge lemmas showing `VerifiedOnnxModel` / `VerifiedOnnxNode` helpers agree bit-for-bit
-- with the unsealed `OnnxModel` / `OnnxNode` helpers in `Vane/Frontend/Onnx.lean`.

theorem verifiedOnnxModel_defaultOpsetVersion_eq (m : OnnxModel) (vm : VerifiedOnnxModel)
    (h : vm.opsetImports = m.opsetImports) :
    vm.defaultOpsetVersion = m.defaultOpsetVersion := by
  unfold VerifiedOnnxModel.defaultOpsetVersion OnnxModel.defaultOpsetVersion
  rw [h]
  rfl

theorem verifiedOnnxNode_attrHelpers_eq (nd : OnnxNode) (vnd : VerifiedOnnxNode)
    (h : vnd.attributes = nd.attributes) (name : String) (dInt : Int) (dStr : String) :
    vnd.attr? name = nd.attr? name ∧
    vnd.attrInt name dInt = nd.attrInt name dInt ∧
    vnd.attrInts? name = nd.attrInts? name ∧
    vnd.attrFloats? name = nd.attrFloats? name ∧
    vnd.attrStringChecked name dStr = nd.attrStringChecked name dStr := by
  unfold VerifiedOnnxNode.attrInt OnnxNode.attrInt
    VerifiedOnnxNode.attrInts? OnnxNode.attrInts?
    VerifiedOnnxNode.attrFloats? OnnxNode.attrFloats?
    VerifiedOnnxNode.attrStringChecked OnnxNode.attrStringChecked
  unfold VerifiedOnnxNode.attr? OnnxNode.attr?
  rw [h]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end Vane.Proofs
