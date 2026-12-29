module

public import Vane.Proofs.BackendPass.Ssa
public import Vane.Proofs.BackendPass.Decompose
public import Vane.IR.Semantics
public import Vane.Backend.ChannelSplit
public import Vane.Backend.Cascade
import all Vane.View
import all Vane.Backend.ChannelSplit
import all Vane.Backend.Cascade
import Vane.Proofs.ProofHelpers
import Vane.Proofs.StripHelpers

public section

/-! # Backend Pass

SSA/decompose preservation in `Vane.Proofs.BackendPass.{Ssa,Decompose}` (re-exported here), Backend/ChannelSplit (SOK) soundness, and Backend/Cascade rolling strip-unrolling index soundness. -/

namespace Vane.Proofs.BackendPass

open Vane.Binary
open Vane.TaskStream
open Vane.Tiling
open Vane.View
open Vane.IR
open Vane.Ane
open Vane.Backend.ChannelSplit
open Vane.Backend.Cascade
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 1B. Backend/ChannelSplit (SOK) Soundness & Semantic Equivalence
-- ============================================================================

private theorem sumSizes_append (xs ys : List Nat) :
    sumSizes (xs ++ ys) = sumSizes xs + sumSizes ys := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons _ _ ih => simp only [List.cons_append, sumSizes, ih, Nat.add_assoc]

private theorem sumSizes_balanced_aux (base rem : Nat) :
    ∀ n, sumSizes ((List.range n).map fun i => base + if i < rem then 1 else 0) =
      n * base + min n rem := by
  intro n; induction n with
  | zero => rw [List.range_zero, List.map_nil, Nat.zero_mul, Nat.min_eq_left (Nat.zero_le _)]; rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, sumSizes_append, ih]
    simp only [List.map_cons, List.map_nil, sumSizes, Nat.add_zero]
    rw [Nat.succ_mul, Nat.add_assoc (k * base), Nat.add_left_comm (min k rem) base, ← Nat.add_assoc]
    congr 1
    by_cases h : k < rem
    · simp only [h, ↓reduceIte, Nat.min_eq_left (Nat.le_of_lt h), Nat.min_eq_left h]
    · simp only [h, ↓reduceIte, Nat.add_zero, Nat.min_eq_right (Nat.le_of_not_lt h),
          Nat.min_eq_right (Nat.le_trans (Nat.le_of_not_lt h) (Nat.le_succ k))]

/-- `balancedSlices cout numSlices` has exact length `numSlices`. -/
theorem balancedSlices_length (cout numSlices : Nat) :
    (balancedSlices cout numSlices).length = numSlices := by
  rw [balancedSlices, List.length_map, List.length_range]

/-- Channel conservation: for any `numSlices > 0`, the widths produced by `balancedSlices`
    sum to `cout` identically. -/
theorem balancedSlices_sum (cout numSlices : Nat) (hPos : numSlices > 0) :
    sumSizes (balancedSlices cout numSlices) = cout := by
  unfold balancedSlices
  rw [sumSizes_balanced_aux, Nat.min_eq_right (Nat.le_of_lt (Nat.mod_lt cout hPos)),
      Nat.mul_comm, Nat.div_add_mod']

/-- Every slice width in `balancedSlices cout numSlices` is strictly positive whenever
    `0 < numSlices ≤ cout`. -/
theorem balancedSlices_pos (cout numSlices : Nat) (hPos : numSlices > 0) (hle : numSlices ≤ cout) :
    ∀ dc ∈ balancedSlices cout numSlices, dc > 0 := by
  intro dc hdc
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp (by unfold balancedSlices at hdc; exact hdc)
  exact Nat.lt_of_lt_of_le (Nat.div_pos hle hPos) (Nat.le_add_right _ _)

/-- Every slice width in `balancedSlices cout (ceilDiv cout bestDc)` is at most `bestDc`
    (guaranteeing every SOK channel slice satisfies the 64 KiB kernel chunk cap!). -/
theorem balancedSlices_le_cap (cout bestDc : Nat) (hCap : bestDc > 0) (hCout : cout > 0) :
    ∀ dc ∈ balancedSlices cout (ceilDiv cout bestDc), dc ≤ bestDc := by
  intro dc hdc
  obtain ⟨idx, _, rfl⟩ := List.mem_map.mp (by unfold balancedSlices at hdc; exact hdc)
  have hkPos : ceilDiv cout bestDc > 0 := by
    rw [StripHelpers.ceilDiv_eq_of_pos cout bestDc hCap]
    exact Nat.div_pos (Nat.sub_add_comm hCout ▸ Nat.le_add_left bestDc (cout - 1)) hCap
  have hProd := StripHelpers.ceilDiv_mul_ge (a := cout) hCap
  generalize ceilDiv cout bestDc = k at hkPos hProd ⊢
  by_cases hlt : cout < k * bestDc
  · have hDiv := Nat.div_lt_of_lt_mul hlt
    by_cases hRem : idx < cout % k
    · simp only [hRem, ↓reduceIte]; exact hDiv
    · simp only [hRem, ↓reduceIte, Nat.add_zero]; exact Nat.le_of_lt hDiv
  · have hEq : cout = k * bestDc := Nat.le_antisymm hProd (Nat.le_of_not_lt hlt)
    rw [hEq, Nat.mul_div_cancel_left bestDc hkPos, Nat.mul_mod_right]
    simp only [Nat.not_lt_zero, ↓reduceIte, Nat.add_zero]
    exact Nat.le_refl _

/-- `prefixStartsAux` gives the exact start offset of every slice `i < sizes.length`
    as `acc + sumSizes (sizes.take i)`. -/
theorem prefixStartsAux_get (acc : Nat) (sizes : List Nat) :
    ∀ i (hi : i < sizes.length),
      (prefixStartsAux acc sizes)[i]'(by
        have hl : ∀ a l, (prefixStartsAux a l).length = l.length := by
          intro a l; induction l generalizing a with
          | nil => rfl
          | cons _ _ ih => rw [prefixStartsAux, List.length_cons, List.length_cons, ih]
        rw [hl]; exact hi) = acc + sumSizes (sizes.take i) := by
  induction sizes generalizing acc with
  | nil => intro _ hi; cases hi
  | cons sz _ ih =>
    intro i hi; cases i with
    | zero => exact (Nat.add_zero acc).symm
    | succ j =>
      simp only [prefixStartsAux, List.getElem_cons_succ, List.take_succ_cons, sumSizes]
      rw [ih (acc + sz) j (Nat.lt_of_succ_lt_succ hi), Nat.add_assoc]

/-- Exact unique channel owner theorem for SOK channel partitioning:
    for ANY channel `c < sumSizes sizes`, there exists a UNIQUE slice index `si < sizes.length`
    such that `c0 ≤ c < c0 + sizes[si]` where `c0 = sumSizes (sizes.take si)`. -/
theorem sok_channel_unique_owner (sizes : List Nat) (c : Nat) (hc : c < sumSizes sizes) :
    ∃ si : Nat, ∃ hsi : si < sizes.length,
      let c0 := sumSizes (sizes.take si)
      c0 ≤ c ∧ c < c0 + sizes[si] ∧
      ∀ sj (hsj : sj < sizes.length),
        sumSizes (sizes.take sj) ≤ c → c < sumSizes (sizes.take sj) + sizes[sj] → sj = si := by
  have hTakeMono : ∀ (l : List Nat) (a b : Nat) (hab : a < b) (hb : b ≤ l.length),
      sumSizes (l.take a) + l[a]'(Nat.lt_of_lt_of_le hab hb) ≤ sumSizes (l.take b) := by
    intro l; induction l with
    | nil => intro _ _ hab hb; exact absurd (Nat.lt_of_lt_of_le hab hb) (Nat.not_lt_zero _)
    | cons _ _ ihl =>
      intro a b hab hb; cases b with
      | zero => cases hab
      | succ b' => cases a with
        | zero => exact Nat.zero_add _ ▸ Nat.le_add_right _ _
        | succ a' =>
          simp only [List.take_succ_cons, sumSizes, List.getElem_cons_succ, Nat.add_assoc]
          exact Nat.add_le_add_left (ihl a' b' (Nat.lt_of_succ_lt_succ hab) (Nat.le_of_succ_le_succ hb)) _
  suffices ∃ si : Nat, ∃ hsi : si < sizes.length,
      sumSizes (sizes.take si) ≤ c ∧ c < sumSizes (sizes.take si) + sizes[si] by
    obtain ⟨si, hsi, hlo, hhi⟩ := this
    refine ⟨si, hsi, hlo, hhi, fun sj hsj hloJ hhiJ => ?_⟩
    rcases Nat.lt_trichotomy sj si with hlt | rfl | hgt
    · exact absurd hhiJ (Nat.not_lt.mpr (Nat.le_trans (hTakeMono sizes sj si hlt (Nat.le_of_lt hsi)) hlo))
    · rfl
    · exact absurd hhi (Nat.not_lt.mpr (Nat.le_trans (hTakeMono sizes si sj hgt (Nat.le_of_lt hsj)) hloJ))
  induction sizes generalizing c with
  | nil => cases hc
  | cons sz _ ih =>
    by_cases h0 : c < sz
    · exact ⟨0, Nat.zero_lt_succ _, Nat.zero_le _, by show c < 0 + sz; rw [Nat.zero_add]; exact h0⟩
    · have hge := Nat.le_of_not_lt h0
      obtain ⟨si', hsi', hlo', hhi'⟩ := ih (c - sz) (Nat.sub_lt_left_of_lt_add hge hc)
      exact ⟨si' + 1, Nat.succ_lt_succ hsi',
        by simp only [List.take_succ_cons, sumSizes]; exact Nat.add_le_of_le_sub' hge hlo',
        by simp only [List.take_succ_cons, sumSizes, List.getElem_cons_succ, Nat.add_assoc]; exact (Nat.sub_lt_iff_lt_add' hge).mp hhi'⟩

/-- SOK fp16 weight slice bounds: extracting `[2 * c0 * cin * k2, 2 * (c0 + dc) * cin * k2)`
    from a weight tensor of size `2 * cout * cin * k2` stays strictly in-bounds and has
    exact byte size `2 * dc * cin * k2` whenever `c0 + dc ≤ cout`. -/
theorem sok_weight_slice_bounds (c0 dc cout cin k2 : Nat) (hBound : c0 + dc ≤ cout) :
    2 * c0 * cin * k2 ≤ 2 * (c0 + dc) * cin * k2 ∧
    2 * (c0 + dc) * cin * k2 ≤ 2 * cout * cin * k2 ∧
    2 * (c0 + dc) * cin * k2 - 2 * c0 * cin * k2 = 2 * dc * cin * k2 := by
  have h1 : 2 * (c0 + dc) * cin * k2 = 2 * c0 * cin * k2 + 2 * dc * cin * k2 := by
    rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
  exact ⟨h1 ▸ Nat.le_add_right _ _,
    Nat.mul_le_mul_right k2 (Nat.mul_le_mul_right cin (Nat.mul_le_mul_left 2 hBound)),
    h1 ▸ Nat.add_sub_cancel_left _ _⟩

/-- SOK bias slice bounds: extracting `[2 * c0, 2 * (c0 + dc))` from a bias vector of
    size `2 * cout` stays strictly in-bounds and has exact byte size `2 * dc`. -/
theorem sok_bias_slice_bounds (c0 dc cout : Nat) (hBound : c0 + dc ≤ cout) :
    2 * c0 ≤ 2 * (c0 + dc) ∧ 2 * (c0 + dc) ≤ 2 * cout ∧ 2 * (c0 + dc) - 2 * c0 = 2 * dc := by
  have h1 : 2 * (c0 + dc) = 2 * c0 + 2 * dc := Nat.mul_add 2 c0 dc
  exact ⟨h1 ▸ Nat.le_add_right _ _, Nat.mul_le_mul_left 2 hBound, h1 ▸ Nat.add_sub_cancel_left _ _⟩

/-- Every existing node in `g` has `opWeightGroupId ≤ maxExistingWeightGroupId g`. -/
theorem opWeightGroupId_le_maxExisting (g : SSAGraph AneOp) :
    ∀ nd ∈ g.nodes.toList, opWeightGroupId nd.op ≤ maxExistingWeightGroupId g := by
  intro nd hnd; unfold maxExistingWeightGroupId; rw [← Array.foldl_toList]
  exact list_foldl_max_ge_mem (fun n => opWeightGroupId n.op) g.nodes.toList 0 hnd

/-- Fresh SOK `weightGroupId` allocation (`maxExistingWeightGroupId g + 1 + si`) is strictly
    greater than every pre-existing `weightGroupId` in `g`, strictly non-zero, and injective
    across all slices `si ≠ sj` (preventing `__KERN_0` cache collisions!). -/
theorem sok_fresh_weightGroupId_distinct (g : SSAGraph AneOp) (si sj : Nat) :
    let base := maxExistingWeightGroupId g + 1
    (base + si > 0) ∧
    (∀ nd ∈ g.nodes.toList, opWeightGroupId nd.op < base + si) ∧
    (base + si = base + sj → si = sj) :=
  ⟨Nat.add_pos_left (Nat.succ_pos _) si,
   fun nd hnd => Nat.lt_of_le_of_lt (opWeightGroupId_le_maxExisting g nd hnd)
     (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)),
   Nat.add_left_cancel⟩

/-- `concatLookup` along axis 1 on channel-sliced 4D tensors `[1, dc_i, H, W]` recovers the
    exact slice tensor and local channel index `c - sum(dc_0 .. dc_{si-1})`! -/
theorem concatLookup_channel_slices {α : Type} (h w : Nat) :
    ∀ (ts : List (TensorVal α)) (c : Nat),
      (∀ t ∈ ts, ∃ dc, t.shape = [1, dc, h, w]) →
      c < ts.foldl (fun acc t => acc + t.shape.getD 1 0) 0 →
      ∃ si : Nat, ∃ hsi : si < ts.length,
        let c0 := (ts.take si).foldl (fun acc t => acc + t.shape.getD 1 0) 0
        c0 ≤ c ∧ c < c0 + ts[si].shape.getD 1 0 ∧
        concatLookup 1 ts c = some (ts[si], c - c0) := by
  have hFoldAdd : ∀ (l : List (TensorVal α)) (init : Nat),
      l.foldl (fun acc t => acc + t.shape.getD 1 0) init =
      init + l.foldl (fun acc t => acc + t.shape.getD 1 0) 0 := by
    intro l; induction l with
    | nil => exact fun _ => (Nat.add_zero _).symm
    | cons x _ ih =>
      intro init; simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + x.shape.getD 1 0), ih (x.shape.getD 1 0), Nat.add_assoc]
  intro ts; induction ts with
  | nil => intro _ _ hc; cases hc
  | cons t rest ih =>
    intro c hSh hc
    simp only [List.foldl_cons, Nat.zero_add] at hc
    rw [hFoldAdd rest (t.shape.getD 1 0)] at hc
    by_cases hlt : c < t.shape.getD 1 0
    · exact ⟨0, Nat.zero_lt_succ _, Nat.zero_le _, Nat.zero_add _ ▸ hlt,
             by unfold concatLookup; simp only [hlt, ↓reduceIte]; rfl⟩
    · have hge := Nat.le_of_not_lt hlt
      obtain ⟨si', hsi', hlo', hhi', hlook'⟩ :=
        ih (c - t.shape.getD 1 0) (fun x hx => hSh x (List.mem_cons_of_mem _ hx)) (Nat.sub_lt_left_of_lt_add hge hc)
      have hTakeC0 : ((t :: rest).take (si' + 1)).foldl (fun acc x => acc + x.shape.getD 1 0) 0 =
          t.shape.getD 1 0 + (rest.take si').foldl (fun acc x => acc + x.shape.getD 1 0) 0 := by
        simp only [List.take_succ_cons, List.foldl_cons, Nat.zero_add]
        exact hFoldAdd (rest.take si') (t.shape.getD 1 0)
      refine ⟨si' + 1, Nat.succ_lt_succ hsi', hTakeC0 ▸ Nat.add_le_of_le_sub' hge hlo',
        by rw [hTakeC0, List.getElem_cons_succ, Nat.add_assoc]; exact (Nat.sub_lt_iff_lt_add' hge).mp hhi', ?_⟩
      rw [hTakeC0, List.getElem_cons_succ]; unfold concatLookup; simp only [hlt, ↓reduceIte, hlook']
      exact congrArg some (Prod.ext rfl (Nat.sub_sub c _ _))

private theorem unflatten_4d_eq (C H W c y x : Nat) (hc : c < C) (hy : y < H) (hx : x < W) :
    unflatten [1, C, H, W] (c * (H * W) + y * W + x) = [0, c, y, x] := by
  have hYW : y * W + x < H * W := mul_add_lt_mul hy hx
  have hAll : c * (H * W) + (y * W + x) < C * (H * W) := mul_add_lt_mul hc hYW
  simp only [unflatten, shapeProd, Nat.mul_one, Nat.add_assoc,
    Nat.div_eq_of_lt hAll, Nat.mod_eq_of_lt hAll,
    mul_add_div hYW, mul_add_mod hYW, mul_add_div hx, mul_add_mod hx, Nat.div_one]

/-- End-to-end SOK semantic equivalence on polymorphic `TensorVal α`:
    concatenating channel slices `ts` of shapes `[1, dc_i, H, W]` with `dc_i > 0` and
    `sum(dc_i) = cout` via `evalConcat 1 ts` succeeds, yields exact output shape `[1, cout, H, W]`,
    AND for EVERY valid coordinate `(c, y, x)` (`c < cout, y < h, x < w`),
    `out.data` at `[0, c, y, x]` equals `ts[si].data` at `[0, c - c0, y, x]` for the unique
    channel-slice owner `si`! -/
theorem sok_evalConcat_shape_and_elements {α : Type} (h w cout : Nat)
    (hh : h > 0) (hw : w > 0)
    (ts : List (TensorVal α)) (hne : ts ≠ [])
    (hShapes : ∀ t ∈ ts, ∃ dc > 0, t.shape = [1, dc, h, w])
    (hSum : ts.foldl (fun acc t => acc + t.shape.getD 1 0) 0 = cout) :
    ∃ out, evalConcat 1 ts = some out ∧ out.shape = [1, cout, h, w] ∧
      ∀ (c y x : Nat) (hc : c < cout) (hy : y < h) (hx : x < w)
        (hOutLt : c * (h * w) + y * w + x < shapeProd out.shape),
        ∃ si : Nat, ∃ hsi : si < ts.length,
          let c0 := (ts.take si).foldl (fun acc t => acc + t.shape.getD 1 0) 0
          c0 ≤ c ∧ c < c0 + ts[si].shape.getD 1 0 ∧
          ∃ hInLt : (c - c0) * (h * w) + y * w + x < shapeProd ts[si].shape,
            out.data ⟨c * (h * w) + y * w + x, hOutLt⟩ =
            ts[si].data ⟨(c - c0) * (h * w) + y * w + x, hInLt⟩ := by
  cases ts with
  | nil => exact absurd rfl hne
  | cons t0 rest =>
    obtain ⟨dc0, hdc0, ht0⟩ := hShapes t0 List.mem_cons_self
    have hr : t0.shape.length = 4 := by rw [ht0]; rfl
    have hRange4 : List.range 4 = [0, 1, 2, 3] := rfl
    have hPos4 : ∀ {dc}, dc > 0 → [1, dc, h, w].all (· > 0) = true := fun hdc => by
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨Nat.zero_lt_one, hdc, hh, hw⟩
    have ht0Pos : t0.shape.all (· > 0) = true := ht0 ▸ hPos4 hdc0
    have hCompat : (t0 :: rest).all (fun t =>
        t.shape.length == 4 && t.shape.all (· > 0) &&
        (List.range 4).all (fun i => i == 1 || t.shape.getD i 0 == t0.shape.getD i 0)) = true :=
      List.all_eq_true.mpr fun t ht => by
        obtain ⟨dc, hdc, hts⟩ := hShapes t ht
        rw [hRange4, hts, ht0, hPos4 hdc]
        simp only [List.length_cons, List.length_nil, beq_self_eq_true, List.all_cons, List.all_nil,
          List.getD_cons_zero, List.getD_cons_succ, Bool.and_true, Bool.or_true, Bool.true_or]
    have hN0 : 0 < shapeProd t0.shape := by
      rw [ht0]; simp only [shapeProd, Nat.mul_one, Nat.one_mul]; exact Nat.mul_pos hdc0 (Nat.mul_pos hh hw)
    have hOutShape : (List.range 4).map (fun i =>
        if i == 1 then (t0 :: rest).foldl (fun acc t => acc + t.shape.getD 1 0) 0
        else t0.shape.getD i 0) = [1, cout, h, w] := by rw [hSum, hRange4, ht0]; rfl
    unfold evalConcat; dsimp only
    rw [hr, ht0Pos]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hCompat, hN0, ↓reduceDIte]
    refine ⟨_, rfl, hOutShape, fun c y x hc hy hx hOutLt => ?_⟩
    obtain ⟨si, hsi, hlo, hhi, hLook⟩ :=
      concatLookup_channel_slices h w (t0 :: rest) c
        (fun t ht => by obtain ⟨dc, _, hs⟩ := hShapes t ht; exact ⟨dc, hs⟩) (hSum.symm ▸ hc)
    obtain ⟨dcsi, _, hTsi⟩ := hShapes (t0 :: rest)[si] (List.getElem_mem hsi)
    let c0 := ((t0 :: rest).take si).foldl (fun acc t => acc + t.shape.getD 1 0) 0
    have hLoc : c - c0 < dcsi := Nat.sub_lt_left_of_lt_add hlo ((by rw [hTsi]; rfl : (t0 :: rest)[si].shape.getD 1 0 = dcsi) ▸ hhi)
    have hInLt : (c - c0) * (h * w) + y * w + x < shapeProd (t0 :: rest)[si].shape := by
      rw [hTsi]; simp only [shapeProd, Nat.mul_one, Nat.one_mul, Nat.add_assoc]; exact mul_add_lt_mul hLoc (mul_add_lt_mul hy hx)
    refine ⟨si, hsi, hlo, hhi, hInLt, ?_⟩
    dsimp only
    rw [show unflatten _ (c * (h * w) + y * w + x) = [0, c, y, x] by rw [hOutShape]; exact unflatten_4d_eq cout h w c y x hc hy hx,
        show [0, c, y, x].getD 1 0 = c from rfl, hLook]
    dsimp only
    rw [show (List.range 4).map (fun i => if i == 1 then c - c0 else [0, c, y, x].getD i 0) = [0, c - c0, y, x] from rfl]
    have hFlat : flatIndex (t0 :: rest)[si].shape [0, c - c0, y, x] = (c - c0) * (h * w) + y * w + x := by
      rw [hTsi]
      simp only [flatIndex, shapeProd, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.add_assoc]
    simp only [hFlat, hInLt, ↓reduceDIte]; rfl

-- ============================================================================
-- 1C. Backend/Cascade Rolling Strip-Unrolling Index Soundness
-- ============================================================================

/-- Every H-strip (or W-strip) window `stripOutBand full step s` for `s < ceilDiv full step`
    is non-empty and strictly within `[0, full]`. -/
theorem stripOutBand_valid (full step s : Nat) (hFull : full > 0) (hStep : step > 0)
    (hs : s < ceilDiv full step) :
    let (lo, hi) := stripOutBand full step s
    lo < hi ∧ hi ≤ full ∧ hi - lo ≤ step := by
  have _ := hFull
  have hlt := StripHelpers.stripOutBand_lt_full hStep hs
  simp only [stripOutBand]
  exact ⟨Nat.lt_min.mpr ⟨hlt, Nat.lt_add_of_pos_right hStep⟩, Nat.min_le_left _ _,
    Nat.le_trans (Nat.sub_le_sub_right (Nat.min_le_right _ _) _) (Nat.le_of_eq (Nat.add_sub_cancel_left _ _))⟩

/-- Adjacent strips are strictly contiguous: strip `s` ends at the exact row where strip `s + 1` begins. -/
theorem stripOutBand_contiguous (full step s : Nat) (hStep : step > 0)
    (hs : s + 1 < ceilDiv full step) :
    (stripOutBand full step s).2 = (stripOutBand full step (s + 1)).1 := by
  have hNextLt := StripHelpers.stripOutBand_lt_full hStep hs
  rw [Nat.succ_mul] at hNextLt
  simp only [stripOutBand, Nat.succ_mul]
  exact Nat.min_eq_right (Nat.le_of_lt hNextLt)

/-- Distinct strips `s1 < s2` are strictly pairwise disjoint (`hi(s1) ≤ lo(s2)`). -/
theorem stripOutBand_pairwise_disjoint (full step s1 s2 : Nat) (hlt : s1 < s2) :
    (stripOutBand full step s1).2 ≤ (stripOutBand full step s2).1 :=
  Nat.le_trans (Nat.min_le_right _ _) (Nat.succ_mul s1 step ▸ Nat.mul_le_mul_right step hlt)

/-- Exact unique row/column coverage: every output index `r ∈ [0, full)` belongs to
    a UNIQUE strip `s = r / step < ceilDiv full step` with `lo(s) ≤ r < hi(s)`. -/
theorem stripOutBand_unique_coverage (full step r : Nat) (hStep : step > 0) (hr : r < full) :
    let s := r / step
    s < ceilDiv full step ∧
    (stripOutBand full step s).1 ≤ r ∧ r < (stripOutBand full step s).2 ∧
    ∀ s', (stripOutBand full step s').1 ≤ r → r < (stripOutBand full step s').2 → s' = s := by
  intro s
  have hDivMod : s * step + r % step = r := Nat.div_add_mod' r step
  have hModLt : r % step < step := Nat.mod_lt r hStep
  have hsLt : s < ceilDiv full step := by
    rw [StripHelpers.ceilDiv_eq_of_pos full step hStep]
    have h1 : r + 1 + (step - 1) ≤ full + (step - 1) := Nat.add_le_add_right hr (step - 1)
    rw [Nat.add_assoc, Nat.add_sub_of_le hStep, ← Nat.add_sub_assoc hStep] at h1
    have hDiv := Nat.div_le_div_right (c := step) h1
    rwa [Nat.add_div_right r hStep] at hDiv
  refine ⟨hsLt, hDivMod ▸ Nat.le_add_right _ _,
    Nat.lt_min.mpr ⟨hr, hDivMod ▸ Nat.add_lt_add_left hModLt _⟩, fun s' hlo hhi => ?_⟩
  rcases Nat.lt_trichotomy s' s with hlt | rfl | hgt
  · exact absurd hhi (Nat.not_lt.mpr (Nat.le_trans (stripOutBand_pairwise_disjoint full step s' s hlt) (hDivMod ▸ Nat.le_add_right _ _)))
  · rfl
  · exact absurd (Nat.lt_min.mpr ⟨hr, hDivMod ▸ Nat.add_lt_add_left hModLt _⟩)
      (Nat.not_lt.mpr (Nat.le_trans (stripOutBand_pairwise_disjoint full step s s' hgt) hlo))

/-- The sum of strip heights `(hi - lo)` across all `s ∈ [0, ceilDiv full step)` equals `full`. -/
theorem stripOutBand_total_sum (full step : Nat) (hStep : step > 0) :
    ((List.range (ceilDiv full step)).map fun s =>
      (stripOutBand full step s).2 - (stripOutBand full step s).1).sum = full := by
  have hPrefix : ∀ k, ((List.range k).map fun s =>
      (stripOutBand full step s).2 - (stripOutBand full step s).1).sum = min full (k * step) := by
    intro k; induction k with
    | zero => rw [List.range_zero, List.map_nil, List.sum_nil, Nat.zero_mul, Nat.min_eq_right (Nat.zero_le _)]
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, stripOutBand, Nat.succ_mul]
      by_cases h : m * step ≤ full
      · rw [Nat.min_eq_right h, Nat.add_sub_of_le (Nat.le_min.mpr ⟨h, Nat.le_add_right _ _⟩)]
      · have hgt := Nat.le_of_not_le h
        rw [Nat.min_eq_left hgt, Nat.min_eq_left (Nat.le_trans hgt (Nat.le_add_right _ _)),
            Nat.sub_eq_zero_of_le hgt, Nat.add_zero]
  rw [hPrefix]; exact Nat.min_eq_left (StripHelpers.ceilDiv_mul_ge hStep)

private theorem haloInBand_fst (hFull rad lo hi : Nat) :
    (haloInBand hFull rad lo hi).1 = lo - rad := by
  unfold haloInBand; dsimp only
  by_cases h : lo ≥ rad
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]; exact (Nat.sub_eq_zero_of_le (Nat.le_of_not_le h)).symm

/-- Every halo input interval `haloInBand hFull rad lo hi` is non-empty, stays strictly within
    `[0, hFull]`, and encloses `[lo, hi)`. -/
theorem haloInBand_in_bounds (hFull rad lo hi : Nat) (hNonEmpty : lo < hi) (hHi : hi ≤ hFull) :
    let (inLo, inHi) := haloInBand hFull rad lo hi
    inLo ≤ lo ∧ hi ≤ inHi ∧ inLo < inHi ∧ inHi ≤ hFull := by
  have hLo : (haloInBand hFull rad lo hi).1 ≤ lo := haloInBand_fst hFull rad lo hi ▸ Nat.sub_le lo rad
  have hHiLe : hi ≤ (haloInBand hFull rad lo hi).2 := Nat.le_min.mpr ⟨hHi, Nat.le_add_right hi rad⟩
  exact ⟨hLo, hHiLe, Nat.lt_of_le_of_lt hLo (Nat.lt_of_lt_of_le hNonEmpty hHiLe), Nat.min_le_left _ _⟩

/-- Exact 3x3 strip output-height preservation: for `rad = 1`, `lo < hi ≤ hFull`,
    `inH = inHi - inLo` with top padding `pt = stripPadTop lo` and bottom padding
    `pb = stripPadBot hi hFull` satisfies `inH + pt + pb = (hi - lo) + 2` identically! -/
theorem conv3x3_strip_pad_exact_height (hFull lo hi : Nat) (hNonEmpty : lo < hi) (hHi : hi ≤ hFull) :
    let (inLo, inHi) := haloInBand hFull 1 lo hi
    let pt := stripPadTop lo
    let pb := stripPadBot hi hFull
    (inHi - inLo) + pt + pb = (hi - lo) + 2 := by
  have hFst := haloInBand_fst hFull 1 lo hi
  have hInLoLe : (haloInBand hFull 1 lo hi).1 ≤ (haloInBand hFull 1 lo hi).2 :=
    Nat.le_of_lt (haloInBand_in_bounds hFull 1 lo hi hNonEmpty hHi).2.2.1
  have hTop : lo + stripPadTop lo = (lo - 1) + 1 := by
    cases lo with | zero => rfl | succ _ => exact Nat.add_zero _
  have hBot : min hFull (hi + 1) + stripPadBot hi hFull = hi + 1 := by
    by_cases hEq : hi = hFull
    · subst hEq
      simp only [stripPadBot, beq_self_eq_true, ↓reduceIte, Nat.min_eq_left (Nat.le_succ _)]
    · have hLt : hi < hFull := Nat.lt_of_le_of_ne hHi hEq
      simp only [stripPadBot, beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.min_eq_right hLt]
  apply Nat.add_right_cancel (m := (haloInBand hFull 1 lo hi).1)
  have hL : (haloInBand hFull 1 lo hi).2 - (haloInBand hFull 1 lo hi).1 + stripPadTop lo + stripPadBot hi hFull +
      (haloInBand hFull 1 lo hi).1 = hi + 1 + stripPadTop lo := by
    rw [Nat.add_right_comm _ (stripPadBot hi hFull), Nat.add_right_comm _ (stripPadTop lo),
        Nat.sub_add_cancel hInLoLe, Nat.add_right_comm _ (stripPadTop lo)]; exact congrArg (· + stripPadTop lo) hBot
  have hR : (hi - lo) + 2 + (haloInBand hFull 1 lo hi).1 = hi + 1 + stripPadTop lo := by
    rw [hFst, show (hi - lo) + 2 + (lo - 1) = (hi - lo) + ((lo - 1) + 1) + 1 by
          rw [Nat.add_assoc, Nat.add_right_comm 1 1 (lo - 1), Nat.add_comm 1 (lo - 1), ← Nat.add_assoc],
        ← hTop, ← Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt hNonEmpty), Nat.add_right_comm]
  exact hL.trans hR.symm

/-- Exact 3x3 strip boundary tap soundness: for every output row `r ∈ [lo, hi)` and vertical
    kernel tap `dr ∈ {0, 1, 2}`:
    - top-boundary zero padding occurs iff `r = 0 ∧ dr = 0` (matching `stripPadTop lo = 1`),
    - bottom-boundary zero padding occurs iff `r = hFull - 1 ∧ dr = 2` (matching `stripPadBot hi hFull = 1`),
    - every non-padded tap row `r + dr - 1` lies strictly inside `[inLo, inHi) ⊆ [0, hFull)`! -/
theorem conv3x3_strip_tap_in_bounds (hFull lo hi r dr : Nat)
    (hHi : hi ≤ hFull) (hLoR : lo ≤ r) (hRHi : r < hi) (hDr : dr ≤ 2) :
    let (inLo, inHi) := haloInBand hFull 1 lo hi
    (r = 0 ∧ dr = 0 ∧ stripPadTop lo = 1) ∨
    (r + 1 = hFull ∧ dr = 2 ∧ stripPadBot hi hFull = 1) ∨
    (1 ≤ r + dr ∧ inLo ≤ r + dr - 1 ∧ r + dr - 1 < inHi ∧ r + dr - 1 < hFull) := by
  have hInLo : (if lo ≥ 1 then lo - 1 else 0) = lo - 1 := haloInBand_fst hFull 1 lo hi
  have hRF : r < hFull := Nat.lt_of_lt_of_le hRHi hHi
  rcases dr with _ | _ | _ | n
  · cases r with
    | zero => exact Or.inl ⟨rfl, rfl, by rw [Nat.le_zero.mp hLoR]; rfl⟩
    | succ r' =>
      exact Or.inr (Or.inr ⟨Nat.succ_pos _, by rw [hInLo, Nat.add_zero, Nat.add_sub_cancel]; exact Nat.sub_le_sub_right hLoR 1,
        by rw [Nat.add_zero, Nat.add_sub_cancel]; exact Nat.lt_min.mpr ⟨Nat.lt_trans (Nat.lt_succ_self r') hRF, Nat.lt_trans (Nat.lt_succ_self r') (Nat.lt_succ_of_lt hRHi)⟩,
        Nat.lt_trans (Nat.lt_succ_self r') hRF⟩)
  · exact Or.inr (Or.inr ⟨Nat.le_add_left 1 r, by rw [hInLo, Nat.add_sub_cancel]; exact Nat.le_trans (Nat.sub_le lo 1) hLoR,
      by rw [Nat.add_sub_cancel]; exact Nat.lt_min.mpr ⟨hRF, Nat.lt_succ_of_lt hRHi⟩, hRF⟩)
  · by_cases hEnd : r + 1 = hFull
    · exact Or.inr (Or.inl ⟨hEnd, rfl, by simp only [stripPadBot, beq_iff_eq.mpr (Nat.le_antisymm hHi (hEnd ▸ hRHi)), ↓reduceIte]⟩)
    · have hR1Lt : r + 1 < hFull := Nat.lt_of_le_of_ne hRF hEnd
      exact Or.inr (Or.inr ⟨Nat.le_add_left 1 (r + 1), by rw [hInLo, show r + 2 - 1 = r + 1 from rfl]; exact Nat.le_trans (Nat.sub_le lo 1) (Nat.le_trans hLoR (Nat.le_succ r)),
        by rw [show r + 2 - 1 = r + 1 from rfl]; exact Nat.lt_min.mpr ⟨hR1Lt, Nat.succ_lt_succ hRHi⟩, hR1Lt⟩)
  · exact absurd hDr (Nat.not_le.mpr (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos n))))

/-- Rolling halo-stitch height exactness: in `unrollRollingHaloCascade` (`hOut ≥ 2`, `sCount > 1`),
    for every strip `s < sCount`, the stitched tensor height
    `(if s > 0 then 1 else 0) + (y1 - y0) + (if s + 1 < sCount then 1 else 0)` equals the exact
    3x3 halo input height `inHi - inLo` of `haloInBand hFull 1 y0 y1`, and both neighbor halo
    slices (bottom row of strip `s - 1`, top row of strip `s + 1`) are strictly in-bounds! -/
theorem rollingHalo_stitch_bounds (hFull hOut s : Nat) (hFullPos : hFull > 0)
    (hOutGe2 : hOut ≥ 2) (hs : s < ceilDiv hFull hOut) :
    let sCount := ceilDiv hFull hOut
    let (y0, y1) := stripOutBand hFull hOut s
    let (inLo, inHi) := haloInBand hFull 1 y0 y1
    let stitchH := (if s > 0 then 1 else 0) + (y1 - y0) + (if s + 1 < sCount then 1 else 0)
    stitchH = inHi - inLo ∧
    (s > 0 → (stripOutBand hFull hOut (s - 1)).2 - (stripOutBand hFull hOut (s - 1)).1 ≥ 1) ∧
    (s + 1 < sCount → (stripOutBand hFull hOut (s + 1)).2 - (stripOutBand hFull hOut (s + 1)).1 ≥ 1) := by
  let b := stripOutBand hFull hOut s
  have hStepPos : hOut > 0 := Nat.lt_trans Nat.zero_lt_one hOutGe2
  have hCur := stripOutBand_valid hFull hOut s hFullPos hStepPos hs
  refine ⟨?_,
    fun _ => Nat.sub_pos_of_lt (stripOutBand_valid hFull hOut (s - 1) hFullPos hStepPos (Nat.lt_of_le_of_lt (Nat.sub_le s 1) hs)).1,
    fun hn => Nat.sub_pos_of_lt (stripOutBand_valid hFull hOut (s + 1) hFullPos hStepPos hn).1⟩
  have hTopEq : (if s > 0 then 1 else 0) = b.1 - (haloInBand hFull 1 b.1 b.2).1 := by
    rw [haloInBand_fst]; cases s with
    | zero => simp only [Nat.lt_irrefl, ↓reduceIte, b, stripOutBand, Nat.zero_mul, Nat.sub_self]
    | succ s' => simp only [Nat.succ_pos, ↓reduceIte, b, stripOutBand]; exact (Nat.sub_sub_self (Nat.mul_pos (Nat.succ_pos s') hStepPos)).symm
  have hBotIff : (s + 1 < ceilDiv hFull hOut) ↔ b.2 < hFull :=
    ⟨fun hnext => by
       rw [show b.2 = (stripOutBand hFull hOut (s + 1)).1 from stripOutBand_contiguous hFull hOut s hStepPos hnext]
       have hV := stripOutBand_valid hFull hOut (s + 1) hFullPos hStepPos hnext
       exact Nat.lt_of_lt_of_le hV.1 hV.2.1,
     fun hlt => by
       have hNextLt : (s + 1) * hOut < hFull := by
         rw [Nat.succ_mul]
         by_cases hle : hFull ≤ s * hOut + hOut
         · rw [show b.2 = min hFull (s * hOut + hOut) from rfl, Nat.min_eq_left hle] at hlt; exact absurd hlt (Nat.lt_irrefl _)
         · exact Nat.lt_of_not_le hle
       have hCov := (stripOutBand_unique_coverage hFull hOut ((s + 1) * hOut) hStepPos hNextLt).1
       rwa [Nat.mul_div_cancel (s + 1) hStepPos] at hCov⟩
  have hBotEq : (if s + 1 < ceilDiv hFull hOut then 1 else 0) = (haloInBand hFull 1 b.1 b.2).2 - b.2 := by
    by_cases hn : s + 1 < ceilDiv hFull hOut
    · simp only [hn, ↓reduceIte, haloInBand, Nat.min_eq_right (show b.2 + 1 ≤ hFull from hBotIff.mp hn), Nat.add_sub_cancel_left]
    · have hEq : b.2 = hFull := Nat.le_antisymm hCur.2.1 (Nat.le_of_not_lt fun h => hn (hBotIff.mpr h))
      simp only [hn, ↓reduceIte, haloInBand, hEq, Nat.min_eq_left (Nat.le_succ _), Nat.sub_self]
  have hHalo := haloInBand_in_bounds hFull 1 b.1 b.2 hCur.1 hCur.2.1
  rw [hTopEq, hBotEq, show min hFull (s * hOut + hOut) - s * hOut = b.2 - b.1 from rfl]
  exact (congrArg (· + _) (Nat.add_comm _ _ ▸ Nat.sub_add_sub_cancel (Nat.le_of_lt hCur.1) hHalo.1)).trans
    (Nat.add_comm _ _ ▸ Nat.sub_add_sub_cancel hHalo.2.1 (Nat.le_trans hHalo.1 (Nat.le_of_lt hCur.1)))

private theorem rollingHaloLayerLagsAux_spec (radii : Array Nat) :
    ∀ rem l accLag (acc : Array Nat),
      rem = radii.size - l → l ≤ radii.size → acc.size = l →
      (l > 0 → acc[l - 1]! = accLag) →
      (∀ j, j < acc.size → j > 0 →
        acc[j]! = acc[j - 1]! + (if radii[j]! > 0 then 1 else 0)) →
      let res := rollingHaloLayerLagsAux radii l accLag acc
      res.size = radii.size ∧
      ∀ j, j < res.size → j > 0 →
        res[j]! = res[j - 1]! + (if radii[j]! > 0 then 1 else 0) := by
  intro rem; induction rem with
  | zero =>
    intro l accLag acc hrem hl hsz _ hRec
    obtain rfl := eq_of_le_of_sub_eq_zero hl hrem
    have hEq : rollingHaloLayerLagsAux radii radii.size accLag acc = acc := by
      rw [rollingHaloLayerLagsAux, dite_eq_right_of_eq_false (eq_false (Nat.lt_irrefl _))]
    rw [hEq]; exact ⟨hsz, hRec⟩
  | succ r ih =>
    intro l accLag acc hrem _ hsz hLast hRec
    have hlLt : l < radii.size := Nat.lt_of_sub_pos (hrem ▸ Nat.zero_lt_succ r)
    let nextLag := if l > 0 && radii[l] > 0 then accLag + 1 else accLag
    have hEq : rollingHaloLayerLagsAux radii l accLag acc =
        rollingHaloLayerLagsAux radii (l + 1) nextLag (acc.push nextLag) := by
      rw [rollingHaloLayerLagsAux, dite_eq_left_of_eq_true (eq_true hlLt)]
    rw [hEq]
    apply ih (l + 1) nextLag (acc.push nextLag)
      (by rw [Nat.sub_add_eq, ← hrem, Nat.add_sub_cancel]) hlLt (by rw [Array.size_push, hsz])
    · intro _; simp only [Nat.add_sub_cancel]
      rw [getElem!_pos _ l (by rw [Array.size_push, hsz]; exact Nat.lt_succ_self l)]
      cases hsz; exact Array.getElem_push_eq
    · intro j hj hjPos; rw [Array.size_push] at hj
      by_cases hjl : j < acc.size
      · have hjPrev : j - 1 < acc.size := Nat.lt_trans (Nat.sub_lt hjPos Nat.zero_lt_one) hjl
        rw [getElem!_pos _ j (Array.size_push nextLag ▸ Nat.lt_succ_of_lt hjl),
            getElem!_pos _ (j - 1) (Array.size_push nextLag ▸ Nat.lt_succ_of_lt hjPrev),
            Array.getElem_push_lt hjl, Array.getElem_push_lt hjPrev,
            ← getElem!_pos acc j hjl, ← getElem!_pos acc (j - 1) hjPrev]
        exact hRec j hjl hjPos
      · have hjEq := Nat.eq_of_le_of_lt_succ (Nat.le_of_not_lt hjl) hj; subst hjEq
        have hlPos : l > 0 := hsz ▸ hjPos
        have hPrev : acc.size - 1 < acc.size := Nat.sub_lt hjPos Nat.zero_lt_one
        rw [getElem!_pos _ acc.size (Array.size_push nextLag ▸ Nat.lt_succ_self _),
            getElem!_pos _ (acc.size - 1) (Array.size_push nextLag ▸ Nat.lt_succ_of_lt hPrev),
            Array.getElem_push_eq, Array.getElem_push_lt hPrev,
            show acc[acc.size - 1] = accLag by rw [← getElem!_pos acc (acc.size - 1) hPrev, hsz]; exact hLast hlPos,
            hsz, getElem!_pos radii l hlLt]
        by_cases hRad : radii[l] > 0
        · simp only [nextLag, hlPos, hRad, decide_true, Bool.and_true, ↓reduceIte]
        · simp only [nextLag, hlPos, hRad, decide_true, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

/-- Exact size and recurrence of `Vane.Backend.Cascade.rollingHaloLayerLags` (called directly by
    `unrollRollingHaloCascade`). -/
theorem rollingHaloLayerLags_spec (radii : Array Nat) :
    (rollingHaloLayerLags radii).size = radii.size ∧
    ∀ l, l < radii.size → l > 0 →
      (rollingHaloLayerLags radii)[l]! =
        (rollingHaloLayerLags radii)[l - 1]! + (if radii[l]! > 0 then 1 else 0) := by
  unfold rollingHaloLayerLags
  have h := rollingHaloLayerLagsAux_spec radii radii.size 0 0 (Array.mkEmpty radii.size)
    rfl (Nat.zero_le _) rfl (fun h0 => False.elim (Nat.lt_irrefl 0 h0))
    (fun _ h => False.elim (Nat.not_lt_zero _ h))
  exact ⟨h.1, fun l hl hlPos => h.2 l (h.1 ▸ hl) hlPos⟩

/-- Wavefront def-before-use soundness directly on `rollingHaloLayerLags` & `rollingHaloWave`
    (called by `unrollRollingHaloCascade`):
    for any layer `l > 0` (`l < radii.size`) executing strip `s` at `(wave = rollingHaloWave lags l s, layer = l)`:
    - when `radii[l] = 0`, strip `s` of layer `l - 1` ran at the same wave with strictly earlier layer `l - 1 < l`;
    - when `radii[l] > 0`, strips `s - 1` (if `s > 0`), `s`, and `s + 1` of layer `l - 1` ALL ran
      strictly earlier in lexicographic `(wave, layer)` order! -/
theorem rollingHalo_wavefront_def_before_use (radii : Array Nat) (l s : Nat)
    (hlPos : l > 0) (hlLt : l < radii.size) :
    let lags := rollingHaloLayerLags radii
    let curWave := rollingHaloWave lags l s
    (radii[l]! = 0 → rollingHaloWave lags (l - 1) s = curWave ∧ l - 1 < l) ∧
    (radii[l]! > 0 →
      (s > 0 → rollingHaloWave lags (l - 1) (s - 1) < curWave) ∧
      (rollingHaloWave lags (l - 1) s < curWave) ∧
      (rollingHaloWave lags (l - 1) (s + 1) = curWave ∧ l - 1 < l)) := by
  have hRec := (rollingHaloLayerLags_spec radii).2 l hlLt hlPos
  have hlPrev : l - 1 < l := Nat.sub_lt hlPos Nat.zero_lt_one
  dsimp only [rollingHaloWave]
  refine ⟨fun h0 => ?_, fun hpos => ?_⟩
  · rw [hRec]; simp only [h0, Nat.lt_irrefl, ↓reduceIte, Nat.add_zero]; exact ⟨trivial, hlPrev⟩
  · rw [hRec]; simp only [hpos, ↓reduceIte]
    exact ⟨fun hs => Nat.lt_trans (Nat.add_lt_add_right (Nat.sub_lt hs Nat.zero_lt_one) _) (Nat.lt_succ_self _),
      Nat.lt_succ_self _, (Nat.add_right_comm s 1 _).trans (Nat.add_assoc s _ 1), hlPrev⟩

/-- W/sequence strip 64B DMA alignment soundness: whenever `stripW % 32 = 0`, every W-strip
    destination byte offset `2 * (stripOutBand wFull stripW s).1` is 64-byte aligned. -/
theorem wStrip_byteOffset_aligned_64 (wFull stripW s : Nat) (hAlign : stripW % 32 = 0) :
    (2 * (stripOutBand wFull stripW s).1) % 64 = 0 := by
  simp only [stripOutBand]; rw [Nat.mul_left_comm]
  exact mul_mod_zero_of_right (by rw [show (64 : Nat) = 2 * 32 from rfl, Nat.mul_mod_mul_left, hAlign])

end Vane.Proofs.BackendPass
