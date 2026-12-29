module

import Vane.Proofs.E2E.SimExtendedBase
import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers

public import Vane.Proofs.E2E.SimExtendedHelpers.StateRel

public section

/-!
# Extended Views Helpers (`Vane.Proofs.E2E.SimExtendedViews.Helpers`)

Shape / axis / split-size helpers, rank-5 symbolic-view creation, and packed transpose/slice validity. Split from `Vane.Proofs.E2E.SimExtendedViews`.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Proofs.ProofHelpers


-- ============================================================================
-- 1. General Legacy-Step Lift Helpers
-- ============================================================================

theorem array_toList_get0_mem {α : Type} [Inhabited α] {a : Array α} (h : a.size = 1) :
    a[0]! ∈ a.toList := by
  have h0 : 0 < a.size := by omega
  have hEq : a[0]! = a[0]'h0 := by simp [getElem!_pos a 0 h0]
  rw [hEq]
  exact Array.getElem_mem_toList h0


theorem resolveOnnxReshapeShape_props {allowZero : Nat} {inShape outShape : List Nat}
    {shapeVals : Array Int} (h : resolveOnnxReshapeShape allowZero inShape shapeVals = .ok outShape) :
    outShape.all (· > 0) = true ∧ shapeProd outShape = shapeProd inShape := by
  unfold resolveOnnxReshapeShape at h
  obtain ⟨⟨rawResolved, negOneIdx?, knownProd⟩, _, h1⟩ := except_bind_ok h
  have hTail : ∀ (oSh : List Nat),
      (if (!oSh.all (· > 0)) = true then
        throw s!"Reshape: non-positive resolved output shape {oSh}" >>= fun (_ : PUnit) =>
          if (shapeProd oSh != shapeProd inShape) = true then
            throw s!"Reshape: element count mismatch {inShape} ({shapeProd inShape}) -> {oSh} ({shapeProd oSh})" >>= fun (_ : PUnit) => pure oSh
          else pure oSh
      else if (shapeProd oSh != shapeProd inShape) = true then
        throw s!"Reshape: element count mismatch {inShape} ({shapeProd inShape}) -> {oSh} ({shapeProd oSh})" >>= fun (_ : PUnit) => pure oSh
      else pure oSh) = Except.ok outShape →
      outShape.all (· > 0) = true ∧ shapeProd outShape = shapeProd inShape := by
    intro oSh hT
    obtain ⟨hPosF, hT1⟩ := except_ite_throw_any hT
    obtain ⟨hProdF, hT2⟩ := except_ite_throw_any hT1
    cases hT2
    have hPos : outShape.all (· > 0) = true := by
      cases hA : outShape.all (· > 0) with | true => rfl | false => simp [hA] at hPosF
    exact ⟨hPos, by simpa [bne_eq_false_iff_eq] using hProdF⟩
  cases negOneIdx? with
  | none => exact hTail rawResolved h1
  | some p =>
    dsimp only at h1
    obtain ⟨_, h1a⟩ := except_ite_throw_any h1
    obtain ⟨_, h1b⟩ := except_ite_throw_any h1a
    exact hTail (rawResolved.set p (shapeProd inShape / knownProd)) h1b


private theorem insertSortedNat_mem (x : Nat) (l : List Nat) (a : Nat) :
    a ∈ insertSortedNat x l ↔ a = x ∨ a ∈ l := by
  induction l with
  | nil => simp [insertSortedNat]
  | cons y ys ih =>
    unfold insertSortedNat
    by_cases h : x < y
    · simp only [h, ↓reduceIte, List.mem_cons]
    · simp only [h, ↓reduceIte, List.mem_cons, ih]
      exact ⟨fun h1 => by rcases h1 with rfl | rfl | h2; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr h2),
             fun h1 => by rcases h1 with rfl | rfl | h2; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr h2)⟩


private theorem insertSortedNat_length (x : Nat) (l : List Nat) :
    (insertSortedNat x l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    unfold insertSortedNat
    by_cases h : x < y
    · simp only [h, ↓reduceIte, List.length_cons]
    · simp only [h, ↓reduceIte, List.length_cons, ih]


private theorem insertSortedNat_nodup {x : Nat} {l : List Nat} (hx : x ∉ l) (hNd : l.Nodup) :
    (insertSortedNat x l).Nodup := by
  induction l with
  | nil => simp [insertSortedNat]
  | cons y ys ih =>
    obtain ⟨hy, hys⟩ := List.nodup_cons.mp hNd
    have hNe : x ≠ y := fun h => hx (h ▸ List.mem_cons_self)
    have hxYs : x ∉ ys := fun h => hx (List.mem_cons_of_mem _ h)
    unfold insertSortedNat
    by_cases h : x < y
    · simp only [h, ↓reduceIte, List.nodup_cons]; exact ⟨hx, hy, hys⟩
    · simp only [h, ↓reduceIte, List.nodup_cons]
      exact ⟨fun hIn => by rcases (insertSortedNat_mem x ys y).mp hIn with rfl | hM; exact hNe rfl; exact hy hM,
             ih hxYs hys⟩


theorem normalizeSortUniqueAxesAux_props (opName : String) (rank : Nat)
    (seen : List Nat) (raw : List Int) {out : List Nat}
    (hSeenNd : seen.Nodup) (hSeenLt : ∀ a ∈ seen, a < rank)
    (hOk : normalizeSortUniqueAxesAux opName rank seen raw = .ok out) :
    out.Nodup ∧ (∀ a ∈ out, a < rank) ∧ out.length = seen.length + raw.length := by
  induction raw generalizing seen with
  | nil => cases hOk; exact ⟨hSeenNd, hSeenLt, by simp⟩
  | cons aRaw rest ih =>
    unfold normalizeSortUniqueAxesAux at hOk
    dsimp only at hOk
    by_cases hBad : (decide ((if aRaw < 0 then aRaw + (rank : Int) else aRaw) < 0) ||
        decide ((if aRaw < 0 then aRaw + (rank : Int) else aRaw) ≥ (rank : Int))) = true
    · simp only [hBad, ↓reduceIte] at hOk; cases hOk
    · have hBadF := Bool.eq_false_iff.mpr hBad
      simp only [hBadF, Bool.false_eq_true, ↓reduceIte] at hOk
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hBadF
      by_cases hDup : seen.contains (if aRaw < 0 then aRaw + (rank : Int) else aRaw).toNat = true
      · simp only [hDup, ↓reduceIte] at hOk; cases hOk
      · have hDupF := Bool.eq_false_iff.mpr hDup
        simp only [hDupF, Bool.false_eq_true, ↓reduceIte] at hOk
        have hNotMem : (if aRaw < 0 then aRaw + (rank : Int) else aRaw).toNat ∉ seen := fun hIn =>
          hDup (List.contains_iff_mem.mpr hIn)
        have hAxLt : (if aRaw < 0 then aRaw + (rank : Int) else aRaw).toNat < rank := by omega
        have hInsNd := insertSortedNat_nodup hNotMem hSeenNd
        have hInsLt : ∀ a ∈ insertSortedNat (if aRaw < 0 then aRaw + (rank : Int) else aRaw).toNat seen, a < rank := by
          intro a ha
          rcases (insertSortedNat_mem _ _ _).mp ha with rfl | hM
          · exact hAxLt
          · exact hSeenLt a hM
        obtain ⟨hNd, hLt, hLen⟩ := ih _ hInsNd hInsLt hOk
        refine ⟨hNd, hLt, ?_⟩
        rw [hLen, insertSortedNat_length]; simp; omega


private theorem filter_range_step_mem_v {idx rem : Nat} {axes : List Nat}
    (hNd : axes.Nodup) (hMem : idx ∈ axes) :
    (axes.filter (fun a => decide (idx ≤ a) && decide (a < idx + (rem + 1)))).length =
      (axes.filter (fun a => decide (idx + 1 ≤ a) && decide (a < idx + 1 + rem))).length + 1 := by
  induction axes with
  | nil => cases hMem
  | cons hd tl ih =>
    obtain ⟨hHdNot, hTlNd⟩ := List.nodup_cons.mp hNd
    rcases List.mem_cons.mp hMem with rfl | hInTl
    · have hEqTail : tl.filter (fun a => decide (idx ≤ a) && decide (a < idx + (rem + 1))) =
          tl.filter (fun a => decide (idx + 1 ≤ a) && decide (a < idx + 1 + rem)) := by
        apply List.filter_congr; intro a ha
        have hNe : a ≠ idx := fun h => hHdNot (h ▸ ha)
        by_cases h1 : idx + 1 ≤ a
        · by_cases h2 : a < idx + 1 + rem
          · have hA1 : idx ≤ a := by omega
            have hA2 : a < idx + (rem + 1) := by omega
            simp [h1, h2, hA1, hA2]
          · have hA2 : ¬(a < idx + (rem + 1)) := by omega
            simp [h1, h2, hA2]
        · by_cases h2 : a < idx + 1 + rem
          · have hA1 : ¬(idx ≤ a) := by omega
            simp [h1, h2, hA1]
          · have hA2 : ¬(a < idx + (rem + 1)) := by omega
            simp [h1, h2, hA2]
      have hT : (decide (idx ≤ idx) && decide (idx < idx + (rem + 1))) = true := by simp
      have hF : (decide (idx + 1 ≤ idx) && decide (idx < idx + 1 + rem)) = false := by
        have hN : ¬(idx + 1 ≤ idx) := by omega
        simp [hN]
      simp only [List.filter_cons, hT, hF, ↓reduceIte, Bool.false_eq_true, List.length_cons, hEqTail]
    · have hNe : hd ≠ idx := fun h => hHdNot (h ▸ hInTl)
      have hSame : (decide (idx ≤ hd) && decide (hd < idx + (rem + 1))) =
          (decide (idx + 1 ≤ hd) && decide (hd < idx + 1 + rem)) := by
        by_cases h1 : idx + 1 ≤ hd
        · by_cases h2 : hd < idx + 1 + rem
          · have hA1 : idx ≤ hd := by omega
            have hA2 : hd < idx + (rem + 1) := by omega
            simp [h1, h2, hA1, hA2]
          · have hA2 : ¬(hd < idx + (rem + 1)) := by omega
            simp [h1, h2, hA2]
        · by_cases h2 : hd < idx + 1 + rem
          · have hA1 : ¬(idx ≤ hd) := by omega
            simp [h1, h2, hA1]
          · have hA2 : ¬(hd < idx + (rem + 1)) := by omega
            simp [h1, h2, hA2]
      simp only [List.filter_cons, hSame]
      split
      · simp only [List.length_cons, ih hTlNd hInTl]
      · exact ih hTlNd hInTl


private theorem filter_nodup_range_le_v (l : List Nat) (lo n : Nat) (hNd : l.Nodup) :
    (l.filter (fun a => decide (lo ≤ a) && decide (a < lo + n))).length ≤ n := by
  induction n generalizing lo with
  | zero =>
    have hEmpty : l.filter (fun a => decide (lo ≤ a) && decide (a < lo + 0)) = [] := by
      rw [List.filter_eq_nil_iff]; intro a _; simp
    rw [hEmpty]; exact Nat.zero_le 0
  | succ n' ihn =>
    by_cases hLo : lo ∈ l
    · rw [filter_range_step_mem_v (rem := n') hNd hLo]
      exact Nat.succ_le_succ (ihn (lo + 1))
    · have hEq : l.filter (fun a => decide (lo ≤ a) && decide (a < lo + (n' + 1))) =
          l.filter (fun a => decide (lo + 1 ≤ a) && decide (a < lo + 1 + n')) := by
        apply List.filter_congr; intro a ha
        have hNe : a ≠ lo := fun h => hLo (h ▸ ha)
        by_cases h1 : lo + 1 ≤ a <;> by_cases h2 : a < lo + 1 + n' <;> simp [h1, h2] <;> omega
      rw [hEq]; exact Nat.le_trans (ihn (lo + 1)) (Nat.le_succ _)


theorem shapeProd_insertUnitAxesAux_v (idx : Nat) (axes : List Nat) (rem : Nat)
    (inDims : List Nat) (hNd : axes.Nodup)
    (hCnt : (axes.filter (fun a => decide (idx ≤ a) && decide (a < idx + rem))).length + inDims.length = rem) :
    shapeProd (insertUnitAxesAux idx axes rem inDims) = shapeProd inDims := by
  induction rem generalizing idx inDims with
  | zero =>
    have hNil : inDims = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hNil; rfl
  | succ rem ih =>
    unfold insertUnitAxesAux
    by_cases hCont : axes.contains idx = true
    · simp only [hCont, ↓reduceIte]
      have hMem : idx ∈ axes := List.contains_iff_mem.mp hCont
      have hStep := filter_range_step_mem_v (rem := rem) hNd hMem
      simp only [shapeProd, Nat.one_mul]
      exact ih (idx + 1) inDims (by omega)
    · have hContF := Bool.eq_false_iff.mpr hCont
      simp only [hContF, Bool.false_eq_true, ↓reduceIte]
      have hNotMem : idx ∉ axes := fun h => hCont (List.contains_iff_mem.mpr h)
      have hFiltEq : axes.filter (fun a => decide (idx ≤ a) && decide (a < idx + (rem + 1))) =
          axes.filter (fun a => decide (idx + 1 ≤ a) && decide (a < idx + 1 + rem)) := by
        apply List.filter_congr; intro a ha
        have hNe : a ≠ idx := fun h => hNotMem (h ▸ ha)
        by_cases h1 : idx + 1 ≤ a <;> by_cases h2 : a < idx + 1 + rem <;> simp [h1, h2] <;> omega
      rw [hFiltEq] at hCnt
      have hLenLe := filter_nodup_range_le_v axes (idx + 1) rem hNd
      cases inDims with
      | nil => simp at hCnt; omega
      | cons d ds =>
        simp only [List.length_cons] at hCnt
        simp only [shapeProd]
        rw [ih (idx + 1) ds (by omega)]


theorem insertUnitAxesAux_all_pos (idx : Nat) (axes : List Nat) (rem : Nat)
    (inDims : List Nat) (hPos : inDims.all (· > 0) = true) :
    (insertUnitAxesAux idx axes rem inDims).all (· > 0) = true := by
  induction rem generalizing idx inDims with
  | zero => rfl
  | succ r ih =>
    unfold insertUnitAxesAux
    by_cases hC : axes.contains idx = true
    · simp only [hC, ↓reduceIte, List.all_cons]
      exact ih (idx + 1) inDims hPos
    · simp only [Bool.eq_false_iff.mpr hC, Bool.false_eq_true, ↓reduceIte]
      cases inDims with
      | nil => rfl
      | cons d ds =>
        simp only [List.all_cons, Bool.and_eq_true] at hPos ⊢
        exact ⟨hPos.1, ih (idx + 1) ds hPos.2⟩


private theorem list_foldl_add_eq_sum (l : List Nat) (acc : Nat) :
    l.foldl (· + ·) acc = acc + l.sum := by
  induction l generalizing acc with
  | nil => simp
  | cons a rest ih => simp [List.foldl, List.sum_cons, ih, Nat.add_assoc]


private theorem computeEqualSplitSizes18_sum (chunk rem n : Nat) {sizes : List Nat}
    (h : computeEqualSplitSizes18 chunk rem n = .ok sizes) :
    sizes.sum = rem := by
  induction n generalizing rem sizes with
  | zero =>
    unfold computeEqualSplitSizes18 at h
    split at h
    · rename_i hZ; cases h; simp [beq_iff_eq.mp hZ]
    · cases h
  | succ n ih =>
    unfold computeEqualSplitSizes18 at h
    dsimp only at h
    split at h
    · cases h
    · obtain ⟨tail, hTail, hPure⟩ := except_bind_ok h
      cases hPure
      have hSub := ih (rem - min chunk rem) hTail
      simp only [List.sum_cons, hSub]
      have hLe : min chunk rem ≤ rem := Nat.min_le_right chunk rem
      omega


private theorem list_sum_replicate_nat (k sz : Nat) :
    (List.replicate k sz).sum = k * sz := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul]; omega


theorem resolveOnnxSplitSizes_sum {opset : Int} {dim k : Nat}
    {numOutputs? : Option Int} {splitVals? : Option (Array Int)} {sizes : List Nat}
    (h : resolveOnnxSplitSizes opset dim k numOutputs? splitVals? = .ok sizes) :
    sizes.sum = dim := by
  unfold resolveOnnxSplitSizes at h
  obtain ⟨hKNe0, h1⟩ := except_ite_throw_any h
  have hKPos : 0 < k := by
    have : k ≠ 0 := by simpa [beq_iff_eq] using hKNe0
    omega
  have hTail : (match splitVals? with
      | some vals => do
        if vals.size != k then
          throw s!"Split: split input length {vals.size} != output count {k}"
        let sizes ← parsePositiveSplitSizes vals.toList
        let total := sizes.foldl (· + ·) 0
        if total != dim then
          throw s!"Split: sum of split sizes ({total}) != axis dimension ({dim})"
        pure sizes
      | none => do
        if opset >= 18 then
          if numOutputs?.isNone then
            throw s!"Split (opset {opset} >= 18): requires either 'split' input or 'num_outputs' attribute"
          let chunk := (dim + k - 1) / k
          computeEqualSplitSizes18 chunk dim k
        else
          if dim % k != 0 then
            throw s!"Split (opset {opset} < 18): axis dimension {dim} is not evenly divisible by {k}"
          let sz := dim / k
          if sz == 0 then
            throw s!"Split: zero output size for dim={dim}, outputs={k}"
          pure (List.replicate k sz)) = Except.ok sizes →
      sizes.sum = dim := by
    intro h2
    cases splitVals? with
    | some vals =>
      dsimp only at h2
      obtain ⟨_, h3⟩ := except_ite_throw_any h2
      obtain ⟨szs, _, h4⟩ := except_bind_ok h3
      obtain ⟨hTot, h5⟩ := except_ite_throw_any h4
      cases h5
      have hEq : List.foldl (· + ·) 0 sizes = dim := by simpa [bne_eq_false_iff_eq] using hTot
      simpa [list_foldl_add_eq_sum] using hEq
    | none =>
      dsimp only at h2
      by_cases h18 : opset >= 18
      · simp only [h18, ↓reduceIte] at h2
        obtain ⟨_, h3⟩ := except_ite_throw_any h2
        exact computeEqualSplitSizes18_sum _ dim k h3
      · simp only [h18, ↓reduceIte] at h2
        obtain ⟨hMod, h3⟩ := except_ite_throw_any h2
        obtain ⟨_, h4⟩ := except_ite_throw_any h3
        cases h4
        have hMod0 : dim % k = 0 := by simpa [bne_eq_false_iff_eq] using hMod
        rw [list_sum_replicate_nat]
        have hDiv := Nat.div_add_mod dim k
        omega
  cases numOutputs? with
  | none => exact hTail h1
  | some nOut =>
    dsimp only at h1
    obtain ⟨_, h1a⟩ := except_ite_throw_any h1
    obtain ⟨_, h1b⟩ := except_ite_throw_any h1a
    exact hTail h1b


-- ============================================================================
-- 2. Rank-5 Symbolic View Creation & 5D Index Bijection Helpers
-- ============================================================================

theorem mkRank5ReshapeSymView_valid
    {baseVid nextVid : Nat} {baseSh outShape : List Nat}
    {envCore : Env CoreQuantScalar} {baseTv tvIn tvOut : TensorVal UInt16}
    (hRsh : evalReshape outShape.toArray tvIn = some tvOut)
    (hBaseLt : baseVid < nextVid)
    (hBaseDims : (onnxShapeToDims? baseSh).isSome = true)
    (hBaseCore : envCore baseVid = some (liftFp16Tensor baseTv))
    (hBaseSh : baseTv.shape = onnxShapeToCoreShape baseSh)
    (hProdEq : shapeProd tvIn.shape = shapeProd baseSh)
    (hDataIn : ∀ (i : Nat) (h1 : i < shapeProd tvIn.shape) (h2 : i < shapeProd baseTv.shape),
      tvIn.data ⟨i, h1⟩ = baseTv.data ⟨i, h2⟩) :
    SymViewValid (mkRank5ReshapeSymView baseVid baseSh outShape) tvOut nextVid envCore := by
  unfold evalReshape at hRsh
  split at hRsh
  · rename_i hP
    split at hRsh
    · rename_i hPos
      simp only [Option.some.injEq] at hRsh; subst hRsh
      have hPosL : outShape.all (· > 0) = true := by simpa [Array.all_toList] using hPos
      have hProdOut : shapeProd outShape = shapeProd baseSh := by
        simpa [List.toList_toArray] using hP.trans hProdEq
      have hDataOut : ∀ (i : Nat) (h1 : i < shapeProd outShape) (h2 : i < shapeProd baseTv.shape),
          tvIn.data ⟨i, hP ▸ h1⟩ = baseTv.data ⟨i, h2⟩ :=
        fun i h1 h2 => hDataIn i (hP ▸ h1) h2
      unfold mkRank5ReshapeSymView
      split
      · rename_i s0 d s k h dh
        split
        · rename_i hCond
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
          rcases hCond with ⟨⟨⟨⟨⟨rfl, hs⟩, hk⟩, hh⟩, hdh⟩, rfl⟩
          exact ⟨rfl, hs, hk, hh, hdh, Or.inl rfl, hBaseLt, hBaseDims, baseTv, hBaseCore, hBaseSh, hDataOut⟩
        · exact ⟨rfl, hProdOut, hPosL, hBaseLt, hBaseDims, baseTv, hBaseCore, hBaseSh, hDataOut⟩
      · rename_i s0 d s k h dh
        split
        · rename_i hCond
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
          rcases hCond with ⟨⟨⟨⟨⟨rfl, hs⟩, hk⟩, hh⟩, hdh⟩, rfl⟩
          exact ⟨rfl, hs, hk, hh, hdh, Or.inr rfl, hBaseLt, hBaseDims, baseTv, hBaseCore, hBaseSh, hDataOut⟩
        · exact ⟨rfl, hProdOut, hPosL, hBaseLt, hBaseDims, baseTv, hBaseCore, hBaseSh, hDataOut⟩
      · exact ⟨rfl, hProdOut, hPosL, hBaseLt, hBaseDims, baseTv, hBaseCore, hBaseSh, hDataOut⟩
    · cases hRsh
  · cases hRsh


private theorem flatIndex_5d_eq (d0 d1 d2 d3 d4 i0 i1 i2 i3 i4 : Nat) :
    flatIndex [d0, d1, d2, d3, d4] [i0, i1, i2, i3, i4] =
      (((i0 * d1 + i1) * d2 + i2) * d3 + i3) * d4 + i4 := by
  simp only [flatIndex, shapeProd, Nat.mul_one, Nat.add_zero]
  have h1 : (((i0 * d1 + i1) * d2 + i2) * d3 + i3) * d4 =
      i0 * (d1 * (d2 * (d3 * d4))) + i1 * (d2 * (d3 * d4)) + i2 * (d3 * d4) + i3 * d4 := by
    simp only [Nat.add_mul, Nat.mul_assoc]
  omega


private theorem unflatten_5d_eq {d0 d1 d2 d3 d4 i0 i1 i2 i3 i4 : Nat}
    (_h0 : i0 < d0) (h1 : i1 < d1) (h2 : i2 < d2) (h3 : i3 < d3) (h4 : i4 < d4) :
    unflatten [d0, d1, d2, d3, d4] ((((i0 * d1 + i1) * d2 + i2) * d3 + i3) * d4 + i4) =
      [i0, i1, i2, i3, i4] := by
  have hd4 : 0 < d4 := by omega
  have hd3 : 0 < d3 := by omega
  have hd2 : 0 < d2 := by omega
  have hd1 : 0 < d1 := by omega
  have hS34 : i3 * d4 + i4 < d3 * d4 := by
    have := Nat.mul_le_mul_right d4 h3; rw [Nat.succ_mul] at this; omega
  have hS234 : (i2 * d3 + i3) * d4 + i4 < d2 * (d3 * d4) := by
    have := Nat.mul_le_mul_right (d3 * d4) h2; rw [Nat.succ_mul] at this
    rw [Nat.add_mul, Nat.mul_assoc]; omega
  have hS1234 : ((i1 * d2 + i2) * d3 + i3) * d4 + i4 < d1 * (d2 * (d3 * d4)) := by
    have := Nat.mul_le_mul_right (d2 * (d3 * d4)) h1; rw [Nat.succ_mul] at this
    simp only [Nat.add_mul, Nat.mul_assoc] at hS234 ⊢; omega
  simp only [unflatten, shapeProd, Nat.mul_one]
  have hE0 : (((i0 * d1 + i1) * d2 + i2) * d3 + i3) * d4 + i4 =
      d1 * (d2 * (d3 * d4)) * i0 + (((i1 * d2 + i2) * d3 + i3) * d4 + i4) := by
    simp only [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm i0]; omega
  rw [hE0, Nat.mul_add_div (Nat.mul_pos hd1 (Nat.mul_pos hd2 (Nat.mul_pos hd3 hd4))),
      Nat.div_eq_of_lt hS1234, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hS1234]
  have hE1 : ((i1 * d2 + i2) * d3 + i3) * d4 + i4 =
      d2 * (d3 * d4) * i1 + ((i2 * d3 + i3) * d4 + i4) := by
    simp only [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm i1]; omega
  rw [hE1, Nat.mul_add_div (Nat.mul_pos hd2 (Nat.mul_pos hd3 hd4)),
      Nat.div_eq_of_lt hS234, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hS234]
  have hE2 : (i2 * d3 + i3) * d4 + i4 = d3 * d4 * i2 + (i3 * d4 + i4) := by
    simp only [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm i2]; omega
  rw [hE2, Nat.mul_add_div (Nat.mul_pos hd3 hd4),
      Nat.div_eq_of_lt hS34, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hS34]
  rw [Nat.mul_comm i3 d4, Nat.mul_add_div hd4, Nat.div_eq_of_lt h4, Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt h4, Nat.div_one]


theorem evalTranspose_packedReshape_valid
    {baseVid nextVid s k h dh : Nat} {baseSh : List Nat}
    {envCore : Env CoreQuantScalar} {tvIn : TensorVal UInt16}
    {batchFirst swapSH : Bool} {perm : Array Nat}
    (hValid : SymViewValid (.packedReshape baseVid baseSh s k h dh) tvIn nextVid envCore)
    (hPerm :
      (batchFirst = false ∧ swapSH = true ∧ perm = #[2, 0, 3, 1, 4]) ∨
      (batchFirst = false ∧ swapSH = false ∧ perm = #[2, 0, 1, 3, 4]) ∨
      (batchFirst = true ∧ swapSH = true ∧ perm = #[0, 2, 3, 1, 4]) ∨
      (batchFirst = true ∧ swapSH = false ∧ perm = #[0, 2, 1, 3, 4])) :
    ∃ tvOut : TensorVal UInt16,
      evalTranspose perm tvIn = some tvOut ∧
      SymViewValid (.packedPermuted baseVid baseSh s k h dh batchFirst swapSH) tvOut nextVid envCore ∧
      (∀ idx, isF16NaN (tvIn.data idx) = false → True) ∧
      ((∀ idx, isF16NaN (tvIn.data idx) = false) → ∀ idx, isF16NaN (tvOut.data idx) = false) := by
  rcases hValid with ⟨hTvSh, hs, hk, hh, hdh, hBSh, hBaseLt, hBaseDims, baseTv, hBaseCore, hBaseSh, hDataIn⟩
  dsimp only [OnnxSymView.shape] at hTvSh
  have hInPos : 0 < shapeProd tvIn.shape := by
    rw [hTvSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
    exact Nat.mul_pos hs (Nat.mul_pos hk (Nat.mul_pos hh hdh))
  have hVp : isValidPerm perm = true ∧ perm.size = 5 := by
    rcases hPerm with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      exact ⟨by unfold isValidPerm; rw [← Array.all_toList]; rfl, rfl⟩
  have hCond : (isValidPerm perm && perm.size == tvIn.shape.length && tvIn.shape.all (· > 0)) = true := by
    rw [hTvSh, hVp.1, hVp.2]; simp [hs, hk, hh, hdh]
  have hEv : ∃ tvOut, evalTranspose perm tvIn = some tvOut ∧
      tvOut.shape = (OnnxSymView.packedPermuted baseVid baseSh s k h dh batchFirst swapSH).shape ∧
      ((∀ idx, isF16NaN (tvIn.data idx) = false) → ∀ idx, isF16NaN (tvOut.data idx) = false) ∧
      ∀ (ki si hi di : Nat), ki < k → si < s → hi < h → di < dh →
        let outFlat := if swapSH then ((ki * h + hi) * s + si) * dh + di else ((ki * s + si) * h + hi) * dh + di
        let inFlat := ((si * k + ki) * h + hi) * dh + di
        ∀ (h1 : outFlat < shapeProd tvOut.shape) (h2 : inFlat < shapeProd tvIn.shape),
          tvOut.data ⟨outFlat, h1⟩ = tvIn.data ⟨inFlat, h2⟩ := by
    have hOutSh : transposeShape tvIn.shape perm =
        (OnnxSymView.packedPermuted baseVid baseSh s k h dh batchFirst swapSH).shape := by
      rw [hTvSh]
      rcases hPerm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rfl
    unfold evalTranspose
    simp only [hCond, ↓reduceIte, hInPos, ↓reduceDIte]
    refine ⟨_, rfl, hOutSh, fun hNN idx => by dsimp only; split <;> exact hNN _, ?_⟩
    intro ki si hi di hki hsi hhi hdi h1 h2
    dsimp only
    let outFlat := if swapSH then ((ki * h + hi) * s + si) * dh + di else ((ki * s + si) * h + hi) * dh + di
    let inFlat := ((si * k + ki) * h + hi) * dh + di
    have hSrcFlat : flatIndex tvIn.shape
        ((List.range tvIn.shape.length).map fun a =>
          (unflatten (transposeShape tvIn.shape perm) outFlat).getD ((invPerm perm).getD a 0) 0) = inFlat := by
      rw [hOutSh, hTvSh]
      rcases hPerm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · have hOf : outFlat = ((((ki * 1 + 0) * h + hi) * s + si) * dh + di) := by simp [outFlat]
        dsimp only [OnnxSymView.shape, inFlat]
        rw [hOf, unflatten_5d_eq hki Nat.zero_lt_one hhi hsi hdi]
        have hInv : invPerm #[2, 0, 3, 1, 4] = #[1, 3, 0, 2, 4] := rfl
        rw [hInv]; simp [List.range_succ, flatIndex_5d_eq]
      · have hOf : outFlat = ((((ki * 1 + 0) * s + si) * h + hi) * dh + di) := by simp [outFlat]
        dsimp only [OnnxSymView.shape, inFlat]
        rw [hOf, unflatten_5d_eq hki Nat.zero_lt_one hsi hhi hdi]
        have hInv : invPerm #[2, 0, 1, 3, 4] = #[1, 2, 0, 3, 4] := rfl
        rw [hInv]; simp [List.range_succ, flatIndex_5d_eq]
      · have hOf : outFlat = ((((0 * k + ki) * h + hi) * s + si) * dh + di) := by simp [outFlat]
        dsimp only [OnnxSymView.shape, inFlat]
        rw [hOf, unflatten_5d_eq Nat.zero_lt_one hki hhi hsi hdi]
        have hInv : invPerm #[0, 2, 3, 1, 4] = #[0, 3, 1, 2, 4] := rfl
        rw [hInv]; simp [List.range_succ, flatIndex_5d_eq]
      · have hOf : outFlat = ((((0 * k + ki) * s + si) * h + hi) * dh + di) := by simp [outFlat]
        dsimp only [OnnxSymView.shape, inFlat]
        rw [hOf, unflatten_5d_eq Nat.zero_lt_one hki hsi hhi hdi]
        have hInv : invPerm #[0, 2, 1, 3, 4] = #[0, 2, 1, 3, 4] := rfl
        rw [hInv]; simp [List.range_succ, flatIndex_5d_eq]
    have hLt : flatIndex tvIn.shape
        ((List.range tvIn.shape.length).map fun a =>
          (unflatten (transposeShape tvIn.shape perm) outFlat).getD ((invPerm perm).getD a 0) 0) <
        shapeProd tvIn.shape := hSrcFlat.symm ▸ h2
    rw [dite_eq_left hLt]
    exact congrArg tvIn.data (Fin.ext hSrcFlat)
  obtain ⟨tvOut, hEvOut, hOutSh, hOutNN, hOutData⟩ := hEv
  refine ⟨tvOut, hEvOut, ⟨hOutSh, hs, hk, hh, hdh, hBSh, hBaseLt, hBaseDims, baseTv, hBaseCore, hBaseSh, ?_⟩,
    fun _ _ => trivial, hOutNN⟩
  intro ki si hi di hki hsi hhi hdi outFlat inFlat h1 h2
  have hInLt : inFlat < shapeProd tvIn.shape := by
    rw [hTvSh]; simp only [shapeProd, Nat.one_mul, Nat.mul_one]
    have h1' := Nat.mul_le_mul_right dh hhi; rw [Nat.succ_mul] at h1'
    have h2' := Nat.mul_le_mul_right (h * dh) hki; rw [Nat.succ_mul] at h2'
    have h3' := Nat.mul_le_mul_right (k * (h * dh)) hsi; rw [Nat.succ_mul] at h3'
    dsimp only [inFlat]; simp only [Nat.add_mul, Nat.mul_assoc] at h1' h2' h3' ⊢; omega
  rw [hOutData ki si hi di hki hsi hhi hdi h1 hInLt, hDataIn inFlat hInLt h2]


theorem evalSlice_packedPermuted_valid
    {baseVid nextVid s k h dh sel : Nat} {baseSh : List Nat}
    {envCore : Env CoreQuantScalar} {tvIn : TensorVal UInt16}
    {batchFirst swapSH : Bool}
    (hValid : SymViewValid (.packedPermuted baseVid baseSh s k h dh batchFirst swapSH) tvIn nextVid envCore)
    (hSel : sel < k) :
    let kAx := if batchFirst then 1 else 0
    let beg := (Array.replicate 5 0).set! kAx sel
    let en := tvIn.shape.toArray.set! kAx (sel + 1)
    let stp := Array.replicate 5 1
    ∃ tvOut : TensorVal UInt16,
      evalSlice beg en stp tvIn = some tvOut ∧
      SymViewValid (.packedSliced baseVid baseSh s k h dh sel swapSH) tvOut nextVid envCore ∧
      ((∀ idx, isF16NaN (tvIn.data idx) = false) → ∀ idx, isF16NaN (tvOut.data idx) = false) := by
  rcases hValid with ⟨hTvSh, hs, hk, hh, hdh, hBSh, hBaseLt, hBaseDims, baseTv, hBaseCore, hBaseSh, hDataIn⟩
  intro kAx beg en stp
  have hDim1 : sliceAxisDim sel (sel + 1) 1 = 1 := by
    unfold sliceAxisDim
    have hF : (1 == 0 || decide (sel + 1 ≤ sel)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨by decide, by omega⟩
    simp only [hF, Bool.false_eq_true, ↓reduceIte]; omega
  have hDimF : ∀ d, 0 < d → sliceAxisDim 0 d 1 = d := by
    intro d hd; unfold sliceAxisDim
    have hF : (1 == 0 || decide (d ≤ 0)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨by decide, by omega⟩
    simp only [hF, Bool.false_eq_true, ↓reduceIte]; omega
  have hInPos : 0 < shapeProd tvIn.shape := by
    rw [hTvSh]; cases batchFirst <;> cases swapSH <;>
      simp only [OnnxSymView.shape, shapeProd, Nat.one_mul, Nat.mul_one]
    · exact Nat.mul_pos hk (Nat.mul_pos hs (Nat.mul_pos hh hdh))
    · exact Nat.mul_pos hk (Nat.mul_pos hh (Nat.mul_pos hs hdh))
    · exact Nat.mul_pos hk (Nat.mul_pos hs (Nat.mul_pos hh hdh))
    · exact Nat.mul_pos hk (Nat.mul_pos hh (Nat.mul_pos hs hdh))
  have hBegEq : beg = if batchFirst then #[0, sel, 0, 0, 0] else #[sel, 0, 0, 0, 0] := by
    cases batchFirst <;> rfl
  have hStpEq : stp = #[1, 1, 1, 1, 1] := rfl
  have hEnEq : en = match batchFirst, swapSH with
      | false, false => #[sel + 1, 1, s, h, dh]
      | false, true => #[sel + 1, 1, h, s, dh]
      | true, false => #[1, sel + 1, s, h, dh]
      | true, true => #[1, sel + 1, h, s, dh] := by
    cases batchFirst <;> cases swapSH <;>
      (dsimp only [en, kAx]; rw [hTvSh]; simp [OnnxSymView.shape, Array.set!_eq_setIfInBounds, Array.setIfInBounds])
  have hValSl : validSliceParams tvIn.shape beg en stp = true := by
    rw [hTvSh, hBegEq, hEnEq, hStpEq]; cases batchFirst <;> cases swapSH <;>
      (dsimp only [OnnxSymView.shape]; unfold validSliceParams
       simp [List.range_succ, hs, hh, hdh]; omega)
  have hAllPos : tvIn.shape.all (· > 0) = true := by
    rw [hTvSh]; cases batchFirst <;> cases swapSH <;> simp [OnnxSymView.shape, hs, hk, hh, hdh]
  have hOutSh : sliceShape tvIn.shape beg en stp =
      (OnnxSymView.packedSliced baseVid baseSh s k h dh sel swapSH).shape := by
    rw [hTvSh, hBegEq, hEnEq, hStpEq]; cases batchFirst <;> cases swapSH <;>
      (dsimp only [OnnxSymView.shape]; unfold sliceShape
       simp [List.range_succ, hDim1, hDimF 1 Nat.zero_lt_one, hDimF s hs, hDimF h hh, hDimF dh hdh])
  unfold evalSlice
  simp only [hValSl, hAllPos, Bool.and_self, ↓reduceIte, hInPos, ↓reduceDIte]
  refine ⟨_, rfl, ⟨hOutSh, hs, hk, hh, hdh, hSel, hBSh, hBaseLt, hBaseDims, baseTv, hBaseCore, hBaseSh, ?_⟩,
    fun hNN idx => by dsimp only; split <;> exact hNN _⟩
  intro si hi di hsi hhi hdi outFlat inFlat h1 h2
  dsimp only
  have hFlatInEq : flatIndex tvIn.shape
      ((List.range tvIn.shape.length).map fun j =>
        beg.getD j 0 + (unflatten (sliceShape tvIn.shape beg en stp) outFlat).getD j 0 * stp.getD j 0) =
      (if swapSH then ((sel * h + hi) * s + si) * dh + di else ((sel * s + si) * h + hi) * dh + di) := by
    rw [hOutSh, hTvSh, hBegEq, hStpEq]
    cases batchFirst <;> cases swapSH
    · have hOf : outFlat = ((((0 * 1 + 0) * s + si) * h + hi) * dh + di) := by simp [outFlat]
      dsimp only [OnnxSymView.shape, Bool.false_eq_true, ↓reduceIte]
      rw [hOf, unflatten_5d_eq Nat.zero_lt_one Nat.zero_lt_one hsi hhi hdi]
      simp [List.range_succ, flatIndex_5d_eq]
    · have hOf : outFlat = ((((0 * 1 + 0) * h + hi) * s + si) * dh + di) := by simp [outFlat]
      dsimp only [OnnxSymView.shape, ↓reduceIte]
      rw [hOf, unflatten_5d_eq Nat.zero_lt_one Nat.zero_lt_one hhi hsi hdi]
      simp [List.range_succ, flatIndex_5d_eq]
    · have hOf : outFlat = ((((0 * 1 + 0) * s + si) * h + hi) * dh + di) := by simp [outFlat]
      dsimp only [OnnxSymView.shape, Bool.false_eq_true, ↓reduceIte]
      rw [hOf, unflatten_5d_eq Nat.zero_lt_one Nat.zero_lt_one hsi hhi hdi]
      simp [List.range_succ, flatIndex_5d_eq]
    · have hOf : outFlat = ((((0 * 1 + 0) * h + hi) * s + si) * dh + di) := by simp [outFlat]
      dsimp only [OnnxSymView.shape, ↓reduceIte]
      rw [hOf, unflatten_5d_eq Nat.zero_lt_one Nat.zero_lt_one hhi hsi hdi]
      simp [List.range_succ, flatIndex_5d_eq]
  have hInLt : (if swapSH then ((sel * h + hi) * s + si) * dh + di else ((sel * s + si) * h + hi) * dh + di) <
      shapeProd tvIn.shape := by
    rw [hTvSh]
    cases batchFirst <;> cases swapSH <;>
      simp only [OnnxSymView.shape, shapeProd, Nat.one_mul, Nat.mul_one, Bool.false_eq_true, ↓reduceIte]
    · have h1' := Nat.mul_le_mul_right dh hhi; rw [Nat.succ_mul] at h1'
      have h2' := Nat.mul_le_mul_right (h * dh) hsi; rw [Nat.succ_mul] at h2'
      have h3' := Nat.mul_le_mul_right (s * (h * dh)) hSel; rw [Nat.succ_mul] at h3'
      simp only [Nat.add_mul, Nat.mul_assoc] at h1' h2' h3' ⊢; omega
    · have h1' := Nat.mul_le_mul_right dh hsi; rw [Nat.succ_mul] at h1'
      have h2' := Nat.mul_le_mul_right (s * dh) hhi; rw [Nat.succ_mul] at h2'
      have h3' := Nat.mul_le_mul_right (h * (s * dh)) hSel; rw [Nat.succ_mul] at h3'
      simp only [Nat.add_mul, Nat.mul_assoc] at h1' h2' h3' ⊢; omega
    · have h1' := Nat.mul_le_mul_right dh hhi; rw [Nat.succ_mul] at h1'
      have h2' := Nat.mul_le_mul_right (h * dh) hsi; rw [Nat.succ_mul] at h2'
      have h3' := Nat.mul_le_mul_right (s * (h * dh)) hSel; rw [Nat.succ_mul] at h3'
      simp only [Nat.add_mul, Nat.mul_assoc] at h1' h2' h3' ⊢; omega
    · have h1' := Nat.mul_le_mul_right dh hsi; rw [Nat.succ_mul] at h1'
      have h2' := Nat.mul_le_mul_right (s * dh) hhi; rw [Nat.succ_mul] at h2'
      have h3' := Nat.mul_le_mul_right (h * (s * dh)) hSel; rw [Nat.succ_mul] at h3'
      simp only [Nat.add_mul, Nat.mul_assoc] at h1' h2' h3' ⊢; omega
  have hLt : flatIndex tvIn.shape
      ((List.range tvIn.shape.length).map fun j =>
        beg.getD j 0 + (unflatten (sliceShape tvIn.shape beg en stp) outFlat).getD j 0 * stp.getD j 0) <
      shapeProd tvIn.shape := hFlatInEq.symm ▸ hInLt
  rw [dite_eq_left hLt]
  have hEqIdx : (⟨flatIndex tvIn.shape
      ((List.range tvIn.shape.length).map fun j =>
        beg.getD j 0 + (unflatten (sliceShape tvIn.shape beg en stp) outFlat).getD j 0 * stp.getD j 0), hLt⟩ :
      Fin (shapeProd tvIn.shape)) = ⟨_, hInLt⟩ := Fin.ext hFlatInEq
  rw [hEqIdx]
  exact hDataIn sel si hi di hSel hsi hhi hdi hInLt h2

end Vane.Proofs.E2E
