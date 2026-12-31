module

import Vane.Proofs.E2E.SimExtendedBase
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimHelpers
import Vane.Proofs.E2E.SimTensorOpsHelpers.Bridged
import Vane.Proofs.E2E.SimTensorOpsHelpers.Const
import Vane.Proofs.E2E.SimExtendedRuntime.State

public import Vane.Proofs.E2E.SimExtendedOps.Core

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

theorem evalReshape_packedSliced_eq_core
    {s k h dh idx : Nat} {swapSH : Bool} {outShape : List Nat}
    {tvSv baseTv yCore : TensorVal UInt16}
    (hs : 0 < s) (hh : 0 < h) (hdh : 0 < dh) (hIdx : idx < k)
    (hBShCore : baseTv.shape = [1, s, k * h * dh] ∨ baseTv.shape = [1, 1, s, k * h * dh])
    (hOutEq : outShape = if swapSH then [1, h, s, dh] else [1, s, h, dh])
    (hOutPos : outShape.all (· > 0) = true)
    (hProdEq : shapeProd tvSv.shape = shapeProd outShape)
    (hYSh : yCore.shape = if swapSH then [1, h, s, dh] else [1, s, h, dh])
    (hDataSv : ∀ si hi di, si < s → hi < h → di < dh →
      ∀ (h1 : (if swapSH then (hi * s + si) * dh + di else (si * h + hi) * dh + di) < shapeProd tvSv.shape)
        (h2 : ((si * k + idx) * h + hi) * dh + di < shapeProd baseTv.shape),
        tvSv.data ⟨_, h1⟩ = baseTv.data ⟨_, h2⟩)
    (hYData : ∀ si hi di, si < s → hi < h → di < dh →
      ∀ (h1 : (if swapSH then (hi * s + si) * dh + di else (si * h + hi) * dh + di) < shapeProd yCore.shape)
        (h2 : ((si * k + idx) * h + hi) * dh + di < shapeProd baseTv.shape),
        yCore.data ⟨_, h1⟩ = baseTv.data ⟨_, h2⟩) :
    evalReshape outShape.toArray tvSv = some yCore := by
  unfold evalReshape
  have hPosA : outShape.toArray.all (· > 0) = true := by rw [← Array.all_toList]; exact hOutPos
  simp only [List.toList_toArray, hProdEq, ↓reduceDIte, hPosA, ↓reduceIte, Option.some.injEq]
  apply tensorVal_ext_u16 (hOutEq.trans hYSh.symm)
  intro i hi1 hi2
  have hILt4 : i < shapeProd (if swapSH then [1, h, s, dh] else [1, s, h, dh]) := hOutEq ▸ hi1
  have hCoords : ∃ si hi di, si < s ∧ hi < h ∧ di < dh ∧
      (if swapSH then (hi * s + si) * dh + di else (si * h + hi) * dh + di) = i := by
    cases swapSH with
    | true =>
      simp only [↓reduceIte, shapeProd, Nat.one_mul, Nat.mul_one] at hILt4
      have hsdh : 0 < s * dh := Nat.mul_pos hs hdh
      have hMod : i % (s * dh) < dh * s := by rw [Nat.mul_comm dh s]; exact Nat.mod_lt i hsdh
      have hTop : i < s * dh * h := by rw [Nat.mul_comm (s * dh) h]; exact hILt4
      refine ⟨(i % (s * dh)) / dh, i / (s * dh), (i % (s * dh)) % dh,
        Nat.div_lt_of_lt_mul hMod, Nat.div_lt_of_lt_mul hTop, Nat.mod_lt _ hdh, ?_⟩
      simp only [↓reduceIte]
      have h1 := Nat.div_add_mod i (s * dh); have h2 := Nat.div_add_mod (i % (s * dh)) dh
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (i / (s * dh)) (s * dh), Nat.mul_comm ((i % (s * dh)) / dh) dh]
      omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, shapeProd, Nat.one_mul, Nat.mul_one] at hILt4
      have hhdh : 0 < h * dh := Nat.mul_pos hh hdh
      have hMod : i % (h * dh) < dh * h := by rw [Nat.mul_comm dh h]; exact Nat.mod_lt i hhdh
      have hTop : i < h * dh * s := by rw [Nat.mul_comm (h * dh) s]; exact hILt4
      refine ⟨i / (h * dh), (i % (h * dh)) / dh, (i % (h * dh)) % dh,
        Nat.div_lt_of_lt_mul hTop, Nat.div_lt_of_lt_mul hMod, Nat.mod_lt _ hdh, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 := Nat.div_add_mod i (h * dh); have h2 := Nat.div_add_mod (i % (h * dh)) dh
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (i / (h * dh)) (h * dh), Nat.mul_comm ((i % (h * dh)) / dh) dh]
      omega
  obtain ⟨si, hi, di, hsi, hhi, hdi, hFlatEq⟩ := hCoords
  have hInLtB : ((si * k + idx) * h + hi) * dh + di < shapeProd baseTv.shape := by
    rcases hBShCore with hB | hB <;> rw [hB] <;> simp only [shapeProd, Nat.one_mul, Nat.mul_one] <;>
      (have h1' := Nat.mul_le_mul_right dh hhi; rw [Nat.succ_mul] at h1'
       have h2' := Nat.mul_le_mul_right (h * dh) hIdx; rw [Nat.succ_mul] at h2'
       have h3' := Nat.mul_le_mul_right (k * (h * dh)) hsi; rw [Nat.succ_mul] at h3'
       simp only [Nat.add_mul, Nat.mul_assoc] at h1' h2' h3' ⊢; omega)
  have h1Sv : (if swapSH then (hi * s + si) * dh + di else (si * h + hi) * dh + di) < shapeProd tvSv.shape :=
    hFlatEq.symm ▸ (hProdEq.symm ▸ hi1)
  have h1Y : (if swapSH then (hi * s + si) * dh + di else (si * h + hi) * dh + di) < shapeProd yCore.shape :=
    hFlatEq.symm ▸ hi2
  have hFin2 : (⟨i, hi2⟩ : Fin (shapeProd yCore.shape)) = ⟨_, h1Y⟩ := Fin.ext hFlatEq.symm
  dsimp only
  rw [show (⟨i, _⟩ : Fin (shapeProd tvSv.shape)) = ⟨_, h1Sv⟩ from Fin.ext hFlatEq.symm, hFin2]
  rw [hDataSv si hi di hsi hhi hdi h1Sv hInLtB, hYData si hi di hsi hhi hdi h1Y hInLtB]

theorem finishBridgedReshapeExt_sim
    {opset : Int} {st st' : LowerState} {nds : List (IRNode CoreOp)} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    {baseVid : ValueId} {baseSh outShape : List Nat} {baseTv tvIn : TensorVal UInt16}
    (hRel : LowerStateRel st evalSt envCore)
    (hOutFresh : onnxValEnvLookup evalSt.env nd.outputs[0]! = none)
    (hOutPos : outShape.all (· > 0) = true)
    (hProdOut : shapeProd tvIn.shape = shapeProd outShape)
    (hOutDims : (onnxShapeToDims? outShape).isSome = true)
    (hBLt : baseVid < st.nextVid)
    (hBCore : envCore baseVid = some (liftFp16Tensor baseTv))
    (hBSh : baseTv.shape = onnxShapeToCoreShape baseSh)
    (hProdIn : shapeProd tvIn.shape = shapeProd baseSh)
    (hDataIn : ∀ i h1 h2, tvIn.data ⟨i, h1⟩ = baseTv.data ⟨i, h2⟩)
    (hEvalExt : ∀ y : TensorVal UInt16, evalReshape outShape.toArray tvIn = some y →
      evalOnnxNodeExtended opset evalSt nd = .ok { evalSt with env := (nd.outputs[0]!, y) :: evalSt.env })
    (hEq : (let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
      let (nv1, outVid, rNds) :=
        emitReshapeBridged baseName baseVid (onnxShapeToCoreShape baseSh) (onnxShapeToCoreShape outShape) st.nextVid
      (Except.ok ({ st with nextVid := nv1, mp := (nd.outputs[0]!, outVid, outShape, false) :: st.mp }, rNds) :
        Except String (LowerState × List (IRNode CoreOp))) = .ok (st', nds)))
    (hInNN : AllNonNaNExt st evalSt → ∀ idx, isF16NaN (tvIn.data idx) = false) :
    LowerOnnxNodeExtResult opset st st' nd nds evalSt envCore := by
  let yOnnx : TensorVal UInt16 := {
    shape := outShape
    data := fun idx => tvIn.data ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt hProdOut.symm⟩
  }
  have hEvROnnx : evalReshape outShape.toArray tvIn = some yOnnx := by
    unfold evalReshape
    have hPosA : outShape.toArray.all (· > 0) = true := by rw [← Array.all_toList]; exact hOutPos
    simp only [List.toList_toArray, hProdOut, ↓reduceDIte, hPosA, ↓reduceIte]; rfl
  have hEvRCore : evalReshape (onnxShapeToCoreShape outShape).toArray baseTv =
      some (liftOnnxToCoreTensorVal yOnnx) := by
    unfold evalReshape
    have hP : shapeProd baseTv.shape = shapeProd (onnxShapeToCoreShape outShape) := by
      rw [hBSh, shapeProd_onnxShapeToCoreShape, shapeProd_onnxShapeToCoreShape, ← hProdIn, hProdOut]
    have hPosC : (onnxShapeToCoreShape outShape).toArray.all (· > 0) = true := by
      rw [← Array.all_toList]
      exact logicalToDims?_all_pos ((onnxShapeToDims?_eq_logicalToDims?_core outShape).symm.trans
        (Option.isSome_iff_exists.mp hOutDims).choose_spec)
    simp only [List.toList_toArray, hP, ↓reduceDIte, hPosC, ↓reduceIte, Option.some.injEq]
    apply tensorVal_ext_u16 (by simp [liftOnnxToCoreTensorVal, yOnnx])
    intro i _ _
    dsimp only [liftOnnxToCoreTensorVal, yOnnx]
    exact (hDataIn i _ _).symm
  let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
  cases hEm : emitReshapeBridged baseName baseVid (onnxShapeToCoreShape baseSh) (onnxShapeToCoreShape outShape) st.nextVid with
  | mk nv1 p1 =>
    rcases p1 with ⟨outVid, rNds⟩
    dsimp only at hEq; rw [hEm] at hEq; cases hEq
    obtain ⟨envMid, rfl, hGe, hNoL, hEvNds, hLo, hHi⟩ :=
      emitReshapeBridged_sim hEm hBLt hBCore hBSh hEvRCore
    refine ⟨_, Env.set envMid outVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx)),
      hEvalExt yOnnx hEvROnnx, hEvNds, ?_, fun hNN => ⟨?_, ?_⟩⟩
    · exact lowerStateRel_add_mp_act hRel hOutFresh
        (Nat.le_trans hGe (Nat.le_succ _)) (Nat.lt_succ_self _)
        rfl hOutDims (Env.set_eq _ _ _)
        (fun v hv => by rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (Nat.lt_of_lt_of_le hv hGe)), hLo v hv])
        (fun v hv => by
          have hGt := Nat.lt_of_lt_of_le (Nat.lt_succ_self outVid) hv
          rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hGt), hHi v (Nat.le_of_lt hGt)]
          exact hRel.freshCore v (Nat.le_trans hGe (Nat.le_of_lt hGt)))
    · rw [evalNodes_onnx_eq_core_of_no_lut envCore rNds hNoL]; exact hEvNds
    · exact allNonNaNExt_add_mp_act hRel hOutFresh hNN (fun idx => hInNN hNN _)

theorem finishRank5ReshapeSymView_sim
    {opset : Int} {st : LowerState} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    {baseVid : ValueId} {baseSh outShape : List Nat} {baseTv tvIn : TensorVal UInt16}
    (hRel : LowerStateRel st evalSt envCore)
    (hOutFresh : onnxValEnvLookup evalSt.env nd.outputs[0]! = none)
    (hOutPos : outShape.all (· > 0) = true)
    (hProdOut : shapeProd outShape = shapeProd tvIn.shape)
    (hBLt : baseVid < st.nextVid)
    (hBDims : (onnxShapeToDims? baseSh).isSome = true)
    (hBCore : envCore baseVid = some (liftFp16Tensor baseTv))
    (hBSh : baseTv.shape = onnxShapeToCoreShape baseSh)
    (hProdIn : shapeProd tvIn.shape = shapeProd baseSh)
    (hDataIn : ∀ i h1 h2, tvIn.data ⟨i, h1⟩ = baseTv.data ⟨i, h2⟩)
    (hEvalExt : ∀ y : TensorVal UInt16, evalReshape outShape.toArray tvIn = some y →
      evalOnnxNodeExtended opset evalSt nd = .ok { evalSt with env := (nd.outputs[0]!, y) :: evalSt.env })
    (hInNN : AllNonNaNExt st evalSt → ∀ idx, isF16NaN (tvIn.data idx) = false) :
    LowerOnnxNodeExtResult opset st
      { st with symViews := (nd.outputs[0]!, mkRank5ReshapeSymView baseVid baseSh outShape) :: st.symViews }
      nd [] evalSt envCore := by
  let yOnnx : TensorVal UInt16 := {
    shape := outShape
    data := fun idx => tvIn.data ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt hProdOut⟩
  }
  have hEvROnnx : evalReshape outShape.toArray tvIn = some yOnnx := by
    unfold evalReshape
    have hPosA : outShape.toArray.all (· > 0) = true := by rw [← Array.all_toList]; exact hOutPos
    simp only [List.toList_toArray, hProdOut.symm, ↓reduceDIte, hPosA, ↓reduceIte]; rfl
  have hSvNew := mkRank5ReshapeSymView_valid hEvROnnx hBLt hBDims hBCore hBSh hProdIn hDataIn
  refine ⟨_, envCore, hEvalExt yOnnx hEvROnnx, rfl,
    lowerStateRel_add_symView hRel hOutFresh hSvNew,
    fun hNN => ⟨rfl, allNonNaNExt_add_symView hRel hOutFresh hNN (fun i => hInNN hNN _)⟩⟩

end Vane.Proofs.E2E
