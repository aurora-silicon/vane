module

public import Vane.Proofs.E2E.SimExtendedOps
import Vane.Proofs.E2E.SimExtendedRuntime
import Vane.Proofs.E2E.Sim
import Vane.Proofs.E2E.SimTensorOpsHelpers
import all Vane.Proofs.E2E.SimExtendedBase
import all Vane.Frontend.Lower
import Vane.Proofs.ProofHelpers

public section

/-!
# Extended ONNX View Ops & Legacy Bridge Simulation (`Vane.Proofs.E2E.SimExtendedViews`)

Proves 0-ULP simulation against `evalOnnxNodeExtended` for:
- Legacy-node lift helper (`evalOnnxNode_added_mem_outputs`, `evalOnnxSplit_implies_extended`,
  `liftLegacyStep_sim`) bridging `lowerOnnxNode_step_sim` on `restrictOnnxValEnv` into
  `LowerStateRel` + `AllNonNaNExt`.
- Rank-5 symbolic view creation and index-bijection lemmas (`mkRank5ReshapeSymView_valid`,
  `evalTranspose_packedReshape_valid`, `evalSlice_packedPermuted_valid`).
- All 6 extended view ops: `lowerReshapeExtended_sim`, `lowerTransposeExtended_sim`,
  `lowerUnsqueezeExtended_sim`, `lowerSqueezeExtended_sim`, `lowerSplitExtended_sim`,
  `lowerSliceExtended_sim`.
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

private theorem except_ite_throw_v {α β : Type} {c : Bool} {msg : String} {k1 : α → Except String β}
    {k2 : Except String β} {v : β}
    (h : (if c = true then throw msg >>= k1 else k2) = Except.ok v) :
    c = false ∧ k2 = Except.ok v := by
  cases c with
  | true => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | false => exact ⟨rfl, h⟩

private theorem except_ite_prop_throw_v {P : Prop} [Decidable P] {α β : Type} {msg : String}
    {k1 : α → Except String β} {k2 : Except String β} {v : β}
    (h : (if P then throw msg >>= k1 else k2) = Except.ok v) :
    ¬ P ∧ k2 = Except.ok v := by
  by_cases hp : P
  · simp [hp, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [hp, ↓reduceIte] at h; exact ⟨hp, h⟩

private theorem array_toList_get0_mem {α : Type} [Inhabited α] {a : Array α} (h : a.size = 1) :
    a[0]! ∈ a.toList := by
  have h0 : 0 < a.size := by omega
  have hEq : a[0]! = a[0]'h0 := by simp [getElem!_pos a 0 h0]
  rw [hEq]
  exact Array.getElem_mem_toList h0

private theorem logicalToDims?_pos {sh : List Nat} {d : TensorDims} (h : logicalToDims? sh = some d) :
    sh.all (· > 0) = true :=
  logicalToDims?_all_pos h

private theorem onnxShapeToDims?_pos {sh : List Nat} {d : TensorDims} (h : onnxShapeToDims? sh = some d) :
    sh.all (· > 0) = true := by
  rw [onnxShapeToDims?_eq_logicalToDims?_core] at h
  have hC := logicalToDims?_all_pos h
  cases sh with
  | nil => simp [onnxShapeToCoreShape, logicalToDims?] at h
  | cons a r0 =>
    cases r0 with
    | nil =>
      simp only [onnxShapeToCoreShape, List.all_cons, List.all_nil, Bool.and_true] at hC ⊢
      exact hC
    | cons b r1 =>
      cases r1 with
      | nil =>
        simp only [onnxShapeToCoreShape] at hC
        split at hC <;> simpa using hC
      | cons c r2 =>
        cases r2 with
        | nil =>
          simp only [onnxShapeToCoreShape, List.all_cons, List.all_nil, Bool.and_true] at hC ⊢
          exact hC
        | cons e r3 =>
          cases r3 with
          | nil => simpa [onnxShapeToCoreShape] using hC
          | cons f r4 => simp [onnxShapeToCoreShape, logicalToDims?] at h

private theorem resolveOnnxReshapeShape_props {allowZero : Nat} {inShape outShape : List Nat}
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
    obtain ⟨hPosF, hT1⟩ := except_ite_throw_v hT
    obtain ⟨hProdF, hT2⟩ := except_ite_throw_v hT1
    cases hT2
    have hPos : outShape.all (· > 0) = true := by
      cases hA : outShape.all (· > 0) with | true => rfl | false => simp [hA] at hPosF
    exact ⟨hPos, by simpa [bne_eq_false_iff_eq] using hProdF⟩
  cases negOneIdx? with
  | none => exact hTail rawResolved h1
  | some p =>
    dsimp only at h1
    obtain ⟨_, h1a⟩ := except_ite_throw_v h1
    obtain ⟨_, h1b⟩ := except_ite_throw_v h1a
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

private theorem normalizeSortUniqueAxesAux_props (opName : String) (rank : Nat)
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

private theorem shapeProd_insertUnitAxesAux_v (idx : Nat) (axes : List Nat) (rem : Nat)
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

private theorem insertUnitAxesAux_all_pos (idx : Nat) (axes : List Nat) (rem : Nat)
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

private theorem resolveOnnxSplitSizes_sum {opset : Int} {dim k : Nat}
    {numOutputs? : Option Int} {splitVals? : Option (Array Int)} {sizes : List Nat}
    (h : resolveOnnxSplitSizes opset dim k numOutputs? splitVals? = .ok sizes) :
    sizes.sum = dim := by
  unfold resolveOnnxSplitSizes at h
  obtain ⟨hKNe0, h1⟩ := except_ite_throw_v h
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
      obtain ⟨_, h3⟩ := except_ite_throw_v h2
      obtain ⟨szs, _, h4⟩ := except_bind_ok h3
      obtain ⟨hTot, h5⟩ := except_ite_throw_v h4
      cases h5
      have hEq : List.foldl (· + ·) 0 sizes = dim := by simpa [bne_eq_false_iff_eq] using hTot
      simpa [list_foldl_add_eq_sum] using hEq
    | none =>
      dsimp only at h2
      by_cases h18 : opset >= 18
      · simp only [h18, ↓reduceIte] at h2
        obtain ⟨_, h3⟩ := except_ite_throw_v h2
        exact computeEqualSplitSizes18_sum _ dim k h3
      · simp only [h18, ↓reduceIte] at h2
        obtain ⟨hMod, h3⟩ := except_ite_throw_v h2
        obtain ⟨_, h4⟩ := except_ite_throw_v h3
        cases h4
        have hMod0 : dim % k = 0 := by simpa [bne_eq_false_iff_eq] using hMod
        rw [list_sum_replicate_nat]
        have hDiv := Nat.div_add_mod dim k
        omega
  cases numOutputs? with
  | none => exact hTail h1
  | some nOut =>
    dsimp only at h1
    obtain ⟨_, h1a⟩ := except_ite_throw_v h1
    obtain ⟨_, h1b⟩ := except_ite_throw_v h1a
    exact hTail h1b

private theorem checkOutputsDisjointFromInt64_of_fresh (i64 : OnnxInt64InitMap) (outs : List String)
    (h : ∀ nm ∈ outs, (onnxInt64EnvLookup i64 nm).isSome = false) :
    checkOutputsDisjointFromInt64 i64 outs = .ok () := by
  induction outs with
  | nil => rfl
  | cons nm rest ih =>
    unfold checkOutputsDisjointFromInt64
    simp only [h nm List.mem_cons_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem checkOutputsDisjointFromQuant_of_fresh (q : OnnxQuantInitMap) (outs : List String)
    (h : ∀ nm ∈ outs, (onnxQuantInitLookup q nm).isSome = false) :
    checkOutputsDisjointFromQuant q outs = .ok () := by
  induction outs with
  | nil => rfl
  | cons nm rest ih =>
    unfold checkOutputsDisjointFromQuant
    simp only [h nm List.mem_cons_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem checkOutputsDisjointFromDeq_of_fresh (d : OnnxDeqWeightMap) (outs : List String)
    (h : ∀ nm ∈ outs, (onnxDeqWeightLookup d nm).isSome = false) :
    checkOutputsDisjointFromDeq d outs = .ok () := by
  induction outs with
  | nil => rfl
  | cons nm rest ih =>
    unfold checkOutputsDisjointFromDeq
    simp only [h nm List.mem_cons_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem checkOutputsDisjointFromDeqLower_of_fresh (d : OnnxDeqLowerMap) (outs : List String)
    (h : ∀ nm ∈ outs, (lookupDeqLowerMap d nm).isSome = false) :
    checkOutputsDisjointFromDeqLower d outs = .ok () := by
  induction outs with
  | nil => rfl
  | cons nm rest ih =>
    unfold checkOutputsDisjointFromDeqLower
    simp only [h nm List.mem_cons_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem onnxValEnvLookup_append_eq {added env : OnnxValEnv} (nm : String) :
    onnxValEnvLookup (added ++ env) nm =
      match onnxValEnvLookup added nm with
      | some v => some v
      | none => onnxValEnvLookup env nm := by
  induction added with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    change (if (k == nm) = true then some v else onnxValEnvLookup (rest ++ env) nm) =
      match (if (k == nm) = true then some v else onnxValEnvLookup rest nm) with
      | some v => some v
      | none => onnxValEnvLookup env nm
    by_cases hEq : (k == nm) = true
    · simp only [hEq, ↓reduceIte]
    · have hF := Bool.eq_false_iff.mpr hEq
      simp only [hF, Bool.false_eq_true, ↓reduceIte]
      exact ih

private theorem onnxValEnvLookup_none_of_not_mem {added : OnnxValEnv} {nm : String}
    (hNot : ∀ p ∈ added, p.1 ≠ nm) :
    onnxValEnvLookup added nm = none := by
  induction added with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    unfold onnxValEnvLookup
    have hNe : (k == nm) = false := beq_false_of_ne (hNot (k, v) List.mem_cons_self)
    simp only [hNe, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun q hq => hNot q (List.mem_cons_of_mem _ hq))

private theorem evalOnnxSplitOutputsAux_implies_extended
    {x : TensorVal UInt16} {ax offset : Nat} {env env' : OnnxValEnv}
    {names : List String} {sizes : List Nat}
    (h : evalOnnxSplitOutputsAux x ax offset env names sizes = .ok env') :
    evalOnnxSplitOutputsExtendedAux x ax offset env names sizes = .ok env' := by
  induction names generalizing offset env sizes with
  | nil =>
    cases sizes with
    | nil => cases h; rfl
    | cons _ _ => cases h
  | cons nm rest ih =>
    cases sizes with
    | nil => cases h
    | cons sz restSz =>
      unfold evalOnnxSplitOutputsAux at h
      unfold evalOnnxSplitOutputsExtendedAux
      dsimp only at h ⊢
      cases hSl : evalSlice ((Array.replicate x.shape.length 0).set! ax offset)
          (x.shape.toArray.set! ax (offset + sz)) (Array.replicate x.shape.length 1) x with
      | none => rw [hSl] at h; cases h
      | some y =>
        rw [hSl] at h; dsimp only at h
        obtain ⟨_, h1⟩ := except_ite_throw_v h
        exact ih h1

/-- If legacy `evalOnnxSplit` succeeds, then `evalOnnxSplitExtended` succeeds with the exact same state. -/
theorem evalOnnxSplit_implies_extended {opset : Int} {evalSt : OnnxEvalState} {nd : OnnxNode}
    {env' : OnnxValEnv}
    (hOk : evalOnnxSplit opset evalSt.int64Inits evalSt.quantInits evalSt.deqEnv evalSt.env nd = .ok env') :
    evalOnnxSplitExtended opset evalSt nd = .ok { evalSt with env := env' } := by
  unfold evalOnnxSplit at hOk
  obtain ⟨hOp13, h1⟩ := except_ite_prop_throw_v hOk
  obtain ⟨hIO, h2⟩ := except_ite_throw_v h1
  obtain ⟨hOuts, h3⟩ := except_ite_throw_v h2
  obtain ⟨attrs, hAttrs, h4⟩ := except_bind_ok h3
  obtain ⟨⟨⟩, _, h5⟩ := except_bind_ok h4
  cases hX : onnxValEnvLookup evalSt.env nd.inputs[0]! with | none => simp [hX] at h5 | some x =>
  simp only [hX] at h5
  obtain ⟨hDims, h6⟩ := except_ite_throw_v h5
  obtain ⟨hAxBnd, h7⟩ := except_ite_throw_v h6
  obtain ⟨_, h7b⟩ := except_ite_throw_v h7
  have hDimsSome : (onnxShapeToDims? x.shape).isSome = true := by
    cases hD : onnxShapeToDims? x.shape with | none => simp [hD] at hDims | some _ => rfl
  obtain ⟨dX, hDX⟩ := Option.isSome_iff_exists.mp hDimsSome
  have hXPos : x.shape.all (· > 0) = true := onnxShapeToDims?_pos hDX
  have hRkNe0 : (x.shape.length == 0) = false := by
    cases hSh : x.shape with
    | nil => rw [hSh] at hDX; simp [onnxShapeToDims?, logicalToDims?, onnxShapeToCoreShape] at hDX
    | cons _ _ => rfl
  unfold evalOnnxSplitExtended
  simp only [bind, Except.bind, pure, Except.pure, hOp13, hIO, hOuts, hAttrs, hX, hRkNe0, hXPos,
    Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hAxBnd]
  by_cases h2In : (nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty) = true
  · simp only [h2In, ↓reduceIte] at h7b ⊢
    cases hSp : onnxInt64EnvLookup evalSt.int64Inits nd.inputs[1]! with
    | none => simp [hSp, throw, MonadExcept.throw, bind, Except.bind] at h7b
    | some sp =>
      simp only [hSp] at h7b ⊢
      obtain ⟨h1D, h7c⟩ := except_ite_throw_v h7b
      simp only [h1D, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h7c ⊢
      obtain ⟨sizes, hSizes, h9⟩ := except_bind_ok h7c
      rw [hSizes]; dsimp only
      rw [evalOnnxSplitOutputsAux_implies_extended h9]
  · have h2F := Bool.eq_false_iff.mpr h2In
    simp only [h2F, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h7b ⊢
    obtain ⟨sizes, hSizes, h9⟩ := except_bind_ok h7b
    rw [hSizes]; dsimp only
    rw [evalOnnxSplitOutputsAux_implies_extended h9]

/-- Lift a single legacy `lowerOnnxNode` step (operating on `restrictOnnxValEnv st.mp evalSt.env`)
    into `LowerStateRel` + `AllNonNaNExt` on full `evalSt`. -/
theorem liftLegacyStep_sim
    {opset : Int} {st : LowerState} {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    {nd : OnnxNode} {initsForOp : List OnnxInitSpec}
    {nv1 : Nat} {mp1 : OnnxLowerMap} {i64' : OnnxInt64InitMap}
    {deq1 : OnnxDeqLowerMap} {nds : List (IRNode CoreOp)}
    (hRel : LowerStateRel st evalSt envCore)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hInitSub : InitEnvMatch initsForOp (restrictOnnxValEnv st.mp evalSt.env))
    (hStep : lowerOnnxNode opset initsForOp st.int64Inits st.quantInits st.nextVid st.mp st.deqMp nd =
      .ok (nv1, mp1, i64', deq1, nds))
    (hLiftSpec : ∀ {envSub' deqEnv1},
      evalOnnxNode opset initsForOp st.quantInits st.int64Inits evalSt.deqEnv
        (restrictOnnxValEnv st.mp evalSt.env) nd = .ok (envSub', i64', deqEnv1) →
      ∃ added,
        envSub' = added ++ restrictOnnxValEnv st.mp evalSt.env ∧
        (∀ p ∈ added, p.1 ∈ nd.outputs.toList) ∧
        evalOnnxNodeExtended opset evalSt nd =
          .ok { evalSt with env := added ++ evalSt.env, int64Inits := i64', deqEnv := deqEnv1 }) :
    LowerOnnxNodeExtResult opset st
      { st with nextVid := nv1, mp := mp1, int64Inits := i64', deqMp := deq1 }
      nd nds evalSt envCore := by
  obtain ⟨_, hOutProps⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  have hStep' : lowerOnnxNode opset initsForOp evalSt.int64Inits evalSt.quantInits
      st.nextVid st.mp st.deqMp nd = .ok (nv1, mp1, i64', deq1, nds) := by
    rw [← hRel.int64InitsEq, ← hRel.quantInitsEq]; exact hStep
  obtain ⟨envSub', deqEnv1, envCore1, hLe, hPres, hEvSub, hEvCore, hRel1, hDeq1, hNNSub⟩ :=
    lowerOnnxNode_step_sim opset initsForOp evalSt.int64Inits i64' evalSt.quantInits nd
      st.nextVid nv1 st.mp mp1 st.deqMp deq1 nds
      (restrictOnnxValEnv st.mp evalSt.env) evalSt.deqEnv envCore
      hStep' hRel.to_lowerEnvRel_restricted hRel.deqRel hInitSub
  have hEvSub' : evalOnnxNode opset initsForOp st.quantInits st.int64Inits evalSt.deqEnv
      (restrictOnnxValEnv st.mp evalSt.env) nd = .ok (envSub', i64', deqEnv1) := by
    rw [hRel.quantInitsEq, hRel.int64InitsEq]; exact hEvSub
  obtain ⟨added, hSubEq, hAddedMem, hEvExt⟩ := hLiftSpec hEvSub'
  have hAddedNotBound : ∀ nm, (onnxValEnvLookup evalSt.env nm).isSome = true →
      onnxValEnvLookup added nm = none := by
    intro nm hSome
    apply onnxValEnvLookup_none_of_not_mem
    intro p hp hEq
    have hOut := hAddedMem p hp
    rw [hEq] at hOut
    have hNB := (isNameBoundInState_false_parts (hOutProps nm hOut).2).1
    rw [hNB] at hSome; cases hSome
  have hLookupAddedEnv : ∀ nm tv, onnxValEnvLookup (added ++ restrictOnnxValEnv st.mp evalSt.env) nm = some tv →
      onnxValEnvLookup (added ++ evalSt.env) nm = some tv := by
    intro nm tv hLu
    rw [onnxValEnvLookup_append_eq] at hLu ⊢
    cases hA : onnxValEnvLookup added nm with
    | some v => simp only [hA] at hLu ⊢; exact hLu
    | none =>
      simp only [hA] at hLu ⊢
      rw [onnxValEnvLookup_restrictOnnxValEnv] at hLu
      split at hLu
      · exact hLu
      · cases hLu
  have hLookupOldPres : ∀ nm tv, onnxValEnvLookup evalSt.env nm = some tv →
      onnxValEnvLookup (added ++ evalSt.env) nm = some tv := by
    intro nm tv hLu
    rw [onnxValEnvLookup_append_eq, hAddedNotBound nm (by simp [hLu])]; exact hLu
  refine ⟨{ evalSt with env := added ++ evalSt.env, int64Inits := i64', deqEnv := deqEnv1 },
    envCore1, hEvExt, hEvCore, ?_, ?_⟩
  · refine {
      fp16InitsEq := hRel.fp16InitsEq
      quantInitsEq := hRel.quantInitsEq
      int64InitsEq := rfl
      f32InitsEq := hRel.f32InitsEq
      deqRel := hDeq1
      envDom := fun nm => by
        rw [onnxValEnvLookup_append_eq]
        have hDom1 := hRel1.1 nm
        rw [hSubEq, onnxValEnvLookup_append_eq] at hDom1
        cases hA : onnxValEnvLookup added nm with
        | some v =>
          simp only [hA, Option.isSome_some] at hDom1 ⊢
          rw [hDom1]; rfl
        | none =>
          simp only [hA] at hDom1 ⊢
          rw [onnxValEnvLookup_restrictOnnxValEnv] at hDom1
          have hMpEq : (lookupLowerMap mp1 nm).isSome = (lookupLowerMap st.mp nm).isSome := by
            rw [hDom1]
            cases hM : (lookupLowerMap st.mp nm).isSome with
            | false => simp
            | true =>
              simp only [↓reduceIte]
              have hDom0 := hRel.envDom nm
              rw [hM] at hDom0; simp at hDom0; exact hDom0
          rw [hMpEq]; exact hRel.envDom nm
      mpValid := fun nm vid sh isC hLu => by
        obtain ⟨hLt, tv, hOnnxSub, hCore, hSh, hDims⟩ := hRel1.2.1 nm vid sh isC hLu
        rw [hSubEq] at hOnnxSub
        exact ⟨hLt, tv, hLookupAddedEnv nm tv hOnnxSub, hCore, hSh, hDims⟩
      freshCore := hRel1.2.2
      staticValid := fun nm e hLu => hLookupOldPres nm e.toTensorVal (hRel.staticValid nm e hLu)
      symValid := fun nm sv hLu => by
        obtain ⟨tv, hOnnx, hValid, hNotFp⟩ := hRel.symValid nm sv hLu
        exact ⟨tv, hLookupOldPres nm tv hOnnx, hValid.mono hLe hPres, hNotFp⟩
      fp16InitsMatch := fun s hs hLu => hLookupOldPres s _ (hRel.fp16InitsMatch s hs hLu)
      constSpecsMatch := fun s hs hLu => hLookupOldPres s _ (hRel.constSpecsMatch s hs hLu)
    }
  · intro hNN
    obtain ⟨hCoreNN, hMpNN⟩ := hNNSub hNN.to_restricted
    refine ⟨hCoreNN, ?_, ?_⟩
    · intro nm vid sh hLu
      obtain ⟨tv, hOnnxSub, hNoNaN⟩ := hMpNN nm vid sh false hLu rfl
      rw [hSubEq] at hOnnxSub
      exact ⟨tv, hLookupAddedEnv nm tv hOnnxSub, hNoNaN⟩
    · intro nm sv hLu
      obtain ⟨tv, hOnnx, hNoNaN⟩ := hNN.2 nm sv hLu
      exact ⟨tv, hLookupOldPres nm tv hOnnx, hNoNaN⟩

-- ============================================================================
-- 2. Rank-5 Symbolic View Creation & 5D Index Bijection Helpers
-- ============================================================================

private theorem mkRank5ReshapeSymView_valid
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

private theorem evalTranspose_packedReshape_valid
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

private theorem evalSlice_packedPermuted_valid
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

-- ============================================================================
-- 3. `lowerReshapeExtended_sim`
-- ============================================================================

theorem lowerReshapeExtended_sim
    {opset : Int} {st st' : LowerState} {nds : List (IRNode CoreOp)} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hNotI64 : (decide (nd.inputs.size ≥ 1) && (onnxInt64EnvLookup st.int64Inits nd.inputs[0]!).isSome) = false)
    (hOp : nd.opType = "Reshape")
    (hStep : lowerReshapeExtended opset st nd = .ok (st', nds))
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st st' nd nds evalSt envCore := by
  obtain ⟨hFreshEval, hOutProps⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  unfold lowerReshapeExtended at hStep
  obtain ⟨hOp5, h1⟩ := except_ite_prop_throw_v hStep
  obtain ⟨hIO, h2⟩ := except_ite_throw_v h1
  obtain ⟨allowZero, hAllowZ, h3⟩ := except_bind_ok h2
  have hOut1 : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hIn2 : nd.inputs.size = 2 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.1
  have hOutProp := hOutProps nd.outputs[0]! (array_toList_get0_mem hOut1)
  have hOutParts := isNameBoundInState_false_parts hOutProp.2
  have hNotI640 : (decide (nd.inputs.size ≥ 1) && (onnxInt64EnvLookup evalSt.int64Inits nd.inputs[0]!).isSome) = false := by
    rw [← hRel.int64InitsEq]; exact hNotI64
  cases hShSpec : onnxInt64EnvLookup st.int64Inits nd.inputs[1]! with
  | none => simp [hShSpec] at h3
  | some shapeSpec =>
    simp only [hShSpec] at h3
    obtain ⟨hSh1D, h4⟩ := except_ite_throw_v h3
    have hShSpecE : onnxInt64EnvLookup evalSt.int64Inits nd.inputs[1]! = some shapeSpec := by
      rw [← hRel.int64InitsEq]; exact hShSpec
    have mkEvalReshape : ∀ (x y : TensorVal UInt16) (outShape : List Nat),
        onnxValEnvLookup evalSt.env nd.inputs[0]! = some x →
        resolveOnnxReshapeShape allowZero x.shape shapeSpec.values = .ok outShape →
        evalReshape outShape.toArray x = some y →
        evalOnnxNodeExtended opset evalSt nd = .ok { evalSt with env := (nd.outputs[0]!, y) :: evalSt.env } := by
      intro x y outShape hOnnxX hResSh hEvR
      unfold evalOnnxNodeExtended
      simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
        hFreshEval, hOp, hNotI640]
      unfold evalOnnxReshape
      simp only [bind, Except.bind, pure, Except.pure, hOp5, hIO, hAllowZ, hOutProp.1,
        hOutParts.1, hOutParts.2.1, Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        hOnnxX, hShSpecE, hSh1D, hResSh, hEvR]
    -- Helper for emitting a flat bridged reshape from `(baseVid, baseSh)` to `outShape`
    have finishBridged : ∀ (baseVid : ValueId) (baseSh outShape : List Nat)
        (baseTv tvIn : TensorVal UInt16),
        onnxValEnvLookup evalSt.env nd.inputs[0]! = some tvIn →
        resolveOnnxReshapeShape allowZero tvIn.shape shapeSpec.values = .ok outShape →
        (onnxShapeToDims? outShape).isSome = true →
        baseVid < st.nextVid →
        envCore baseVid = some (liftFp16Tensor baseTv) →
        baseTv.shape = onnxShapeToCoreShape baseSh →
        shapeProd tvIn.shape = shapeProd baseSh →
        (∀ i h1 h2, tvIn.data ⟨i, h1⟩ = baseTv.data ⟨i, h2⟩) →
        (let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
         let (nv1, outVid, rNds) :=
           emitReshapeBridged baseName baseVid (onnxShapeToCoreShape baseSh) (onnxShapeToCoreShape outShape) st.nextVid
         (Except.ok ({ st with nextVid := nv1, mp := (nd.outputs[0]!, outVid, outShape, false) :: st.mp }, rNds) :
           Except String (LowerState × List (IRNode CoreOp))) = .ok (st', nds)) →
        ((∀ idx, isF16NaN (tvIn.data idx) = false) → True) →
        (AllNonNaNExt st evalSt → ∀ idx, isF16NaN (tvIn.data idx) = false) →
        LowerOnnxNodeExtResult opset st st' nd nds evalSt envCore := by
      intro baseVid baseSh outShape baseTv tvIn hOnnxIn hResSh hOutDims hBLt hBCore hBSh hProdIn hDataIn hEq _ hInNN
      have hOutPos : outShape.all (· > 0) = true :=
        onnxShapeToDims?_pos (Option.isSome_iff_exists.mp hOutDims).choose_spec
      have hProdOut : shapeProd tvIn.shape = shapeProd outShape :=
        (resolveOnnxReshapeShape_props hResSh).2.symm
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
          exact logicalToDims?_pos ((onnxShapeToDims?_eq_logicalToDims?_core outShape).symm.trans
            (Option.isSome_iff_exists.mp hOutDims).choose_spec)
        simp only [List.toList_toArray, hP, ↓reduceDIte, hPosC, ↓reduceIte, Option.some.injEq]
        apply tensorVal_ext_u16 (by simp [liftOnnxToCoreTensorVal, yOnnx])
        intro i hi1 hi2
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
          mkEvalReshape tvIn yOnnx outShape hOnnxIn hResSh hEvROnnx, hEvNds, ?_, fun hNN => ⟨?_, ?_⟩⟩
        · exact lowerStateRel_add_mp_act hRel hOutParts.1
            (Nat.le_trans hGe (Nat.le_succ _)) (Nat.lt_succ_self _)
            rfl hOutDims (Env.set_eq _ _ _)
            (fun v hv => by rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (Nat.lt_of_lt_of_le hv hGe)), hLo v hv])
            (fun v hv => by
              have hGt := Nat.lt_of_lt_of_le (Nat.lt_succ_self outVid) hv
              rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hGt), hHi v (Nat.le_of_lt hGt)]
              exact hRel.freshCore v (Nat.le_trans hGe (Nat.le_of_lt hGt)))
        · rw [evalNodes_onnx_eq_core_of_no_lut envCore rNds hNoL]; exact hEvNds
        · exact allNonNaNExt_add_mp_act hRel hOutParts.1 hNN (fun idx => hInNN hNN _)
    cases hSv : lookupSymView st.symViews nd.inputs[0]! with
    | some sv =>
      simp only [hSv] at h4
      obtain ⟨outShape, hResSh, h5⟩ := except_bind_ok h4
      obtain ⟨tvSv, hOnnxSv, hSvValid, _⟩ := hRel.symValid nd.inputs[0]! sv hSv
      have hTvSvSh := hSvValid.1
      have hResShTv : resolveOnnxReshapeShape allowZero tvSv.shape shapeSpec.values = .ok outShape :=
        hTvSvSh.symm ▸ hResSh
      cases sv with
      | packedSliced baseVid baseSh s k h dh idx swapSH =>
        dsimp only at h5
        obtain ⟨hGuard, h6⟩ := except_ite_throw_v h5
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, Option.isNone_eq_false_iff] at hGuard
        obtain ⟨hOutEq, hOutDims⟩ := hGuard
        obtain ⟨⟨nv1, outVid, rNds⟩, hEm, hPure⟩ := except_bind_ok h6
        cases hPure
        rcases hSvValid with ⟨_, hs, hk, hh, hdh, hIdx, hBSh, hBLt, hBDims, baseTv, hBCore, hBShEq, hDataSv⟩
        have hBShCore : baseTv.shape = [1, s, k * h * dh] ∨ baseTv.shape = [1, 1, s, k * h * dh] := by
          rw [hBShEq]; rcases hBSh with rfl | rfl <;> simp [onnxShapeToCoreShape]
        obtain ⟨yCore, envCore', hLe, hOutLt, hNoL, hEvNds, hCoreOut, hLo, hHi, hYSh, hYData⟩ :=
          emitPackedRank5Collapse4D_sim hEm hs hk hh hdh hIdx hBShCore hBLt hBCore
        have hOutPos : outShape.all (· > 0) = true :=
          onnxShapeToDims?_pos (Option.isSome_iff_exists.mp hOutDims).choose_spec
        have hProdEq : shapeProd tvSv.shape = shapeProd outShape :=
          (resolveOnnxReshapeShape_props hResShTv).2.symm
        have hEvROnnx : evalReshape outShape.toArray tvSv = some yCore := by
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
                Nat.div_lt_of_lt_mul hMod,
                Nat.div_lt_of_lt_mul hTop, Nat.mod_lt _ hdh, ?_⟩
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
                Nat.div_lt_of_lt_mul hTop,
                Nat.div_lt_of_lt_mul hMod, Nat.mod_lt _ hdh, ?_⟩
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
          have hFin1 : (⟨i, by rw [hProdEq]; exact hi1⟩ : Fin (shapeProd tvSv.shape)) = ⟨_, h1Sv⟩ := Fin.ext hFlatEq.symm
          have hFin2 : (⟨i, hi2⟩ : Fin (shapeProd yCore.shape)) = ⟨_, h1Y⟩ := Fin.ext hFlatEq.symm
          dsimp only
          rw [show (⟨i, _⟩ : Fin (shapeProd tvSv.shape)) = ⟨_, h1Sv⟩ from Fin.ext hFlatEq.symm, hFin2]
          rw [hDataSv si hi di hsi hhi hdi h1Sv hInLtB, hYData si hi di hsi hhi hdi h1Y hInLtB]
        have hLiftY : liftOnnxToCoreTensorVal yCore = yCore := by
          apply liftOnnxToCoreTensorVal_eq_self; rw [hYSh]; cases swapSH <;> rfl
        refine ⟨_, envCore', mkEvalReshape tvSv yCore outShape hOnnxSv hResShTv hEvROnnx, hEvNds, ?_, fun hNN => ⟨?_, ?_⟩⟩
        · exact lowerStateRel_add_mp_act hRel hOutParts.1 hLe hOutLt (hYSh.trans hOutEq.symm)
            hOutDims (hLiftY.symm ▸ hCoreOut) hLo (fun v hv => (hHi v hv).trans (hRel.freshCore v (Nat.le_trans hLe hv)))
        · rw [evalNodes_onnx_eq_core_of_no_lut envCore rNds hNoL]; exact hEvNds
        · obtain ⟨tv0, hO0, hNN0⟩ := hNN.2 nd.inputs[0]! _ hSv
          have hEq : tv0 = tvSv := Option.some.inj (hO0.symm.trans hOnnxSv); subst hEq
          have hYNN : ∀ i, isF16NaN (yCore.data i) = false := by
            intro i
            unfold evalReshape at hEvROnnx
            have hPosA : outShape.toArray.all (· > 0) = true := by rw [← Array.all_toList]; exact hOutPos
            simp only [List.toList_toArray, hProdEq, ↓reduceDIte, hPosA, ↓reduceIte, Option.some.injEq] at hEvROnnx
            cases hEvROnnx; exact hNN0 _
          exact allNonNaNExt_add_mp_act hRel hOutParts.1 hNN hYNN
      | flatView baseVid baseSh symSh =>
        rcases hSvValid with ⟨_, hProdS, _, hBLt, hBDims, baseTv, hBCore, hBShEq, hDataSv⟩
        have hProdIn : shapeProd tvSv.shape = shapeProd baseSh := by rw [hTvSvSh]; exact hProdS
        by_cases hRk5 : (outShape.length == 5) = true
        · simp only [hRk5, ↓reduceIte] at h5; cases h5
          obtain ⟨hOutPos, hProdOut⟩ := resolveOnnxReshapeShape_props hResShTv
          let yOnnx : TensorVal UInt16 := { shape := outShape, data := fun idx => tvSv.data ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt hProdOut⟩ }
          have hEvROnnx : evalReshape outShape.toArray tvSv = some yOnnx := by
            unfold evalReshape
            have hPosA : outShape.toArray.all (· > 0) = true := by rw [← Array.all_toList]; exact hOutPos
            simp only [List.toList_toArray, hProdOut.symm, ↓reduceDIte, hPosA, ↓reduceIte]; rfl
          have hSvNew := mkRank5ReshapeSymView_valid hEvROnnx hBLt hBDims hBCore hBShEq hProdIn hDataSv
          refine ⟨_, envCore, mkEvalReshape tvSv yOnnx outShape hOnnxSv hResShTv hEvROnnx, rfl,
            lowerStateRel_add_symView hRel hOutParts.1 hSvNew,
            fun hNN => ⟨rfl, ?_⟩⟩
          obtain ⟨tv0, hO0, hNN0⟩ := hNN.2 nd.inputs[0]! _ hSv
          have hEq : tv0 = tvSv := Option.some.inj (hO0.symm.trans hOnnxSv); subst hEq
          exact allNonNaNExt_add_symView hRel hOutParts.1 hNN (fun i => hNN0 _)
        · have hRkF := Bool.eq_false_iff.mpr hRk5
          simp only [hRkF, Bool.false_eq_true, ↓reduceIte] at h5
          obtain ⟨hOutDimsN, h6⟩ := except_ite_throw_v h5
          have hOutDims : (onnxShapeToDims? outShape).isSome = true := by
            cases hD : onnxShapeToDims? outShape with | none => simp [hD] at hOutDimsN | some _ => rfl
          exact finishBridged baseVid baseSh outShape baseTv tvSv hOnnxSv hResShTv hOutDims hBLt hBCore hBShEq
            hProdIn hDataSv h6 (fun _ => trivial) (fun hNN => by
              obtain ⟨tv0, hO0, hNN0⟩ := hNN.2 nd.inputs[0]! _ hSv
              have hEq : tv0 = tvSv := Option.some.inj (hO0.symm.trans hOnnxSv); subst hEq; exact hNN0)
      | packedReshape baseVid baseSh s k h dh =>
        rcases hSvValid with ⟨_, hs, hk, hh, hdh, hBSh, hBLt, hBDims, baseTv, hBCore, hBShEq, hDataSv⟩
        have hProdIn : shapeProd tvSv.shape = shapeProd baseSh := by
          rw [hTvSvSh]; rcases hBSh with rfl | rfl <;> simp [OnnxSymView.shape, shapeProd, Nat.mul_assoc]
        by_cases hRk5 : (outShape.length == 5) = true
        · simp only [hRk5, ↓reduceIte] at h5; cases h5
          obtain ⟨hOutPos, hProdOut⟩ := resolveOnnxReshapeShape_props hResShTv
          let yOnnx : TensorVal UInt16 := { shape := outShape, data := fun idx => tvSv.data ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt hProdOut⟩ }
          have hEvROnnx : evalReshape outShape.toArray tvSv = some yOnnx := by
            unfold evalReshape
            have hPosA : outShape.toArray.all (· > 0) = true := by rw [← Array.all_toList]; exact hOutPos
            simp only [List.toList_toArray, hProdOut.symm, ↓reduceDIte, hPosA, ↓reduceIte]; rfl
          have hSvNew := mkRank5ReshapeSymView_valid hEvROnnx hBLt hBDims hBCore hBShEq hProdIn hDataSv
          refine ⟨_, envCore, mkEvalReshape tvSv yOnnx outShape hOnnxSv hResShTv hEvROnnx, rfl,
            lowerStateRel_add_symView hRel hOutParts.1 hSvNew,
            fun hNN => ⟨rfl, ?_⟩⟩
          obtain ⟨tv0, hO0, hNN0⟩ := hNN.2 nd.inputs[0]! _ hSv
          have hEq : tv0 = tvSv := Option.some.inj (hO0.symm.trans hOnnxSv); subst hEq
          exact allNonNaNExt_add_symView hRel hOutParts.1 hNN (fun i => hNN0 _)
        · have hRkF := Bool.eq_false_iff.mpr hRk5
          simp only [hRkF, Bool.false_eq_true, ↓reduceIte] at h5
          obtain ⟨hOutDimsN, h6⟩ := except_ite_throw_v h5
          have hOutDims : (onnxShapeToDims? outShape).isSome = true := by
            cases hD : onnxShapeToDims? outShape with | none => simp [hD] at hOutDimsN | some _ => rfl
          exact finishBridged baseVid baseSh outShape baseTv tvSv hOnnxSv hResShTv hOutDims hBLt hBCore hBShEq
            hProdIn hDataSv h6 (fun _ => trivial) (fun hNN => by
              obtain ⟨tv0, hO0, hNN0⟩ := hNN.2 nd.inputs[0]! _ hSv
              have hEq : tv0 = tvSv := Option.some.inj (hO0.symm.trans hOnnxSv); subst hEq; exact hNN0)
      | packedPermuted _ _ _ _ _ _ _ _ => cases h5
    | none =>
      simp only [hSv] at h4
      obtain ⟨⟨inVid, inShape⟩, hInAct, h5⟩ := except_bind_ok h4
      obtain ⟨outShape, hResSh, h6⟩ := except_bind_ok h5
      have hLu := lookupActivation_ok hInAct
      obtain ⟨hInLt, tvIn, hOnnxIn, hCoreIn, hTvSh, hInDimsFn⟩ := hRel.mpValid nd.inputs[0]! inVid inShape false hLu
      simp only [Bool.false_eq_true, ↓reduceIte] at hCoreIn
      have hResShTv : resolveOnnxReshapeShape allowZero tvIn.shape shapeSpec.values = .ok outShape :=
        hTvSh.symm ▸ hResSh
      have hDataIn : ∀ (i : Nat) (h1 : i < shapeProd tvIn.shape) (h2 : i < shapeProd (liftOnnxToCoreTensorVal tvIn).shape),
          tvIn.data ⟨i, h1⟩ = (liftOnnxToCoreTensorVal tvIn).data ⟨i, h2⟩ := fun _ _ _ => rfl
      by_cases hRk5 : (outShape.length == 5) = true
      · simp only [hRk5, ↓reduceIte] at h6; cases h6
        obtain ⟨hOutPos, hProdOut⟩ := resolveOnnxReshapeShape_props hResShTv
        let yOnnx : TensorVal UInt16 := { shape := outShape, data := fun idx => tvIn.data ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt hProdOut⟩ }
        have hEvROnnx : evalReshape outShape.toArray tvIn = some yOnnx := by
          unfold evalReshape
          have hPosA : outShape.toArray.all (· > 0) = true := by rw [← Array.all_toList]; exact hOutPos
          simp only [List.toList_toArray, hProdOut.symm, ↓reduceDIte, hPosA, ↓reduceIte]; rfl
        have hSvNew := mkRank5ReshapeSymView_valid hEvROnnx hInLt (hInDimsFn rfl) hCoreIn
          (by rw [liftOnnxToCoreTensorVal_shape, hTvSh]) (by rw [hTvSh]) hDataIn
        refine ⟨_, envCore, mkEvalReshape tvIn yOnnx outShape hOnnxIn hResShTv hEvROnnx, rfl,
          lowerStateRel_add_symView hRel hOutParts.1 hSvNew,
          fun hNN => ⟨rfl, ?_⟩⟩
        obtain ⟨tv0, hO0, hNN0⟩ := hNN.1 nd.inputs[0]! inVid inShape hLu
        have hEq : tv0 = tvIn := Option.some.inj (hO0.symm.trans hOnnxIn); subst hEq
        exact allNonNaNExt_add_symView hRel hOutParts.1 hNN (fun i => hNN0 _)
      · have hRkF := Bool.eq_false_iff.mpr hRk5
        simp only [hRkF, Bool.false_eq_true, ↓reduceIte] at h6
        obtain ⟨hOutDimsN, h7⟩ := except_ite_throw_v h6
        have hOutDims : (onnxShapeToDims? outShape).isSome = true := by
          cases hD : onnxShapeToDims? outShape with | none => simp [hD] at hOutDimsN | some _ => rfl
        exact finishBridged inVid inShape outShape (liftOnnxToCoreTensorVal tvIn) tvIn hOnnxIn hResShTv
          hOutDims hInLt hCoreIn (by rw [liftOnnxToCoreTensorVal_shape, hTvSh]) (by rw [hTvSh])
          hDataIn h7 (fun _ => trivial) (fun hNN => by
            obtain ⟨tv0, hO0, hNN0⟩ := hNN.1 nd.inputs[0]! inVid inShape hLu
            have hEq : tv0 = tvIn := Option.some.inj (hO0.symm.trans hOnnxIn); subst hEq; exact hNN0)

-- ============================================================================
-- 5. `lowerTransposeExtended_sim`
-- ============================================================================

theorem lowerTransposeExtended_sim
    {opset : Int} {st st' : LowerState} {nds : List (IRNode CoreOp)} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Transpose")
    (hStep : lowerTransposeExtended st nd = .ok (st', nds))
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st st' nd nds evalSt envCore := by
  obtain ⟨hFreshEval, hOutProps⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  unfold lowerTransposeExtended at hStep
  obtain ⟨hIO, h1⟩ := except_ite_throw_v hStep
  have hOut1 : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hOutProp := hOutProps nd.outputs[0]! (array_toList_get0_mem hOut1)
  have hOutParts := isNameBoundInState_false_parts hOutProp.2
  cases hSv : lookupSymView st.symViews nd.inputs[0]! with
  | some sv =>
    simp only [hSv] at h1
    obtain ⟨perm?, hPerm?, h2⟩ := except_bind_ok h1
    obtain ⟨perm, hPerm, h3⟩ := except_bind_ok h2
    obtain ⟨tvSv, hOnnxSv, hSvValid, _⟩ := hRel.symValid nd.inputs[0]! sv hSv
    have hPermTv : resolveOnnxTransposePerm tvSv.shape.length perm? = .ok perm := by
      rw [hSvValid.1]; exact hPerm
    cases sv with
    | packedReshape baseVid baseSh s k h dh =>
      dsimp only at h3
      have hBranch : ∃ (bf sw : Bool),
          ((bf = false ∧ sw = true ∧ perm = #[2, 0, 3, 1, 4]) ∨
           (bf = false ∧ sw = false ∧ perm = #[2, 0, 1, 3, 4]) ∨
           (bf = true ∧ sw = true ∧ perm = #[0, 2, 3, 1, 4]) ∨
           (bf = true ∧ sw = false ∧ perm = #[0, 2, 1, 3, 4])) ∧
          st' = { st with symViews := (nd.outputs[0]!, .packedPermuted baseVid baseSh s k h dh bf sw) :: st.symViews } ∧
          nds = [] := by
        by_cases h1p : (perm == #[2, 0, 3, 1, 4]) = true
        · simp only [h1p, ↓reduceIte] at h3; cases h3
          exact ⟨false, true, Or.inl ⟨rfl, rfl, beq_iff_eq.mp h1p⟩, rfl, rfl⟩
        · simp only [Bool.eq_false_iff.mpr h1p, Bool.false_eq_true, ↓reduceIte] at h3
          by_cases h2p : (perm == #[2, 0, 1, 3, 4]) = true
          · simp only [h2p, ↓reduceIte] at h3; cases h3
            exact ⟨false, false, Or.inr (Or.inl ⟨rfl, rfl, beq_iff_eq.mp h2p⟩), rfl, rfl⟩
          · simp only [Bool.eq_false_iff.mpr h2p, Bool.false_eq_true, ↓reduceIte] at h3
            by_cases h3p : (perm == #[0, 2, 3, 1, 4]) = true
            · simp only [h3p, ↓reduceIte] at h3; cases h3
              exact ⟨true, true, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, beq_iff_eq.mp h3p⟩)), rfl, rfl⟩
            · simp only [Bool.eq_false_iff.mpr h3p, Bool.false_eq_true, ↓reduceIte] at h3
              by_cases h4p : (perm == #[0, 2, 1, 3, 4]) = true
              · simp only [h4p, ↓reduceIte] at h3; cases h3
                exact ⟨true, false, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, beq_iff_eq.mp h4p⟩)), rfl, rfl⟩
              · simp only [Bool.eq_false_iff.mpr h4p, Bool.false_eq_true, ↓reduceIte] at h3; cases h3
      obtain ⟨bf, sw, hP, rfl, rfl⟩ := hBranch
      obtain ⟨tvOut, hEvTr, hValidOut, _, hOutNN⟩ := evalTranspose_packedReshape_valid hSvValid hP
      have hEvExt : evalOnnxNodeExtended opset evalSt nd = .ok { evalSt with env := (nd.outputs[0]!, tvOut) :: evalSt.env } := by
        have hDisjI := checkOutputsDisjointFromInt64_of_fresh evalSt.int64Inits nd.outputs.toList
          (fun nm hm => by rw [(isNameBoundInState_false_parts (hOutProps nm hm).2).2.1]; rfl)
        have hDisjQ := checkOutputsDisjointFromQuant_of_fresh evalSt.quantInits nd.outputs.toList
          (fun nm hm => by rw [(isNameBoundInState_false_parts (hOutProps nm hm).2).2.2.1]; rfl)
        have hDisjD := checkOutputsDisjointFromDeq_of_fresh evalSt.deqEnv nd.outputs.toList
          (fun nm hm => by rw [(isNameBoundInState_false_parts (hOutProps nm hm).2).2.2.2.2]; rfl)
        have hTrEv : evalOnnxTranspose evalSt.env nd = .ok ((nd.outputs[0]!, tvOut) :: evalSt.env) := by
          unfold evalOnnxTranspose
          simp only [bind, Except.bind, pure, Except.pure, hIO, Bool.false_eq_true, ↓reduceIte,
            hPerm?, hOutProp.1, hOutParts.1, Option.isSome_none, hOnnxSv, hPermTv, hEvTr]
        unfold evalOnnxNodeExtended evalOnnxNode
        simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
          hFreshEval, hOp, hDisjI, hDisjQ, hDisjD]
        rw [hTrEv]; rfl
      refine ⟨_, envCore, hEvExt, rfl, lowerStateRel_add_symView hRel hOutParts.1 hValidOut,
        fun hNN => ⟨rfl, ?_⟩⟩
      obtain ⟨tv0, hO0, hNN0⟩ := hNN.2 nd.inputs[0]! _ hSv
      have hEq : tv0 = tvSv := Option.some.inj (hO0.symm.trans hOnnxSv); subst hEq
      exact allNonNaNExt_add_symView hRel hOutParts.1 hNN (hOutNN hNN0)
    | packedPermuted _ _ _ _ _ _ _ _ => cases h3
    | packedSliced _ _ _ _ _ _ _ _ => cases h3
    | flatView _ _ _ => cases h3
  | none =>
    simp only [hSv] at h1
    obtain ⟨⟨nv1, mp1, nds1⟩, hTr, hPure⟩ := except_bind_ok h1
    cases hPure
    have hDisjI := checkOutputsDisjointFromInt64_of_fresh st.int64Inits nd.outputs.toList
      (fun nm hm => by rw [hRel.int64InitsEq, (isNameBoundInState_false_parts (hOutProps nm hm).2).2.1]; rfl)
    have hDisjQ := checkOutputsDisjointFromQuant_of_fresh st.quantInits nd.outputs.toList
      (fun nm hm => by rw [hRel.quantInitsEq, (isNameBoundInState_false_parts (hOutProps nm hm).2).2.2.1]; rfl)
    have hDisjD := checkOutputsDisjointFromDeqLower_of_fresh st.deqMp nd.outputs.toList
      (fun nm hm => by
        have := (isNameBoundInState_false_parts (hOutProps nm hm).2).2.2.2.2
        have hE := hRel.deqRel.1 nm; rw [this] at hE; exact hE)
    have hLegStep : lowerOnnxNode opset [] st.int64Inits st.quantInits st.nextVid st.mp st.deqMp nd =
        .ok (nv1, mp1, st.int64Inits, st.deqMp, nds1) := by
      unfold lowerOnnxNode
      simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
        hDisjI, hDisjQ, hDisjD, hOp]
      rw [hTr]; rfl
    exact liftLegacyStep_sim hRel hFresh (fun _ _ hm => by cases hm) hLegStep (fun hEvSub => by
      have hExt : OnnxNodeEnvExtends [] evalSt.fp16Inits (restrictOnnxValEnv st.mp evalSt.env) evalSt.env nd.outputs.toList := by
        unfold OnnxNodeEnvExtends
        exact ⟨(fun _ _ h => by cases h),
          (fun nm tv h => by rw [onnxValEnvLookup_restrictOnnxValEnv] at h; split at h <;> first | exact h | cases h),
          (fun nm hm => by rw [(isNameBoundInState_false_parts (hOutProps nm hm).2).1]; rfl)⟩
      obtain ⟨added, hSubEq, hMem, hEvFull⟩ := evalOnnxNode_env_lift hExt hEvSub
      refine ⟨added, hSubEq, hMem, ?_⟩
      unfold evalOnnxNodeExtended
      rw [hRel.quantInitsEq, hRel.int64InitsEq] at hEvFull
      simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
        hFreshEval, hOp]
      change (evalOnnxNode opset evalSt.fp16Inits evalSt.quantInits evalSt.int64Inits evalSt.deqEnv evalSt.env nd >>= _) = _
      rw [hEvFull]; simp only [bind, Except.bind, hRel.int64InitsEq])

-- ============================================================================
-- 6. `lowerUnsqueezeExtended_sim` & `lowerSqueezeExtended_sim`
-- ============================================================================

theorem lowerUnsqueezeExtended_sim
    {opset : Int} {st st' : LowerState} {nds : List (IRNode CoreOp)} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hNotI64 : (decide (nd.inputs.size ≥ 1) && (onnxInt64EnvLookup st.int64Inits nd.inputs[0]!).isSome) = false)
    (hOp : nd.opType = "Unsqueeze")
    (hStep : lowerUnsqueezeExtended opset st nd = .ok (st', nds))
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st st' nd nds evalSt envCore := by
  obtain ⟨hFreshEval, hOutProps⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  unfold lowerUnsqueezeExtended at hStep
  obtain ⟨axesVals, hAxes, h1⟩ := except_bind_ok hStep
  obtain ⟨hAxNe, h2⟩ := except_ite_throw_v h1
  obtain ⟨⟨inVid, inShape⟩, hInAct, h3⟩ := except_bind_ok h2
  obtain ⟨sortedAxes, hSort, h4⟩ := except_bind_ok h3
  have hOut1 : nd.outputs.size = 1 := by
    unfold extractOnnxUnsqueezeAxes at hAxes
    by_cases h13 : opset >= 13
    · simp only [h13, ↓reduceIte] at hAxes
      obtain ⟨hIO, _⟩ := except_ite_throw_v hAxes
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    · simp only [h13, ↓reduceIte] at hAxes
      obtain ⟨hIO, _⟩ := except_ite_throw_v hAxes
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hOutProp := hOutProps nd.outputs[0]! (array_toList_get0_mem hOut1)
  have hOutParts := isNameBoundInState_false_parts hOutProp.2
  have hNotI640 : (decide (nd.inputs.size ≥ 1) && (onnxInt64EnvLookup evalSt.int64Inits nd.inputs[0]!).isSome) = false := by
    rw [← hRel.int64InitsEq]; exact hNotI64
  have hLu := lookupActivation_ok hInAct
  obtain ⟨hInLt, tvIn, hOnnxIn, hCoreIn, hTvSh, hInDimsFn⟩ := hRel.mpValid nd.inputs[0]! inVid inShape false hLu
  simp only [Bool.false_eq_true, ↓reduceIte] at hCoreIn
  let outShape := insertUnitAxesAux 0 sortedAxes (inShape.length + axesVals.size) inShape
  have hSortProps := normalizeSortUniqueAxesAux_props "Unsqueeze" (inShape.length + axesVals.size) [] axesVals.toList
    List.nodup_nil (fun _ hm => by cases hm) hSort
  have hFiltAll : sortedAxes.filter (fun a => decide (0 ≤ a) && decide (a < 0 + (inShape.length + axesVals.size))) = sortedAxes := by
    rw [List.filter_eq_self]
    intro a ha
    have hLt := hSortProps.2.1 a ha
    simp [hLt]
  have hProdOut : shapeProd outShape = shapeProd inShape :=
    shapeProd_insertUnitAxesAux_v 0 sortedAxes (inShape.length + axesVals.size) inShape
      hSortProps.1 (by rw [hFiltAll, hSortProps.2.2]; simp; omega)
  have hInPos : inShape.all (· > 0) = true :=
    onnxShapeToDims?_pos (Option.isSome_iff_exists.mp (hInDimsFn rfl)).choose_spec
  have hOutPos : outShape.all (· > 0) = true := insertUnitAxesAux_all_pos 0 sortedAxes _ inShape hInPos
  let yOnnx : TensorVal UInt16 := { shape := outShape, data := fun idx => tvIn.data ⟨idx.val, by rw [hTvSh, ← hProdOut]; exact idx.isLt⟩ }
  have hEvROnnx : evalReshape outShape.toArray tvIn = some yOnnx := by
    unfold evalReshape
    have hP : shapeProd tvIn.shape = shapeProd outShape := by rw [hTvSh, hProdOut]
    have hPosA : outShape.toArray.all (· > 0) = true := by rw [← Array.all_toList]; exact hOutPos
    simp only [List.toList_toArray, hP, ↓reduceDIte, hPosA, ↓reduceIte]; rfl
  have hEvExt : evalOnnxNodeExtended opset evalSt nd = .ok { evalSt with env := (nd.outputs[0]!, yOnnx) :: evalSt.env } := by
    have hAxesE : extractOnnxUnsqueezeAxes opset evalSt.int64Inits nd = .ok axesVals := by
      rw [← hRel.int64InitsEq]; exact hAxes
    unfold evalOnnxNodeExtended evalOnnxUnsqueezeExtended
    simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
      hFreshEval, hOp, hNotI640, hAxesE, hAxNe, hOnnxIn, hTvSh, hSort]
    exact congrArg (fun o => match o with | some y => Except.ok { evalSt with env := (nd.outputs[0]!, y) :: evalSt.env } | none => throw s!"evalOnnxNode: Unsqueeze evaluation failed for {inShape} -> {outShape}") hEvROnnx
  by_cases hRk5 : (outShape.length == 5) = true
  · simp only [outShape] at hRk5
    simp only [hRk5, ↓reduceIte] at h4; cases h4
    have hSvNew := mkRank5ReshapeSymView_valid hEvROnnx hInLt (hInDimsFn rfl) hCoreIn
      (by rw [liftOnnxToCoreTensorVal_shape, hTvSh]) (by rw [hTvSh]) (fun _ _ _ => rfl)
    refine ⟨_, envCore, hEvExt, rfl, lowerStateRel_add_symView hRel hOutParts.1 hSvNew,
      fun hNN => ⟨rfl, ?_⟩⟩
    obtain ⟨tv0, hO0, hNN0⟩ := hNN.1 nd.inputs[0]! inVid inShape hLu
    have hEq : tv0 = tvIn := Option.some.inj (hO0.symm.trans hOnnxIn); subst hEq
    exact allNonNaNExt_add_symView hRel hOutParts.1 hNN (fun i => hNN0 _)
  · have hRkF := Bool.eq_false_iff.mpr hRk5
    simp only [outShape] at hRkF
    simp only [hRkF, Bool.false_eq_true, ↓reduceIte] at h4
    obtain ⟨hOutDimsN, h5⟩ := except_ite_throw_v h4
    have hOutDims : (onnxShapeToDims? outShape).isSome = true := by
      dsimp only [outShape]
      cases hD : onnxShapeToDims? (insertUnitAxesAux 0 sortedAxes (inShape.length + axesVals.size) inShape) with
      | none => simp [hD] at hOutDimsN
      | some _ => rfl
    have hEvRCore : evalReshape (onnxShapeToCoreShape outShape).toArray (liftOnnxToCoreTensorVal tvIn) =
        some (liftOnnxToCoreTensorVal yOnnx) := by
      unfold evalReshape
      have hP : shapeProd (liftOnnxToCoreTensorVal tvIn).shape = shapeProd (onnxShapeToCoreShape outShape) := by
        rw [liftOnnxToCoreTensorVal_shape, shapeProd_onnxShapeToCoreShape, shapeProd_onnxShapeToCoreShape, hTvSh, hProdOut]
      have hPosC : (onnxShapeToCoreShape outShape).toArray.all (· > 0) = true := by
        rw [← Array.all_toList]
        exact logicalToDims?_pos ((onnxShapeToDims?_eq_logicalToDims?_core outShape).symm.trans
          (Option.isSome_iff_exists.mp hOutDims).choose_spec)
      simp only [List.toList_toArray, hP, ↓reduceDIte, hPosC, ↓reduceIte, Option.some.injEq]
      apply tensorVal_ext_u16 (by simp [liftOnnxToCoreTensorVal, yOnnx])
      intro _ _ _; rfl
    let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
    cases hEm : emitReshapeBridged baseName inVid (onnxShapeToCoreShape inShape) (onnxShapeToCoreShape outShape) st.nextVid with
    | mk nv1 p1 =>
      rcases p1 with ⟨outVid, rNds⟩
      simp only [baseName, outShape] at hEm
      rw [hEm] at h5; cases h5
      obtain ⟨envMid, rfl, hGe, hNoL, hEvNds, hLo, hHi⟩ :=
        emitReshapeBridged_sim hEm hInLt hCoreIn (by rw [liftOnnxToCoreTensorVal_shape, hTvSh]) hEvRCore
      refine ⟨_, Env.set envMid outVid (liftFp16Tensor (liftOnnxToCoreTensorVal yOnnx)), hEvExt, hEvNds, ?_, fun hNN => ⟨?_, ?_⟩⟩
      · exact lowerStateRel_add_mp_act hRel hOutParts.1
          (Nat.le_trans hGe (Nat.le_succ _)) (Nat.lt_succ_self _)
          rfl hOutDims (Env.set_eq _ _ _)
          (fun v hv => by rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (Nat.lt_of_lt_of_le hv hGe)), hLo v hv])
          (fun v hv => by
            have hGt := Nat.lt_of_lt_of_le (Nat.lt_succ_self outVid) hv
            rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hGt), hHi v (Nat.le_of_lt hGt)]
            exact hRel.freshCore v (Nat.le_trans hGe (Nat.le_of_lt hGt)))
      · rw [evalNodes_onnx_eq_core_of_no_lut envCore rNds hNoL]; exact hEvNds
      · obtain ⟨tv0, hO0, hNN0⟩ := hNN.1 nd.inputs[0]! inVid inShape hLu
        have hEq : tv0 = tvIn := Option.some.inj (hO0.symm.trans hOnnxIn); subst hEq
        exact allNonNaNExt_add_mp_act hRel hOutParts.1 hNN (fun i => hNN0 _)

private theorem squeeze_shape_props {axesVals? : Option (Array Int)} {inShape outShape : List Nat}
    (hPos : inShape.all (· > 0) = true)
    (hComp : (match axesVals? with
      | some axesVals => do
        if axesVals.isEmpty then throw "lowerOnnxToCore: Squeeze axes must be non-empty"
        let sortedAxes ← normalizeSortUniqueAxesAux "Squeeze" inShape.length [] axesVals.toList
        if !sortedAxes.all (fun a => inShape.getD a 0 == 1) then
          throw s!"lowerOnnxToCore: Squeeze cannot squeeze non-unit axis in {inShape}"
        pure (dropAxesFromShapeAux 0 sortedAxes inShape)
      | none => pure (inShape.filter (· != 1))) = .ok outShape) :
    outShape.all (· > 0) = true ∧ shapeProd outShape = shapeProd inShape ∧
    (match axesVals? with
      | some axesVals => do
        if axesVals.isEmpty then throw "evalOnnxNode: Squeeze axes must be non-empty"
        let sortedAxes ← normalizeSortUniqueAxesAux "Squeeze" inShape.length [] axesVals.toList
        if !sortedAxes.all (fun a => inShape.getD a 0 == 1) then
          throw s!"evalOnnxNode: Squeeze cannot squeeze non-unit axis in shape {inShape} with axes {sortedAxes}"
        pure (dropAxesFromShapeAux 0 sortedAxes inShape)
      | none => pure (inShape.filter (· != 1))) = .ok outShape := by
  have hDropAux : ∀ (idx : Nat) (axes sh : List Nat),
      sh.all (· > 0) = true →
      (∀ a ∈ axes, idx ≤ a → sh.getD (a - idx) 0 = 1) →
      (dropAxesFromShapeAux idx axes sh).all (· > 0) = true ∧
      shapeProd (dropAxesFromShapeAux idx axes sh) = shapeProd sh := by
    intro idx axes sh
    induction sh generalizing idx with
    | nil => intro _ _; exact ⟨rfl, rfl⟩
    | cons d rest ih =>
      intro hP hO
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hP
      have hRestO : ∀ a ∈ axes, idx + 1 ≤ a → rest.getD (a - (idx + 1)) 0 = 1 := by
        intro a ha hGe
        have h1 := hO a ha (by omega)
        have hSub : a - idx = (a - (idx + 1)) + 1 := by omega
        rw [hSub, List.getD_cons_succ] at h1; exact h1
      obtain ⟨hRP, hRProd⟩ := ih (idx + 1) hP.2 hRestO
      unfold dropAxesFromShapeAux
      by_cases hC : axes.contains idx = true
      · simp only [hC, ↓reduceIte]
        have hD1 : d = 1 := by
          have := hO idx (List.elem_iff.mp hC) (Nat.le_refl _)
          simpa using this
        refine ⟨hRP, ?_⟩
        rw [hRProd, hD1]; simp [shapeProd]
      · simp only [Bool.eq_false_iff.mpr hC, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by simp [hP.1, hRP], by simp [shapeProd, hRProd]⟩
  have hFiltAux : ∀ sh : List Nat, sh.all (· > 0) = true →
      (sh.filter (· != 1)).all (· > 0) = true ∧ shapeProd (sh.filter (· != 1)) = shapeProd sh := by
    intro sh; induction sh with
    | nil => intro _; exact ⟨rfl, rfl⟩
    | cons d rest ih =>
      intro hP
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hP
      obtain ⟨hRP, hRProd⟩ := ih hP.2
      simp only [List.filter_cons]
      by_cases h1 : d = 1
      · subst h1; simp [shapeProd, hRP, hRProd]
      · have hNe : (d != 1) = true := by simp [bne, beq_false_of_ne h1]
        simp [hNe, hP.1, hRP, shapeProd, hRProd]
  cases axesVals? with
  | none =>
    cases hComp
    obtain ⟨h1, h2⟩ := hFiltAux inShape hPos
    exact ⟨h1, h2, rfl⟩
  | some axesVals =>
    dsimp only at hComp ⊢
    obtain ⟨hNe, h1⟩ := except_ite_throw_v hComp
    obtain ⟨sortedAxes, hSort, h2⟩ := except_bind_ok h1
    obtain ⟨hAll1, h3⟩ := except_ite_throw_v h2
    cases h3
    have hAll1T : sortedAxes.all (fun a => inShape.getD a 0 == 1) = true := by
      simpa [Bool.not_eq_false'] using hAll1
    obtain ⟨hP1, hP2⟩ := hDropAux 0 sortedAxes inShape hPos (fun a ha _ => by
      have := List.all_eq_true.mp hAll1T a ha
      simpa using this)
    refine ⟨hP1, hP2, ?_⟩
    simp only [bind, Except.bind, pure, Except.pure, hNe, Bool.false_eq_true, ↓reduceIte,
      hSort, hAll1T, Bool.not_true]

theorem lowerSqueezeExtended_sim
    {opset : Int} {st st' : LowerState} {nds : List (IRNode CoreOp)} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hNotI64 : (decide (nd.inputs.size ≥ 1) && (onnxInt64EnvLookup st.int64Inits nd.inputs[0]!).isSome) = false)
    (hOp : nd.opType = "Squeeze")
    (hStep : lowerSqueezeExtended opset st nd = .ok (st', nds))
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st st' nd nds evalSt envCore := by
  obtain ⟨hFreshEval, hOutProps⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  unfold lowerSqueezeExtended at hStep
  obtain ⟨axesVals?, hAxes, h1⟩ := except_bind_ok hStep
  have hOut1 : nd.outputs.size = 1 := by
    unfold extractOnnxSqueezeAxes at hAxes
    by_cases h13 : opset >= 13
    · simp only [h13, ↓reduceIte] at hAxes
      obtain ⟨hIO, _⟩ := except_ite_throw_v hAxes
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
    · simp only [h13, ↓reduceIte] at hAxes
      obtain ⟨hIO, _⟩ := except_ite_throw_v hAxes
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hOutProp := hOutProps nd.outputs[0]! (array_toList_get0_mem hOut1)
  have hOutParts := isNameBoundInState_false_parts hOutProp.2
  have mkEvalSqueeze : ∀ (x y : TensorVal UInt16) (outShape : List Nat),
      onnxValEnvLookup evalSt.env nd.inputs[0]! = some x →
      (match axesVals? with
        | some axesVals => do
          if axesVals.isEmpty then throw "evalOnnxNode: Squeeze axes must be non-empty"
          let sortedAxes ← normalizeSortUniqueAxesAux "Squeeze" x.shape.length [] axesVals.toList
          if !sortedAxes.all (fun a => x.shape.getD a 0 == 1) then
            throw s!"evalOnnxNode: Squeeze cannot squeeze non-unit axis in shape {x.shape} with axes {sortedAxes}"
          pure (dropAxesFromShapeAux 0 sortedAxes x.shape)
        | none => pure (x.shape.filter (· != 1))) = .ok outShape →
      evalReshape outShape.toArray x = some y →
      evalOnnxNodeExtended opset evalSt nd = .ok { evalSt with env := (nd.outputs[0]!, y) :: evalSt.env } := by
    intro x y outShape hOnnxX hSqSpec hEvR
    have hNotI640 : (decide (nd.inputs.size ≥ 1) && (onnxInt64EnvLookup evalSt.int64Inits nd.inputs[0]!).isSome) = false := by
      rw [← hRel.int64InitsEq]; exact hNotI64
    have hAxesE : extractOnnxSqueezeAxes opset evalSt.int64Inits nd = .ok axesVals? := by
      rw [← hRel.int64InitsEq]; exact hAxes
    unfold evalOnnxNodeExtended evalOnnxSqueezeExtended
    simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
      hFreshEval, hOp, hNotI640, hAxesE, hOnnxX]
    cases axesVals? with
    | none =>
      simp only [pure, Except.pure, Except.ok.injEq] at hSqSpec; subst hSqSpec
      simp only [hEvR]
    | some axesVals =>
      dsimp only at hSqSpec ⊢
      obtain ⟨hEmp, hS1⟩ := except_ite_throw_v hSqSpec
      obtain ⟨sAx, hSAx, hS2⟩ := except_bind_ok hS1
      obtain ⟨hAll1, hS3⟩ := except_ite_throw_v hS2
      cases hS3
      simp only [hEmp, Bool.false_eq_true, ↓reduceIte, hSAx, hAll1, hEvR]
  have finishBridged : ∀ (baseVid : ValueId) (baseSh outShape : List Nat)
      (baseTv tvIn : TensorVal UInt16),
      onnxValEnvLookup evalSt.env nd.inputs[0]! = some tvIn →
      tvIn.shape.all (· > 0) = true →
      (match axesVals? with
        | some axesVals => do
          if axesVals.isEmpty then throw "lowerOnnxToCore: Squeeze axes must be non-empty"
          let sortedAxes ← normalizeSortUniqueAxesAux "Squeeze" tvIn.shape.length [] axesVals.toList
          if !sortedAxes.all (fun a => tvIn.shape.getD a 0 == 1) then
            throw s!"lowerOnnxToCore: Squeeze cannot squeeze non-unit axis in {tvIn.shape}"
          pure (dropAxesFromShapeAux 0 sortedAxes tvIn.shape)
        | none => pure (tvIn.shape.filter (· != 1))) = .ok outShape →
      (onnxShapeToDims? outShape).isSome = true →
      baseVid < st.nextVid →
      envCore baseVid = some (liftFp16Tensor baseTv) →
      baseTv.shape = onnxShapeToCoreShape baseSh →
      shapeProd tvIn.shape = shapeProd baseSh →
      (∀ i h1 h2, tvIn.data ⟨i, h1⟩ = baseTv.data ⟨i, h2⟩) →
      (let baseName := if nd.name.isEmpty then nd.outputs[0]! else nd.name
       let (nv1, outVid, rNds) :=
         emitReshapeBridged baseName baseVid (onnxShapeToCoreShape baseSh) (onnxShapeToCoreShape outShape) st.nextVid
       (Except.ok ({ st with nextVid := nv1, mp := (nd.outputs[0]!, outVid, outShape, false) :: st.mp }, rNds) :
         Except String (LowerState × List (IRNode CoreOp))) = .ok (st', nds)) →
      (AllNonNaNExt st evalSt → ∀ idx, isF16NaN (tvIn.data idx) = false) →
      LowerOnnxNodeExtResult opset st st' nd nds evalSt envCore := by
    intro baseVid baseSh outShape baseTv tvIn hOnnxIn hPosIn hComp hOutDims hBLt hBCore hBSh hProdIn hDataIn hEq hInNN
    obtain ⟨hOutPos, hProdOut, hSqSpec⟩ := squeeze_shape_props hPosIn hComp
    let yOnnx : TensorVal UInt16 := { shape := outShape, data := fun idx => tvIn.data ⟨idx.val, hProdOut ▸ idx.isLt⟩ }
    have hEvROnnx : evalReshape outShape.toArray tvIn = some yOnnx := by
      unfold evalReshape
      have hPosA : outShape.toArray.all (· > 0) = true := by rw [← Array.all_toList]; exact hOutPos
      simp only [List.toList_toArray, hProdOut.symm, ↓reduceDIte, hPosA, ↓reduceIte]; rfl
    have hEvRCore : evalReshape (onnxShapeToCoreShape outShape).toArray baseTv =
        some (liftOnnxToCoreTensorVal yOnnx) := by
      unfold evalReshape
      have hP : shapeProd baseTv.shape = shapeProd (onnxShapeToCoreShape outShape) := by
        rw [hBSh, shapeProd_onnxShapeToCoreShape, shapeProd_onnxShapeToCoreShape, ← hProdIn, hProdOut]
      have hPosC : (onnxShapeToCoreShape outShape).toArray.all (· > 0) = true := by
        rw [← Array.all_toList]
        exact logicalToDims?_pos ((onnxShapeToDims?_eq_logicalToDims?_core outShape).symm.trans
          (Option.isSome_iff_exists.mp hOutDims).choose_spec)
      simp only [List.toList_toArray, hP, ↓reduceDIte, hPosC, ↓reduceIte, Option.some.injEq]
      apply tensorVal_ext_u16 (by simp [liftOnnxToCoreTensorVal, yOnnx])
      intro i hi1 hi2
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
        mkEvalSqueeze tvIn yOnnx outShape hOnnxIn hSqSpec hEvROnnx, hEvNds, ?_, fun hNN => ⟨?_, ?_⟩⟩
      · exact lowerStateRel_add_mp_act hRel hOutParts.1
          (Nat.le_trans hGe (Nat.le_succ _)) (Nat.lt_succ_self _)
          rfl hOutDims (Env.set_eq _ _ _)
          (fun v hv => by rw [Env.set_ne _ _ _ v (Nat.ne_of_lt (Nat.lt_of_lt_of_le hv hGe)), hLo v hv])
          (fun v hv => by
            have hGt := Nat.lt_of_lt_of_le (Nat.lt_succ_self outVid) hv
            rw [Env.set_ne _ _ _ v (Nat.ne_of_gt hGt), hHi v (Nat.le_of_lt hGt)]
            exact hRel.freshCore v (Nat.le_trans hGe (Nat.le_of_lt hGt)))
      · rw [evalNodes_onnx_eq_core_of_no_lut envCore rNds hNoL]; exact hEvNds
      · exact allNonNaNExt_add_mp_act hRel hOutParts.1 hNN (fun i => hInNN hNN _)
  cases hSv : lookupSymView st.symViews nd.inputs[0]! with
  | some sv =>
    simp only [hSv] at h1
    obtain ⟨outShape, hComp, h2⟩ := except_bind_ok h1
    obtain ⟨tvSv, hOnnxSv, hSvValid, _⟩ := hRel.symValid nd.inputs[0]! sv hSv
    have hTvSvSh := hSvValid.1
    have hCompTv : _ = Except.ok outShape := hTvSvSh.symm ▸ hComp
    cases sv with
    | packedSliced baseVid baseSh s k h dh idx swapSH =>
      dsimp only at h2
      obtain ⟨hGuard, h3⟩ := except_ite_throw_v h2
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, Option.isNone_eq_false_iff] at hGuard
      obtain ⟨hOutEq, hOutDims⟩ := hGuard
      obtain ⟨⟨nv1, outVid, rNds⟩, hEm, hPure⟩ := except_bind_ok h3
      cases hPure
      rcases hSvValid with ⟨_, hs, hk, hh, hdh, hIdx, hBSh, hBLt, hBDims, baseTv, hBCore, hBShEq, hDataSv⟩
      have hPosSv : tvSv.shape.all (· > 0) = true := by
        rw [hTvSvSh]; cases swapSH <;> simp [OnnxSymView.shape, hs, hh, hdh]
      obtain ⟨hOutPos, hProdOut, hSqSpec⟩ := squeeze_shape_props hPosSv hCompTv
      have hBShCore : baseTv.shape = [1, s, k * h * dh] ∨ baseTv.shape = [1, 1, s, k * h * dh] := by
        rw [hBShEq]; rcases hBSh with rfl | rfl <;> simp [onnxShapeToCoreShape]
      obtain ⟨yCore, envCore', hLe, hOutLt, hNoL, hEvNds, hCoreOut, hLo, hHi, hYSh, hYData⟩ :=
        emitPackedRank5Collapse4D_sim hEm hs hk hh hdh hIdx hBShCore hBLt hBCore
      have hEvROnnx : evalReshape outShape.toArray tvSv = some yCore := by
        unfold evalReshape
        have hPosA : outShape.toArray.all (· > 0) = true := by rw [← Array.all_toList]; exact hOutPos
        simp only [List.toList_toArray, hProdOut.symm, ↓reduceDIte, hPosA, ↓reduceIte, Option.some.injEq]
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
              Nat.div_lt_of_lt_mul hMod,
              Nat.div_lt_of_lt_mul hTop, Nat.mod_lt _ hdh, ?_⟩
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
              Nat.div_lt_of_lt_mul hTop,
              Nat.div_lt_of_lt_mul hMod, Nat.mod_lt _ hdh, ?_⟩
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
          hFlatEq.symm ▸ (hProdOut ▸ hi1)
        have h1Y : (if swapSH then (hi * s + si) * dh + di else (si * h + hi) * dh + di) < shapeProd yCore.shape :=
          hFlatEq.symm ▸ hi2
        have hFin2 : (⟨i, hi2⟩ : Fin (shapeProd yCore.shape)) = ⟨_, h1Y⟩ := Fin.ext hFlatEq.symm
        dsimp only
        rw [show (⟨i, _⟩ : Fin (shapeProd tvSv.shape)) = ⟨_, h1Sv⟩ from Fin.ext hFlatEq.symm, hFin2]
        rw [hDataSv si hi di hsi hhi hdi h1Sv hInLtB, hYData si hi di hsi hhi hdi h1Y hInLtB]
      have hLiftY : liftOnnxToCoreTensorVal yCore = yCore := by
        apply liftOnnxToCoreTensorVal_eq_self; rw [hYSh]; cases swapSH <;> rfl
      refine ⟨_, envCore', mkEvalSqueeze tvSv yCore outShape hOnnxSv hSqSpec hEvROnnx, hEvNds, ?_, fun hNN => ⟨?_, ?_⟩⟩
      · exact lowerStateRel_add_mp_act hRel hOutParts.1 hLe hOutLt (hYSh.trans hOutEq.symm)
          hOutDims (hLiftY.symm ▸ hCoreOut) hLo (fun v hv => (hHi v hv).trans (hRel.freshCore v (Nat.le_trans hLe hv)))
      · rw [evalNodes_onnx_eq_core_of_no_lut envCore rNds hNoL]; exact hEvNds
      · obtain ⟨tv0, hO0, hNN0⟩ := hNN.2 nd.inputs[0]! _ hSv
        have hEq : tv0 = tvSv := Option.some.inj (hO0.symm.trans hOnnxSv); subst hEq
        have hYNN : ∀ i, isF16NaN (yCore.data i) = false := by
          intro i
          unfold evalReshape at hEvROnnx
          have hPosA : outShape.toArray.all (· > 0) = true := by rw [← Array.all_toList]; exact hOutPos
          simp only [List.toList_toArray, hProdOut.symm, ↓reduceDIte, hPosA, ↓reduceIte, Option.some.injEq] at hEvROnnx
          cases hEvROnnx; exact hNN0 _
        exact allNonNaNExt_add_mp_act hRel hOutParts.1 hNN hYNN
    | flatView baseVid baseSh symSh =>
      rcases hSvValid with ⟨_, hProdS, hPosS, hBLt, _, baseTv, hBCore, hBShEq, hDataSv⟩
      obtain ⟨hOutDimsN, h3⟩ := except_ite_throw_v h2
      have hOutDims : (onnxShapeToDims? outShape).isSome = true := by
        cases hD : onnxShapeToDims? outShape with | none => simp [hD] at hOutDimsN | some _ => rfl
      exact finishBridged baseVid baseSh outShape baseTv tvSv hOnnxSv (hTvSvSh.symm ▸ hPosS) hCompTv hOutDims
        hBLt hBCore hBShEq (by rw [hTvSvSh]; exact hProdS) hDataSv h3 (fun hNN => by
          obtain ⟨tv0, hO0, hNN0⟩ := hNN.2 nd.inputs[0]! _ hSv
          have hEq : tv0 = tvSv := Option.some.inj (hO0.symm.trans hOnnxSv); subst hEq; exact hNN0)
    | packedReshape baseVid baseSh s k h dh =>
      rcases hSvValid with ⟨_, hs, hk, hh, hdh, hBSh, hBLt, _, baseTv, hBCore, hBShEq, hDataSv⟩
      obtain ⟨hOutDimsN, h3⟩ := except_ite_throw_v h2
      have hOutDims : (onnxShapeToDims? outShape).isSome = true := by
        cases hD : onnxShapeToDims? outShape with | none => simp [hD] at hOutDimsN | some _ => rfl
      have hPosS : tvSv.shape.all (· > 0) = true := by rw [hTvSvSh]; simp [OnnxSymView.shape, hs, hk, hh, hdh]
      have hProdIn : shapeProd tvSv.shape = shapeProd baseSh := by
        rw [hTvSvSh]; rcases hBSh with rfl | rfl <;> simp [OnnxSymView.shape, shapeProd, Nat.mul_assoc]
      exact finishBridged baseVid baseSh outShape baseTv tvSv hOnnxSv hPosS hCompTv hOutDims
        hBLt hBCore hBShEq hProdIn hDataSv h3 (fun hNN => by
          obtain ⟨tv0, hO0, hNN0⟩ := hNN.2 nd.inputs[0]! _ hSv
          have hEq : tv0 = tvSv := Option.some.inj (hO0.symm.trans hOnnxSv); subst hEq; exact hNN0)
    | packedPermuted _ _ _ _ _ _ _ _ => cases h2
  | none =>
    simp only [hSv] at h1
    obtain ⟨⟨inVid, inShape⟩, hInAct, h2⟩ := except_bind_ok h1
    obtain ⟨outShape, hComp, h3⟩ := except_bind_ok h2
    obtain ⟨hOutDimsN, h4⟩ := except_ite_throw_v h3
    have hOutDims : (onnxShapeToDims? outShape).isSome = true := by
      cases hD : onnxShapeToDims? outShape with | none => simp [hD] at hOutDimsN | some _ => rfl
    have hLu := lookupActivation_ok hInAct
    obtain ⟨hInLt, tvIn, hOnnxIn, hCoreIn, hTvSh, hInDimsFn⟩ := hRel.mpValid nd.inputs[0]! inVid inShape false hLu
    simp only [Bool.false_eq_true, ↓reduceIte] at hCoreIn
    have hPosIn : tvIn.shape.all (· > 0) = true := by
      rw [hTvSh]; exact onnxShapeToDims?_pos (Option.isSome_iff_exists.mp (hInDimsFn rfl)).choose_spec
    exact finishBridged inVid inShape outShape (liftOnnxToCoreTensorVal tvIn) tvIn hOnnxIn hPosIn
      (hTvSh.symm ▸ hComp) hOutDims hInLt hCoreIn (by rw [liftOnnxToCoreTensorVal_shape, hTvSh])
      (by rw [hTvSh]) (fun _ _ _ => rfl) h4 (fun hNN => by
        obtain ⟨tv0, hO0, hNN0⟩ := hNN.1 nd.inputs[0]! inVid inShape hLu
        have hEq : tv0 = tvIn := Option.some.inj (hO0.symm.trans hOnnxIn); subst hEq; exact hNN0)

-- ============================================================================
-- 7. `lowerSplitExtended_sim` & `lowerSliceExtended_sim`
-- ============================================================================

private theorem bindPackedSplitSymViews_sim
    {baseVid nextVid s k h dh : Nat} {baseSh : List Nat} {batchFirst swapSH : Bool}
    {envCore : Env CoreQuantScalar} {tvIn : TensorVal UInt16}
    (hValid : SymViewValid (.packedPermuted baseVid baseSh s k h dh batchFirst swapSH) tvIn nextVid envCore) :
    ∀ (names : List String) (sizes : List Nat) (offset : Nat)
      (stCur : LowerState) (evalCur : OnnxEvalState) (symViews' : OnnxSymViewMap),
      stCur.nextVid = nextVid →
      LowerStateRel stCur evalCur envCore →
      (∀ nm ∈ names, nm.isEmpty = false ∧ isNameBoundInState evalCur nm = false) →
      names.Nodup →
      offset + sizes.sum ≤ k →
      bindPackedSplitSymViews baseVid baseSh s k h dh swapSH offset stCur.symViews names sizes = .ok symViews' →
      ∃ env' : OnnxValEnv,
        evalOnnxSplitOutputsExtendedAux tvIn (if batchFirst then 1 else 0) offset evalCur.env names sizes = .ok env' ∧
        LowerStateRel { stCur with symViews := symViews' } { evalCur with env := env' } envCore ∧
        (AllNonNaNExt stCur evalCur →
          (∀ idx, isF16NaN (tvIn.data idx) = false) →
          AllNonNaNExt { stCur with symViews := symViews' } { evalCur with env := env' }) := by
  intro names
  induction names with
  | nil =>
    intro sizes offset stCur evalCur symViews' _ hRelCur _ _ _ hBind
    cases sizes with
    | nil => cases hBind; exact ⟨evalCur.env, rfl, hRelCur, fun hNN _ => hNN⟩
    | cons _ _ => cases hBind
  | cons nm rest ih =>
    intro sizes offset stCur evalCur symViews' hNvEq hRelCur hFresh hNodup hSum hBind
    cases sizes with
    | nil => cases hBind
    | cons sz restSz =>
      unfold bindPackedSplitSymViews at hBind
      by_cases hSz1 : (sz != 1) = true
      · simp only [hSz1, ↓reduceIte] at hBind; cases hBind
      · have hSzF := Bool.eq_false_iff.mpr hSz1
        simp only [hSzF, Bool.false_eq_true, ↓reduceIte] at hBind
        have hSzEq : sz = 1 := by simpa [bne_eq_false_iff_eq] using hSzF
        subst hSzEq
        have hOffLt : offset < k := by simp only [List.sum_cons] at hSum; omega
        have hValidCur : SymViewValid (.packedPermuted baseVid baseSh s k h dh batchFirst swapSH) tvIn stCur.nextVid envCore :=
          hNvEq.symm ▸ hValid
        obtain ⟨tvSl, hEvSl, hValidSl, hSlNN⟩ := evalSlice_packedPermuted_valid hValidCur hOffLt
        have hNmProp := hFresh nm List.mem_cons_self
        have hNmParts := isNameBoundInState_false_parts hNmProp.2
        have hRelNext := lowerStateRel_add_symView hRelCur hNmParts.1 hValidSl
        obtain ⟨hNotMem, hRestNodup⟩ := List.nodup_cons.mp hNodup
        have hFreshRest : ∀ nm' ∈ rest, nm'.isEmpty = false ∧
            isNameBoundInState { evalCur with env := (nm, tvSl) :: evalCur.env } nm' = false := by
          intro nm' hMem
          have hP := hFresh nm' (List.mem_cons_of_mem _ hMem)
          refine ⟨hP.1, ?_⟩
          have hNe : (nm == nm') = false := beq_false_of_ne (fun hEq => hNotMem (hEq ▸ hMem))
          have hOld := hP.2
          unfold isNameBoundInState at hOld ⊢
          dsimp only
          unfold onnxValEnvLookup; simp only [hNe, Bool.false_eq_true, ↓reduceIte]; exact hOld
        have hSumRest : (offset + 1) + restSz.sum ≤ k := by simp only [List.sum_cons] at hSum; omega
        obtain ⟨env', hEvRest, hRelEnd, hNNEnd⟩ :=
          ih restSz (offset + 1) { stCur with symViews := (nm, .packedSliced baseVid baseSh s k h dh offset swapSH) :: stCur.symViews }
            { evalCur with env := (nm, tvSl) :: evalCur.env } symViews' hNvEq hRelNext hFreshRest hRestNodup hSumRest hBind
        refine ⟨env', ?_, hRelEnd, fun hNN hTvNN => hNNEnd (allNonNaNExt_add_symView hRelCur hNmParts.1 hNN (hSlNN hTvNN)) hTvNN⟩
        unfold evalOnnxSplitOutputsExtendedAux
        dsimp only
        have hRk5 : tvIn.shape.length = 5 := by
          rw [hValid.1]; cases batchFirst <;> cases swapSH <;> rfl
        rw [hRk5, hEvSl]; exact hEvRest

theorem lowerSplitExtended_sim
    {opset : Int} {st st' : LowerState} {nds : List (IRNode CoreOp)} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hOp : nd.opType = "Split")
    (hStep : lowerSplitExtended opset st nd = .ok (st', nds))
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st st' nd nds evalSt envCore := by
  obtain ⟨hFreshEval, hOutProps⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  have hNodup := (checkOutputsFresh_nodup [] nd.outputs.toList hFresh).1
  unfold lowerSplitExtended at hStep
  by_cases hIn1 : nd.inputs.size >= 1
  · simp only [hIn1, ↓reduceIte] at hStep
    cases hSv : lookupSymView st.symViews nd.inputs[0]! with
    | some sv =>
      simp only [hSv] at hStep
      obtain ⟨hOp13, h1⟩ := except_ite_prop_throw_v hStep
      obtain ⟨hIO, h2⟩ := except_ite_throw_v h1
      obtain ⟨hOuts, h3⟩ := except_ite_throw_v h2
      obtain ⟨attrs, hAttrs, h4⟩ := except_bind_ok h3
      obtain ⟨tvSv, hOnnxSv, hSvValid, _⟩ := hRel.symValid nd.inputs[0]! sv hSv
      cases sv with
      | packedPermuted baseVid baseSh s k h dh batchFirst swapSH =>
        dsimp only at h4
        obtain ⟨hAxEqB, h5⟩ := except_ite_throw_v h4
        have hSplitSplit : ∃ (splitVals? : Option (Array Int)) (sizes : List Nat) (symViews' : OnnxSymViewMap),
            (if (nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty) = true then
              match onnxInt64EnvLookup evalSt.int64Inits nd.inputs[1]! with
              | some splitSpec =>
                if (splitSpec.shape.length != 1) = true then
                  throw s!"evalOnnxNode: Split split tensor '{nd.inputs[1]!}' must be 1D, got shape {splitSpec.shape}"
                else pure (some splitSpec.values)
              | none => throw s!"evalOnnxNode: Split split input '{nd.inputs[1]!}' must be a static INT64 tensor"
            else pure none) = Except.ok splitVals? ∧
            resolveOnnxSplitSizes opset k nd.outputs.size attrs.numOutputs? splitVals? = .ok sizes ∧
            bindPackedSplitSymViews baseVid baseSh s k h dh swapSH 0 st.symViews nd.outputs.toList sizes = .ok symViews' ∧
            st' = { st with symViews := symViews' } ∧ nds = [] := by
          by_cases h2In : (nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty) = true
          · simp only [h2In, ↓reduceIte] at h5 ⊢
            cases hSp : onnxInt64EnvLookup st.int64Inits nd.inputs[1]! with
            | none => simp [hSp, throw, MonadExcept.throw, bind, Except.bind] at h5
            | some sp =>
              simp only [hSp] at h5
              obtain ⟨h1D, h5b⟩ := except_ite_throw_v h5
              simp only [bind, Except.bind, pure, Except.pure] at h5b
              obtain ⟨sizes, hSizes, h7⟩ := except_bind_ok h5b
              obtain ⟨symViews', hBind, hPure⟩ := except_bind_ok h7
              cases hPure
              refine ⟨some sp.values, sizes, symViews', ?_, hSizes, hBind, rfl, rfl⟩
              rw [← hRel.int64InitsEq, hSp]; simp only [h1D, Bool.false_eq_true, ↓reduceIte]; rfl
          · have h2F := Bool.eq_false_iff.mpr h2In
            simp only [h2F, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h5 ⊢
            obtain ⟨sizes, hSizes, h7⟩ := except_bind_ok h5
            obtain ⟨symViews', hBind, hPure⟩ := except_bind_ok h7
            cases hPure
            exact ⟨none, sizes, symViews', rfl, hSizes, hBind, rfl, rfl⟩
        obtain ⟨splitVals?, sizes, symViews', hSplitVSpec, hSizes, hBind, rfl, rfl⟩ := hSplitSplit
        have hTvSh := hSvValid.1
        have hRk5 : tvSv.shape.length = 5 := by rw [hTvSh]; cases batchFirst <;> cases swapSH <;> rfl
        have hAxEq : (if attrs.axis < 0 then attrs.axis + (5 : Int) else attrs.axis) =
            (if batchFirst then (1 : Int) else (0 : Int)) := by
          cases batchFirst <;> simpa [bne_eq_false_iff_eq] using hAxEqB
        have hAxBnd : ((if attrs.axis < 0 then attrs.axis + (tvSv.shape.length : Int) else attrs.axis) < 0 ||
            (if attrs.axis < 0 then attrs.axis + (tvSv.shape.length : Int) else attrs.axis) >= (tvSv.shape.length : Int)) = false := by
          rw [hRk5]
          change ((if attrs.axis < 0 then attrs.axis + (5 : Int) else attrs.axis) < 0 ||
              (if attrs.axis < 0 then attrs.axis + (5 : Int) else attrs.axis) >= (5 : Int)) = false
          rw [hAxEq]; cases batchFirst <;> decide
        have hAxNat : (if attrs.axis < 0 then attrs.axis + (tvSv.shape.length : Int) else attrs.axis).toNat =
            if batchFirst then 1 else 0 := by
          rw [hRk5]
          change (if attrs.axis < 0 then attrs.axis + (5 : Int) else attrs.axis).toNat = if batchFirst then 1 else 0
          rw [hAxEq]; cases batchFirst <;> rfl
        have hDimK : tvSv.shape.getD (if batchFirst then 1 else 0) 0 = k := by
          rw [hTvSh]; cases batchFirst <;> cases swapSH <;> rfl
        have hSumLe : 0 + sizes.sum ≤ k := by
          have hSum := resolveOnnxSplitSizes_sum hSizes; omega
        obtain ⟨env', hEvAux, hRelEnd, hNNEnd⟩ :=
          bindPackedSplitSymViews_sim hSvValid nd.outputs.toList sizes 0 st evalSt symViews' rfl
            hRel hOutProps hNodup hSumLe hBind
        have hPosSv : tvSv.shape.all (· > 0) = true := by
          rcases hSvValid with ⟨_, hs, hk, hh, hdh, _⟩
          rw [hTvSh]; cases batchFirst <;> cases swapSH <;> simp [OnnxSymView.shape, hs, hk, hh, hdh]
        have hEvExt : evalOnnxNodeExtended opset evalSt nd = .ok { evalSt with env := env' } := by
          have hAxNat' : (if attrs.axis < 0 then attrs.axis + ((5 : Nat) : Int) else attrs.axis).toNat =
              if batchFirst then 1 else 0 := by rw [← hRk5]; exact hAxNat
          have hAxBnd' : ((if attrs.axis < 0 then attrs.axis + ((5 : Nat) : Int) else attrs.axis) < 0 ||
              (if attrs.axis < 0 then attrs.axis + ((5 : Nat) : Int) else attrs.axis) >= ((5 : Nat) : Int)) = false := by
            rw [← hRk5]; exact hAxBnd
          unfold evalOnnxNodeExtended evalOnnxSplitExtended
          simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
            hFreshEval, hOp, hOp13, hIO, hOuts, hAttrs, hOnnxSv, hRk5,
            hPosSv, Bool.not_true, show (5 == 0 || false) = false from rfl, hAxBnd']
          by_cases h2In : (nd.inputs.size == 2 && !nd.inputs[1]!.isEmpty) = true
          · simp only [h2In, ↓reduceIte] at hSplitVSpec ⊢
            cases hSp : onnxInt64EnvLookup evalSt.int64Inits nd.inputs[1]! with
            | none => simp [hSp] at hSplitVSpec
            | some sp =>
              simp only [hSp] at hSplitVSpec ⊢
              split at hSplitVSpec
              · cases hSplitVSpec
              · rename_i h1D; cases hSplitVSpec
                have h1DF := Bool.eq_false_iff.mpr h1D
                simp only [h1DF, Bool.false_eq_true, ↓reduceIte, hAxNat', hDimK, hSizes, hEvAux]
          · have h2F := Bool.eq_false_iff.mpr h2In
            simp only [h2F, Bool.false_eq_true, ↓reduceIte] at hSplitVSpec ⊢
            cases hSplitVSpec
            simp only [hAxNat', hDimK, hSizes, hEvAux]
        refine ⟨_, envCore, hEvExt, rfl, hRelEnd, fun hNN => ⟨rfl, ?_⟩⟩
        obtain ⟨tv0, hO0, hNN0⟩ := hNN.2 nd.inputs[0]! _ hSv
        have hEq : tv0 = tvSv := Option.some.inj (hO0.symm.trans hOnnxSv); subst hEq
        exact hNNEnd hNN hNN0
      | packedReshape _ _ _ _ _ _ => cases h4
      | packedSliced _ _ _ _ _ _ _ _ => cases h4
      | flatView _ _ _ => cases h4
    | none =>
      simp only [hSv] at hStep
      obtain ⟨⟨nv1, mp1, nds1⟩, hSp, hPure⟩ := except_bind_ok hStep
      cases hPure
      have hDisjI := checkOutputsDisjointFromInt64_of_fresh st.int64Inits nd.outputs.toList
        (fun nm hm => by rw [hRel.int64InitsEq, (isNameBoundInState_false_parts (hOutProps nm hm).2).2.1]; rfl)
      have hDisjQ := checkOutputsDisjointFromQuant_of_fresh st.quantInits nd.outputs.toList
        (fun nm hm => by rw [hRel.quantInitsEq, (isNameBoundInState_false_parts (hOutProps nm hm).2).2.2.1]; rfl)
      have hDisjD := checkOutputsDisjointFromDeqLower_of_fresh st.deqMp nd.outputs.toList
        (fun nm hm => by
          have := (isNameBoundInState_false_parts (hOutProps nm hm).2).2.2.2.2
          have hE := hRel.deqRel.1 nm; rw [this] at hE; exact hE)
      have hLegStep : lowerOnnxNode opset [] st.int64Inits st.quantInits st.nextVid st.mp st.deqMp nd =
          .ok (nv1, mp1, st.int64Inits, st.deqMp, nds1) := by
        unfold lowerOnnxNode
        simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
          hDisjI, hDisjQ, hDisjD, hOp, hSp]
      exact liftLegacyStep_sim hRel hFresh (fun _ _ hm => by cases hm) hLegStep (fun hEvSub => by
        have hExt : OnnxNodeEnvExtends [] evalSt.fp16Inits (restrictOnnxValEnv st.mp evalSt.env) evalSt.env nd.outputs.toList := by
          unfold OnnxNodeEnvExtends
          exact ⟨(fun _ _ h => by cases h),
          (fun nm tv h => by rw [onnxValEnvLookup_restrictOnnxValEnv] at h; split at h <;> first | exact h | cases h),
            (fun nm hm => by rw [(isNameBoundInState_false_parts (hOutProps nm hm).2).1]; rfl)⟩
        obtain ⟨added, hSubEq, hMem, hEvFull⟩ := evalOnnxNode_env_lift hExt hEvSub
        refine ⟨added, hSubEq, hMem, ?_⟩
        rw [hRel.quantInitsEq, hRel.int64InitsEq] at hEvFull
        unfold evalOnnxNode at hEvFull
        obtain ⟨_, ha1⟩ := except_ite_throw_v hEvFull
        obtain ⟨_, _, ha2⟩ := except_bind_ok ha1
        obtain ⟨_, _, ha3⟩ := except_bind_ok ha2
        obtain ⟨_, _, ha4⟩ := except_bind_ok ha3
        simp only [hOp] at ha4
        obtain ⟨envSp, hSpE, hP⟩ := except_bind_ok ha4
        cases hP
        unfold evalOnnxNodeExtended
        simp only [bind, Except.bind, hDom, Bool.false_eq_true, ↓reduceIte,
          hFreshEval, hOp]
        rw [evalOnnxSplit_implies_extended hSpE, hRel.int64InitsEq])
  · simp only [hIn1, ↓reduceIte] at hStep; cases hStep

theorem lowerSliceExtended_sim
    {opset : Int} {st st' : LowerState} {nds : List (IRNode CoreOp)} {nd : OnnxNode}
    {evalSt : OnnxEvalState} {envCore : Env CoreQuantScalar}
    (hDom : (!nd.domain.isEmpty && nd.domain != "ai.onnx") = false)
    (hFresh : checkOutputsFreshInLowerState st [] nd.outputs.toList = .ok ())
    (hNotI64 : (decide (nd.inputs.size ≥ 1) && (onnxInt64EnvLookup st.int64Inits nd.inputs[0]!).isSome) = false)
    (hOp : nd.opType = "Slice")
    (hStep : lowerSliceExtended opset st nd = .ok (st', nds))
    (hRel : LowerStateRel st evalSt envCore) :
    LowerOnnxNodeExtResult opset st st' nd nds evalSt envCore := by
  obtain ⟨hFreshEval, hOutProps⟩ := hRel.checkOutputsFresh_eq [] nd.outputs.toList hFresh
  have hNotI640 : (decide (nd.inputs.size ≥ 1) && (onnxInt64EnvLookup evalSt.int64Inits nd.inputs[0]!).isSome) = false := by
    rw [← hRel.int64InitsEq]; exact hNotI64
  unfold lowerSliceExtended at hStep
  by_cases hIn1 : nd.inputs.size >= 1
  · simp only [hIn1, ↓reduceIte] at hStep
    cases hSv : lookupSymView st.symViews nd.inputs[0]! with
    | some sv =>
      simp only [hSv] at hStep
      obtain ⟨hOp10, h1⟩ := except_ite_prop_throw_v hStep
      obtain ⟨hIO, h2⟩ := except_ite_throw_v h1
      obtain ⟨hAttr, h3⟩ := except_ite_throw_v h2
      obtain ⟨starts, hStarts, h4⟩ := except_bind_ok h3
      obtain ⟨ends, hEnds, h5⟩ := except_bind_ok h4
      obtain ⟨hSE, h6⟩ := except_ite_throw_v h5
      have hOut1 : nd.outputs.size = 1 := by simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
      have hOutProp := hOutProps nd.outputs[0]! (array_toList_get0_mem hOut1)
      have hOutParts := isNameBoundInState_false_parts hOutProp.2
      obtain ⟨tvSv, hOnnxSv, hSvValid, _⟩ := hRel.symValid nd.inputs[0]! sv hSv
      -- Factor out the axes/steps continuation so both `if` branches share one clean proof
      have hExtractAxStp : ∃ (axes steps : Array Int),
          (if (nd.inputs.size >= 4 && !nd.inputs[3]!.isEmpty) = true then
            lookupOnnxSliceInt64Param "axes" evalSt.int64Inits nd.inputs[3]! >>= fun a =>
              if (a.size != starts.size) = true then
                throw s!"evalOnnxNode: Slice axes length {a.size} != starts length {starts.size}"
              else pure a
          else pure ((List.range starts.size).map Int.ofNat).toArray) = Except.ok axes ∧
          (if (nd.inputs.size >= 5 && !nd.inputs[4]!.isEmpty) = true then
            lookupOnnxSliceInt64Param "steps" evalSt.int64Inits nd.inputs[4]! >>= fun s =>
              if (s.size != starts.size) = true then
                throw s!"evalOnnxNode: Slice steps length {s.size} != starts length {starts.size}"
              else pure s
          else pure (Array.replicate starts.size (1 : Int))) = Except.ok steps ∧
          (do
            let (beg, en, stp) ←
              applyOnnxSliceSpecs sv.shape (Array.replicate 5 0) sv.shape.toArray (Array.replicate 5 1) []
                axes.toList starts.toList ends.toList steps.toList
            if !validSliceParams sv.shape beg en stp then
              throw s!"lowerOnnxToCore: rank-5 Slice invalid bounds for {sv.shape}"
            match sv with
            | .packedPermuted baseVid baseSh s k h dh batchFirst swapSH =>
              let kAx := if batchFirst then 1 else 0
              let sel := beg.getD kAx 0
              let expectedBeg := (Array.replicate 5 0).set! kAx sel
              let expectedEn := sv.shape.toArray.set! kAx (sel + 1)
              if beg == expectedBeg && en == expectedEn && stp == Array.replicate 5 1 then
                pure ({ st with symViews := (nd.outputs[0]!, .packedSliced baseVid baseSh s k h dh sel swapSH) :: st.symViews }, [])
              else
                throw s!"lowerOnnxToCore: rank-5 Slice must select a single slice along axis {kAx}"
            | _ =>
              throw s!"lowerOnnxToCore: unsupported rank-5 Slice on symbolic view '{nd.inputs[0]!}'") = Except.ok (st', nds) := by
        have hStepCont : ∀ (axes : Array Int),
            (if (nd.inputs.size >= 5 && !nd.inputs[4]!.isEmpty) = true then
              lookupOnnxSliceInt64Param "steps" st.int64Inits nd.inputs[4]! >>= fun s =>
                if (s.size != starts.size) = true then
                  throw "lowerOnnxToCore: Slice steps length mismatch" >>= fun (_ : PUnit) =>
                    pure s >>= fun steps => (do
                      let (beg, en, stp) ← applyOnnxSliceSpecs sv.shape (Array.replicate 5 0) sv.shape.toArray (Array.replicate 5 1) []
                        axes.toList starts.toList ends.toList steps.toList
                      if !validSliceParams sv.shape beg en stp then
                        throw s!"lowerOnnxToCore: rank-5 Slice invalid bounds for {sv.shape}"
                      match sv with
                      | .packedPermuted baseVid baseSh s k h dh batchFirst swapSH =>
                        let kAx := if batchFirst then 1 else 0
                        let sel := beg.getD kAx 0
                        let expectedBeg := (Array.replicate 5 0).set! kAx sel
                        let expectedEn := sv.shape.toArray.set! kAx (sel + 1)
                        if beg == expectedBeg && en == expectedEn && stp == Array.replicate 5 1 then
                          pure ({ st with symViews := (nd.outputs[0]!, .packedSliced baseVid baseSh s k h dh sel swapSH) :: st.symViews }, [])
                        else
                          throw s!"lowerOnnxToCore: rank-5 Slice must select a single slice along axis {kAx}"
                      | _ => throw s!"lowerOnnxToCore: unsupported rank-5 Slice on symbolic view '{nd.inputs[0]!}'")
                else (do
                  let (beg, en, stp) ← applyOnnxSliceSpecs sv.shape (Array.replicate 5 0) sv.shape.toArray (Array.replicate 5 1) []
                    axes.toList starts.toList ends.toList s.toList
                  if !validSliceParams sv.shape beg en stp then
                    throw s!"lowerOnnxToCore: rank-5 Slice invalid bounds for {sv.shape}"
                  match sv with
                  | .packedPermuted baseVid baseSh s k h dh batchFirst swapSH =>
                    let kAx := if batchFirst then 1 else 0
                    let sel := beg.getD kAx 0
                    let expectedBeg := (Array.replicate 5 0).set! kAx sel
                    let expectedEn := sv.shape.toArray.set! kAx (sel + 1)
                    if beg == expectedBeg && en == expectedEn && stp == Array.replicate 5 1 then
                      pure ({ st with symViews := (nd.outputs[0]!, .packedSliced baseVid baseSh s k h dh sel swapSH) :: st.symViews }, [])
                    else
                      throw s!"lowerOnnxToCore: rank-5 Slice must select a single slice along axis {kAx}"
                  | _ => throw s!"lowerOnnxToCore: unsupported rank-5 Slice on symbolic view '{nd.inputs[0]!}'")
            else (do
              let steps := Array.replicate starts.size (1 : Int)
              let (beg, en, stp) ← applyOnnxSliceSpecs sv.shape (Array.replicate 5 0) sv.shape.toArray (Array.replicate 5 1) []
                axes.toList starts.toList ends.toList steps.toList
              if !validSliceParams sv.shape beg en stp then
                throw s!"lowerOnnxToCore: rank-5 Slice invalid bounds for {sv.shape}"
              match sv with
              | .packedPermuted baseVid baseSh s k h dh batchFirst swapSH =>
                let kAx := if batchFirst then 1 else 0
                let sel := beg.getD kAx 0
                let expectedBeg := (Array.replicate 5 0).set! kAx sel
                let expectedEn := sv.shape.toArray.set! kAx (sel + 1)
                if beg == expectedBeg && en == expectedEn && stp == Array.replicate 5 1 then
                  pure ({ st with symViews := (nd.outputs[0]!, .packedSliced baseVid baseSh s k h dh sel swapSH) :: st.symViews }, [])
                else
                  throw s!"lowerOnnxToCore: rank-5 Slice must select a single slice along axis {kAx}"
              | _ => throw s!"lowerOnnxToCore: unsupported rank-5 Slice on symbolic view '{nd.inputs[0]!}'")) = Except.ok (st', nds) →
            ∃ steps,
              (if (nd.inputs.size >= 5 && !nd.inputs[4]!.isEmpty) = true then
                lookupOnnxSliceInt64Param "steps" evalSt.int64Inits nd.inputs[4]! >>= fun s =>
                  if (s.size != starts.size) = true then
                    throw s!"evalOnnxNode: Slice steps length {s.size} != starts length {starts.size}"
                  else pure s
              else pure (Array.replicate starts.size (1 : Int))) = Except.ok steps ∧
              (do
                let (beg, en, stp) ← applyOnnxSliceSpecs sv.shape (Array.replicate 5 0) sv.shape.toArray (Array.replicate 5 1) []
                  axes.toList starts.toList ends.toList steps.toList
                if !validSliceParams sv.shape beg en stp then
                  throw s!"lowerOnnxToCore: rank-5 Slice invalid bounds for {sv.shape}"
                match sv with
                | .packedPermuted baseVid baseSh s k h dh batchFirst swapSH =>
                  let kAx := if batchFirst then 1 else 0
                  let sel := beg.getD kAx 0
                  let expectedBeg := (Array.replicate 5 0).set! kAx sel
                  let expectedEn := sv.shape.toArray.set! kAx (sel + 1)
                  if beg == expectedBeg && en == expectedEn && stp == Array.replicate 5 1 then
                    pure ({ st with symViews := (nd.outputs[0]!, .packedSliced baseVid baseSh s k h dh sel swapSH) :: st.symViews }, [])
                  else
                    throw s!"lowerOnnxToCore: rank-5 Slice must select a single slice along axis {kAx}"
                | _ => throw s!"lowerOnnxToCore: unsupported rank-5 Slice on symbolic view '{nd.inputs[0]!}'") = Except.ok (st', nds) := by
          intro axes hStpC
          by_cases h5I : (nd.inputs.size >= 5 && !nd.inputs[4]!.isEmpty) = true
          · simp only [h5I, ↓reduceIte] at hStpC ⊢
            obtain ⟨s0, hs0, hP⟩ := except_bind_ok hStpC
            obtain ⟨hsSz, hP2⟩ := except_ite_throw_v hP
            refine ⟨s0, ?_, hP2⟩
            rw [← hRel.int64InitsEq, hs0]; simp only [bind, Except.bind, hsSz, Bool.false_eq_true, ↓reduceIte]; rfl
          · have h5F := Bool.eq_false_iff.mpr h5I
            simp only [h5F, Bool.false_eq_true, ↓reduceIte] at hStpC ⊢
            exact ⟨Array.replicate starts.size (1 : Int), rfl, hStpC⟩
        by_cases h4I : (nd.inputs.size >= 4 && !nd.inputs[3]!.isEmpty) = true
        · simp only [h4I, ↓reduceIte] at h6 ⊢
          obtain ⟨a0, ha0, h6a⟩ := except_bind_ok h6
          obtain ⟨haSz, h6b⟩ := except_ite_throw_v h6a
          obtain ⟨steps, hStpSp, hCont⟩ := hStepCont a0 h6b
          refine ⟨a0, steps, ?_, hStpSp, hCont⟩
          rw [← hRel.int64InitsEq, ha0]; simp only [bind, Except.bind, haSz, Bool.false_eq_true, ↓reduceIte]; rfl
        · have h4F := Bool.eq_false_iff.mpr h4I
          simp only [h4F, Bool.false_eq_true, ↓reduceIte] at h6 ⊢
          obtain ⟨steps, hStpSp, hCont⟩ := hStepCont ((List.range starts.size).map Int.ofNat).toArray h6
          exact ⟨((List.range starts.size).map Int.ofNat).toArray, steps, rfl, hStpSp, hCont⟩
      obtain ⟨axes, steps, hAxesSpec, hStepsSpec, h8⟩ := hExtractAxStp
      obtain ⟨⟨beg, en, stp⟩, hApp, h9⟩ := except_bind_ok h8
      obtain ⟨hValidP, h10⟩ := except_ite_throw_v h9
      cases sv with
      | packedPermuted baseVid baseSh s k h dh batchFirst swapSH =>
        dsimp only at h10
        by_cases hEqSl : (beg == (Array.replicate 5 0).set! (if batchFirst then 1 else 0) (beg.getD (if batchFirst then 1 else 0) 0) &&
            en == (OnnxSymView.packedPermuted baseVid baseSh s k h dh batchFirst swapSH).shape.toArray.set!
              (if batchFirst then 1 else 0) (beg.getD (if batchFirst then 1 else 0) 0 + 1) &&
            stp == Array.replicate 5 1) = true
        · simp only [hEqSl, ↓reduceIte] at h10; cases h10
          simp only [Bool.and_eq_true, beq_iff_eq] at hEqSl
          rcases hEqSl with ⟨⟨hBegEq, hEnEq⟩, hStpEq⟩
          let kAx := if batchFirst then 1 else 0
          let sel := beg.getD kAx 0
          have hSelLt : sel < k := by
            have hValT : validSliceParams (OnnxSymView.packedPermuted baseVid baseSh s k h dh batchFirst swapSH).shape beg en stp = true := by
              simpa [Bool.not_eq_false'] using hValidP
            unfold validSliceParams at hValT
            have hDimK : (OnnxSymView.packedPermuted baseVid baseSh s k h dh batchFirst swapSH).shape.getD kAx 0 = k := by
              cases batchFirst <;> cases swapSH <;> rfl
            have hKAxLt : kAx < (OnnxSymView.packedPermuted baseVid baseSh s k h dh batchFirst swapSH).shape.length := by
              cases batchFirst <;> cases swapSH <;> simp [kAx, OnnxSymView.shape]
            have hAll := (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hValT).2) kAx (List.mem_range.mpr hKAxLt)
            simp only [Bool.and_eq_true, decide_eq_true_eq, hDimK] at hAll
            have hEnK : en.getD kAx 0 = sel + 1 := by
              rw [hEnEq]; cases batchFirst <;> cases swapSH <;> rfl
            rw [hEnK] at hAll; omega
          obtain ⟨tvOut, hEvSl, hValidOut, hOutNN⟩ := evalSlice_packedPermuted_valid hSvValid hSelLt
          have hEvSl' : evalSlice beg en stp tvSv = some tvOut := by
            rw [hBegEq, hEnEq, hStpEq, ← hSvValid.1]; exact hEvSl
          have hEvExt : evalOnnxNodeExtended opset evalSt nd = .ok { evalSt with env := (nd.outputs[0]!, tvOut) :: evalSt.env } := by
            have hRk5 : tvSv.shape.length = 5 := by rw [hSvValid.1]; cases batchFirst <;> cases swapSH <;> rfl
            have hSENe : (starts.size != ends.size) = false := (Bool.or_eq_false_iff.mp hSE).1
            have hMGt : ¬(starts.size > tvSv.shape.length) := by
              rw [hRk5]; exact decide_eq_false_iff_not.mp (Bool.or_eq_false_iff.mp hSE).2
            have hStartsE : lookupOnnxSliceInt64Param "starts" evalSt.int64Inits nd.inputs[1]! = .ok starts := by
              rw [← hRel.int64InitsEq]; exact hStarts
            have hEndsE : lookupOnnxSliceInt64Param "ends" evalSt.int64Inits nd.inputs[2]! = .ok ends := by
              rw [← hRel.int64InitsEq]; exact hEnds
            have hSlEv : evalOnnxSlice opset evalSt.int64Inits evalSt.env nd = .ok ((nd.outputs[0]!, tvOut) :: evalSt.env) := by
              unfold evalOnnxSlice
              simp only [bind, Except.bind, pure, Except.pure, hOp10, hIO, hAttr, hOutProp.1, hOutParts.1, hOutParts.2.1,
                Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hOnnxSv, hStartsE, hEndsE, hSENe, hMGt]
              by_cases h4I : (nd.inputs.size >= 4 && !nd.inputs[3]!.isEmpty) = true
              · simp only [h4I, ↓reduceIte] at hAxesSpec ⊢
                obtain ⟨a0, ha0, hPa⟩ := except_bind_ok hAxesSpec
                split at hPa
                · cases hPa
                · rename_i haSz; cases hPa
                  have haSzF := Bool.eq_false_iff.mpr haSz
                  rw [ha0]; simp only [haSzF, Bool.false_eq_true, ↓reduceIte]
                  by_cases h5I : (nd.inputs.size >= 5 && !nd.inputs[4]!.isEmpty) = true
                  · simp only [h5I, ↓reduceIte] at hStepsSpec ⊢
                    obtain ⟨s0, hs0, hPs⟩ := except_bind_ok hStepsSpec
                    split at hPs
                    · cases hPs
                    · rename_i hsSz; cases hPs
                      have hsSzF := Bool.eq_false_iff.mpr hsSz
                      rw [hs0]; simp only [hsSzF, Bool.false_eq_true, ↓reduceIte]
                      rw [hRk5, hSvValid.1, hApp]; dsimp only; rw [← hSvValid.1, hEvSl']
                  · have h5F := Bool.eq_false_iff.mpr h5I
                    simp only [h5F, Bool.false_eq_true, ↓reduceIte] at hStepsSpec ⊢; cases hStepsSpec
                    rw [hRk5, hSvValid.1, hApp]; dsimp only; rw [← hSvValid.1, hEvSl']
              · have h4F := Bool.eq_false_iff.mpr h4I
                simp only [h4F, Bool.false_eq_true, ↓reduceIte] at hAxesSpec ⊢; cases hAxesSpec
                by_cases h5I : (nd.inputs.size >= 5 && !nd.inputs[4]!.isEmpty) = true
                · simp only [h5I, ↓reduceIte] at hStepsSpec ⊢
                  obtain ⟨s0, hs0, hPs⟩ := except_bind_ok hStepsSpec
                  split at hPs
                  · cases hPs
                  · rename_i hsSz; cases hPs
                    have hsSzF := Bool.eq_false_iff.mpr hsSz
                    rw [hs0]; simp only [hsSzF, Bool.false_eq_true, ↓reduceIte]
                    rw [hRk5, hSvValid.1, hApp]; dsimp only; rw [← hSvValid.1, hEvSl']
                · have h5F := Bool.eq_false_iff.mpr h5I
                  simp only [h5F, Bool.false_eq_true, ↓reduceIte] at hStepsSpec ⊢; cases hStepsSpec
                  rw [hRk5, hSvValid.1, hApp]; dsimp only; rw [← hSvValid.1, hEvSl']
            unfold evalOnnxNodeExtended
            simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
              hFreshEval, hOp, hNotI640]
            rw [hSlEv]
          refine ⟨_, envCore, hEvExt, rfl, lowerStateRel_add_symView hRel hOutParts.1 hValidOut,
            fun hNN => ⟨rfl, ?_⟩⟩
          obtain ⟨tv0, hO0, hNN0⟩ := hNN.2 nd.inputs[0]! _ hSv
          have hEq : tv0 = tvSv := Option.some.inj (hO0.symm.trans hOnnxSv); subst hEq
          exact allNonNaNExt_add_symView hRel hOutParts.1 hNN (hOutNN hNN0)
        · simp only [Bool.eq_false_iff.mpr hEqSl, Bool.false_eq_true, ↓reduceIte] at h10; cases h10
      | packedReshape _ _ _ _ _ _ => cases h10
      | packedSliced _ _ _ _ _ _ _ _ => cases h10
      | flatView _ _ _ => cases h10
    | none =>
      simp only [hSv] at hStep
      obtain ⟨⟨nv1, mp1, nds1⟩, hSl, hPure⟩ := except_bind_ok hStep
      cases hPure
      have hDisjI := checkOutputsDisjointFromInt64_of_fresh st.int64Inits nd.outputs.toList
        (fun nm hm => by rw [hRel.int64InitsEq, (isNameBoundInState_false_parts (hOutProps nm hm).2).2.1]; rfl)
      have hDisjQ := checkOutputsDisjointFromQuant_of_fresh st.quantInits nd.outputs.toList
        (fun nm hm => by rw [hRel.quantInitsEq, (isNameBoundInState_false_parts (hOutProps nm hm).2).2.2.1]; rfl)
      have hDisjD := checkOutputsDisjointFromDeqLower_of_fresh st.deqMp nd.outputs.toList
        (fun nm hm => by
          have := (isNameBoundInState_false_parts (hOutProps nm hm).2).2.2.2.2
          have hE := hRel.deqRel.1 nm; rw [this] at hE; exact hE)
      have hLegStep : lowerOnnxNode opset [] st.int64Inits st.quantInits st.nextVid st.mp st.deqMp nd =
          .ok (nv1, mp1, st.int64Inits, st.deqMp, nds1) := by
        unfold lowerOnnxNode
        simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
          hDisjI, hDisjQ, hDisjD, hOp]
        rw [hSl]; rfl
      exact liftLegacyStep_sim hRel hFresh (fun _ _ hm => by cases hm) hLegStep (fun hEvSub => by
        have hExt : OnnxNodeEnvExtends [] evalSt.fp16Inits (restrictOnnxValEnv st.mp evalSt.env) evalSt.env nd.outputs.toList := by
          unfold OnnxNodeEnvExtends
          exact ⟨(fun _ _ h => by cases h),
          (fun nm tv h => by rw [onnxValEnvLookup_restrictOnnxValEnv] at h; split at h <;> first | exact h | cases h),
            (fun nm hm => by rw [(isNameBoundInState_false_parts (hOutProps nm hm).2).1]; rfl)⟩
        obtain ⟨added, hSubEq, hMem, hEvFull⟩ := evalOnnxNode_env_lift hExt hEvSub
        refine ⟨added, hSubEq, hMem, ?_⟩
        rw [hRel.quantInitsEq, hRel.int64InitsEq] at hEvFull
        unfold evalOnnxNode at hEvFull
        obtain ⟨_, ha1⟩ := except_ite_throw_v hEvFull
        obtain ⟨_, _, ha2⟩ := except_bind_ok ha1
        obtain ⟨_, _, ha3⟩ := except_bind_ok ha2
        obtain ⟨_, _, ha4⟩ := except_bind_ok ha3
        simp only [hOp] at ha4
        obtain ⟨envSl, hSlE, hP⟩ := except_bind_ok ha4
        cases hP
        unfold evalOnnxNodeExtended
        simp only [bind, Except.bind, pure, Except.pure, hDom, Bool.false_eq_true, ↓reduceIte,
          hFreshEval, hOp, hNotI640]
        rw [hSlE, hRel.int64InitsEq])
  · simp only [hIn1, ↓reduceIte] at hStep; cases hStep

end Vane.Proofs.E2E
